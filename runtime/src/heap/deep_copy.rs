//! Deep copies between heaps and into a heap's own gift window.
//!
//! A copy reads one heap and allocates into another. The source is read
//! through a `HeapView`, an owned snapshot of the source's schema table (and,
//! in debug builds, its address ranges), so a sender that copies into a gift window on its own heap
//! holds one `&mut Heap` and no second reference to the same heap.

use std::cell::RefCell;
use std::ops::ControlFlow;
use std::ptr::{read, write};
use std::rc::Rc;

use super::Heap;
use super::edges_boundary::{for_each_edge, has_edges};
use super::gc::gc_boundary::{copy_slots, naming};
#[cfg(debug_assertions)]
use super::ref_io::ptr_in_ranges;
use super::schema::SchemaRegistry;
use super::stats::StubSite;
use crate::alloc_site::RuntimeAllocSite;
use crate::any_value::{
    AnyValue, AnyValueRef, AnyValueRefPacking, ListCons, ListLink, ListTail, STRUCT_HEADER_SHARED_MASK, Stored,
    ValueKind, bitstring_bit_len, bitstring_header_word, closure_is_continuation, closure_may_hold_heap,
    object_size_of_kind, struct_schema_id,
};
use crate::bits::{BINREF_BYTES, BinView, SharedBinHandle, alloc_binref, alloc_view, shared_bin_freeze};
use crate::resource::{ResourceHandle, ResourceStub, alloc_resource};

/// What a deep copy needs to know about the heap it reads: how its structs are
/// laid out, and, in debug builds, which addresses belong to it. Taken by
/// value, so reading a heap and allocating into a gift window on that same
/// heap needs no second reference to it.
///
/// A copy shares an object named by a literal address and copies every other
/// object, which is the source heap's own.
pub struct HeapView {
    #[cfg(debug_assertions)]
    ranges: Vec<(*mut u8, *mut u8)>,
    schemas: Rc<RefCell<SchemaRegistry>>,
}

impl HeapView {
    /// Whether a copy passes `value` through by pointer. Debug builds check
    /// that the literal bit agrees with where the object lies.
    fn shares(&self, value: AnyValue) -> bool {
        let AnyValue::HeapRef(value_ref) = value else {
            return false;
        };
        let literal = value_ref.is_literal();
        self.assert_classified(value_ref.addr(), literal);
        literal
    }

    /// Debug-only: a source object is in the source heap exactly when it is not a literal.
    fn assert_classified(&self, p: *mut u8, literal: bool) {
        #[cfg(debug_assertions)]
        assert_eq!(
            ptr_in_ranges(p, self.ranges.iter().copied()),
            !literal,
            "{p:p} is {} but lies {} the source heap",
            if literal {
                "a tagged literal"
            } else {
                "an untagged object"
            },
            if literal { "inside" } else { "outside" },
        );
        #[cfg(not(debug_assertions))]
        let _ = (p, literal);
    }
}

impl Heap {
    /// A snapshot of every address range this heap owns right now: the tip,
    /// the tip set aside by an open gift window, and parked blocks.
    pub fn view(&self) -> HeapView {
        HeapView {
            #[cfg(debug_assertions)]
            ranges: self.block_ranges().collect(),
            schemas: Rc::clone(&self.schemas),
        }
    }
}

/// The bytes `deep_copy_any_value` allocates when it copies `values`, without
/// allocating or writing anything.
///
/// It walks what the copy walks: the same kinds, the same ownership test
/// against the source view, and, like the copy, it keeps no record of what it
/// has reached: a subterm reached twice is counted twice, as the copy makes it
/// twice. A copied object has the size of its source, which
/// `object_size_of_kind` states for the collector too. A number, an atom, a pid
/// or the empty list is its own copy and measures nothing.
pub fn measure_deep_copy(values: &[Stored], src_heap: &HeapView) -> usize {
    let mut measure = CopyMeasure { src_heap, bytes: 0 };
    for value in values {
        measure.word(value.word, value.kind as u8);
    }
    measure.bytes
}

struct CopyMeasure<'a> {
    src_heap: &'a HeapView,
    bytes: usize,
}

impl CopyMeasure<'_> {
    /// Count the value a container stores as `word` of kind `tag`, walked from
    /// its raw words with no value decoded along the way; an inline slot, a
    /// literal and the empty list cost a test.
    #[inline(always)]
    fn word(&mut self, word: u64, tag: u8) {
        if !ValueKind::tag_is_heap(tag) {
            return;
        }
        const PACKING: AnyValueRefPacking = AnyValueRefPacking::current();
        let addr = (word & PACKING.address_mask()) as *mut u8;
        if addr.is_null() || PACKING.is_literal(word) {
            return;
        }
        self.src_heap.assert_classified(addr, false);
        if tag == ValueKind::LIST.tag() {
            self.list(addr);
        } else {
            self.object(addr, ValueKind::new(tag).expect("a heap kind"));
        }
    }

    /// Count the object of `kind` at `sp` and what its values reach.
    fn object(&mut self, sp: *mut u8, kind: ValueKind) {
        let src_heap = self.src_heap;
        let schemas = src_heap.schemas.borrow();
        self.bytes += unsafe { object_size(kind, sp, &schemas) };
        match kind {
            // Each copied view arrives with a BinRef of its own.
            ValueKind::BINVIEW => self.bytes += BINREF_BYTES,
            ValueKind::CLOSURE => {
                assert!(
                    !unsafe { closure_is_continuation(sp as *const u8) },
                    "a continuation frame is never part of a copied term"
                );
                if !unsafe { closure_may_hold_heap(sp as *const u8) } {
                    return;
                }
            }
            _ => {}
        }
        if has_edges(kind) {
            let _ = unsafe {
                for_each_edge(sp, kind, &schemas, |slot, kind| {
                    self.word(read(slot), kind.tag());
                    ControlFlow::Continue(())
                })
            };
        }
    }

    /// A list is walked along its spine, like the copy: it stops at the empty
    /// list.
    fn list(&mut self, first: *mut u8) {
        let mut cells = 0;
        let mut cell = first;
        while !cell.is_null() {
            cells += 1;
            let cons = unsafe { &*(cell as *const ListCons) };
            self.word(cons.head, cons.head_tag());
            assert!(
                cons.tail() != ListTail::Hole,
                "a list whose tail is a hole is not a value to copy"
            );
            cell = cons.tail_cell_addr() as *mut u8;
            if !cell.is_null() {
                self.src_heap.assert_classified(cell, false);
            }
        }
        self.bytes += cells * size_of::<ListCons>();
    }
}

pub fn deep_copy_any_value_ref(value: AnyValueRef, src_heap: &HeapView, dst_heap: &mut Heap) -> AnyValueRef {
    if value.is_empty_list() {
        return value;
    }
    match value.tag() {
        ValueKind::NULL => value,
        tag if tag.is_immediate() => value,
        tag if tag.is_heap() => {
            let src = AnyValue::from_ref(value).expect("heap ref value");
            deep_copy_any_value(src, src_heap, dst_heap).ref_word()
        }
        _ => unreachable!("AnyValueRef tag set is exhaustive"),
    }
}

/// The copy of `value` in `dst_heap`, as the pair a container stores. What
/// `measure_deep_copy` counts is what this allocates.
pub fn deep_copy_stored(value: Stored, src_heap: &HeapView, dst_heap: &mut Heap) -> Stored {
    Stored::of(deep_copy_any_value(value.value("deep_copy_stored"), src_heap, dst_heap))
}

pub fn deep_copy_any_value(src: AnyValue, src_heap: &HeapView, dst_heap: &mut Heap) -> AnyValue {
    let Some(sp) = src.heap_addr() else {
        return src;
    };
    if sp.is_null() || src_heap.shares(src) {
        return src;
    }
    AnyValue::heap_ptr(copy_object(src.kind(), sp, src_heap, dst_heap), src.kind())
}

/// The word that names the copy of what `word`, of `kind`, names: `word`
/// itself for an immediate, the empty list or a literal, and otherwise `word`
/// with the copy's address. Any other heap kind with no address is a field a
/// destination has not yet filled, which no send may carry.
fn copy_word(word: u64, kind: ValueKind, src_heap: &HeapView, dst_heap: &mut Heap) -> u64 {
    if !kind.is_heap() {
        return word;
    }
    const PACKING: AnyValueRefPacking = AnyValueRefPacking::current();
    let addr = (word & PACKING.address_mask()) as *mut u8;
    if addr.is_null() {
        assert_eq!(kind, ValueKind::LIST, "an open field is not a value to copy");
        return word;
    }
    let literal = PACKING.is_literal(word);
    src_heap.assert_classified(addr, literal);
    if literal {
        return word;
    }
    naming(word, copy_object(kind, addr, src_heap, dst_heap))
}

/// The copy in `dst_heap` of the object of `kind` at `sp` and of everything it
/// holds.
fn copy_object(kind: ValueKind, sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> *mut u8 {
    match kind {
        ValueKind::LIST => deep_copy_list(sp, src_heap, dst_heap),
        ValueKind::STRUCT | ValueKind::MAP | ValueKind::CLOSURE | ValueKind::BITSTRING => {
            copy_then_fix(kind, sp, src_heap, dst_heap)
        }
        ValueKind::BINVIEW => copy_view(sp, dst_heap),
        ValueKind::RESOURCE => copy_resource(sp, dst_heap),
        kind => unreachable!("a {kind:?} is never a value a copy reaches"),
    }
}

/// Copy the object of `kind` at `sp` whole, as the collector does, then make
/// it the destination's own: a fresh header where the source's carries a
/// shared mark, and each value it holds replaced by that value's copy, which
/// is published as a constructor publishes what it stores.
fn copy_then_fix(kind: ValueKind, sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> *mut u8 {
    let schemas = src_heap.schemas.borrow();
    let size = unsafe { object_size(kind, sp, &schemas) };
    let dp = dst_heap.alloc_at(copy_site(kind), size);
    unsafe { copy_slots(sp, dp, size) };
    match kind {
        ValueKind::STRUCT => unsafe { write(dp as *mut u64, struct_copy_header(sp, &schemas, dst_heap)) },
        ValueKind::BITSTRING => unsafe { write(dp as *mut u64, bitstring_header_word(bitstring_bit_len(sp))) },
        ValueKind::CLOSURE => assert!(
            !unsafe { closure_is_continuation(sp as *const u8) },
            "a continuation frame is never part of a copied term"
        ),
        _ => {}
    }
    if has_edges(kind) {
        let _ = unsafe {
            for_each_edge(dp, kind, &schemas, |slot, kind| {
                let copied = copy_word(read(slot), kind, src_heap, dst_heap);
                write(slot, copied);
                dst_heap.publish_contained_parts(copied, kind);
                ControlFlow::Continue(())
            })
        };
    }
    dp
}

/// Where the copy of an object of `kind` is counted: at its constructor's
/// site, as if it had been built.
fn copy_site(kind: ValueKind) -> RuntimeAllocSite {
    match kind {
        ValueKind::STRUCT => RuntimeAllocSite::Struct,
        ValueKind::MAP => RuntimeAllocSite::MapNode,
        ValueKind::CLOSURE => RuntimeAllocSite::Closure,
        ValueKind::BITSTRING => RuntimeAllocSite::InlineBitstring,
        kind => unreachable!("a {kind:?} is not copied whole"),
    }
}

/// The first word of the copy of the struct at `sp`: its schema's header,
/// which carries no shared mark, marked shared when the copy goes into a gift
/// window, since a message is never written in place.
unsafe fn struct_copy_header(sp: *mut u8, schemas: &SchemaRegistry, dst_heap: &Heap) -> u64 {
    let header = schemas.struct_header(unsafe { struct_schema_id(sp as *const u8) });
    if dst_heap.gift_window_is_open() {
        header | STRUCT_HEADER_SHARED_MASK
    } else {
        header
    }
}

/// The bytes the object of `kind` at `sp` occupies, and its copy with it.
unsafe fn object_size(kind: ValueKind, sp: *mut u8, schemas: &SchemaRegistry) -> usize {
    unsafe { object_size_of_kind(kind, sp, |schema_id| schemas.get(schema_id).allocation_payload_size()) }
}

/// A view of the same window of the same buffer, through a BinRef of the
/// destination's own.
fn copy_view(sp: *mut u8, dst_heap: &mut Heap) -> *mut u8 {
    let src_view = unsafe { BinView::from_raw(sp) };
    // The copy belongs to another heap, possibly another process: from
    // here on no one may append into the buffer both of them view.
    unsafe { shared_bin_freeze(src_view.shared_raw()) };
    let handle = unsafe { SharedBinHandle::retain_from_raw(src_view.shared_raw()) };
    dst_heap.record_binary_received(unsafe { (*src_view.shared_raw()).capacity() });
    let binref = alloc_binref(dst_heap, handle, StubSite::MessageCopy);
    alloc_view(
        dst_heap,
        binref,
        src_view.bytes_ptr(),
        src_view.bit_len(),
        StubSite::MessageCopy,
    )
    .as_raw()
}

/// A stub of the destination's own holding a reference to the same resource.
fn copy_resource(sp: *mut u8, dst_heap: &mut Heap) -> *mut u8 {
    let src_rs = unsafe { ResourceStub::from_raw(sp) };
    let handle = unsafe { ResourceHandle::retain_from_raw(src_rs.shared_raw()) };
    alloc_resource(dst_heap, handle).as_raw()
}

/// Copy a list cell by cell along its spine, so a long list costs stack for
/// its deepest head, not for its length. A terminator cell is the last cell
/// of the spine: it is copied like any cell, and its copy is linked behind the
/// same flag.
fn deep_copy_list(sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> *mut u8 {
    let first = copy_list_cell(sp, src_heap, dst_heap);
    let mut prev = first;
    let mut src_link = unsafe { &*(sp as *const ListCons) }.link();
    loop {
        let next_addr = src_link.tail_cell_addr();
        if next_addr == 0 {
            break;
        }
        let next = copy_list_cell(next_addr as *mut u8, src_heap, dst_heap);
        let link = ListLink::to_addr(next.addr as u64, prev.head_kind).with_terminator_of(src_link);
        write_list_cell(dst_heap, prev, link);
        prev = next;
        src_link = unsafe { &*(next_addr as *const ListCons) }.link();
    }
    assert_ne!(
        src_link.tail(),
        ListTail::Hole,
        "a list whose tail is a hole is not a value to copy"
    );
    write_list_cell(dst_heap, prev, ListLink::to_addr(0, prev.head_kind));
    first.addr
}

/// A copied cell whose link is not yet written.
#[derive(Clone, Copy)]
struct CopiedCell {
    addr: *mut u8,
    head: u64,
    head_kind: ValueKind,
}

/// Allocate the copy of one cell and copy its head.
/// The cell is written by `write_list_cell` once the caller knows its link.
fn copy_list_cell(sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> CopiedCell {
    let bits = dst_heap.alloc_copied_list_cell();
    let addr = crate::any_value::list_addr_from_tagged(bits).expect("new list ptr");
    let cons = unsafe { &*(sp as *const ListCons) };
    let head_kind = cons.head_kind();
    let head = copy_word(cons.head, head_kind, src_heap, dst_heap);
    dst_heap.publish_contained_parts(head, head_kind);
    CopiedCell { addr, head, head_kind }
}

/// Write the finished cell. A cell copied into a gift window is shared from
/// birth: a message's cells are never rewritten in place.
fn write_list_cell(dst_heap: &Heap, cell: CopiedCell, link: ListLink) {
    let mut cons = ListCons::with_link(cell.head, link);
    if dst_heap.gift_window_is_open() {
        cons.mark_aliased();
    }
    unsafe {
        write(cell.addr as *mut ListCons, cons);
    }
}
