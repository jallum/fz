//! Deep copies between heaps and into a heap's own gift window.
//!
//! A copy reads one heap and allocates into another. The source is read
//! through a `HeapView`, an owned snapshot of the source's schema table (and,
//! in debug builds, its address ranges), so a sender that copies into a gift window on its own heap
//! holds one `&mut Heap` and no second reference to the same heap.

use crate::alloc_site::RuntimeAllocSite;
use smallvec::SmallVec;
use std::cell::RefCell;
use std::ptr::{copy_nonoverlapping, read, write};
use std::rc::Rc;
use std::slice::from_raw_parts;

use super::Heap;
#[cfg(debug_assertions)]
use super::ref_io::ptr_in_ranges;
use super::ref_io::strict_object_size;
use super::schema::{FieldKind, SchemaRegistry};
use super::stats::StubSite;
use crate::any_value::{
    AnyValue, ListCons, ListLink, ListTail, ValueKind, bitstring_bit_len, bitstring_bytes_ptr,
    closure_addr_from_tagged, closure_arity, closure_capture_set, closure_capture_value, closure_capture_word_tag,
    closure_captured_count, closure_fn_ptr, closure_halt_kind, closure_is_continuation, closure_may_hold_heap,
    heap_object_word, lambda_size_for_count, list_addr_from_tagged, map_addr_from_tagged, map_node_child,
    map_node_child_count, map_node_entry_count, map_slot, share_struct, struct_field_kind_slot, struct_field_raw_slot,
    struct_schema_id,
};
use crate::any_value::{AnyValueRef, AnyValueRefPacking, Stored};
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

    fn read_field_slot(&self, obj: *mut u8, field_offset: u32) -> AnyValue {
        let schema_id = unsafe { struct_schema_id(obj as *const u8) };
        let schema = self.schemas.borrow();
        let kind_offset = schema.get(schema_id).value_field_kind_offset(field_offset);
        unsafe {
            let raw = read(struct_field_raw_slot(obj as *const u8, field_offset));
            let kind = read(struct_field_kind_slot(obj as *const u8, kind_offset));
            AnyValue::decode_parts(raw, kind).expect("struct field kind")
        }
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
    /// Count the value a container stores as `word` of kind `tag`. A list or a
    /// closure is walked from its raw words, with no value decoded along the
    /// way; an inline slot, a literal and the empty list cost a test.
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
        } else if tag == ValueKind::CLOSURE.tag() {
            self.closure(addr);
        } else {
            let kind = ValueKind::new(tag).expect("a heap kind");
            self.object(addr, AnyValue::heap_ptr(addr, kind));
        }
    }

    fn value(&mut self, src: AnyValue) {
        self.word(src.raw(), src.kind().tag());
    }

    /// A closure is its header and captures, and what its heap captures hold.
    fn closure(&mut self, sp: *mut u8) {
        assert!(
            !unsafe { closure_is_continuation(sp as *const u8) },
            "a continuation frame is never part of a copied term"
        );
        let count = unsafe { closure_captured_count(sp as *const u8) };
        self.bytes += lambda_size_for_count(count);
        if !unsafe { closure_may_hold_heap(sp as *const u8) } {
            return;
        }
        for i in 0..count {
            let (word, tag) = unsafe { closure_capture_word_tag(sp as *const u8, i) };
            self.word(word, tag);
        }
    }

    /// Count the object at `sp` and what it holds.
    fn object(&mut self, sp: *mut u8, src: AnyValue) {
        self.bytes += strict_object_size(src.kind(), sp, &self.src_heap.schemas.borrow());
        if src.kind() == ValueKind::BINVIEW {
            // Each copied view arrives with a BinRef of its own.
            self.bytes += BINREF_BYTES;
        }
        self.children(sp, src.kind());
    }

    fn children(&mut self, sp: *mut u8, kind: ValueKind) {
        match kind {
            ValueKind::MAP => {
                for i in 0..unsafe { map_node_entry_count(sp as *const u8) } {
                    let (key, value) = unsafe { map_slot(sp as *const u8, i) };
                    self.value(key);
                    self.value(value);
                }
                for i in 0..unsafe { map_node_child_count(sp as *const u8) } {
                    let child = unsafe { map_node_child(sp as *const u8, i) };
                    self.value(AnyValue::heap_ptr(child, ValueKind::MAP));
                }
            }
            ValueKind::STRUCT => {
                let schema_id = unsafe { struct_schema_id(sp as *const u8) };
                let registry = self.src_heap.schemas.borrow();
                for (field, _) in registry.get(schema_id).any_value_fields_with_kind_offsets() {
                    self.value(self.src_heap.read_field_slot(sp, field.offset));
                }
            }
            _ => {}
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
        tag if tag.is_boxed_scalar() => {
            let src = value.addr();
            let dst = dst_heap.alloc_at(RuntimeAllocSite::ScalarBoxCopy, 8);
            unsafe {
                write(dst as *mut u64, read(src as *const u64));
            }
            AnyValueRef::from_scalar_slot(tag, dst as *const u64).expect("deep-copied scalar ref")
        }
        tag if tag.is_heap() => {
            let src = AnyValue::from_ref(value).expect("heap ref value");
            deep_copy_any_value(src, src_heap, dst_heap).ref_word()
        }
        _ => unreachable!("AnyValueRef tag set is exhaustive"),
    }
}

/// A copy of the map node at `sp` in `dst_heap`, with its entries and children
/// copied. The copy has the node's header, so a trie node
/// keeps its bitmaps and a flat map its count.
fn deep_copy_map_node(sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> u64 {
    let node = sp as *const u8;
    let mut copy = |value: AnyValue| {
        if value.kind().is_heap() {
            deep_copy_any_value(value, src_heap, dst_heap)
        } else {
            value
        }
    };
    let entries: SmallVec<[(AnyValue, AnyValue); 8]> = (0..unsafe { map_node_entry_count(node) })
        .map(|slot| {
            let (key, value) = unsafe { map_slot(node, slot) };
            (copy(key), copy(value))
        })
        .collect();
    let children: SmallVec<[*mut u8; 8]> = (0..unsafe { map_node_child_count(node) })
        .map(|index| {
            let child = AnyValue::heap_ptr(unsafe { map_node_child(node, index) }, ValueKind::MAP);
            copy(child).heap_addr().expect("a copied child node")
        })
        .collect();
    let header = unsafe { std::ptr::read(node as *const u64) };
    heap_object_word(dst_heap.alloc_map_node(header, &entries, &children), ValueKind::MAP)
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

    match src.kind() {
        ValueKind::MAP => {
            let new_bits = deep_copy_map_node(sp, src_heap, dst_heap);
            let new_p = map_addr_from_tagged(new_bits).expect("new map ptr");
            AnyValue::heap_ptr(new_p, ValueKind::MAP)
        }
        ValueKind::LIST => deep_copy_list(sp, src_heap, dst_heap),
        ValueKind::CLOSURE => deep_copy_strict_closure(sp, src_heap, dst_heap),
        ValueKind::STRUCT => deep_copy_strict_struct(sp, src_heap, dst_heap),
        ValueKind::BITSTRING => {
            let bit_len = unsafe { bitstring_bit_len(sp as *const u8) };
            let bytes_len = (bit_len as usize).div_ceil(8);
            let bytes = unsafe { from_raw_parts(bitstring_bytes_ptr(sp as *const u8), bytes_len) };
            // The copy classifies itself: an inline bitstring stays inline
            // because it is under the threshold by construction, but nothing
            // here has to know that.
            dst_heap.alloc_bitstring(bytes, bit_len)
        }
        ValueKind::BINVIEW => {
            let src_view = unsafe { BinView::from_raw(sp) };
            // The copy belongs to another heap, possibly another process: from
            // here on no one may append into the buffer both of them view.
            unsafe { shared_bin_freeze(src_view.shared_raw()) };
            // The destination heap holds its own reference to the buffer, one
            // BinRef for each view copied, and the copy views the same window
            // of the same bytes.
            let handle = unsafe { SharedBinHandle::retain_from_raw(src_view.shared_raw()) };
            dst_heap.record_binary_received(unsafe { (*src_view.shared_raw()).capacity() });
            let binref = alloc_binref(dst_heap, handle, StubSite::MessageCopy);
            let new_p = alloc_view(
                dst_heap,
                binref,
                src_view.bytes_ptr(),
                src_view.bit_len(),
                StubSite::MessageCopy,
            )
            .as_raw();
            AnyValue::heap_ptr(new_p, ValueKind::BINVIEW)
        }
        ValueKind::RESOURCE => {
            let src_rs = unsafe { ResourceStub::from_raw(sp) };
            let handle = unsafe { ResourceHandle::retain_from_raw(src_rs.shared_raw()) };
            let new_p = alloc_resource(dst_heap, handle).as_raw();
            AnyValue::heap_ptr(new_p, ValueKind::RESOURCE)
        }
        _ => src,
    }
}

/// Copy a list cell by cell along its spine, so a long list costs stack for
/// its deepest head, not for its length. A terminator cell is the last cell
/// of the spine: it is copied like any cell, and its copy is linked behind the
/// same flag.
fn deep_copy_list(sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> AnyValue {
    let first = copy_list_cell(sp, src_heap, dst_heap);
    let mut prev = first;
    let mut src_link = unsafe { &*(sp as *const ListCons) }.link();
    loop {
        let next_addr = src_link.tail_cell_addr();
        if next_addr == 0 {
            break;
        }
        let next = copy_list_cell(next_addr as *mut u8, src_heap, dst_heap);
        let link = ListLink::to_addr(next.0 as u64, prev.1.kind()).with_terminator_of(src_link);
        write_list_cell(dst_heap, prev.0, prev.1, link);
        prev = next;
        src_link = unsafe { &*(next_addr as *const ListCons) }.link();
    }
    assert_ne!(
        src_link.tail(),
        ListTail::Hole,
        "a list whose tail is a hole is not a value to copy"
    );
    write_list_cell(dst_heap, prev.0, prev.1, ListLink::to_addr(0, prev.1.kind()));
    AnyValue::heap_ptr(first.0, ValueKind::LIST)
}

/// Allocate the copy of one cell and copy its head.
/// The cell is written by `write_list_cell` once the caller knows it.
fn copy_list_cell(sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> (*mut u8, AnyValue) {
    let bits = dst_heap.alloc_copied_list_cell();
    let dp = list_addr_from_tagged(bits).expect("new list ptr");
    let cons = unsafe { &*(sp as *const ListCons) };
    let new_head = if cons.head_kind().is_heap() {
        deep_copy_any_value(cons.head_value(), src_heap, dst_heap)
    } else {
        cons.head_value()
    };
    dst_heap.publish_contained_parts(new_head.raw(), new_head.kind());
    (dp, new_head)
}

/// Write the finished cell at `dp`. A cell copied into a gift window is shared
/// from birth: a message's cells are never rewritten in place.
fn write_list_cell(dst_heap: &Heap, dp: *mut u8, head: AnyValue, link: ListLink) {
    let mut cons = ListCons::with_link(head.raw(), link);
    if dst_heap.gift_window_is_open() {
        cons.mark_aliased();
    }
    unsafe {
        write(dp as *mut ListCons, cons);
    }
}

fn deep_copy_strict_closure(sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> AnyValue {
    assert!(
        !unsafe { closure_is_continuation(sp as *const u8) },
        "a continuation frame is never part of a copied term"
    );
    let captured_count = unsafe { closure_captured_count(sp as *const u8) };
    let halt_kind = unsafe { closure_halt_kind(sp as *const u8) };
    let fn_ptr = unsafe { closure_fn_ptr(sp as *const u8) };
    let arity = unsafe { closure_arity(sp as *const u8) };
    let denotation = unsafe { crate::any_value::closure_denotation(sp) };
    let new_bits = dst_heap.alloc_closure_slots(denotation, arity, captured_count, halt_kind);
    let dp = closure_addr_from_tagged(new_bits).expect("new closure ptr");
    unsafe { write(dp.add(8) as *mut u64, fn_ptr) };
    for i in 0..captured_count {
        let cv = unsafe { closure_capture_value(sp as *const u8, i) };
        let copied = if cv.kind().is_heap() {
            deep_copy_any_value(cv, src_heap, dst_heap)
        } else {
            cv
        };
        dst_heap.publish_contained_parts(copied.raw(), copied.kind());
        unsafe { closure_capture_set(dp as *const u8, i, copied) };
    }
    AnyValue::heap_ptr(dp, ValueKind::CLOSURE)
}

fn deep_copy_strict_struct(sp: *mut u8, src_heap: &HeapView, dst_heap: &mut Heap) -> AnyValue {
    let schema_id = unsafe { struct_schema_id(sp as *const u8) };
    let dp = dst_heap.alloc_struct(schema_id);
    // A struct copied into a gift window is shared from birth: a message is
    // never written in place.
    if dst_heap.gift_window_is_open() {
        unsafe { share_struct(dp) };
    }
    let registry = src_heap.schemas.borrow();
    let schema = registry.get(schema_id);
    for (f, _) in schema.any_value_fields_with_kind_offsets() {
        let child = src_heap.read_field_slot(sp, f.offset);
        let copied = if child.kind().is_heap() {
            deep_copy_any_value(child, src_heap, dst_heap)
        } else {
            child
        };
        dst_heap.publish_contained_parts(copied.raw(), copied.kind());
        unsafe { dst_heap.write_field_slot(dp, f.offset, copied) };
    }
    for f in &schema.fields {
        match f.kind {
            FieldKind::AnyValue => {}
            FieldKind::RawF64 | FieldKind::RawI64 | FieldKind::RawBytes(_) => unsafe {
                let width = match f.kind {
                    FieldKind::RawBytes(n) => n as usize,
                    _ => 8,
                };
                copy_nonoverlapping(sp.add(8 + f.offset as usize), dp.add(8 + f.offset as usize), width);
            },
        }
    }
    AnyValue::heap_ptr(dp, ValueKind::STRUCT)
}

pub fn deep_copy_slot(src: AnyValue, src_heap: &HeapView, dst_heap: &mut Heap) -> AnyValue {
    deep_copy_any_value(src, src_heap, dst_heap)
}
