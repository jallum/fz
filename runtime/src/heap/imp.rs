//! impl Heap — the giant impl block + Drop.

use super::arena::{Age, Reservation, range};
use super::block_pool::{
    Block, SIZE_TABLE, next_block_capacity, pick_block_capacity, pick_tip_capacity, pool_alloc, round_up_16,
};
use super::collected::{Collected, CollectedBlocks};
use super::gc::roots::{RootForwarder, Roots};
use super::gc::{FromSpace, Tracer};
use super::map_view::destination_layout;
use super::ref_io::ptr_in_ranges;
use super::ref_io::{
    any_value_ref_from_storage, list_tail_bits_from_ref, reject_scalar_ref_write, write_any_value_to_storage,
};
use super::schema::{Schema, SchemaRegistry};
use super::stats::{GcStats, Generation, StubCounts, StubSite};
use super::{BinaryBudget, Heap, MapLayout, Resumable, SHARED_BIN_THRESHOLD_BYTES, Tip};
use crate::alloc_site::RuntimeAllocSite;
use crate::any_value::{
    AnyValue, AnyValueRef, AnyValueRefError, ContinuationShape, ListCons, ListLink, ListTail, MAP_FLAT_MAX,
    MAP_HEADER_FIELD_SHIFT, MapDestinationKind, STRUCT_HEADER_SCHEMA_SHIFT, STRUCT_HEADER_SHARED_MASK,
    STRUCT_PAYLOAD_OFFSET, SlotLayout, Stored, ValueKind, bitstring_header_word, bitstring_size_for_bit_len,
    closure_addr_from_tagged, closure_capture_kind_slot, closure_capture_raw_kind, closure_capture_raw_slot,
    closure_capture_set, closure_capture_value, closure_captured_field, closure_header_word, closure_header_write,
    heap_object_word, lambda_size_for_count, list_addr_from_tagged, map_addr_from_tagged, map_count,
    map_destination_header_word, map_destination_state, map_entry, map_header_word, map_key, map_key_in_arrays,
    map_key_kind, map_keys_ptr, map_pack_tag, map_size_for_count, map_tag_bytes_len, map_tag_ptr, map_value_kind,
    map_values_ptr, share_bitstring, share_struct, struct_field_kind_slot, struct_field_raw_slot, struct_schema_id,
    struct_size_for_payload,
};
use crate::bits::{Bin, BinView, SharedBinHandle, alloc_buffer_view, alloc_view, shared_bin_append};
use crate::bitstr::BitSink;
use crate::off_heap;
use crate::process::Node;
use crate::term::TermComparator;
use crate::term_hash::int_hash;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::mem::{MaybeUninit, size_of};
use std::ptr::{copy, copy_nonoverlapping, read, write, write_bytes};
use std::rc::Rc;
use std::slice::{from_raw_parts, from_raw_parts_mut};

/// A major collection runs once the old bytes exceed this multiple of what the
/// last major collection left. A larger multiple copies the old generation less
/// often and lets more dead old data stay in memory: up to this multiple minus
/// one times the live old bytes. Two holds at most as much dead data as live.
pub(super) const MAJOR_GROWTH_FACTOR: usize = 2;

/// The least young budget in bytes: a heap holding less than this still takes
/// in this many before a collection is due, and its tip is this large.
pub(super) const BUDGET_FLOOR: usize = 4096;

// Pure reads that need no heap state. Reading a list head/tail or a
// closure capture is a dereference of the self-describing value pointer, so these
// are free functions (the `Heap::read_*` methods below delegate). BIFs call them
// directly, with no `current_process()` and no process argument — which is also
// why the receive matcher can project list/closure shapes without a process.

fn entries_map_ref(addr: *mut u8) -> AnyValueRef {
    AnyValueRef::from_heap_object(ValueKind::MAP, addr).expect("published map")
}

fn map_bits_ref(bits: u64) -> AnyValueRef {
    entries_map_ref(map_addr_from_tagged(bits).expect("published map"))
}

/// Whether `cons` already continues with `tail`: the same next cell, or a
/// terminator cell holding the same value.
fn ends_in(cons: &ListCons, tail: AnyValue) -> bool {
    match cons.tail() {
        ListTail::Proper(next) => tail.kind() == ValueKind::LIST && next == tail.raw(),
        ListTail::Terminator(cell) => {
            let terminator = unsafe { &*(cell as *const ListCons) };
            terminator.head_raw_kind() == (tail.raw(), tail.kind())
        }
        ListTail::Hole => panic!("a list cell whose tail is a hole is not rebuilt"),
    }
}

/// The head of the cell `list` names, as the word and kind the cell stores.
pub fn list_head_stored(list: AnyValueRef) -> Result<Stored, AnyValueRefError> {
    let cons = unsafe { &*(list.list_addr()? as *const ListCons) };
    Ok(Stored::of(cons.head_value()))
}

/// What follows the cell `list` names, as a stored word and kind: the empty
/// list, the next cell under the list kind, or the value the list ends in,
/// which its terminator cell holds as a head does.
pub fn list_tail_stored(list: AnyValueRef) -> Result<Stored, AnyValueRefError> {
    let cons = unsafe { &*(list.list_addr()? as *const ListCons) };
    Ok(Stored::of(unsafe { cons.tail().value() }))
}

pub fn list_head_ref(list: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
    let addr = list.list_addr()?;
    let cons = unsafe { &*(addr as *const ListCons) };
    any_value_ref_from_storage(&cons.head as *const u64, cons.head_kind())
}

/// What follows the cell `list` names: `[]`, the next cell, or the value the
/// list ends in, which its terminator cell holds as a head does.
pub fn list_tail_ref(list: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
    let addr = list.list_addr()?;
    let cons = unsafe { &*(addr as *const ListCons) };
    match cons.tail() {
        ListTail::Proper(0) => Ok(AnyValueRef::empty_list()),
        ListTail::Proper(next) => AnyValueRef::from_heap_object(ValueKind::LIST, next as *const u8),
        ending => terminator_tail_ref(ending),
    }
}

/// The value a list ends in, read from its terminator cell.
#[cold]
#[inline(never)]
fn terminator_tail_ref(tail: ListTail) -> Result<AnyValueRef, AnyValueRefError> {
    match tail {
        ListTail::Terminator(cell) => {
            let terminator = unsafe { &*(cell as *const ListCons) };
            any_value_ref_from_storage(&terminator.head as *const u64, terminator.head_kind())
        }
        ListTail::Hole => panic!("list_tail_ref: the tail is a hole"),
        ListTail::Proper(_) => unreachable!("a proper tail is read in place"),
    }
}

/// The capture `idx` of the closure `closure` names, as the word and kind the
/// closure stores for it.
pub fn closure_capture_stored(closure: AnyValueRef, idx: usize) -> Result<Stored, AnyValueRefError> {
    let addr = closure.closure_addr()?;
    let (word, kind) = unsafe { closure_capture_raw_kind(addr as *const u8, idx) };
    Ok(Stored::of_parts(word, kind))
}

pub fn closure_capture_ref(closure: AnyValueRef, idx: usize) -> Result<AnyValueRef, AnyValueRefError> {
    let addr = closure.closure_addr()?;
    let raw_slot = unsafe { closure_capture_raw_slot(addr as *const u8, idx) };
    let kind_slot = unsafe { closure_capture_kind_slot(addr as *const u8, idx) };
    let kind = unsafe { read(kind_slot) };
    any_value_ref_from_storage(
        raw_slot as *const u64,
        ValueKind::new(kind).expect("closure capture kind"),
    )
}

impl Heap {
    /// A heap on a node of its own that counts memory, so what it places is
    /// observable. Tests build one; a program's heaps and processes are made on
    /// its node.
    #[cfg(any(test, feature = "test-support"))]
    pub fn new(capacity: usize, schemas: Rc<RefCell<SchemaRegistry>>) -> Self {
        Self::with_node(
            capacity,
            schemas,
            Rc::new(Node::empty().with_counting(crate::counting::Counting::MEMORY)),
        )
    }

    /// A heap whose first block holds `capacity` bytes, rounded by
    /// [`pick_block_capacity`]: a request below the first table entry gets a
    /// block of that many bytes, not the entry.
    pub fn with_node(capacity: usize, schemas: Rc<RefCell<SchemaRegistry>>, node: Rc<Node>) -> Self {
        assert!(
            capacity > 0 && capacity.is_multiple_of(16),
            "capacity must be 16-aligned"
        );
        let counts_memory = node.counted().memory();
        let block_size = pick_block_capacity(capacity);
        let block_start = pool_alloc(block_size, Age::Young);
        let block_end = unsafe { block_start.add(block_size) };
        let mut heap = Self {
            block_start,
            tip: Tip {
                top: block_start,
                end: block_end,
            },
            age_bias: range().age_bias(),
            old_targets_copied: 0,
            block_size,
            live_baseline: 0,
            old_after_last_major: 0,
            last_minor_copied_bytes: 0,
            overflow_step: SIZE_TABLE[0],
            to_space_first_capacity: 0,
            young_blocks: Vec::new(),
            from_blocks: Vec::new(),
            retired_from: 0,
            worklist: Vec::new(),
            cell_blocks: Vec::new(),
            cell_tip: Block::EMPTY,
            resumable: Resumable::default(),
            resumed: [Block::EMPTY; 2],
            last_minor_cell_bytes: 0,
            old_cell_bytes: 0,
            open_holes: Vec::new(),
            collect_at: std::ptr::null_mut(),
            collect_room: 0,
            parked_fill: 0,
            received_bytes: 0,
            old_blocks: Vec::new(),
            gift: None,
            node,
            schemas,
            module_schemas: Default::default(),
            gc_run_count: 0,
            old_objects: 0,
            binaries_shared: 0,
            off_heap_head: 0,
            off_heap_old_head: 0,
            binary_budget: BinaryBudget::new(),
            stubs_made: StubCounts::default(),
            binrefs_made: StubCounts::default(),
            pending_dtors: VecDeque::new(),
            counts_memory,
        };
        heap.reset_collect_room();
        heap
    }

    /// Whether a collection is due: the young bytes, those allocated or
    /// received since the last collection, have reached the larger of the old
    /// bytes and `BUDGET_FLOOR`. A collection sets the old bytes to what it
    /// keeps, so a heap that holds N live bytes collects after taking in N
    /// more. A pure function of the heap's state, so a collection that
    /// reclaims the bytes answers the question by itself.
    ///
    /// One compare: `collect_at` is the bump pointer at which the young bytes
    /// reach the budget, and the tip's start while the binary budget is due.
    pub fn should_gc(&self) -> bool {
        let due = self.tip.top >= self.collect_at;
        debug_assert_eq!(
            due,
            self.young_bytes() >= self.collection_budget() || self.binary_budget.is_due(),
            "collect_at answers the budget formula"
        );
        due
    }

    /// Set the room the tip has before a collection is due from the budget:
    /// the collection budget less the bytes parked blocks hold, and none while
    /// the binary budget is due.
    fn reset_collect_room(&mut self) {
        let room = if self.binary_budget.is_due() {
            0
        } else {
            self.collection_budget().saturating_sub(self.parked_fill)
        };
        self.set_collect_room(room);
    }

    /// The tip may take `room` more bytes before a collection is due.
    fn set_collect_room(&mut self, room: usize) {
        self.collect_room = room;
        self.collect_at = self.block_start.wrapping_add(room);
    }

    /// Count a shared binary buffer of `capacity` bytes at its allocation
    /// site.
    fn record_shared_bin_made(&self, capacity: usize) {
        if self.counts_memory {
            self.node
                .runtime_allocs
                .record(RuntimeAllocSite::SharedBin, capacity as u64);
        }
    }

    /// Count `capacity` bytes of shared binary buffer made. The collection that
    /// answers the binary budget is due as soon as it is reached.
    pub(super) fn record_binary_made(&mut self, capacity: usize) {
        self.binary_budget.record_made(capacity);
        if self.binary_budget.is_due() {
            self.set_collect_room(0);
        }
    }

    /// The young bytes at which a collection is due: the young budget, and at
    /// least `BUDGET_FLOOR`.
    fn collection_budget(&self) -> usize {
        self.young_budget().max(BUDGET_FLOOR)
    }

    /// The young bytes the heap allocates before a collection is due: as many
    /// as it holds old, and never more than the largest pooled block. A larger
    /// young generation would be a block made and released at every collection,
    /// and it keeps nothing more from being copied: what
    /// dies young is already dead well inside that many bytes.
    fn young_budget(&self) -> usize {
        self.live_baseline.min(SIZE_TABLE[SIZE_TABLE.len() - 1])
    }

    /// Bump-only allocator. Rounds `size` up to 16 and advances `bump_top`.
    /// On overflow, an object larger than the capacity one step above the tip
    /// is placed alone in a block sized for it, parked on `young_blocks` with the tip
    /// unchanged; any other object abandons the tip for a fresh tip one capacity
    /// step up. The next collection copies what is live out of the
    /// parked blocks and releases them.
    pub fn alloc(&mut self, size: usize) -> *mut u8 {
        self.alloc_at(RuntimeAllocSite::Other, size)
    }

    /// Place `size` bytes for the runtime function `site`.
    pub fn alloc_at(&mut self, site: RuntimeAllocSite, size: usize) -> *mut u8 {
        let size = round_up_16(size);
        assert!(size >= 16, "alloc must reserve at least one 16-byte object slot");
        if self.counts_memory {
            self.node.runtime_allocs.record(site, size as u64);
        }
        self.bump(size)
    }

    /// Room for up to `wanted` records side by side, each made of `parts` (a
    /// site and that part's size, a multiple of 16) in order: as many records
    /// as the tip holds, or, when it holds none, as many as a fresh tip one
    /// step up holds. Answers where the first record starts and how many fit.
    /// Each part is counted at its site once per record, as if each had been
    /// placed alone.
    pub(super) fn alloc_run_at(&mut self, parts: &[(RuntimeAllocSite, usize)], wanted: usize) -> (*mut u8, usize) {
        let size: usize = parts.iter().map(|&(_, part)| part).sum();
        debug_assert!(wanted > 0, "a run places at least one record");
        debug_assert!(
            parts.iter().all(|&(_, part)| part >= 16 && part.is_multiple_of(16)),
            "placements are whole 16-byte slots"
        );
        let mut fits = self.tip_room() / size;
        if fits == 0 {
            assert!(!self.parks_alone(size), "a record of a run fits a fresh tip");
            self.climb_tip();
            fits = self.tip_room() / size;
        }
        let count = fits.min(wanted);
        if self.counts_memory {
            for &(site, part) in parts {
                self.node.runtime_allocs.record_run(site, count as u64, part as u64);
            }
        }
        (self.take_from_tip(count * size), count)
    }

    /// The bytes left in the tip.
    fn tip_room(&self) -> usize {
        self.tip.end as usize - self.tip.top as usize
    }

    /// Place `size` bytes (already a multiple of 16) in the tip, or beyond it
    /// when the tip is full. The collector's copies place through
    /// `bump_to_space` instead.
    pub(super) fn bump(&mut self, size: usize) -> *mut u8 {
        debug_assert!(
            size >= 16 && size.is_multiple_of(16),
            "placements are whole 16-byte slots"
        );
        let new_top = unsafe { self.tip.top.add(size) };
        if new_top > self.tip.end {
            self.room(size)
        } else {
            self.take_from_tip(size)
        }
    }

    /// The slow half of `bump`, which compiled code calls when its inline bump
    /// finds the tip full: place `size` bytes (a multiple of 16) beyond the
    /// full tip and answer where they start. An object larger than the
    /// capacity one step above the tip is parked alone in a block sized for it
    /// and the tip is unchanged; any other object abandons the tip for a fresh
    /// tip one capacity step up and lands in it. Nothing is written into the
    /// object, and the allocation is not counted: the caller counts it.
    #[cold]
    #[inline(never)]
    pub fn room(&mut self, size: usize) -> *mut u8 {
        debug_assert!(
            size >= 16 && size.is_multiple_of(16),
            "placements are whole 16-byte slots"
        );
        debug_assert!(
            unsafe { self.tip.top.add(size) } > self.tip.end,
            "room is asked for only when the tip is full"
        );
        if self.parks_alone(size) {
            return self.alloc_parked(size, Age::Young);
        }
        self.climb_tip();
        self.take_from_tip(size)
    }

    /// Advance `bump_top` over `size` bytes the tip has room for.
    fn take_from_tip(&mut self, size: usize) -> *mut u8 {
        let p = self.tip.top;
        self.tip.top = unsafe { p.add(size) };
        p
    }

    /// Whether an object of `size` bytes is huge: larger than the capacity one
    /// step above the tip. Such an object gets a block of its own beside the
    /// tip; anything smaller moves the tip up a step and lands in it.
    fn parks_alone(&self, size: usize) -> bool {
        size > next_block_capacity(self.block_size)
    }

    /// Place a huge object at the start of a block sized for it, made `age`,
    /// and park the block on `young_blocks`, full. The tip is untouched, so the allocations after
    /// it keep filling the block they were filling.
    ///
    /// A gift window never reaches this: its copy allocates exactly the
    /// measured bytes into a block of that size, and the object is part of them.
    fn alloc_parked(&mut self, size: usize, age: Age) -> *mut u8 {
        assert!(
            self.gift.is_none(),
            "a huge object was allocated inside a gift window: the measure and the copy disagree"
        );
        let capacity = pick_block_capacity(size);
        let start = pool_alloc(capacity, age);
        self.park(Block {
            start,
            top: unsafe { start.add(size) },
            capacity,
        });
        start
    }

    /// Park the tip and install a fresh tip one capacity step above it.
    fn climb_tip(&mut self) {
        self.park_tip_and_install(next_block_capacity(self.block_size), Age::Young);
    }

    /// Place `size` bytes (already a multiple of 16) for the collector's copy.
    /// A copy that outgrows its to-space block takes an overflow block sized
    /// for the overflow: the first is the smallest class, each later one the
    /// class above the last (`overflow_step`), and an object above the step
    /// parks alone. The to-space block's own size, which is a guess and may be
    /// huge, never sets the next block's size. Allocation outside a collection
    /// never comes here: it climbs from the tip it holds (`bump`).
    pub(super) fn bump_to_space(&mut self, size: usize) -> *mut u8 {
        debug_assert!(
            size >= 16 && size.is_multiple_of(16),
            "placements are whole 16-byte slots"
        );
        // Before the collection's first copy the tip is no block, null, and
        // the test sends the copy to `overflow_to_space`.
        let new_top = self.tip.top.wrapping_add(size);
        if new_top <= self.tip.end {
            self.take_from_tip(size)
        } else {
            self.overflow_to_space(size)
        }
    }

    /// Place a copy that does not fit the to-space block: the collection's
    /// first, in the block the guess sized; else in an overflow block, or
    /// parked alone above the overflow step.
    #[cold]
    #[inline(never)]
    fn overflow_to_space(&mut self, size: usize) -> *mut u8 {
        if self.block_start.is_null() {
            return self.first_to_space(size);
        }
        if size > self.overflow_step {
            self.alloc_parked(size, Age::Old)
        } else {
            self.park_tip_and_install(self.overflow_step, Age::Old);
            self.overflow_step = next_block_capacity(self.overflow_step);
            self.take_from_tip(size)
        }
    }

    /// Place the collection's first copied object: in the to-space block the
    /// guess sized, taken now, or parked alone when the object is larger than
    /// the guess. A collection that copies nothing into to-space takes no block.
    fn first_to_space(&mut self, size: usize) -> *mut u8 {
        if size > self.to_space_first_capacity {
            return self.alloc_parked(size, Age::Old);
        }
        let start = pool_alloc(self.to_space_first_capacity, Age::Old);
        self.install_block(Block {
            start,
            top: start,
            capacity: self.to_space_first_capacity,
        });
        self.take_from_tip(size)
    }

    /// Park the tip and install an empty tip of `capacity` and `age`.
    fn park_tip_and_install(&mut self, capacity: usize, age: Age) {
        self.park(self.current_block());
        let start = pool_alloc(capacity, age);
        self.install_block(Block {
            start,
            top: start,
            capacity,
        });
    }

    /// Park `block` among the young blocks: a tip allocation abandoned, a huge
    /// object's block, or a received message's.
    pub(super) fn park(&mut self, block: Block) {
        self.parked_fill += block.fill();
        self.set_collect_room(self.collect_room.saturating_sub(block.fill()));
        self.young_blocks.push(block);
    }

    /// The block being bumped into, with its fill so far.
    pub(super) fn current_block(&self) -> Block {
        Block {
            start: self.block_start,
            top: self.tip.top,
            capacity: self.block_size,
        }
    }

    pub(super) fn install_block(&mut self, block: Block) {
        self.block_start = block.start;
        self.tip.top = block.top;
        self.tip.end = block.end();
        self.block_size = block.capacity;
        self.collect_at = self.block_start.wrapping_add(self.collect_room);
    }

    pub fn alloc_struct(&mut self, schema_id: u32) -> *mut u8 {
        let payload_size = self.schemas.borrow().get(schema_id).allocation_payload_size();
        let size = struct_size_for_payload(payload_size);
        let header = self.schemas.borrow().struct_header(schema_id);
        let p = self.alloc_struct_unwritten(header, size);
        unsafe { write_bytes(p.add(STRUCT_PAYLOAD_OFFSET), 0, size - STRUCT_PAYLOAD_OFFSET) };
        p
    }

    /// A tuple of `elements`, each a value that already exists. A list among
    /// them becomes shared, since the tuple now holds it too.
    pub fn alloc_tuple(&mut self, elements: &[AnyValue]) -> AnyValue {
        let schema = self.schemas.borrow_mut().tuple(elements.len());
        let object = self.alloc_struct(schema);
        let layout = SlotLayout::of(elements.len());
        for (index, element) in elements.iter().enumerate() {
            // SAFETY: the tuple is unpublished and the offsets are the layout's.
            unsafe {
                self.store_struct_field(
                    object,
                    SlotLayout::slot_offset(index),
                    layout.kind_offset(index),
                    *element,
                )
            }
            .expect("a tuple element is a live value");
        }
        AnyValue::HeapRef(AnyValueRef::from_heap_object(ValueKind::STRUCT, object).expect("a tuple ref"))
    }

    /// A struct of `size` bytes whose first word is `header` (see
    /// `SchemaRegistry::struct_header`) and whose payload is not yet written. The caller stores every slot and kind byte
    /// before the object can be read. A collection only runs between quanta,
    /// so one cannot see the object in between.
    pub fn alloc_struct_unwritten(&mut self, header: u64, size: usize) -> *mut u8 {
        let schema_id = (header >> STRUCT_HEADER_SCHEMA_SHIFT) as u32;
        debug_assert_eq!(
            header,
            self.schemas.borrow().struct_header(schema_id),
            "the header is the schema's"
        );
        debug_assert_eq!(
            size,
            struct_size_for_payload(self.schemas.borrow().get(schema_id).allocation_payload_size()),
            "the size is the schema's"
        );
        let p = self.alloc_at(RuntimeAllocSite::Struct, size);
        unsafe { write(p as *mut u64, header) };
        p
    }

    /// An unpublished copy of the struct at `object`, whose fields `layout`
    /// places. A list the struct holds becomes shared, since the copy holds
    /// it too.
    ///
    /// # Safety
    /// `object` must be a published struct of `layout`'s field count.
    pub unsafe fn copy_struct(&mut self, object: *const u8, layout: SlotLayout) -> *mut u8 {
        // The copy has one holder, so it is the original's header without the shared mark; a
        // debug build checks the result against the registry.
        let header = unsafe { read(object.cast::<u64>()) } & !STRUCT_HEADER_SHARED_MASK;
        let copy = self.alloc_struct_unwritten(header, layout.size());
        unsafe {
            copy_nonoverlapping(
                object.add(STRUCT_PAYLOAD_OFFSET),
                copy.add(STRUCT_PAYLOAD_OFFSET),
                layout.payload_size(),
            );
        }
        for index in 0..layout.fields() {
            let raw = unsafe { read(object.add(SlotLayout::slot_offset(index)).cast::<u64>()) };
            let kind = unsafe { read(object.add(layout.kind_offset(index))) };
            self.publish_contained_parts(raw, ValueKind::new(kind).expect("struct field kind"));
        }
        copy
    }

    fn alloc_list_cons_value(&mut self, head: AnyValueRef, tail_bits: u64) -> u64 {
        self.mark_published_ref_aliased(head).expect("published list head");
        let p = self.alloc_at(RuntimeAllocSite::ListConsValue, 16);
        unsafe {
            write(
                p as *mut ListCons,
                ListCons::new(
                    head.storage_raw().expect("list head storage raw"),
                    head.tag(),
                    tail_bits,
                ),
            );
        }
        heap_object_word(p, ValueKind::LIST)
    }

    pub fn alloc_list_cons_slot(&mut self, head: AnyValue, tail_bits: u64) -> u64 {
        self.alloc_list_cons_raw_kind(head.raw(), head.kind(), tail_bits)
    }

    fn alloc_list_cons_raw_kind(&mut self, head_raw: u64, head_kind: ValueKind, tail_bits: u64) -> u64 {
        self.publish_contained_parts(head_raw, head_kind);
        self.alloc_list_cons_storage(head_raw, head_kind, tail_bits)
    }

    /// Place the cell a deep copy is about to fill: an empty cell, counted as
    /// a copy so a run can tell cells that were copied from cells that were
    /// built.
    pub(super) fn alloc_copied_list_cell(&mut self) -> u64 {
        let unfilled = AnyValue::nil_atom();
        self.place_list_cons(
            RuntimeAllocSite::ListConsCopy,
            unfilled.raw(),
            ListLink::new(crate::any_value::EMPTY_LIST, unfilled.kind()),
        )
    }

    fn alloc_list_cons_storage(&mut self, head_raw: u64, head_kind: ValueKind, tail_bits: u64) -> u64 {
        self.place_list_cons(
            RuntimeAllocSite::ListConsStorage,
            head_raw,
            ListLink::new(tail_bits, head_kind),
        )
    }

    pub(super) fn place_list_cons(&mut self, site: RuntimeAllocSite, head_raw: u64, link: ListLink) -> u64 {
        let p = self.alloc_at(site, 16);
        unsafe {
            write(p as *mut ListCons, ListCons::with_link(head_raw, link));
        }
        heap_object_word(p, ValueKind::LIST)
    }

    /// The link a new cell holding a head of `head_kind` takes to `tail`. A
    /// list is linked as it is; any other value is placed in a terminator
    /// cell, an ordinary cell holding it as a head with `[]` for a tail, and
    /// the link names that cell behind the terminator flag.
    pub(super) fn link_to_tail(&mut self, head_kind: ValueKind, tail: AnyValue) -> ListLink {
        if tail.kind() == ValueKind::LIST {
            return ListLink::to_addr(tail.raw(), head_kind);
        }
        assert_ne!(tail.kind(), ValueKind::NULL, "an absent value cannot end a list");
        self.publish_contained_parts(tail.raw(), tail.kind());
        let cell = self.place_list_cons(
            RuntimeAllocSite::ListConsStorage,
            tail.raw(),
            ListLink::new(crate::any_value::EMPTY_LIST, tail.kind()),
        );
        let cell = list_addr_from_tagged(cell).expect("terminator cell");
        ListLink::to_terminator(cell as u64, head_kind)
    }

    pub(super) fn publish_contained_parts(&mut self, raw: u64, kind: ValueKind) {
        if matches!(
            kind,
            ValueKind::LIST | ValueKind::STRUCT | ValueKind::BITSTRING | ValueKind::BINVIEW
        ) && raw != 0
        {
            let value = AnyValueRef::from_heap_object(kind, raw as *const u8).expect("contained value");
            self.mark_published_ref_aliased(value)
                .expect("published contained value");
        }
    }

    /// A cell holding `head` in front of `tail`, which is any value: a list
    /// is linked, and anything else ends the list in a terminator cell.
    pub fn alloc_list_cons_any(&mut self, head: AnyValue, tail: AnyValue) -> AnyValueRef {
        self.publish_contained_parts(head.raw(), head.kind());
        let link = self.link_to_tail(head.kind(), tail);
        let cell = self.place_list_cons(RuntimeAllocSite::ListConsStorage, head.raw(), link);
        let list_addr = list_addr_from_tagged(cell).expect("new list addr");
        AnyValueRef::from_heap_object(ValueKind::LIST, list_addr).expect("new list ref")
    }

    pub fn box_any_value_ref(&mut self, value: AnyValue) -> AnyValueRef {
        match value {
            AnyValue::Null => AnyValueRef::null(),
            AnyValue::EmptyList => AnyValueRef::empty_list(),
            AnyValue::HeapRef(value) => value,
            AnyValue::Int(value) => {
                let slot = self.alloc_at(RuntimeAllocSite::ScalarBox, size_of::<u64>()) as *mut u64;
                unsafe {
                    write(slot, value as u64);
                }
                AnyValueRef::from_scalar_slot(ValueKind::INT, slot as *const u64).expect("int ref")
            }
            AnyValue::Opaque(ValueKind::PID, word) => AnyValueRef::pid(word).expect("a pid fits its ref"),
            AnyValue::Opaque(kind, word) => {
                let slot = self.alloc_at(RuntimeAllocSite::ScalarBox, size_of::<u64>()) as *mut u64;
                unsafe {
                    write(slot, word);
                }
                AnyValueRef::from_scalar_slot(kind, slot as *const u64).expect("opaque word ref")
            }
            AnyValue::Float(bits) => {
                let bits = AnyValue::float(f64::from_bits(bits)).raw();
                let slot = self.alloc_at(RuntimeAllocSite::ScalarBox, size_of::<u64>()) as *mut u64;
                unsafe {
                    write(slot, bits);
                }
                AnyValueRef::from_scalar_slot(ValueKind::FLOAT, slot as *const u64).expect("float ref")
            }
            AnyValue::Atom(atom_id) => AnyValueRef::atom(atom_id),
        }
    }

    pub fn alloc_list_cons_ref(
        &mut self,
        head: AnyValueRef,
        tail: AnyValueRef,
    ) -> Result<AnyValueRef, AnyValueRefError> {
        reject_scalar_ref_write("alloc_list_cons_ref head", head);
        let tail_bits = list_tail_bits_from_ref(tail)?;
        let list_bits = self.alloc_list_cons_value(head, tail_bits);
        let list_addr = list_addr_from_tagged(list_bits).expect("new list addr");
        AnyValueRef::from_heap_object(ValueKind::LIST, list_addr)
    }

    pub fn alloc_list_cons_int(&mut self, head: i64, tail: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
        let tail_bits = list_tail_bits_from_ref(tail)?;
        let list_bits = self.alloc_list_cons_slot(AnyValue::int(head), tail_bits);
        let list_addr = list_addr_from_tagged(list_bits).expect("new list addr");
        AnyValueRef::from_heap_object(ValueKind::LIST, list_addr)
    }

    pub fn alloc_list_cons_float(&mut self, head: f64, tail: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
        let tail_bits = list_tail_bits_from_ref(tail)?;
        let list_bits = self.alloc_list_cons_slot(AnyValue::float(head), tail_bits);
        let list_addr = list_addr_from_tagged(list_bits).expect("new list addr");
        AnyValueRef::from_heap_object(ValueKind::LIST, list_addr)
    }

    pub fn alloc_list_cons_atom(&mut self, atom_id: u32, tail: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
        let tail_bits = list_tail_bits_from_ref(tail)?;
        let list_bits = self.alloc_list_cons_slot(AnyValue::atom(atom_id), tail_bits);
        let list_addr = list_addr_from_tagged(list_bits).expect("new list addr");
        AnyValueRef::from_heap_object(ValueKind::LIST, list_addr)
    }

    pub fn contains_heap_addr(&self, p: *mut u8) -> bool {
        ptr_in_ranges(p, self.block_ranges())
    }

    /// Publish a map, normalizing its strict structural keys exactly once.
    pub fn alloc_map_refs_bits(&mut self, entries: &[(AnyValueRef, AnyValueRef)]) -> u64 {
        self.alloc_map_unordered(entries.iter().map(|&(key, value)| {
            (
                AnyValue::from_ref(key).expect("map key"),
                AnyValue::from_ref(value).expect("map value"),
            )
        }))
    }

    pub fn alloc_map_slots(&mut self, entries: &[(AnyValue, AnyValue)]) -> u64 {
        self.alloc_map_unordered(entries.iter().copied())
    }

    /// Publish entries in key order with no key repeated, as a trie when there
    /// are more than `MAP_FLAT_MAX` of them and as a flat array otherwise.
    pub(super) fn alloc_bulk_map_entries(&mut self, entries: &[(AnyValue, AnyValue)]) -> u64 {
        if entries.len() > MAP_FLAT_MAX {
            self.alloc_trie(entries)
        } else {
            self.alloc_ordered_map_entries(entries.iter().copied())
        }
    }

    /// A flat map of `size` bytes whose first word is `header`, and nothing
    /// else written: its tag bytes, keys and values are the caller's, and
    /// nothing may read the map until they are.
    pub fn alloc_flat_map_unwritten(&mut self, header: u64, size: usize) -> *mut u8 {
        debug_assert_eq!(
            size,
            map_size_for_count((header >> MAP_HEADER_FIELD_SHIFT) as usize),
            "the size is the header's count's"
        );
        let p = self.alloc_at(RuntimeAllocSite::OrderedMapEntries, size);
        unsafe { write(p as *mut u64, header) };
        p
    }

    /// Copy entries whose ordering is preserved by an immutable map operation.
    pub(super) fn alloc_ordered_map_entries(
        &mut self,
        entries: impl ExactSizeIterator<Item = (AnyValue, AnyValue)>,
    ) -> u64 {
        let count = entries.len();
        debug_assert!(count <= MAP_FLAT_MAX, "a flat map holds at most {MAP_FLAT_MAX} entries");
        let p = self.alloc_flat_map_unwritten(map_header_word(count), map_size_for_count(count));
        self.write_map_entries(p, count, entries);
        heap_object_word(p, ValueKind::MAP)
    }

    /// Write `count` entries, as the kind bytes, keys and values of the node at
    /// `p`, which has room for them and whose header is written already.
    pub(super) fn write_map_entries(
        &mut self,
        p: *mut u8,
        count: usize,
        entries: impl Iterator<Item = (AnyValue, AnyValue)>,
    ) {
        unsafe {
            let tag_p = map_tag_ptr(p);
            write_bytes(tag_p, 0, map_tag_bytes_len(count));
            let keys = map_keys_ptr(p, count);
            let values = map_values_ptr(p, count);
            for (i, (key, value)) in entries.enumerate() {
                assert_ne!(key.kind(), ValueKind::NULL, "unpublished map key");
                self.publish_contained_parts(key.raw(), key.kind());
                self.publish_contained_parts(value.raw(), value.kind());
                write(tag_p.add(i), map_pack_tag(key.kind(), value.kind()));
                write_any_value_to_storage(keys.add(i), None, key);
                write_any_value_to_storage(values.add(i), None, value);
            }
        }
    }

    /// An unpublished destination with room for `extra` entries, which freezes
    /// into a new map.
    pub fn alloc_map_destination(&mut self, extra: usize) -> u64 {
        let p = self.alloc_at(RuntimeAllocSite::MapDestination, map_size_for_count(extra));
        unsafe {
            write(
                p as *mut u64,
                map_destination_header_word(extra, 0, MapDestinationKind::Build),
            );
            write_bytes(map_tag_ptr(p), 0, map_tag_bytes_len(extra));
        }
        heap_object_word(p, ValueKind::MAP)
    }

    /// A destination holding `base`'s entries, whose puts may only replace
    /// them. A struct's destination is a copy of the struct, so replacing its
    /// fields keeps it that struct. A trie is its own destination: each put
    /// copies one path of it and leaves the map it was given as it was.
    pub fn alloc_map_update(&mut self, base: AnyValueRef) -> u64 {
        match self.expect_map_layout(base, "map update base") {
            MapLayout::Struct { object, schema_id } => self.alloc_struct_update(object, schema_id),
            MapLayout::Trie(root) => heap_object_word(root, ValueKind::MAP),
            entries @ MapLayout::Entries(_) => self.alloc_entries_update(entries),
        }
    }

    /// An unpublished entries destination holding the entries of `base`, in
    /// key order: a flat map is copied as it is, a struct is read in key order.
    pub(super) fn alloc_entries_update(&mut self, base: MapLayout) -> u64 {
        let count = self.map_view_count(base);
        let p = match base {
            MapLayout::Entries(base) => self.write_flat_map(base, Edit::NONE),
            MapLayout::Struct { .. } => {
                let entries = self.map_view_entries(base);
                map_addr_from_tagged(self.alloc_ordered_map_entries(entries.into_iter())).expect("new map")
            }
            MapLayout::Trie(_) => unreachable!("a trie is its own update destination"),
        };
        let header = map_destination_header_word(count, count, MapDestinationKind::Update);
        unsafe { write(p as *mut u64, header) };
        heap_object_word(p, ValueKind::MAP)
    }

    /// Store `key` and `value` in an exclusively owned, unpublished map
    /// destination, and answer the destination the next put or the freeze
    /// continues with. A build destination appends. An update destination
    /// replaces the value under `key`; when it has no such key the update has
    /// missed and there is no destination to continue with, which is `0`.
    ///
    /// # Safety
    /// `key` and `value` must be finite immutable terms. Neither may reach this
    /// or any other unfinished destination. Freezing publishes the stored fields.
    pub unsafe fn map_destination_put(&mut self, dest_bits: u64, key: AnyValue, value: AnyValue) -> u64 {
        assert_ne!(key.kind(), ValueKind::NULL, "unpublished map key");
        match destination_layout(dest_bits) {
            None => 0,
            Some(MapLayout::Struct { object, schema_id }) => self.struct_update_put(object, schema_id, key, value),
            Some(MapLayout::Entries(dest)) if unsafe { self.entries_destination_put(dest, key, value) } => dest_bits,
            Some(MapLayout::Entries(_)) => 0,
            Some(MapLayout::Trie(root)) => match self.find(root, key) {
                Some(_) => self.trie_put(root, key, value),
                None => 0,
            },
        }
    }

    /// Store one entry in the entries destination at `dest`: a build takes
    /// its next free slot, an update the slot already holding `key`. False
    /// when an update has no such key, and nothing is stored.
    unsafe fn entries_destination_put(&mut self, dest: *mut u8, key: AnyValue, value: AnyValue) -> bool {
        self.assert_written_object_is_young(dest);
        let (count, filled, kind) = unsafe { map_destination_state(dest) };
        let slot = match kind {
            MapDestinationKind::Build => {
                assert!(filled < count, "map destination has no free entry slot");
                filled
            }
            MapDestinationKind::Update => match self.find_or_place(dest, key) {
                Ok(index) => index,
                Err(_) => return false,
            },
        };
        unsafe {
            write(map_tag_ptr(dest).add(slot), map_pack_tag(key.kind(), value.kind()));
            write_any_value_to_storage(map_keys_ptr(dest, count).add(slot), None, key);
            write_any_value_to_storage(map_values_ptr(dest, count).add(slot), None, value);
            if kind == MapDestinationKind::Build {
                write(dest as *mut u64, map_destination_header_word(count, filled + 1, kind));
            }
        }
        true
    }

    /// Publish a destination. An update that missed a key has no destination
    /// left and answers `None`: `%{map | k: v}` with no `k` in `map` makes no
    /// map, and its caller raises `KeyError`. An update's puts only replace,
    /// so its entries are already in key order and it publishes in place; a
    /// struct's destination is the finished struct and a trie's is the trie the
    /// puts made. A destination that holds more than `MAP_FLAT_MAX` entries
    /// once published becomes a trie.
    pub fn map_destination_freeze(&mut self, dest_bits: u64) -> Option<AnyValueRef> {
        let dest = match destination_layout(dest_bits)? {
            MapLayout::Struct { object, .. } => return Some(object),
            MapLayout::Entries(dest) => dest,
            MapLayout::Trie(root) => return Some(map_bits_ref(heap_object_word(root, ValueKind::MAP))),
        };
        let (capacity, filled, kind) = unsafe { map_destination_state(dest) };
        match kind {
            MapDestinationKind::Build if filled > MAP_FLAT_MAX => {
                let entries: Vec<_> = (0..filled).map(|i| unsafe { map_entry(dest, i) }).collect();
                return Some(map_bits_ref(self.alloc_map_unordered(entries.into_iter())));
            }
            MapDestinationKind::Build => {
                let count = self.normalize_destination_entries(dest, capacity, filled);
                self.compact_destination_entries(dest, capacity, count);
                self.publish_entries_in_place(dest, count);
            }
            MapDestinationKind::Update if filled > MAP_FLAT_MAX => {
                let entries: Vec<_> = (0..filled).map(|i| unsafe { map_entry(dest, i) }).collect();
                return Some(map_bits_ref(self.alloc_bulk_map_entries(&entries)));
            }
            MapDestinationKind::Update => self.publish_entries_in_place(dest, filled),
        }
        Some(entries_map_ref(dest))
    }

    /// Publish a build destination whose entries were put in key order with
    /// no key repeated, which is how the compiler writes a map literal whose
    /// keys are all literal atoms. Nothing is sorted or moved.
    pub fn map_destination_publish(&mut self, dest_bits: u64) -> AnyValueRef {
        let dest = map_addr_from_tagged(dest_bits).expect("a map destination");
        let (_, filled, _) = unsafe { map_destination_state(dest) };
        debug_assert!(
            self.entries_are_in_key_order(dest, filled),
            "a map published in place must already be in key order"
        );
        if filled > MAP_FLAT_MAX {
            let entries: Vec<_> = (0..filled).map(|i| unsafe { map_entry(dest, i) }).collect();
            return map_bits_ref(self.alloc_bulk_map_entries(&entries));
        }
        self.publish_entries_in_place(dest, filled);
        entries_map_ref(dest)
    }

    /// Sort the first `filled` entries of the build destination at `dest`,
    /// laid out for `capacity`, by strict structural key where they stand,
    /// and merge equal keys, the last value winning. Answers how many leading
    /// entries remain. Entries move as the words and kind tags they are
    /// stored as; only keys are decoded, to be compared. The sort is stable,
    /// so of equal keys the last put is the last one met.
    fn normalize_destination_entries(&self, dest: *mut u8, capacity: usize, filled: usize) -> usize {
        let schemas = self.schemas.borrow();
        let comparator = TermComparator::new(&self.node, &schemas);
        let entries = unsafe { StoredEntries::of(dest, capacity) };
        let key = |i| unsafe { entries.key(i) };
        for i in 1..filled {
            let moving = unsafe { entries.read(i) };
            let moving_key = key(i);
            let mut j = i;
            while j > 0 && comparator.key_order_of(key(j - 1), moving_key).is_gt() {
                unsafe { entries.write(j, entries.read(j - 1)) };
                j -= 1;
            }
            unsafe { entries.write(j, moving) };
        }
        let mut kept = 0;
        for i in 1..filled {
            if comparator.key_order_of(key(i), key(kept)).is_eq() {
                unsafe { entries.take_value(i, kept) };
            } else {
                kept += 1;
                unsafe { entries.write(kept, entries.read(i)) };
            }
        }
        if filled == 0 { 0 } else { kept + 1 }
    }

    /// Move the first `count` entries of the build destination at `dest`
    /// from its `capacity` layout to a `count`-entry layout, where they
    /// stand. Every array starts no later than it did, so each moves down.
    fn compact_destination_entries(&mut self, dest: *mut u8, capacity: usize, count: usize) {
        if count == capacity {
            return;
        }
        unsafe {
            write_bytes(map_tag_ptr(dest).add(count), 0, map_tag_bytes_len(count) - count);
            copy(map_keys_ptr(dest, capacity), map_keys_ptr(dest, count), count);
            copy(map_values_ptr(dest, capacity), map_values_ptr(dest, count), count);
            write(
                dest as *mut u64,
                map_destination_header_word(count, count, MapDestinationKind::Build),
            );
        }
    }

    /// Make the first `filled` entries of the destination at `dest` the
    /// published map, where they stand.
    fn publish_entries_in_place(&mut self, dest: *mut u8, filled: usize) {
        for i in 0..filled {
            let (key, value) = unsafe { map_entry(dest, i) };
            self.publish_contained_parts(key.raw(), key.kind());
            self.publish_contained_parts(value.raw(), value.kind());
        }
        debug_assert!(
            filled <= MAP_FLAT_MAX,
            "a flat map holds at most {MAP_FLAT_MAX} entries"
        );
        unsafe { write(dest as *mut u64, map_header_word(filled)) };
    }

    fn entries_are_in_key_order(&self, dest: *mut u8, filled: usize) -> bool {
        let schemas = self.schemas.borrow();
        let comparator = TermComparator::new(&self.node, &schemas);
        (1..filled).all(|i| {
            let (earlier, later) = unsafe { (map_key(dest, i - 1), map_key(dest, i)) };
            comparator.key_order_of(earlier, later).is_lt()
        })
    }

    pub fn alloc_map_refs(&mut self, entries: &[(AnyValueRef, AnyValueRef)]) -> Result<AnyValueRef, AnyValueRefError> {
        let map_bits = self.alloc_map_refs_bits(entries);
        let map_addr = map_addr_from_tagged(map_bits).expect("new map addr");
        AnyValueRef::from_heap_object(ValueKind::MAP, map_addr)
    }

    /// `map`, a map, with `key` bound to `value`.
    pub fn map_put_slot(&mut self, map: AnyValueRef, key: AnyValue, value: AnyValue) -> AnyValueRef {
        let layout = self.expect_map_layout(map, "map put");
        self.map_view_put(layout, key, value)
    }

    /// The flat map at `addr` with `key` bound to `value`: a trie when the
    /// key is new and the map held `MAP_FLAT_MAX` entries.
    pub(super) fn map_put_entry(&mut self, addr: *mut u8, key: AnyValue, value: AnyValue) -> u64 {
        let count = unsafe { map_count(addr) };
        match self.find_or_place(addr, key) {
            Err(index) if count == MAP_FLAT_MAX => {
                let mut entries: Vec<_> = (0..count).map(|i| unsafe { map_entry(addr, i) }).collect();
                entries.insert(index, (key, value));
                self.alloc_trie(&entries)
            }
            Err(slot) => self.flat_map_bits(addr, Edit::insert(slot, key, value)),
            Ok(slot) => self.flat_map_bits(addr, Edit::replace(slot, key, value)),
        }
    }

    /// The flat map at `addr` without the entry at `slot`.
    pub(super) fn flat_map_without_slot(&mut self, addr: *const u8, slot: usize) -> u64 {
        self.flat_map_bits(addr, Edit::skip(slot))
    }

    fn flat_map_bits(&mut self, source: *const u8, edit: Edit) -> u64 {
        heap_object_word(self.write_flat_map(source, edit), ValueKind::MAP)
    }

    /// A flat map of the entries of the flat map at `source`, changed by
    /// `edit`. An edit that keeps the count copies the map whole; one that
    /// changes it copies each array around the slot. The entries kept were
    /// shared when they were first stored, so only a new entry is published.
    fn write_flat_map(&mut self, source: *const u8, edit: Edit) -> *mut u8 {
        let count = unsafe { map_count(source) };
        let puts = usize::from(edit.puts.is_some());
        let new_count = count - edit.drops + puts;
        debug_assert!(
            new_count <= MAP_FLAT_MAX,
            "a flat map holds at most {MAP_FLAT_MAX} entries"
        );
        let put = edit.puts.map(|(key, value)| self.publish_entry(key, value));
        let size = map_size_for_count(new_count);
        let p = self.alloc_at(RuntimeAllocSite::FlatMap, size);
        unsafe {
            let to = StoredEntries::of(p, new_count);
            if new_count == count {
                copy_nonoverlapping(source, p, size);
            } else {
                let from = StoredEntries::of(source as *mut u8, count);
                let kept = Kept {
                    before: edit.at,
                    from: edit.at + edit.drops,
                    to: edit.at + puts,
                    after: count - edit.at - edit.drops,
                };
                write(p as *mut u64, map_header_word(new_count));
                to.clear_kind_padding(new_count);
                kept.copy(from.tags, to.tags);
                kept.copy(from.keys, to.keys);
                kept.copy(from.values, to.values);
            }
            if let Some(entry) = put {
                to.write(edit.at, entry);
            }
        }
        p
    }

    /// Publish what a new entry holds, and answer the entry as it is stored.
    fn publish_entry(&mut self, key: AnyValue, value: AnyValue) -> StoredEntry {
        assert_ne!(key.kind(), ValueKind::NULL, "unpublished map key");
        self.publish_contained_parts(key.raw(), key.kind());
        self.publish_contained_parts(value.raw(), value.kind());
        StoredEntry {
            tag: map_pack_tag(key.kind(), value.kind()),
            key: key.raw(),
            value: value.raw(),
        }
    }

    /// Where `key` is in the flat map at `addr`, or where a new entry for it
    /// goes: one ordered search, which a put needs either way.
    pub(super) fn find_or_place(&self, addr: *const u8, key: AnyValue) -> Result<usize, usize> {
        let count = unsafe { map_count(addr) };
        let schemas = self.schemas.borrow();
        let comparator = TermComparator::new(&self.node, &schemas);
        let (keys, kinds) = unsafe { (map_keys_ptr(addr, count), map_tag_ptr(addr)) };
        let (word, kind) = (key.raw(), key.kind());
        let (mut low, mut high) = (0, count);
        while low < high {
            let middle = low + (high - low) / 2;
            let (entry_word, entry_kind) = unsafe { (read(keys.add(middle)), map_key_kind(read(kinds.add(middle)))) };
            match comparator.key_order(entry_word, entry_kind, word, kind) {
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
                std::cmp::Ordering::Equal => return Ok(middle),
            }
        }
        Err(low)
    }

    /// The slot of the flat map at `addr` that holds `key`. A key that is its
    /// stored word is found by that word, with no key ordered; any other is
    /// found by the ordered search.
    pub(super) fn flat_find(&self, addr: *const u8, key: AnyValue) -> Option<usize> {
        match word_key(key) {
            Some((word, kind)) => unsafe { slot_of_word_key(addr, map_count(addr), word, kind) },
            None => self.find_or_place(addr, key).ok(),
        }
    }

    /// The node and entry slot that hold the key `word` of `kind`, an integer
    /// or an atom, in the map at `addr`, a flat map or a trie. Nothing is
    /// decoded: the key is compared and hashed as the word it is.
    pub(super) fn find_word_key(&self, addr: *const u8, word: u64, kind: ValueKind) -> Option<(*const u8, usize)> {
        if !unsafe { crate::any_value::map_header_is_trie(addr) } {
            return unsafe { slot_of_word_key(addr, map_count(addr), word, kind) }.map(|slot| (addr, slot));
        }
        let hash = if kind == ValueKind::ATOM {
            self.node.atom_key_hash(word as u32)
        } else {
            int_hash(word as i64)
        };
        super::map_trie::find(addr, hash, |node, slot| unsafe {
            slot_holds_word(node, slot, word, kind)
        })
    }

    /// Whether entry `slot` of the node at `node` holds `key`.
    pub(super) fn slot_holds(&self, node: *const u8, slot: usize, key: AnyValue) -> bool {
        let count = unsafe { crate::any_value::map_node_entry_count(node) };
        let (stored, stored_kind) = unsafe {
            (
                read(map_keys_ptr(node, count).add(slot)),
                map_key_kind(read(map_tag_ptr(node).add(slot))),
            )
        };
        if let Some((word, kind)) = word_key(key) {
            return stored == word && stored_kind == kind;
        }
        let schemas = self.schemas.borrow();
        TermComparator::new(&self.node, &schemas)
            .key_order(stored, stored_kind, key.raw(), key.kind())
            .is_eq()
    }

    /// Strict inline Bitstring layout: bit_len: u64 + bytes (padded to 16).
    /// Caller supplies a fully-built byte buffer + bit_len; this performs the
    /// heap copy.
    ///
    /// This always COPIES `bytes`. To view an existing shared buffer
    /// without copying it, use `slice`.
    pub fn alloc_bitstring(&mut self, bytes: &[u8], bit_len: u64) -> AnyValue {
        self.alloc_bitstring_with(bytes.len(), bit_len, |dest| {
            dest.write_copy_of_slice(bytes);
        })
    }

    /// Allocate a bitstring of `byte_len` bytes and let `fill` write them in
    /// place, so a caller that computes its payload never builds it twice.
    /// The bytes `fill` receives are unwritten heap memory, so it writes every
    /// one of them.
    ///
    /// Payloads larger than `SHARED_BIN_THRESHOLD_BYTES` route
    /// through the shared zone: a SharedBin is allocated off-heap and the
    /// per-process heap gets a BinRef holding it and a tagged
    /// view of it. Render and bit-match dispatch decode either form with
    /// `Bin::of_binary`.
    ///
    /// Returns the VALUE, kind included. The storage choice is
    /// made here and only here: a caller that re-derived it from the length
    /// could disagree with what was actually allocated.
    pub fn alloc_bitstring_with(
        &mut self,
        byte_len: usize,
        bit_len: u64,
        fill: impl FnOnce(&mut [MaybeUninit<u8>]),
    ) -> AnyValue {
        if byte_len > SHARED_BIN_THRESHOLD_BYTES {
            let handle = SharedBinHandle::from_filled(byte_len, fill);
            self.record_shared_bin_made(byte_len);
            self.record_binary_made(byte_len);
            return AnyValue::heap_ptr(
                alloc_buffer_view(self, handle, bit_len, StubSite::FilledBuffer).as_raw(),
                ValueKind::BINVIEW,
            );
        }
        self.alloc_inline_bitstring(byte_len, bit_len, fill)
    }

    /// An inline bitstring of `byte_len` bytes that `fill` writes in place.
    /// Reserves at least 1 byte past the payload for the invisible
    /// trailing NUL; the pad-zeroing guarantees it reads as 0, and
    /// bytes_len / bit_len are unchanged by it.
    fn alloc_inline_bitstring(
        &mut self,
        byte_len: usize,
        bit_len: u64,
        fill: impl FnOnce(&mut [MaybeUninit<u8>]),
    ) -> AnyValue {
        let total = bitstring_size_for_bit_len(bit_len);
        let p = self.alloc_at(RuntimeAllocSite::InlineBitstring, total);
        unsafe {
            write(p as *mut u64, bitstring_header_word(bit_len));
            fill(from_raw_parts_mut(p.add(8) as *mut MaybeUninit<u8>, byte_len));
            // Zero the trailing padding so renders / debug aren't garbage.
            let pad_start = 8 + byte_len;
            if pad_start < total {
                write_bytes(p.add(pad_start), 0, total - pad_start);
            }
        }
        AnyValue::heap_ptr(p, ValueKind::BITSTRING)
    }

    /// The binary that is `left_bytes`, a whole-byte value viewed through
    /// `left_view` when it is a BinView, followed by `right_len` bytes that
    /// `fill` writes. `fill` gets exactly those bytes, unwritten, and must
    /// write every one; it runs after `left` is placed, and may read any live
    /// binary, `left` included.
    ///
    /// When `left` ends where its buffer's written bytes end and the buffer has
    /// room for the right side (only a buffer a concatenation allocated, and
    /// not yet frozen, has any), it is written into that room and the result is
    /// a longer view of the same buffer: `left` is not copied, and keeps its
    /// own length. Otherwise a result of at most `SHARED_BIN_THRESHOLD_BYTES` is
    /// built inline, and a larger one gets a new buffer with as much room as it
    /// holds bytes, so a run of appends allocates a buffer per doubling. Each
    /// side is written once. This is the one append: `<>` and a construction
    /// that starts with an unsized binary both end here.
    ///
    /// # Safety
    /// `left_bytes` must be a live byte slice that stays valid for the call,
    /// and `left_view`, if present, the BinView it views.
    pub unsafe fn alloc_concatenation(
        &mut self,
        left_bytes: &[u8],
        left_view: Option<BinView>,
        right_len: usize,
        fill: impl FnOnce(&mut [MaybeUninit<u8>]),
    ) -> AnyValue {
        if let Some(view) = left_view.filter(BinView::ends_at_buffer_end) {
            let shared = view.shared_raw();
            if right_len <= unsafe { &*shared }.spare() {
                unsafe { shared_bin_append(shared, right_len, fill) };
                self.count_binary_shared(view.share());
                let bit_len = (left_bytes.len() + right_len) as u64 * 8;
                let longer = alloc_view(
                    self,
                    view.binref(),
                    view.bytes_ptr(),
                    bit_len,
                    StubSite::AppendedInPlace,
                );
                return AnyValue::heap_ptr(longer.as_raw(), ValueKind::BINVIEW);
            }
        }
        let total = left_bytes.len() + right_len;
        if total <= SHARED_BIN_THRESHOLD_BYTES {
            return self.alloc_inline_bitstring(total, total as u64 * 8, |dest| {
                let (left, right) = dest.split_at_mut(left_bytes.len());
                left.write_copy_of_slice(left_bytes);
                fill(right);
            });
        }
        let handle = SharedBinHandle::from_bytes_with_room(&[], total * 2);
        let shared = handle.as_raw();
        unsafe {
            shared_bin_append(shared, left_bytes.len(), |dest| {
                dest.write_copy_of_slice(left_bytes);
            });
            shared_bin_append(shared, right_len, fill);
        }
        self.record_shared_bin_made(total * 2);
        self.record_binary_made(total * 2);
        AnyValue::heap_ptr(
            alloc_buffer_view(self, handle, total as u64 * 8, StubSite::GrownBuffer).as_raw(),
            ValueKind::BINVIEW,
        )
    }

    /// The `bit_len` bits of the binary `source` that start at bit `start_bit`.
    /// This is the one place a slice chooses between the source itself, a view
    /// of its buffer, and a copy:
    ///
    /// * a field that is the whole source is the source, marked shared;
    /// * a byte-aligned window over `SHARED_BIN_THRESHOLD_BYTES` is a view on
    ///   the source's buffer. Nothing is copied, which is what stops a byte
    ///   scanner being quadratic and makes a field of a large binary cost a
    ///   view rather than the field;
    /// * anything else is a copy, which also keeps a small slice from pinning
    ///   a large buffer alive. A byte-aligned window copies its bytes, an
    ///   unaligned one its bits.
    ///
    /// # Safety
    /// `source` must be the tagged word of a live binary on this heap, and the
    /// window must lie inside it. A debug build checks that it does.
    pub unsafe fn slice(&mut self, source: u64, start_bit: u64, bit_len: u64) -> AnyValue {
        let bin = unsafe { Bin::of_binary(source) };
        debug_assert!(
            start_bit + bit_len <= bin.bit_len(),
            "binary slice [{start_bit}, +{bit_len}) runs past the {} bits it slices",
            bin.bit_len()
        );
        let source_ref = AnyValueRef::from_raw_word(source).expect("a binary's tagged word is a ref");
        if start_bit == 0 && bit_len == bin.bit_len() {
            self.share(source_ref).expect("a binary can be shared");
            return AnyValue::from_ref(source_ref).expect("a binary is a value");
        }
        let aligned = start_bit.is_multiple_of(8) && bit_len.is_multiple_of(8);
        let (first_byte, byte_len) = ((start_bit / 8) as usize, (bit_len / 8) as usize);
        if aligned && byte_len > SHARED_BIN_THRESHOLD_BYTES {
            // A binary over the threshold is always a view: every allocator
            // puts more than the threshold in a shared buffer, and an inline
            // bitstring holds at most the threshold.
            debug_assert!(
                source_ref.tag() == ValueKind::BINVIEW,
                "a slice over the threshold has a source over the threshold, which is a view"
            );
            let parent = unsafe { BinView::from_raw(source_ref.binview_addr().expect("a view source")) };
            self.count_binary_shared(parent.share());
            let window = alloc_view(
                self,
                parent.binref(),
                unsafe { bin.ptr().add(first_byte) },
                bit_len,
                StubSite::WindowOfBuffer,
            );
            return AnyValue::heap_ptr(window.as_raw(), ValueKind::BINVIEW);
        }
        if aligned {
            return self.alloc_bitstring(unsafe { from_raw_parts(bin.ptr().add(first_byte), byte_len) }, bit_len);
        }
        let bytes = unsafe { from_raw_parts(bin.ptr(), (bin.bit_len() as usize).div_ceil(8)) };
        self.alloc_bitstring_with(bit_len.div_ceil(8) as usize, bit_len, |dest| {
            BitSink::new(dest).write_bit_range(bytes, start_bit, bit_len)
        })
    }

    /// Denotation, layout header, code pointer, then captures and their kind bytes.
    pub fn alloc_closure_slots(
        &mut self,
        denotation: crate::any_value::ClosureDenotationId,
        arity: u16,
        captured_count: usize,
        halt_kind: u16,
    ) -> u64 {
        self.alloc_closure_slots_of(RuntimeAllocSite::Closure, denotation, arity, captured_count, halt_kind)
    }

    /// A continuation frame: an internal closure the compiler builds to
    /// resume a call's caller. The statistics count it apart from the
    /// closures a program makes.
    pub fn alloc_continuation_slots(&mut self, shape: ContinuationShape) -> u64 {
        self.alloc_continuation_of(RuntimeAllocSite::Continuation, shape, 0)
    }

    /// A continuation the runtime builds on a program's behalf, such as the
    /// closure a receive or a raise resumes through.
    pub fn alloc_continuation(&mut self, shape: ContinuationShape, halt_kind: u16) -> u64 {
        self.alloc_continuation_of(RuntimeAllocSite::Closure, shape, halt_kind)
    }

    fn alloc_continuation_of(&mut self, site: RuntimeAllocSite, shape: ContinuationShape, halt_kind: u16) -> u64 {
        let total = shape.size();
        let p = self.alloc_at(site, total);
        unsafe {
            closure_header_write(p, shape.header_word(halt_kind));
            write_bytes(p.add(8), 0, total - 8);
        }
        heap_object_word(p, ValueKind::CLOSURE)
    }

    fn alloc_closure_slots_of(
        &mut self,
        site: RuntimeAllocSite,
        denotation: crate::any_value::ClosureDenotationId,
        arity: u16,
        captured_count: usize,
        halt_kind: u16,
    ) -> u64 {
        let captured_field = closure_captured_field(captured_count).unwrap_or_else(|overflow| panic!("{overflow}"));
        let total = lambda_size_for_count(captured_count);
        let p = self.alloc_at(site, total);
        unsafe {
            closure_header_write(p, closure_header_word(denotation, captured_field, halt_kind, arity));
            write(p.add(8) as *mut u64, 0);
            if total > 16 {
                write_bytes(p.add(16), 0, total - 16);
            }
        }
        heap_object_word(p, ValueKind::CLOSURE)
    }

    pub fn alloc_closure(
        &mut self,
        denotation: crate::any_value::ClosureDenotationId,
        arity: u16,
        captured_count: usize,
        halt_kind: u16,
        fn_ptr: u64,
        captures: &[AnyValue],
    ) -> u64 {
        assert!(captures.len() <= captured_count, "too many closure captures");
        let bits = self.alloc_closure_slots(denotation, arity, captured_count, halt_kind);
        let p = closure_addr_from_tagged(bits).expect("new closure ptr");
        unsafe {
            write(p.add(8) as *mut u64, fn_ptr);
            for (i, capture) in captures.iter().enumerate() {
                closure_capture_set(p, i, *capture);
            }
        }
        bits
    }

    /// # Safety
    ///
    /// The caller exclusively owns the live, unpublished closure allocation at
    /// `closure_addr`, and `idx` is an allocated capture slot. `value` must be a
    /// published immutable finite acyclic term with no path to this closure.
    pub unsafe fn write_closure_capture_value(&mut self, closure_addr: *mut u8, idx: usize, value: AnyValue) {
        self.assert_written_object_is_young(closure_addr);
        unsafe { closure_capture_set(closure_addr, idx, value) };
    }

    /// # Safety
    ///
    /// `closure_addr` must point to a live closure allocation with a capture
    /// slot at `idx`.
    pub unsafe fn read_closure_capture_value(&self, closure_addr: *const u8, idx: usize) -> AnyValue {
        unsafe { closure_capture_value(closure_addr, idx) }
    }

    /// Initialize an unpublished Struct's generic payload slot.
    ///
    /// # Safety
    /// The caller exclusively owns the unpublished object. The written value
    /// must be a published finite immutable term, with no path back to this object.
    /// Collector tests may construct non-language graphs only while keeping them
    /// outside all runtime term operations.
    pub unsafe fn write_field_slot(&mut self, obj: *mut u8, field_offset: u32, value: AnyValue) {
        self.write_struct_field_value(obj, field_offset, value);
    }

    /// Store `value` as the field of `object` whose raw word is at
    /// `slot_offset` and whose kind byte is at `kind_offset`, both from the
    /// start of the object. A list becomes shared, since the struct now holds
    /// it too.
    ///
    /// # Safety
    /// `object` is a struct under construction and the offsets are one
    /// field's, by its `SlotLayout`.
    pub unsafe fn store_struct_field(
        &mut self,
        object: *mut u8,
        slot_offset: usize,
        kind_offset: usize,
        value: AnyValue,
    ) -> Result<(), AnyValueRefError> {
        self.assert_written_object_is_young(object);
        if let AnyValue::HeapRef(heap_value) = value {
            self.share(heap_value)?;
        }
        unsafe {
            write(object.add(slot_offset).cast::<u64>(), value.raw());
            write(object.add(kind_offset), value.kind().tag());
        }
        Ok(())
    }

    fn write_struct_field_value(&self, obj: *mut u8, field_offset: u32, value: AnyValue) {
        let schema_id = unsafe { struct_schema_id(obj as *const u8) };
        let schema = self.schemas.borrow();
        let kind_offset = schema.get(schema_id).value_field_kind_offset(field_offset);
        let raw = value.raw();
        unsafe {
            write(struct_field_raw_slot(obj as *const u8, field_offset), raw);
            write(
                struct_field_kind_slot(obj as *const u8, kind_offset),
                value.kind().tag(),
            );
        }
    }

    /// Read a canonical value from a Struct's generic payload slot.
    pub fn read_field_slot(&self, obj: *mut u8, field_offset: u32) -> AnyValue {
        let schema_id = unsafe { struct_schema_id(obj as *const u8) };
        let kind_offset = self
            .schemas
            .borrow()
            .get(schema_id)
            .value_field_kind_offset(field_offset);
        self.read_field_slot_at(obj, field_offset, kind_offset)
    }

    /// A field whose raw word and kind byte the caller has located. It is
    /// always inlined, as `read_struct_field_ref_at` is.
    pub(super) fn read_field_slot_at(&self, obj: *mut u8, field_offset: u32, kind_offset: u32) -> AnyValue {
        unsafe {
            let raw = read(struct_field_raw_slot(obj as *const u8, field_offset));
            let kind = read(struct_field_kind_slot(obj as *const u8, kind_offset));
            AnyValue::decode_parts(raw, kind).expect("struct field kind")
        }
    }

    pub fn read_list_head_ref(&self, list: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
        list_head_ref(list)
    }

    pub fn read_list_tail_ref(&self, list: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
        list_tail_ref(list)
    }

    pub fn mark_published_ref_aliased(&mut self, value: AnyValueRef) -> Result<AnyValueRef, AnyValueRefError> {
        self.share(value)?;
        Ok(value)
    }

    /// Mark `value` shared: from now on it may have a second holder and is
    /// never written again. A list marks its spine up to the first cell
    /// already marked, so an aliased cell certifies an entirely shared tail. A
    /// struct or tuple marks its header; everything it holds was shared when
    /// it was stored. A binary marks its first word, in either layout. Other
    /// kinds are never written in place and carry no mark. The count is the
    /// objects this call newly protected.
    pub(super) fn share(&mut self, value: AnyValueRef) -> Result<usize, AnyValueRefError> {
        match value.tag() {
            ValueKind::LIST if !value.is_empty_list() => Ok(unsafe { ListCons::share_spine(value.list_addr()?) }),
            ValueKind::STRUCT => Ok(usize::from(unsafe { share_struct(value.struct_addr()?) })),
            ValueKind::BITSTRING => {
                let marked = unsafe { share_bitstring(value.bitstring_addr()?) };
                Ok(usize::from(self.count_binary_shared(marked)))
            }
            ValueKind::BINVIEW => {
                let marked = unsafe { BinView::from_raw(value.binview_addr()?) }.share();
                Ok(usize::from(self.count_binary_shared(marked)))
            }
            _ => Ok(0),
        }
    }

    /// Count a binary whose mark `marked` says this call just set.
    pub(crate) fn count_binary_shared(&mut self, marked: bool) -> bool {
        self.binaries_shared += u64::from(marked && self.counts_memory);
        marked
    }

    /// Whether `object`, a heap object of this process, lies in a young block.
    /// A write in place goes only to a young object.
    pub(crate) fn is_young(&self, object: *const u8) -> bool {
        debug_assert!(range().contains(object), "{object:p} is outside the heap range");
        Reservation::young_at(self.age_bias, object)
    }

    /// How many writes into an old object this heap answered with a copy.
    pub fn old_targets_copied(&self) -> u64 {
        self.old_targets_copied
    }

    /// Record that a write in place found its target old and went to a copy.
    pub(crate) fn count_old_target_copied(&mut self) {
        self.old_targets_copied += u64::from(self.counts_memory);
    }

    /// How many binaries this heap has marked shared.
    pub fn binaries_shared(&self) -> u64 {
        self.binaries_shared
    }

    /// Retain identical immutable contents without allocation. Changed contents
    /// require construction-owned rewrite permission and a source that is
    /// unshared and young; otherwise allocate a fresh cell. A source a
    /// collection kept is old, and a minor collection does not look inside it,
    /// so a rewrite that made it point at a younger value would go unseen.
    ///
    /// Return contract: in-place reuse returns the original `list` ref;
    /// fallback allocation returns a distinct freshly-allocated cons ref.
    /// Callers that need to count reuse vs fallback should interpret the
    /// result through that identity contract rather than through a parallel
    /// outcome channel.
    pub fn reuse_or_alloc_list_cons_raw_kind(
        &mut self,
        list: AnyValueRef,
        head_raw: u64,
        head_kind: ValueKind,
        tail: AnyValue,
        may_rewrite: bool,
    ) -> Result<AnyValueRef, AnyValueRefError> {
        let addr = nonempty_list_addr(list)?;
        let cons = unsafe { &mut *(addr as *mut ListCons) };
        if cons.head_raw_kind() == (head_raw, head_kind) && ends_in(cons, tail) {
            return Ok(list);
        }
        self.publish_contained_parts(head_raw, head_kind);
        let link = self.link_to_tail(head_kind, tail);
        let cons = unsafe { &mut *(addr as *mut ListCons) };
        if may_rewrite && !cons.aliased() {
            if self.is_young(addr) {
                cons.rewrite(head_raw, link);
                return Ok(list);
            }
            self.count_old_target_copied();
        }
        let fresh = self.place_list_cons(RuntimeAllocSite::ListConsStorage, head_raw, link);
        let addr = list_addr_from_tagged(fresh).expect("fresh list cons");
        AnyValueRef::from_heap_object(ValueKind::LIST, addr)
    }

    pub fn read_struct_field_ref(&self, obj: AnyValueRef, field_offset: u32) -> Result<AnyValueRef, AnyValueRefError> {
        let kind_offset = self.struct_field_kind_offset(obj, field_offset)?;
        self.read_struct_field_ref_at(obj, field_offset, kind_offset)
    }

    /// The field of the struct or tuple `obj` at byte `field_offset`, as the
    /// word and kind the struct stores for it. No ref is built, so a number is
    /// never named by its slot.
    pub fn read_struct_field_stored(&self, obj: AnyValueRef, field_offset: u32) -> Result<Stored, AnyValueRefError> {
        let kind_offset = self.struct_field_kind_offset(obj, field_offset)?;
        let addr = obj.struct_addr()?;
        let word = unsafe { read(struct_field_raw_slot(addr as *const u8, field_offset)) };
        let kind = unsafe { read(struct_field_kind_slot(addr as *const u8, kind_offset)) };
        Ok(Stored::of_parts(word, ValueKind::new(kind).expect("struct field kind")))
    }

    /// Where the kind byte of the field at `field_offset` lies in `obj`.
    fn struct_field_kind_offset(&self, obj: AnyValueRef, field_offset: u32) -> Result<u32, AnyValueRefError> {
        let addr = obj.struct_addr()?;
        let schema_id = unsafe { struct_schema_id(addr as *const u8) };
        Ok(self
            .schemas
            .borrow()
            .get(schema_id)
            .value_field_kind_offset(field_offset))
    }

    /// The field of `obj` whose raw word and kind byte the caller has located.
    /// It is always inlined: as a call of its own, the field reads behind
    /// `read_struct_field_ref` cost the distiller 1.5% more instructions.
    pub(super) fn read_struct_field_ref_at(
        &self,
        obj: AnyValueRef,
        field_offset: u32,
        kind_offset: u32,
    ) -> Result<AnyValueRef, AnyValueRefError> {
        let addr = obj.struct_addr()?;
        let raw_slot = unsafe { struct_field_raw_slot(addr as *const u8, field_offset) };
        let kind = unsafe { read(struct_field_kind_slot(addr as *const u8, kind_offset)) };
        let field =
            any_value_ref_from_storage(raw_slot as *const u64, ValueKind::new(kind).expect("struct field kind"))?;
        // An integer, float or reference field's ref points into the struct's own payload,
        // so it is read-only data exactly when the struct is. A heap field's ref
        // is its stored address and an atom or pid field's ref is its value; each already
        // says what it names.
        Ok(
            if obj.is_literal() && matches!(field.tag(), ValueKind::INT | ValueKind::FLOAT | ValueKind::REF) {
                field.literal()
            } else {
                field
            },
        )
    }

    pub fn read_closure_capture_ref(&self, closure: AnyValueRef, idx: usize) -> Result<AnyValueRef, AnyValueRefError> {
        closure_capture_ref(closure, idx)
    }

    /// Register a schema in this heap's registry, returning its id. Codegen
    /// uses this to register tuple-arity / record schemas at JIT
    /// compile time so the tracer can walk their typed fields.
    pub fn register_schema(&self, schema: Schema) -> u32 {
        let mut schemas = self.schemas.borrow_mut();
        let id = schemas.register(schema);
        self.node.read_struct_schemas(&schemas);
        id
    }

    /// The arity of a tuple, or `None` for any other value. Structs share the
    /// STRUCT tag with tuples, and only a tuple schema carries an arity.
    pub fn tuple_arity(&self, value: AnyValueRef) -> Option<usize> {
        let addr = value.struct_addr().ok()?;
        let schema_id = unsafe { struct_schema_id(addr as *const u8) };
        match self.schemas.borrow().get(schema_id).identity {
            super::schema::SchemaIdentity::Tuple(arity) => Some(arity),
            _ => None,
        }
    }

    /// Borrow the SchemaRegistry handle. Used by render paths that need to
    /// know a struct's arity / field layout from its schema_id.
    pub fn schemas_registry(&self) -> Rc<RefCell<SchemaRegistry>> {
        self.schemas.clone()
    }

    /// Bytes written into the heap, old and young. Blocks count by fill, never
    /// by capacity: a gift's block is mostly empty, and an abandoned block's
    /// tail was never written.
    pub fn bytes_used(&self) -> usize {
        self.live_baseline + self.young_bytes()
    }

    /// A write into an object that already exists is sound only while the
    /// object is young. A minor collection does not look inside old objects, so
    /// an old object must never come to hold a pointer to a young one. Checked
    /// in debug builds.
    pub(crate) fn assert_written_object_is_young(&self, object: *mut u8) {
        debug_assert!(
            self.is_young(object),
            "a write into an object a collection has already kept"
        );
    }

    /// Bytes written since the last collection, which is also the most a minor
    /// collection can copy: the tip's fill plus every young parked block's
    /// fill. While a collection retires its to-space they are the blocks it
    /// copied into, with the cell region's tip.
    pub fn young_bytes(&self) -> usize {
        self.current_block().fill() + self.parked_fill + self.cell_tip.fill()
    }

    /// The address range of the tip, of the tip set aside by an open gift
    /// window, and of every young parked block. During a collection the tip and
    /// the parked blocks are to-space.
    pub(super) fn young_ranges(&self) -> impl Iterator<Item = (*mut u8, *mut u8)> + '_ {
        let saved_tip = self.gift.as_ref().map(|window| window.saved_tip);
        std::iter::once((self.block_start, self.tip.end))
            .chain(saved_tip.map(|block| (block.start, block.end())))
            .chain(self.young_blocks.iter().map(|block| (block.start, block.end())))
    }

    /// The address range of every block the heap owns.
    pub(super) fn block_ranges(&self) -> impl Iterator<Item = (*mut u8, *mut u8)> + '_ {
        self.young_ranges()
            .chain(self.old_blocks.iter().map(|block| (block.start, block.end())))
    }

    pub fn bytes_remaining_in_block(&self) -> usize {
        unsafe { self.tip.end.offset_from(self.tip.top) as usize }
    }

    /// The generation the next collection takes: major once the old bytes have
    /// outgrown what the last major collection left by `MAJOR_GROWTH_FACTOR`,
    /// minor otherwise. A heap with no major collection yet is measured against
    /// half the smallest tip, so a heap with nothing old is always minor.
    pub(super) fn next_generation(&self) -> Generation {
        let reference = self.old_after_last_major.max(SIZE_TABLE[0] / 2);
        if self.live_baseline > MAJOR_GROWTH_FACTOR * reference {
            Generation::Major
        } else {
            Generation::Minor
        }
    }

    /// The one collection entry: a Cheney copy of everything `roots` reaches
    /// in the from-space into fresh blocks, which become old. A minor
    /// collection's from-space is the young blocks; a major collection's is
    /// every block (`next_generation`).
    ///
    /// To-space has two regions. List cells are copied into a cell region of
    /// their own (`gc::cells`), spine first, and scanned there by address;
    /// every other copy goes to the object to-space and, if it holds edges,
    /// onto the worklist. Each region takes its first block when its first
    /// copy is made, so a collection that copies nothing into a region takes
    /// no block for it.
    ///
    /// A minor collection resumes copying in the room left in the last block
    /// each region ended in (`take_resumable`), so the partly filled blocks a
    /// collection leaves are filled by the next one instead of piling up until
    /// a major. A region that resumes takes its first new block only when the
    /// room is full, sized to the guess less the room.
    ///
    /// The two regions' first blocks split one guess, at least the smallest
    /// tip each: for a major collection the old bytes, for a minor one the
    /// bytes the last minor collection copied (a major's much larger copy says
    /// nothing about what the young generation keeps). The guess is capped at
    /// the table's last entry before the split, so the two first blocks
    /// together are no larger than one; cells take their share of it and
    /// everything else the rest. A copy that
    /// outgrows the guess takes overflow blocks sized for the overflow
    /// (`bump_to_space`), so the room a wrong guess leaves unused is bounded by
    /// the overflow, not by the guess; a huge object parks alone. A wrong guess
    /// costs a block, never correctness.
    ///
    /// The collection writes its statistics once, into `stats`. Every root
    /// holds its forwarded value on return. A root that is not a pointer into
    /// the from-space (a scalar immediate, the empty list, a static closure or
    /// halt continuation, a pointer into an old block a minor collection
    /// leaves) is left as it was; a scalar box in the from-space is copied
    /// without tracing its payload.
    ///
    /// The caller passes every reference it holds into this heap. For a
    /// `Process` that is `Process::collect`, which hands over the runnable
    /// closure, the park record, a delivered handler, the captures of the
    /// handlers the process is inside and the caller's transient values. Gifts
    /// still waiting in a delivery in-queue are not roots: their blocks join the
    /// heap, old, only when grafted, and every reference inside a gift points
    /// into its own segment.
    ///
    /// The from-space is released when the returned [`Collected`] is dropped,
    /// after the fresh tip is installed. The heap must not have a gift window
    /// open.
    ///
    /// Never inlined: a collection is rare next to the quantum that may start
    /// one, and inlined into its caller it would make every quantum pay for
    /// the collector's frame and saved registers.
    pub fn collect<'h>(&'h mut self, roots: &mut (impl Roots + ?Sized)) -> Collected<'h> {
        assert!(
            self.gift.is_none(),
            "a gift window is open; the heap collects only between end_gift and the next begin_gift"
        );
        debug_assert!(
            self.from_blocks.is_empty(),
            "the previous collection's from-space is released"
        );
        debug_assert_eq!(
            self.live_baseline,
            self.old_blocks.iter().map(Block::fill).sum::<usize>(),
            "the old bytes are the fill of the old blocks"
        );
        let generation = self.next_generation();
        let from_space = FromSpace::of(generation);
        let (guess, cell_share) = match generation {
            Generation::Major => (self.live_baseline, self.old_cell_bytes),
            Generation::Minor => (self.last_minor_copied_bytes, self.last_minor_cell_bytes),
        };
        let (to_capacity_guess, cell_guess) = split_guess(guess, cell_share);
        let mut stats = GcStats {
            generation,
            young_bytes: self.young_bytes() as u64,
            young_budget: self.collection_budget() as u64,
            young_binary_bytes: self.binary_budget.young_binary_bytes() as u64,
            binary_budget: self.binary_budget.budget() as u64,
            received_bytes: std::mem::take(&mut self.received_bytes) as u64,
            stubs_made: std::mem::take(&mut self.stubs_made),
            binrefs_made: std::mem::take(&mut self.binrefs_made),
            ..GcStats::default()
        };
        self.resumed = self.take_resumable(generation);
        self.take_from_space(generation);
        let [object_room, cell_room] = self.resumed.map(room_after_top);
        let to_capacity = pick_tip_capacity(to_capacity_guess.max(SIZE_TABLE[0]));
        self.overflow_step = match object_room {
            _ if to_capacity_guess >= SIZE_TABLE[SIZE_TABLE.len() - 1] => SIZE_TABLE[SIZE_TABLE.len() - 1],
            // The first block a resumed region takes is the guess less the room.
            Some(room) => pick_tip_capacity(to_capacity_guess.saturating_sub(room.capacity).max(SIZE_TABLE[0])),
            None => SIZE_TABLE[0],
        };
        self.to_space_first_capacity = to_capacity;
        self.install_block(object_room.unwrap_or(Block::EMPTY));
        stats.to_space_guess_bytes = to_capacity as u64;
        let schemas_handle = self.schemas.clone();

        let schemas = schemas_handle.borrow();
        let mut tracer = Tracer::new(from_space, self, &schemas, cell_guess, cell_room);
        tracer.read_open_holes(generation);
        roots.forward_into(&mut RootForwarder::new(&mut tracer));
        tracer.scan();
        let copied = tracer.finish();
        // To-space is the heap's young area now: the fresh tip and the blocks
        // the copy parked, so its fill is what the collection copied.
        stats.copied_objects = copied.copied();
        stats.scanned_objects = copied.scanned;
        stats.copied_cells = copied.cells;
        stats.open_holes = self.open_holes.len() as u64;
        stats.copied_bytes = self.young_bytes() as u64;
        drop(schemas);

        // The off-heap sweep walks the intrusive chain of the from-space: survivors
        // are rewritten to their to-space copies and move to the old chain, and
        // dead entries drop their off-heap reference. It must run before the
        // from-space is released because it reads from-space stubs (their
        // `off_heap_next` link, which Cheney never overwrites).
        let survivor_binary_bytes =
            off_heap::sweep(self, generation, &mut stats.stub_visits, &mut stats.stubs_survived);
        self.binary_budget.after_collection(generation, survivor_binary_bytes);

        self.retire_to_space_as_old();
        match generation {
            Generation::Major => {
                self.old_cell_bytes = copied.cells as usize * 16;
                self.live_baseline = stats.copied_bytes as usize;
                self.old_objects = copied.kept();
                self.old_after_last_major = self.live_baseline;
            }
            Generation::Minor => {
                self.old_cell_bytes += copied.cells as usize * 16;
                self.last_minor_cell_bytes = copied.cells as usize * 16;
                self.live_baseline += stats.copied_bytes as usize;
                self.old_objects += copied.kept();
                self.last_minor_copied_bytes = stats.copied_bytes as usize;
            }
        }
        self.install_fresh_tip();
        self.gc_run_count += 1;
        stats.live_objects = self.old_objects;
        stats.live_bytes = self.live_baseline as u64;
        stats.blocks_after = self.old_blocks.len() as u64;
        Collected::new(self, stats)
    }

    /// The old blocks a collection of `generation` resumes copying in, taken
    /// off the end of `old_blocks`: the object region's, then the cell
    /// region's, each `Block::EMPTY` when that region ended full. A major
    /// collection copies out of every old block, so it resumes in none.
    fn take_resumable(&mut self, generation: Generation) -> [Block; 2] {
        let resumable = std::mem::take(&mut self.resumable);
        if generation == Generation::Major {
            return [Block::EMPTY; 2];
        }
        let mut take = |resumes: bool| {
            if resumes {
                self.old_blocks.pop().expect("a resumable block is old")
            } else {
                Block::EMPTY
            }
        };
        let cells = take(resumable.cells);
        let objects = take(resumable.objects);
        [objects, cells]
    }

    /// Detach the blocks a collection of `generation` copies out of, onto
    /// `from_blocks`: the tip and the young parked blocks, and for a major
    /// collection the old blocks too. `young_blocks` and `from_blocks` trade
    /// places, so the copy's overflow blocks park on the list the previous
    /// collection emptied.
    fn take_from_space(&mut self, generation: Generation) {
        std::mem::swap(&mut self.young_blocks, &mut self.from_blocks);
        self.parked_fill = 0;
        self.from_blocks.push(self.current_block());
        if generation == Generation::Major {
            self.from_blocks.append(&mut self.old_blocks);
        }
    }

    /// Release the from-space of the latest collection: pooled capacities
    /// return to the pool, exact blocks to the span list.
    pub(super) fn release_from_space(&mut self) {
        for block in self.from_blocks.drain(..) {
            block.release();
        }
    }

    /// The blocks of the latest collection: its from-space, until it is
    /// released, and the old blocks it filled.
    pub fn collected_blocks(&self) -> CollectedBlocks<'_> {
        let resumed_fill = self.resumed.iter().map(Block::fill).sum();
        CollectedBlocks::new(&self.from_blocks, &self.old_blocks[self.retired_from..], resumed_fill)
    }

    /// Park the cell blocks a collection filled beside the object blocks its
    /// copy parked, so to-space is retired as one, all but the last, which is
    /// held as the cell region's tip. A cell block is the room an old block
    /// resumes with or is taken to hold a copy, so a parked one is never
    /// empty: the room fills before a block is taken.
    pub(super) fn park_cell_blocks(&mut self, blocks: &mut Vec<Block>) {
        self.cell_tip = blocks.pop().unwrap_or(Block::EMPTY);
        for block in blocks.drain(..) {
            debug_assert!(block.fill() > 0, "a cell block is parked only once it is full");
            self.park(block);
        }
    }

    /// Make the blocks a collection copied into old, each room rejoined to
    /// the old block it resumed: the blocks the copy parked, then each
    /// region's tip. A tip with room left is resumable, and the resumable tips
    /// go last, so the next minor collection takes them off the end.
    fn retire_to_space_as_old(&mut self) {
        self.retired_from = self.old_blocks.len();
        let resumed = self.resumed;
        let parked = self.young_blocks.drain(..).map(|block| rejoined(&resumed, block));
        self.old_blocks.extend(parked);
        self.parked_fill = 0;
        let cell_tip = std::mem::replace(&mut self.cell_tip, Block::EMPTY);
        let tips = [self.current_block(), cell_tip].map(|tip| rejoined(&resumed, tip));
        let [objects, cells] = tips.map(|tip| has_room(&tip));
        self.resumable = Resumable { objects, cells };
        let full = tips.iter().filter(|tip| !tip.start.is_null() && !has_room(tip));
        let resumable = tips.iter().filter(|tip| has_room(tip));
        for tip in full.chain(resumable) {
            debug_assert!(tip.fill() > 0, "a to-space block is taken only to hold a copy");
            self.old_blocks.push(*tip);
        }
    }

    /// Install the empty tip allocation continues in after a collection,
    /// sized to the old bytes: the heap collects again after allocating as many.
    fn install_fresh_tip(&mut self) {
        let capacity = pick_tip_capacity(self.collection_budget().max(SIZE_TABLE[0]));
        let start = pool_alloc(capacity, Age::Young);
        self.install_block(Block {
            start,
            top: start,
            capacity,
        });
        self.reset_collect_room();
    }

    /// Release every object on the off-heap chain as a process exit does: nothing is
    /// live, so every resource whose last reference this heap held queues its
    /// destructor on `pending_dtors`. Allocates no to-space.
    pub fn release_resources_at_exit(&mut self) {
        off_heap::sweep(self, Generation::Major, &mut 0, &mut StubCounts::default());
    }
}

/// The room left in `block` above its top, as a block of its own; none for no
/// block. A block holds whole objects of 16-byte multiples, so any room fits
/// one.
fn room_after_top(block: Block) -> Option<Block> {
    (!block.start.is_null()).then(|| Block {
        start: block.top,
        top: block.top,
        capacity: block.capacity - block.fill(),
    })
}

/// Whether `block` is a block with room left above its top.
fn has_room(block: &Block) -> bool {
    !block.start.is_null() && block.fill() < block.capacity
}

/// `block`, or the whole old block it is the room of, with the room's top.
fn rejoined(resumed: &[Block; 2], block: Block) -> Block {
    resumed
        .iter()
        .find(|old| !old.start.is_null() && old.end() == block.end())
        .map_or(block, |old| Block {
            start: old.start,
            top: block.top,
            capacity: old.capacity,
        })
}

fn nonempty_list_addr(list: AnyValueRef) -> Result<*mut u8, AnyValueRefError> {
    let addr = list.list_addr()?;
    if addr.is_null() {
        return Err(AnyValueRefError::NullAddress(ValueKind::LIST));
    }
    Ok(addr)
}

impl Heap {
    /// Hand every block the heap holds back to the pool and release the
    /// off-heap chain, leaving the heap empty of storage. A process that ended
    /// calls this while its blocks are still hot; a heap dropped later finds
    /// nothing left to release.
    pub fn release_all(&mut self) {
        if self.block_start.is_null() {
            return;
        }
        // release every SharedBin held via the intrusive off-heap
        // chain. Order matters: must run before the block release below, since
        // off_heap_drop_all walks BinRef payloads in the heap's blocks.
        off_heap::drop_all(self);
        // Release blocks: pooled capacities go back to the pool (§6.6) so the
        // next spawn pulls from it; exact blocks go
        // to the span list. A tip set aside by an unfinished gift
        // window goes back too.
        self.current_block().release();
        if let Some(window) = self.gift.take() {
            window.saved_tip.release();
        }
        for block in self
            .from_blocks
            .drain(..)
            .chain(self.young_blocks.drain(..))
            .chain(self.old_blocks.drain(..))
        {
            block.release();
        }
        self.block_start = std::ptr::null_mut();
        self.tip.top = std::ptr::null_mut();
        self.tip.end = std::ptr::null_mut();
        self.block_size = 0;
    }
}

impl Drop for Heap {
    fn drop(&mut self) {
        self.release_all();
    }
}

/// One entry as it is stored: its kind tag, key word and value word.
#[derive(Clone, Copy)]
struct StoredEntry {
    tag: u8,
    key: u64,
    value: u64,
}

/// The word and kind of a key that is the same key exactly when its stored
/// word is the same: an integer, an atom, a pid, a reference. A float is
/// left out, since its word must first be checked to be a number.
fn word_key(key: AnyValue) -> Option<(u64, ValueKind)> {
    match key {
        AnyValue::Int(value) => Some((value as u64, ValueKind::INT)),
        AnyValue::Atom(id) => Some((id as u64, ValueKind::ATOM)),
        AnyValue::Opaque(kind, word) => Some((word, kind)),
        _ => None,
    }
}

/// The first of the `count` words at `words` that is `word`.
///
/// # Safety
/// `words` must point at `count` readable words.
pub(super) unsafe fn position_of_word(words: *const u64, count: usize, word: u64) -> Option<usize> {
    (0..count).find(|&i| unsafe { read(words.add(i)) } == word)
}

/// Whether entry `slot` of the map node at `node` holds the key `word` of
/// `kind`.
///
/// # Safety
/// `node` must be a map node and `slot` one of its entries.
unsafe fn slot_holds_word(node: *const u8, slot: usize, word: u64, kind: ValueKind) -> bool {
    let count = unsafe { crate::any_value::map_node_entry_count(node) };
    unsafe {
        read(map_keys_ptr(node, count).add(slot)) == word && map_key_kind(read(map_tag_ptr(node).add(slot))) == kind
    }
}

/// The slot among the `count` entries of the node at `addr` whose stored key
/// is `word` with kind `kind`.
///
/// # Safety
/// `addr` must be a map node laid out for `count` entries, all written.
unsafe fn slot_of_word_key(addr: *const u8, count: usize, word: u64, kind: ValueKind) -> Option<usize> {
    let (keys, kinds) = unsafe { (map_keys_ptr(addr, count), map_tag_ptr(addr)) };
    let mut from = 0;
    loop {
        let slot = from + unsafe { position_of_word(keys.add(from), count - from, word) }?;
        if map_key_kind(unsafe { read(kinds.add(slot)) }) == kind {
            return Some(slot);
        }
        from = slot + 1;
    }
}

/// The kind tags, keys and values of a flat map's entries, read and written
/// as stored.
struct StoredEntries {
    tags: *mut u8,
    keys: *mut u64,
    values: *mut u64,
}

impl StoredEntries {
    /// # Safety
    ///
    /// `node` must be a map or a map destination laid out for `capacity`
    /// entries.
    unsafe fn of(node: *mut u8, capacity: usize) -> Self {
        unsafe {
            Self {
                tags: map_tag_ptr(node),
                keys: map_keys_ptr(node, capacity),
                values: map_values_ptr(node, capacity),
            }
        }
    }

    /// Zero the kind bytes past the last of `count` entries. They share the
    /// last word of kind bytes, which is cleared whole before any is written.
    ///
    /// # Safety
    ///
    /// The arrays must be laid out for `count` entries, none written yet.
    unsafe fn clear_kind_padding(&self, count: usize) {
        if count > 0 {
            unsafe { write(self.keys.sub(1), 0) };
        }
    }

    /// # Safety
    ///
    /// Entry `i` must be written.
    unsafe fn key(&self, i: usize) -> AnyValue {
        unsafe { map_key_in_arrays(self.keys, self.tags, i) }
    }

    /// # Safety
    ///
    /// Entry `i` must be in bounds.
    unsafe fn read(&self, i: usize) -> StoredEntry {
        unsafe {
            StoredEntry {
                tag: read(self.tags.add(i)),
                key: read(self.keys.add(i)),
                value: read(self.values.add(i)),
            }
        }
    }

    /// # Safety
    ///
    /// Entry `i` must be in bounds.
    unsafe fn write(&self, i: usize, entry: StoredEntry) {
        unsafe {
            write(self.tags.add(i), entry.tag);
            write(self.keys.add(i), entry.key);
            write(self.values.add(i), entry.value);
        }
    }

    /// Give entry `to` the value of entry `from`, keeping its key.
    ///
    /// # Safety
    ///
    /// Both entries must be in bounds.
    unsafe fn take_value(&self, from: usize, to: usize) {
        unsafe {
            let from = self.read(from);
            let tag = self.tags.add(to);
            write(tag, map_pack_tag(map_key_kind(read(tag)), map_value_kind(from.tag)));
            write(self.values.add(to), from.value);
        }
    }
}

/// The entries an edit keeps: `before` of them from the front of the source,
/// and `after` of them from slot `from` of the source to slot `to`.
struct Kept {
    before: usize,
    from: usize,
    to: usize,
    after: usize,
}

impl Kept {
    /// Copy the kept items of one of a flat map's arrays.
    ///
    /// # Safety
    ///
    /// `source` must hold `from + after` items and `dest` have room for
    /// `to + after`, and the two must not overlap.
    unsafe fn copy<T: Copy>(&self, source: *const T, dest: *mut T) {
        unsafe {
            copy_nonoverlapping(source, dest, self.before);
            copy_nonoverlapping(source.add(self.from), dest.add(self.to), self.after);
        }
    }
}

/// What a flat map's writer changes as it copies: at slot `at` of the
/// source it leaves out `drops` entries (none or one) and writes `puts`.
struct Edit {
    at: usize,
    drops: usize,
    puts: Option<(AnyValue, AnyValue)>,
}

impl Edit {
    /// Every entry is copied.
    const NONE: Self = Self {
        at: 0,
        drops: 0,
        puts: None,
    };

    /// A new entry goes in ahead of the entry at `at`.
    fn insert(at: usize, key: AnyValue, value: AnyValue) -> Self {
        Self {
            at,
            drops: 0,
            puts: Some((key, value)),
        }
    }

    /// The entry at `at` gives way to a new one.
    fn replace(at: usize, key: AnyValue, value: AnyValue) -> Self {
        Self {
            at,
            drops: 1,
            puts: Some((key, value)),
        }
    }

    /// The entry at `at` is left out.
    fn skip(at: usize) -> Self {
        Self {
            at,
            drops: 1,
            puts: None,
        }
    }
}

/// The first-block guesses of a collection's object to-space and cell region,
/// split from one guess of what it copies, `cell_share` of it cells. The guess
/// is capped at the table's last entry before the split, so the two first
/// blocks together are no larger than one.
pub(super) fn split_guess(guess: usize, cell_share: usize) -> (usize, usize) {
    let guess = guess.min(SIZE_TABLE[SIZE_TABLE.len() - 1]);
    let cells = cell_share.min(guess);
    (guess - cells, cells)
}
