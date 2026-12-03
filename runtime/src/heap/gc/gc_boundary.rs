//! Where the collector's hot loops end in machine code.
//!
//! The release build inlines freely across the runtime, so the trace loops, the
//! forwarding primitive, the cell copy and the from-space test can compile into
//! one machine function with one register allocation, or into several. A choice
//! of inlining there moves the cost of every collection, and each link of the
//! chain is a separate decision that pays only together with the others.
//!
//! So every function of the collector that is kept inline, or kept out of line
//! because the path is rare, is here: forwarding and copying (`Tracer`), the
//! cell region's bump and scan window (`CellSpace`), the from-space questions
//! (`FromSpace`), the age table's two bit tests (`Reservation`), the placement
//! of a copy or of an allocation that outgrows its block (`Heap::room`,
//! `Heap::overflow_to_space`), and a destination's forwarding.
//!
//! These are all of the collector's machine-code boundaries, and nothing
//! outside this module marks one. What each machine function holds is read from
//! a release build's disassembly.

use super::super::Heap;
use super::super::arena::{Age, GRANULE_SHIFT, REGION, Reservation, YOUNG, range};
use super::super::block_pool::{Block, next_block_capacity, pool_alloc};
use super::super::edges_boundary::for_each_edge;
use super::CopiedObject;
use super::cells::CellSpace;
use super::forward::Tracer;
use super::forwarding::{forwarded_target, write_forwarding_marker};
use super::from_space::FromSpace;
use crate::any_value::{AnyValueRef, AnyValueRefPacking, ListCons, ValueKind, object_size_of_kind};
use crate::heap::destination::FieldDestination;
use std::ops::ControlFlow;
use std::ptr::{copy_nonoverlapping, read, write};
use std::sync::atomic::{AtomicU8, Ordering};

impl Tracer<'_> {
    /// Forward every slot of the copied object at `obj`. Each slot's
    /// forwarding is inlined at its load, as the scan's speed depends on it,
    /// rather than left to the optimizer's choice.
    #[inline(always)]
    pub(super) fn forward_edges(&mut self, obj: *mut u8, kind: ValueKind) {
        let _ = unsafe {
            for_each_edge(
                obj,
                kind,
                self.schemas,
                #[inline(always)]
                |slot, kind| {
                    self.forward_slot(slot, kind);
                    ControlFlow::Continue(())
                },
            )
        };
    }

    /// Forward the ref word in `slot` as a root: a continuation frame holds
    /// each of its refs as the word the code held.
    ///
    /// # Safety
    /// `slot` must be a readable, writable word in a to-space object that holds
    /// a ref word.
    #[inline(always)]
    pub(super) unsafe fn forward_ref_word(&mut self, slot: *mut u64) {
        let mut root =
            AnyValueRef::from_raw_word(unsafe { slot.read() }).expect("a continuation ref slot holds a ref word");
        self.forward_root(&mut root);
        unsafe { write(slot, root.raw_word()) };
    }

    /// Forward the value stored in `slot`, whose kind is `kind`, and store the
    /// word that results. A slot that holds no heap reference is not touched.
    ///
    /// # Safety
    /// `slot` must be a readable, writable word in a to-space object.
    #[inline(always)]
    pub(super) unsafe fn forward_slot(&mut self, slot: *mut u64, kind: ValueKind) {
        unsafe { self.forward_slot_class::<false>(slot, kind) };
    }

    /// `forward_slot` for a slot of a frame, whose value may be a frame of a
    /// region, which no collection moves.
    ///
    /// # Safety
    /// As `forward_slot`.
    #[inline(always)]
    pub(super) unsafe fn forward_frame_slot(&mut self, slot: *mut u64, kind: ValueKind) {
        unsafe { self.forward_slot_class::<true>(slot, kind) };
    }

    #[inline(always)]
    pub(super) unsafe fn forward_slot_class<const MAY_BE_FRAME: bool>(&mut self, slot: *mut u64, kind: ValueKind) {
        // One range test sorts out the scalar kinds a slot mostly holds; only a
        // kind inside the range (the heap kinds, pid, reference, destination)
        // looks further.
        if kind.may_need_forwarding() {
            if kind.is_heap() {
                unsafe { write(slot, self.forward_class::<MAY_BE_FRAME>(slot.read(), kind)) };
            } else if kind.is_destination() {
                unsafe { write(slot, self.forward_destination(slot.read())) };
            }
        }
    }

    /// The word that names `word`'s object after the collection: `word`
    /// itself unless `kind` is a heap kind whose non-null object this
    /// collection moves, in which case the object is copied (once) and the
    /// word names the copy. Only the address bits change, so a word that
    /// carries a tag above its address keeps it.
    ///
    /// Inlined into every trace loop because the trace's speed depends on it;
    /// leaving it to the optimizer lets a codegen-unit split change the choice.
    #[inline(always)]
    pub(super) fn forward(&mut self, word: u64, kind: ValueKind) -> u64 {
        self.forward_class::<false>(word, kind)
    }

    /// `forward`, for a word that `MAY_BE_FRAME`: it names a frame of a
    /// region, which stays where it is, unless it names the heap.
    #[inline(always)]
    pub(super) fn forward_class<const MAY_BE_FRAME: bool>(&mut self, word: u64, kind: ValueKind) -> u64 {
        if !kind.is_heap() {
            return word;
        }
        match self.moving_object::<MAY_BE_FRAME>(word) {
            Some(addr) => naming(word, self.copy_object(kind, addr)),
            None => word,
        }
    }

    /// The object `word` names, when this collection moves it: not null, and
    /// in from-space.
    #[inline(always)]
    pub(super) fn moving_object<const MAY_BE_FRAME: bool>(&self, word: u64) -> Option<*mut u8> {
        let packing = AnyValueRefPacking::current();
        let addr = packing.raw_address(word) as *mut u8;
        debug_assert!(
            !self.cells.holds(addr),
            "{addr:p} lies in the cell region while it is being forwarded"
        );
        #[cfg(debug_assertions)]
        debug_assert!(
            !self.data_scan || addr.is_null() || packing.is_literal(word) || self.from_space.in_heap_block(addr),
            "a data object's edge points at {addr:p}, which is in no heap block: no frame is held by data"
        );
        if addr.is_null() {
            return None;
        }
        if MAY_BE_FRAME && self.is_outside_the_moved(addr) {
            #[cfg(debug_assertions)]
            Self::assert_literal_or_frame(addr, packing.is_literal(word));
            return None;
        }
        self.from_space
            .moves(self.heap, addr, packing.is_literal(word))
            .then_some(addr)
    }

    /// Whether the non-null `addr`, an edge that `MAY_BE_FRAME`, is what no
    /// collection moves: a literal or a frame of a region outside the heap
    /// range, or, for a major collection, a frame of a region chunk in it.
    #[inline(always)]
    pub(super) fn is_outside_the_moved(&self, addr: *mut u8) -> bool {
        !self.from_space.in_heap(addr) || self.from_space.keeps_frame(addr)
    }

    /// Move the object of `kind` at `p` into to-space unless an earlier visit
    /// already did, and return its to-space address. The size comes from the
    /// kind: a constant for a cell, a view, a BinRef or a resource, the schema
    /// for a struct, and the header for the rest.
    ///
    /// Inlined with `forward`, so a trace that names the kind (a list's tail)
    /// copies a constant size.
    #[inline(always)]
    pub(super) fn copy_object(&mut self, kind: ValueKind, p: *mut u8) -> *mut u8 {
        if let Some(forwarded) = forwarded_target(p, kind) {
            return forwarded;
        }
        if kind == ValueKind::LIST {
            return self.copy_spine(p);
        }
        let schemas = self.schemas;
        let size =
            unsafe { object_size_of_kind(kind, p, |schema_id| schemas.get(schema_id).allocation_payload_size()) };
        let copy = self.copy_to_space(p, size);
        write_forwarding_marker(p, kind, copy);
        self.finish_copy(copy, kind);
        copy
    }

    /// Leave the copy at `copy` with nothing for the scan to do, or list it.
    /// A bitstring, a BinRef or a resource holds no edge. A view's one edge
    /// names a BinRef, a leaf, so it is forwarded now. A struct or map node
    /// whose every field, key and value is an immediate holds nothing a
    /// collection moves. Anything else waits on the worklist.
    #[inline(always)]
    pub(super) fn finish_copy(&mut self, copy: *mut u8, kind: ValueKind) {
        match kind {
            ValueKind::BITSTRING | ValueKind::BINREF | ValueKind::RESOURCE => self.leaves += 1,
            ValueKind::BINVIEW => self.finish_view(copy),
            ValueKind::STRUCT | ValueKind::MAP if !self.has_movable_edge(copy, kind) => self.leaves += 1,
            _ => self.worklist.push(CopiedObject { ptr: copy, kind }),
        }
    }

    /// Copy the cell at `p` into the cell region, then each cell its tail
    /// leads to that this collection moves and has not copied yet, each into
    /// the next slot. Every copy's tail is final when this returns, so the scan
    /// of a cell reads only its head.
    #[inline(always)]
    pub(super) fn copy_spine(&mut self, p: *mut u8) -> *mut u8 {
        let from = self.from_space;
        let first = self.copy_cell(p);
        let mut copy = first as *mut ListCons;
        let (mut cursor, mut end) = self.cells.window();
        loop {
            let cons = unsafe { &mut *copy };
            let link = cons.link();
            let tail = link.tail_cell_addr() as *mut u8;
            if tail.is_null() || !from.moves(self.heap, tail, false) {
                break;
            }
            if let Some(forwarded) = forwarded_target(tail, ValueKind::LIST) {
                cons.relink_for_gc(link, forwarded as u64);
                break;
            }
            let next = if cursor.wrapping_add(16) <= end {
                let next = cursor;
                cursor = unsafe { cursor.add(16) };
                next
            } else {
                self.cells.set_cursor(cursor);
                let next = self.cells.bump_new_block();
                (cursor, end) = self.cells.window();
                next
            };
            unsafe { copy_words::<2>(tail, next) };
            write_forwarding_marker(tail, ValueKind::LIST, next);
            cons.relink_for_gc(link, next as u64);
            copy = next as *mut ListCons;
        }
        self.cells.set_cursor(cursor);
        first
    }

    /// Copy one cell into the cell region and leave its forwarding marker.
    #[inline(always)]
    pub(super) fn copy_cell(&mut self, p: *mut u8) -> *mut u8 {
        let dst = self.cells.bump();
        unsafe { copy_words::<2>(p, dst) };
        write_forwarding_marker(p, ValueKind::LIST, dst);
        dst
    }

    /// Copy `size` bytes at `p` to where the heap's to-space bump places them,
    /// so to-space is the tip plus the overflow blocks it parks.
    #[inline(always)]
    pub(super) fn copy_to_space(&mut self, p: *mut u8, size: usize) -> *mut u8 {
        let dst = self.heap.bump_to_space(size);
        unsafe { copy_slots(p, dst, size) };
        dst
    }

    /// The destination word `word` after the collection: its cell forwarded
    /// like any cell, its layout kept. A destination whose field is still
    /// open is written down for the next minor collection.
    ///
    /// Not inlined into the trace loops: a slot of this kind is rare, and the
    /// loops stay as they are for every other kind.
    #[cold]
    #[inline(never)]
    pub(super) fn forward_destination(&mut self, word: u64) -> u64 {
        let dest = FieldDestination::from_word(word);
        let cell = self.forward(dest.cell_addr() as u64, dest.layout().cell_kind());
        let dest = dest.rebased(cell as *mut u8);
        // The copy is read, never the from-space original, whose first word
        // may already be a forwarding marker.
        self.write_down_if_open(dest);
        dest.word()
    }

    /// Scan the cell region by address until the scan catches up with the
    /// copy. A copied cell's tail was made final as its spine was copied, so
    /// only its head is left to forward; a head that may move ends the run,
    /// since forwarding it can copy more cells.
    #[inline(always)]
    pub(super) fn scan_cells(&mut self) {
        #[cfg(debug_assertions)]
        {
            self.data_scan = true;
        }
        'runs: while let Some((mut scan, limit)) = self.cells.unscanned_run() {
            while scan != limit {
                let cons = unsafe { &mut *(scan as *mut ListCons) };
                scan = unsafe { scan.add(16) };
                let kind = cons.head_kind();
                if kind.may_need_forwarding() {
                    self.cells.set_scan(scan);
                    unsafe { self.forward_slot(&raw mut cons.head, kind) };
                    continue 'runs;
                }
            }
            self.cells.set_scan(scan);
        }
    }

    /// Whether a copied struct or map holds anything a collection may move.
    /// One that holds only immediates is finished at its copy and never listed.
    #[inline(always)]
    pub(super) fn has_movable_edge(&self, obj: *mut u8, kind: ValueKind) -> bool {
        unsafe {
            for_each_edge(obj, kind, self.schemas, |_, kind| {
                if kind.may_need_forwarding() {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            })
        }
        .is_break()
    }
}

impl CellSpace {
    /// Room for one cell.
    #[inline(always)]
    pub(super) fn bump(&mut self) -> *mut u8 {
        let p = self.cursor;
        if p.wrapping_add(16) > self.end {
            return self.bump_new_block();
        }
        self.cursor = unsafe { p.add(16) };
        p
    }

    /// The fill cursor and the end of its block.
    #[inline(always)]
    pub(super) fn window(&self) -> (*mut u8, *mut u8) {
        (self.cursor, self.end)
    }

    #[inline(always)]
    pub(super) fn set_cursor(&mut self, cursor: *mut u8) {
        self.cursor = cursor;
    }

    #[cold]
    #[inline(never)]
    pub(super) fn bump_new_block(&mut self) -> *mut u8 {
        let capacity = if let Some(last) = self.blocks.last_mut() {
            last.top = self.cursor;
            let c = self.next_capacity;
            self.next_capacity = next_block_capacity(c);
            c
        } else {
            self.first_capacity
        };
        let start = pool_alloc(capacity, Age::Old);
        self.blocks.push(Block {
            start,
            top: start,
            capacity,
        });
        if self.scan.is_null() {
            self.scan = start;
        }
        self.cursor = unsafe { start.add(16) };
        self.end = unsafe { start.add(capacity) };
        start
    }

    /// The run of copied cells the scan has not read in its current block,
    /// `[scan, limit)`, moving to the next block when this one is read; none
    /// once the scan has caught up with the copy.
    #[inline(always)]
    pub(super) fn unscanned_run(&mut self) -> Option<(*mut u8, *mut u8)> {
        loop {
            let last = self.blocks.len().checked_sub(1)?;
            let limit = if self.scan_block == last {
                self.cursor
            } else {
                self.blocks[self.scan_block].top
            };
            if self.scan != limit {
                return Some((self.scan, limit));
            }
            if self.scan_block == last {
                return None;
            }
            self.scan_block += 1;
            self.scan = self.blocks[self.scan_block].start;
        }
    }

    /// Record that the scan has read every cell below `scan`.
    #[inline(always)]
    pub(super) fn set_scan(&mut self, scan: *mut u8) {
        self.scan = scan;
    }
}

impl FromSpace {
    /// Whether the collection moves the object at `p`, whose literal bit is
    /// `literal`: untagged and, for a minor collection, young. An edge of a
    /// data object is a literal or a heap pointer, so this asks nothing more;
    /// a word that may name a frame of a region asks [`FromSpace::in_heap`] first.
    #[inline(always)]
    pub(in super::super) fn moves(&self, heap: &Heap, p: *mut u8, literal: bool) -> bool {
        self.assert_classified(heap, p, literal);
        !literal && (!self.minor || Reservation::young_at(self.age_bias, p))
    }

    /// Whether a major collection must leave the untagged pointer `p`, which
    /// lies in the heap range, where it is because it names a frame of a
    /// region. A minor collection never asks: a frame is not young, so `moves`
    /// refuses it.
    #[inline(always)]
    pub(in super::super) fn keeps_frame(&self, p: *mut u8) -> bool {
        !self.minor && Reservation::region_at(self.age_bias, p)
    }

    /// Whether `p` lies in the heap's range, which a literal and a process's
    /// first chunk do not.
    #[inline(always)]
    pub(in super::super) fn in_heap(&self, p: *mut u8) -> bool {
        range().contains(p)
    }
}

impl Reservation {
    /// Whether `p` lies in a young block, given the range's `age_bias`: one
    /// shift, one byte load and one bit test. The one question the collector,
    /// the writers that update an object in place and the debug asserts ask of
    /// age, from the bias their heap holds, so it reaches no global; compiled
    /// code emits the same three steps. `p` must lie in the range: a heap
    /// object, never a literal (whose address word carries the literal bit)
    /// and never the system allocator's, or the load reads past the table.
    /// The caller's literal bit is the bounds check.
    #[inline(always)]
    pub(crate) fn young_at(age_bias: usize, p: *const u8) -> bool {
        let byte = unsafe { &*(age_bias.wrapping_add(p as usize >> GRANULE_SHIFT) as *const AtomicU8) };
        byte.load(Ordering::Relaxed) & YOUNG != 0
    }

    /// Whether `p` lies in a chunk of a continuation region, given the range's
    /// `age_bias`: one shift, one byte load and one bit test, as `young_at`.
    /// `p` must lie in the range, as `young_at` requires.
    #[inline(always)]
    pub(crate) fn region_at(age_bias: usize, p: *const u8) -> bool {
        let byte = unsafe { &*(age_bias.wrapping_add(p as usize >> GRANULE_SHIFT) as *const AtomicU8) };
        byte.load(Ordering::Relaxed) & REGION != 0
    }
}

impl Heap {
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

    /// Place a copy that does not fit the to-space block: the collection's
    /// first, in the block the guess sized; else in an overflow block, or
    /// parked alone above the overflow step.
    #[cold]
    #[inline(never)]
    pub(in super::super) fn overflow_to_space(&mut self, size: usize) -> *mut u8 {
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
}

/// `word` with its address bits replaced by `copy`'s, so a tag above the
/// address is kept.
#[inline(always)]
pub(in crate::heap) fn naming(word: u64, copy: *mut u8) -> u64 {
    (word & !AnyValueRefPacking::current().address_mask()) | copy as u64
}

/// Copy `size` bytes, whole 16-byte slots, from `src` to `dst`. An object of
/// up to four slots, which is nearly every object, is copied as paired words;
/// a larger one by the library copy.
///
/// # Safety
/// `src` and `dst` must each span `size` bytes and must not overlap.
#[inline(always)]
pub(in crate::heap) unsafe fn copy_slots(src: *const u8, dst: *mut u8, size: usize) {
    unsafe {
        match size {
            16 => copy_words::<2>(src, dst),
            32 => copy_words::<4>(src, dst),
            48 => copy_words::<6>(src, dst),
            64 => copy_words::<8>(src, dst),
            _ => copy_nonoverlapping(src, dst, size),
        }
    }
}

/// Copy `N` words from `src` to `dst`.
///
/// # Safety
/// As `copy_slots`, for `N` words.
#[inline(always)]
pub(super) unsafe fn copy_words<const N: usize>(src: *const u8, dst: *mut u8) {
    unsafe { write(dst as *mut [u64; N], read(src as *const [u64; N])) }
}
