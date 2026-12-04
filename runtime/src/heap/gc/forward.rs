//! Cheney forwarding: the collector's context and the one primitive that moves
//! a value's object from from-space into to-space.

use super::super::Heap;
use super::super::block_pool::Block;
use super::cells::CellSpace;
use super::forwarding::{forwarded_target, write_forwarding_marker};
use super::{CopiedCounts, CopiedObject, FromSpace};
use crate::any_value::ListCons;
use crate::any_value::{AnyValueRef, ValueKind, heap_word_addr, object_size_of_kind, ref_word};
use crate::bits::BinView;
use crate::region::FrameWalk;
use std::ptr::{copy_nonoverlapping, read, write};

/// One collection's working state: what moves, where it goes, the queue of
/// copied objects whose own edges are still to be forwarded, and the count of
/// the copies that are finished as they are made.
pub(in super::super) struct Tracer<'a> {
    pub(super) from_space: FromSpace,
    pub(super) heap: &'a mut Heap,
    pub(super) worklist: Vec<CopiedObject>,
    pub(super) cells: CellSpace,
    leaves: u64,
    /// The frames of continuation regions the roots walked.
    root_frames: FrameWalk,
    /// Whether the edge being forwarded is one of a data object, which never
    /// points at a continuation frame of the region.
    #[cfg(debug_assertions)]
    pub(super) data_scan: bool,
}

impl<'a> Tracer<'a> {
    pub(in super::super) fn new(
        from_space: FromSpace,
        heap: &'a mut Heap,
        cell_guess: usize,
        cell_room: Option<Block>,
    ) -> Self {
        let worklist = std::mem::take(&mut heap.worklist);
        let cells = CellSpace::new(std::mem::take(&mut heap.cell_blocks), cell_guess, cell_room);
        Self {
            from_space,
            heap,
            worklist,
            cells,
            leaves: 0,
            root_frames: FrameWalk::default(),
            #[cfg(debug_assertions)]
            data_scan: false,
        }
    }

    /// Add `walk`, a walk of a region's frames, to what the collection counts.
    pub(super) fn frames_walked(&mut self, walk: FrameWalk) {
        self.root_frames = self.root_frames.plus(walk);
    }

    /// What the collection copied. The scan visited the cell region's cells
    /// and every object the worklist held; a leaf, a view, and a struct or map
    /// node holding only immediates were counted as they were copied. The worklist
    /// goes back to the heap emptied, with the capacity it grew to.
    pub(in super::super) fn finish(self) -> CopiedCounts {
        let Self {
            heap,
            mut worklist,
            cells,
            leaves,
            root_frames,
            ..
        } = self;
        let objects = worklist.len() as u64;
        worklist.clear();
        heap.worklist = worklist;
        let (mut blocks, cells) = cells.finish();
        heap.park_cell_blocks(&mut blocks);
        heap.cell_blocks = blocks;
        CopiedCounts {
            scanned: objects + cells,
            cells,
            leaves,
            frames: root_frames,
        }
    }

    /// Forward a root: the word it is.
    pub(in super::super) fn forward_root(&mut self, root: &mut AnyValueRef) {
        let kind = root.tag();
        debug_assert!(
            !kind.is_destination(),
            "a root is a value; a destination names only a slot"
        );
        let word = self.forward_class::<true>(root.raw_word(), kind);
        *root = AnyValueRef::from_raw_word(word).expect("forwarded root ref");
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
    unsafe fn forward_slot_class<const MAY_BE_FRAME: bool>(&mut self, slot: *mut u64, kind: ValueKind) {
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
    fn forward_class<const MAY_BE_FRAME: bool>(&mut self, word: u64, kind: ValueKind) -> u64 {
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
    fn moving_object<const MAY_BE_FRAME: bool>(&self, word: u64) -> Option<*mut u8> {
        let addr = heap_word_addr(word);
        debug_assert!(
            !self.cells.holds(addr),
            "{addr:p} lies in the cell region while it is being forwarded"
        );
        #[cfg(debug_assertions)]
        debug_assert!(
            !self.data_scan || addr.is_null() || ref_word::is_literal(word) || self.from_space.in_heap_block(addr),
            "a data object's edge points at {addr:p}, which is in no heap block: no frame is held by data"
        );
        if addr.is_null() {
            return None;
        }
        if MAY_BE_FRAME && self.is_outside_the_moved(addr) {
            #[cfg(debug_assertions)]
            Self::assert_literal_or_frame(addr, ref_word::is_literal(word));
            return None;
        }
        self.from_space
            .moves(self.heap, addr, ref_word::is_literal(word))
            .then_some(addr)
    }

    /// Whether the non-null `addr`, an edge that `MAY_BE_FRAME`, is what no
    /// collection moves: a literal or a frame of a region outside the heap
    /// range, or, for a major collection, a frame of a region chunk in it.
    #[inline(always)]
    fn is_outside_the_moved(&self, addr: *mut u8) -> bool {
        !self.from_space.in_heap(addr) || self.from_space.keeps_frame(addr)
    }

    /// Debug: an edge that is outside the moved is a literal, or the first word
    /// of a frame in a region chunk, and never the address one past a frame.
    #[cfg(debug_assertions)]
    fn assert_literal_or_frame(addr: *mut u8, literal: bool) {
        if literal {
            return;
        }
        assert!(
            crate::region::in_some_region(addr),
            "{addr:p} is an untagged heap pointer that lies in no heap block and no region chunk",
        );
        assert!(
            crate::region::is_frame_start(addr),
            "{addr:p} is in a region chunk but is not the first word of a frame"
        );
    }

    /// Move the object of `kind` at `p` into to-space unless an earlier visit
    /// already did, and return its to-space address. The size comes from the
    /// kind: a constant for a cell, a view, a BinRef or a resource, the schema
    /// for a struct, and the header for the rest.
    ///
    /// Inlined with `forward`, so a trace that names the kind (a list's tail)
    /// copies a constant size.
    #[inline(always)]
    fn copy_object(&mut self, kind: ValueKind, p: *mut u8) -> *mut u8 {
        if let Some(forwarded) = forwarded_target(p, kind) {
            return forwarded;
        }
        if kind == ValueKind::LIST {
            return self.copy_spine(p);
        }
        let size = unsafe { object_size_of_kind(kind, p) };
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
    fn finish_copy(&mut self, copy: *mut u8, kind: ValueKind) {
        match kind {
            ValueKind::BITSTRING | ValueKind::BINREF | ValueKind::RESOURCE => self.leaves += 1,
            ValueKind::BINVIEW => self.finish_view(copy),
            ValueKind::STRUCT | ValueKind::MAP if !self.has_movable_edge(copy, kind) => self.leaves += 1,
            _ => self.worklist.push(CopiedObject { ptr: copy, kind }),
        }
    }

    /// Forward a copied view's BinRef. The first view to reach a BinRef copies
    /// it, and every later view of that buffer in the same heap finds it
    /// already forwarded, so each live BinRef is copied once. A BinRef an
    /// earlier collection kept is not in from-space and stays where it is.
    fn finish_view(&mut self, copy: *mut u8) {
        let view = unsafe { BinView::from_raw(copy) };
        let binref = view.binref_word();
        if let Some(addr) = self.moving_object::<false>(binref) {
            view.binref_word_set(naming(binref, self.copy_binref(addr)));
        }
        self.leaves += 1;
    }

    /// Copy the BinRef at `p` unless a view already did.
    fn copy_binref(&mut self, p: *mut u8) -> *mut u8 {
        if let Some(forwarded) = forwarded_target(p, ValueKind::BINREF) {
            return forwarded;
        }
        let copy = self.copy_to_space(p, crate::bits::BINREF_BYTES);
        write_forwarding_marker(p, ValueKind::BINREF, copy);
        self.leaves += 1;
        copy
    }

    /// Copy the cell at `p` into the cell region, then each cell its tail
    /// leads to that this collection moves and has not copied yet, each into
    /// the next slot. Every copy's tail is final when this returns, so the scan
    /// of a cell reads only its head.
    #[inline(always)]
    fn copy_spine(&mut self, p: *mut u8) -> *mut u8 {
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
    fn copy_cell(&mut self, p: *mut u8) -> *mut u8 {
        let dst = self.cells.bump();
        unsafe { copy_words::<2>(p, dst) };
        write_forwarding_marker(p, ValueKind::LIST, dst);
        dst
    }

    /// Copy `size` bytes at `p` to where the heap's to-space bump places them,
    /// so to-space is the tip plus the overflow blocks it parks.
    #[inline(always)]
    fn copy_to_space(&mut self, p: *mut u8, size: usize) -> *mut u8 {
        let dst = self.heap.bump_to_space(size);
        unsafe { copy_slots(p, dst, size) };
        dst
    }
}

/// `word` with its address bits replaced by `copy`'s, so a tag above the
/// address is kept.
#[inline(always)]
pub(in crate::heap) fn naming(word: u64, copy: *mut u8) -> u64 {
    ref_word::renamed(word, copy as usize)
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
unsafe fn copy_words<const N: usize>(src: *const u8, dst: *mut u8) {
    unsafe { write(dst as *mut [u64; N], read(src as *const [u64; N])) }
}

#[cfg(test)]
#[path = "forward_test.rs"]
mod forward_test;
