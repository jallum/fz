//! Cheney forwarding: the collector's context and the one primitive that moves
//! a value's object from from-space into to-space.

use super::super::Heap;
use super::super::block_pool::Block;
use super::super::schema::SchemaRegistry;
use super::cells::CellSpace;
use super::forwarding::{forwarded_target, write_forwarding_marker};
use super::gc_boundary::naming;
use super::{CopiedCounts, CopiedObject, FromSpace};
use crate::any_value::{AnyValueRef, ValueKind};
use crate::bits::BinView;

/// One collection's working state: what moves, where it goes, the queue of
/// copied objects whose own edges are still to be forwarded, and the count of
/// the copies that are finished as they are made.
pub(in super::super) struct Tracer<'a> {
    pub(super) from_space: FromSpace,
    pub(super) heap: &'a mut Heap,
    pub(super) schemas: &'a SchemaRegistry,
    pub(super) worklist: Vec<CopiedObject>,
    pub(super) cells: CellSpace,
    pub(super) leaves: u64,
    /// Whether the edge being forwarded is one of a data object, which never
    /// points at a continuation frame of the region.
    #[cfg(debug_assertions)]
    pub(super) data_scan: bool,
}

impl<'a> Tracer<'a> {
    pub(in super::super) fn new(
        from_space: FromSpace,
        heap: &'a mut Heap,
        schemas: &'a SchemaRegistry,
        cell_guess: usize,
        cell_room: Option<Block>,
    ) -> Self {
        let worklist = std::mem::take(&mut heap.worklist);
        let cells = CellSpace::new(std::mem::take(&mut heap.cell_blocks), cell_guess, cell_room);
        Self {
            from_space,
            heap,
            schemas,
            worklist,
            cells,
            leaves: 0,
            #[cfg(debug_assertions)]
            data_scan: false,
        }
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

    /// Debug: an edge that is outside the moved is a literal, or the first word
    /// of a frame in a region chunk, and never the address one past a frame.
    #[cfg(debug_assertions)]
    pub(super) fn assert_literal_or_frame(addr: *mut u8, literal: bool) {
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

    /// Forward a copied view's BinRef. The first view to reach a BinRef copies
    /// it, and every later view of that buffer in the same heap finds it
    /// already forwarded, so each live BinRef is copied once. A BinRef an
    /// earlier collection kept is not in from-space and stays where it is.
    pub(super) fn finish_view(&mut self, copy: *mut u8) {
        let view = unsafe { BinView::from_raw(copy) };
        let binref = view.binref_word();
        if let Some(addr) = self.moving_object::<false>(binref) {
            view.binref_word_set(naming(binref, self.copy_binref(addr)));
        }
        self.leaves += 1;
    }

    /// Copy the BinRef at `p` unless a view already did.
    pub(super) fn copy_binref(&mut self, p: *mut u8) -> *mut u8 {
        if let Some(forwarded) = forwarded_target(p, ValueKind::BINREF) {
            return forwarded;
        }
        let copy = self.copy_to_space(p, crate::bits::BINREF_BYTES);
        write_forwarding_marker(p, ValueKind::BINREF, copy);
        self.leaves += 1;
        copy
    }
}

#[cfg(test)]
#[path = "forward_test.rs"]
mod forward_test;
