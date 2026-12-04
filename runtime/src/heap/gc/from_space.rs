//! What a collection takes as from-space, and the one question it asks of it.

use super::super::Heap;
use super::super::arena::{Reservation, range};
use crate::heap::Generation;

/// What a collection knows about from-space.
///
/// A major collection takes every block, so every untagged pointer is in it. A
/// minor collection takes the young blocks, and an untagged pointer to any
/// other block points into an old one, which the collection leaves as it is.
/// The age table says which: a block is young from the moment it is made, and a
/// collection's to-space is made old.
///
/// A pointer is one of three classes. A literal is read-only program data and
/// lies outside the heap range. A heap pointer is untagged and lies in a block.
/// A frame pointer is untagged and lies in a chunk of a process's continuation
/// region, which is in the heap range (the table marks it a region chunk, never
/// young) or, for a process's first chunk, in its shell's allocation outside
/// it: the collection walks the frames themselves as roots and never moves one.
/// A data object never holds a frame pointer, so the trace of data asks only
/// the age table for youth and adds nothing to the instructions it runs; the
/// roots and the slots of a frame, which may hold one, ask the heap range first,
/// and a major collection, which moves everything it reaches, then asks the
/// table for the region mark. A minor collection needs no such question: a
/// chunk reads not young, which is already the answer `moves` gives. A debug
/// build also checks that the literal bit and the address agree: a tagged
/// pointer lies outside every heap block and every region chunk, an untagged
/// one lies in a young or an old block or in a region chunk, and none lies in
/// to-space.
#[derive(Clone, Copy)]
pub(in super::super) struct FromSpace {
    age_bias: usize,
    minor: bool,
}

impl FromSpace {
    /// The from-space of a collection of `generation` about to start.
    pub(in super::super) fn of(generation: Generation) -> Self {
        Self {
            age_bias: range().age_bias(),
            minor: generation == Generation::Minor,
        }
    }

    /// The generation this collection is.
    pub(in super::super) fn generation(&self) -> Generation {
        if self.minor {
            Generation::Minor
        } else {
            Generation::Major
        }
    }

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

    /// Whether `p`, untagged, lies in a block of the heap range.
    #[cfg(debug_assertions)]
    pub(in super::super) fn in_heap_block(&self, p: *const u8) -> bool {
        range().in_block(p)
    }

    #[inline]
    fn assert_classified(&self, heap: &Heap, p: *mut u8, literal: bool) {
        #[cfg(debug_assertions)]
        {
            use super::super::ref_io::ptr_in_ranges;
            let in_block = range().in_block(p);
            let in_region = crate::region::in_some_region(p);
            if literal {
                assert!(
                    !in_block && !in_region,
                    "{p:p} is tagged literal but lies in a {}",
                    if in_block { "heap block" } else { "region chunk" },
                );
            } else {
                assert!(
                    in_block || in_region,
                    "{p:p} is an untagged heap pointer that lies in no heap block and no region chunk",
                );
            }
            assert!(
                !ptr_in_ranges(p, heap.young_ranges()),
                "{p:p} lies in to-space while it is being forwarded"
            );
        }
        #[cfg(not(debug_assertions))]
        let _ = (heap, p, literal);
    }
}

#[cfg(test)]
#[path = "from_space_test.rs"]
mod from_space_test;
