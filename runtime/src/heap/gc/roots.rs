//! The references a collection forwards where they live.

use super::forward::Tracer;
use crate::any_value::{AnyValueRef, ValueKind};
use crate::heap::Generation;
use crate::region::FrameWalk;

/// Moves the references a collection's roots hold: each is forwarded in place,
/// so a root holds its forwarded value as soon as `forward` returns.
pub struct RootForwarder<'t, 'a> {
    tracer: &'t mut Tracer<'a>,
}

impl<'t, 'a> RootForwarder<'t, 'a> {
    pub(in super::super) fn new(tracer: &'t mut Tracer<'a>) -> Self {
        Self { tracer }
    }

    /// The generation of the collection these roots are forwarded for.
    pub fn generation(&self) -> Generation {
        self.tracer.from_space.generation()
    }

    /// Record the walk of a region's frames, whose slots the holder has
    /// forwarded.
    pub fn frames_walked(&mut self, walk: FrameWalk) {
        self.tracer.frames_walked(walk);
    }

    /// Forward `root`. A root that is not a pointer into the from-space (a
    /// scalar immediate, the empty list, a static closure or halt continuation,
    /// a pointer into an old block a minor collection leaves) is left as it
    /// was.
    pub fn forward(&mut self, root: &mut AnyValueRef) {
        self.tracer.forward_root(root);
    }

    /// Forward the ref word in `slot`, as a root.
    ///
    /// # Safety
    /// `slot` is a readable, writable word holding a ref word.
    pub unsafe fn forward_ref_word(&mut self, slot: *mut u64) {
        unsafe { self.tracer.forward_ref_word(slot) };
    }

    /// Forward the value in the kinded slot `slot`, as a collection forwards a
    /// closure's capture: a heap kind moves, a destination moves its cell and
    /// is rebased, and any other kind is left alone.
    ///
    /// # Safety
    /// `slot` is a readable, writable word holding a value of kind `kind`.
    pub unsafe fn forward_slot(&mut self, slot: *mut u64, kind: ValueKind) {
        unsafe { self.tracer.forward_frame_slot(slot, kind) };
    }
}

/// Everything a holder keeps into a heap, which a collection forwards in
/// place: the holder hands each reference it owns to the forwarder, in a fixed
/// order, and no list of them is made.
pub trait Roots {
    fn forward_into(&mut self, forwarder: &mut RootForwarder<'_, '_>);

    /// The bytes of live frames the roots hold outside the heap. A collection
    /// walks them and moves none, and they count with the heap's live bytes
    /// toward the next budget.
    fn live_bytes_outside_heap(&self) -> usize {
        0
    }
}

impl Roots for [AnyValueRef] {
    fn forward_into(&mut self, forwarder: &mut RootForwarder<'_, '_>) {
        for root in self {
            forwarder.forward(root);
        }
    }
}

impl<const N: usize> Roots for [AnyValueRef; N] {
    fn forward_into(&mut self, forwarder: &mut RootForwarder<'_, '_>) {
        self.as_mut_slice().forward_into(forwarder);
    }
}

impl Roots for Vec<AnyValueRef> {
    fn forward_into(&mut self, forwarder: &mut RootForwarder<'_, '_>) {
        self.as_mut_slice().forward_into(forwarder);
    }
}
