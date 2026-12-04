//! Cheney garbage collection: from-space, forwarding, tracing, marker I/O.

use crate::any_value::ValueKind;
use crate::region::FrameWalk;

mod cells;
pub(super) mod forward;
pub(super) mod forwarding;
mod from_space;
mod holes;
pub(super) mod roots;
pub(super) mod trace;

/// A to-space object queued for scanning, with the kind that picks its tracer.
#[derive(Clone, Copy)]
pub(super) struct CopiedObject {
    pub(super) ptr: *mut u8,
    pub(super) kind: ValueKind,
}

/// What a collection copied, counted where each copy was made.
#[derive(Clone, Copy)]
pub(super) struct CopiedCounts {
    /// Objects the scan visited to forward their edges, cells included.
    pub(super) scanned: u64,
    /// The cells the cell region holds.
    pub(super) cells: u64,
    /// Objects finished as they were copied: leaves, views, and structs and
    /// map nodes that hold only immediates.
    pub(super) leaves: u64,
    /// The frames of continuation regions the roots walked.
    pub(super) frames: FrameWalk,
}

impl CopiedCounts {
    /// The heap objects the collection kept.
    pub(super) fn kept(self) -> u64 {
        self.scanned + self.leaves
    }

    /// Everything the collection copied.
    pub(super) fn copied(self) -> u64 {
        self.kept()
    }
}

pub(super) use forward::Tracer;
pub(super) use from_space::FromSpace;
