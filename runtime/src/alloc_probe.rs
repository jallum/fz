//! The runtime test binary's global allocator: it counts the allocation calls
//! of the calling thread, so a test can say how many a stretch of work makes.
//! A binary has one global allocator, so every such test reads its count here.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct CountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static OVER_ALIGNED: Cell<usize> = const { Cell::new(0) };
}

/// The strictest alignment the system allocator gives any allocation without being asked.
const MAX_NATURAL_ALIGN: usize = 16;

fn count(layout: Layout) {
    ALLOCATIONS.with(|n| n.set(n.get() + 1));
    if layout.align() > MAX_NATURAL_ALIGN {
        OVER_ALIGNED.with(|n| n.set(n.get() + 1));
    }
}

// SAFETY: every call forwards to `System` unchanged; the counter is a
// const-initialised thread-local `Cell` and never allocates.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout);
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count(layout);
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count(layout);
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

/// The result of `work` and the number of allocation calls it made.
pub(crate) fn allocations_during<R>(work: impl FnOnce() -> R) -> (R, usize) {
    let before = ALLOCATIONS.with(Cell::get);
    let result = work();
    (result, ALLOCATIONS.with(Cell::get) - before)
}

/// The result of `work` and the number of allocation calls it made that asked
/// for more than the natural alignment: a continuation region's chunks and a
/// process table's slabs, and nothing a map or a vector allocates.
pub(crate) fn over_aligned_allocations_during<R>(work: impl FnOnce() -> R) -> (R, usize) {
    let before = OVER_ALIGNED.with(Cell::get);
    let result = work();
    (result, OVER_ALIGNED.with(Cell::get) - before)
}
