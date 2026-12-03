//! Where the continuation region ends in machine code: `push_fits`, the window
//! test of a push, and `Region::release`, the one store of a resume. The
//! layout they work on is described in `region.rs`. What each machine function
//! holds is read from a release build's disassembly.

use crate::region::{REGION_CHUNK_SHIFT, Region};

/// Whether a push of `size` bytes from `top` ends in `top`'s window, as the
/// compiled push tests it.
#[inline(always)]
pub(crate) fn push_fits(top: u64, size: usize) -> bool {
    (top ^ top.wrapping_add(size as u64)) >> REGION_CHUNK_SHIFT == 0
}

impl Region {
    /// Give back `frame` and every frame made after it: the one store of a
    /// resume. A frame that is not one this region holds, or that lies above
    /// `top`, was never pushed and cannot be resumed.
    #[inline(always)]
    pub fn release(&mut self, frame: *mut u8) {
        debug_assert!(
            self.holds_live(frame as u64),
            "{frame:p} is not a live frame of this region"
        );
        self.top = frame as u64;
    }
}
