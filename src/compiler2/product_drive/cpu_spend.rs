//! What a drive has spent, counted in the time its own thread ran.
//!
//! The drive's limit is CPU time, not time on the wall clock: a runner that is
//! slow or busy stretches the wall clock without making the compile's work
//! grow, and a limit that reads the wall stops a compile that did nothing
//! wrong. The drive is one thread, so the thread's clock is the drive's.

use std::time::{Duration, Instant};

/// Carried by `[fz, compiler2, drive, cpu]`: the CPU time a drive's thread ran
/// between the drive's start and its end, however the drive ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct DriveCpu(pub(crate) Duration);

pub(super) struct DriveSpend {
    began_wall: Instant,
    began_cpu: Duration,
}

impl DriveSpend {
    pub(super) fn begin() -> Self {
        Self {
            began_wall: Instant::now(),
            began_cpu: thread_cpu_time(),
        }
    }

    pub(super) fn cpu(&self) -> Duration {
        thread_cpu_time() - self.began_cpu
    }

    pub(super) fn reached(&self, limit: Duration) -> bool {
        reached(limit, self.began_wall.elapsed(), || self.cpu())
    }
}

/// A thread cannot run for longer than the wall clock did, so a drive younger
/// than the limit is under it and the thread clock is left unread.
fn reached(limit: Duration, wall: Duration, cpu: impl FnOnce() -> Duration) -> bool {
    wall >= limit && cpu() >= limit
}

fn thread_cpu_time() -> Duration {
    let mut time = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: `time` is a valid `timespec` the call fills in.
    let read = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut time) };
    assert_eq!(read, 0, "the thread's CPU clock is readable");
    Duration::new(time.tv_sec as u64, time.tv_nsec as u32)
}

#[cfg(test)]
#[path = "cpu_spend_test.rs"]
mod cpu_spend_test;
