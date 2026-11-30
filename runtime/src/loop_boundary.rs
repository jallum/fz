//! Where the scheduler's run-queue loop ends in machine code.
//!
//! The release build inlines freely across the runtime, so a loop and
//! everything it calls can compile into one machine function with one
//! register allocation. A change to any helper inlined there then moves the
//! loop's registers, even when the loop never takes that helper's path, and
//! the loop's cost moves with it.
//!
//! Every phase of the loop that does more than a few instructions is called
//! through this module, and every function here is kept out of line. The
//! loop's machine function holds the loop and nothing else: the
//! process-table lookup, the in-queue check, the resume call and the requeue.
//! Each phase is allocated on its own, so a change to one phase moves only
//! that phase's code.
//!
//! These are all of the scheduler's machine-code boundaries, and nothing
//! outside this module marks one. What each machine function holds is read
//! from the inline remarks of a release build (`-C remark=inline`).

use crate::aot_shim::{AotScheduler, aot_run_queue_loop};
use crate::process::Process;
use crate::sched;
use crate::sched_core::{self, Scheduler};
use crate::telemetry::SignalEvent;

/// The AOT run-queue loop, apart from the setup and teardown of
/// `fz_aot_run_main`.
#[inline(never)]
pub(crate) fn run_queue_loop(scheduler: *mut AotScheduler) {
    aot_run_queue_loop(scheduler);
}

/// Delivery of a non-empty in-queue: messages, a matched receive, signals.
#[inline(never)]
pub(crate) fn deliver_queued(task: &mut Process, handled: impl FnMut(SignalEvent)) {
    sched::deliver_queued(task, handled);
}

/// Waking the processes whose timers have expired.
#[inline(never)]
pub(crate) fn wake_expired_timers<S: Scheduler + ?Sized>(scheduler: &mut S) {
    sched_core::wake_expired_timers(scheduler);
}

/// Sleeping until the next timer, when nothing is runnable.
#[inline(never)]
pub(crate) fn sleep_until_next_deadline<S: Scheduler + ?Sized>(scheduler: &mut S) -> Option<()> {
    sched_core::sleep_until_next_deadline(scheduler)
}
