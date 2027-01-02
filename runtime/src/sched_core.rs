//! The scheduling core: the run queue, the timer wheel, and the one loop that
//! decides when a program is idle.
//!
//! The JIT `Runtime`, the AOT `AotScheduler`, and the interpreter's scheduler
//! adapter each own a [`SchedulingCore`] and implement [`Scheduler`] to say how
//! an expired timer wakes their process. [`SchedulingCore::make_runnable`] is
//! the one place a process becomes Ready: it writes the state and queues the
//! pid together, so a process is in the run queue exactly when it is Ready.
//! [`next_runnable`] is the single place that answers "what runs next?": it
//! wakes expired timers, hands out the next runnable process, sleeps until the
//! next deadline when only timers remain, and reports idle only when nothing is
//! runnable and no timer is pending. [`end_quantum`] is the single place that
//! answers "what happens to a process after its quantum?": it collects when
//! the heap is due, runs the destructors of the resources that collection or
//! the exit freed, and says whether the process is requeued, parked or gone.
//!
//! The core also owns how a program ends. A program ends when it halts: either
//! a process calls `System.halt/1`, or the main process ends, which
//! [`end_quantum`] records. The first halt is the program's end, with its
//! status, and [`next_runnable`] hands out nothing after it.

use crate::any_value::{Stored, ValueKind};
use crate::clock::Clock;
use crate::heap::Collected;
use crate::loop_boundary;
use crate::monitor::end_signals;
use crate::proc_table::ProcTable;
use crate::process::{Collection, CollectionBoundary, Disposition, PidId, Process, ProcessState};
use crate::sched::{ProbeOutcome, probe_sender, self_send};
use crate::scheduler_hooks::{HaltHook, TimerCancelHook, TimerScheduleHook};
use crate::telemetry::{RuntimeEvent, TimerArmed, TimerCancelled, TimerFired};
use crate::timer::{TimerId, TimerWheel};
use std::collections::VecDeque;
use std::time::{Duration, Instant};

/// The pid of the process a program starts with. Its end is the program's end.
pub const MAIN_PID: PidId = 1;

/// The run queue, the timer wheel, the clock the timers are read against and
/// the recorded end of one scheduler.
#[derive(Default)]
pub struct SchedulingCore {
    run_queue: VecDeque<PidId>,
    timers: TimerWheel,
    clock: Clock,
    halted: Option<i32>,
    main_value: Option<i64>,
}

impl SchedulingCore {
    pub fn new() -> Self {
        Self::default()
    }

    /// A core that reads and waits on `clock` instead of the system clock.
    #[cfg(test)]
    pub fn with_clock(clock: Clock) -> Self {
        Self {
            clock,
            ..Self::default()
        }
    }

    /// Make `pid` runnable and record that in `state`. A process that is New,
    /// Running (it yielded) or Blocked becomes Ready and is queued behind every
    /// process already runnable. A process that is already Ready sits in the
    /// queue and is not queued twice; an Exited process never runs again.
    /// Returns whether this call is the one that made the process runnable.
    pub fn make_runnable(&mut self, pid: PidId, state: &mut ProcessState) -> bool {
        match *state {
            ProcessState::New | ProcessState::Running | ProcessState::Blocked => {
                *state = ProcessState::Ready;
                self.run_queue.push_back(pid);
                true
            }
            ProcessState::Ready | ProcessState::Exited => false,
        }
    }

    /// End the program with `status`. The first halt stands; a later one,
    /// such as the main process ending after a child halted, changes nothing.
    pub fn halt(&mut self, status: i32) {
        self.halted.get_or_insert(status);
    }

    /// Note that process `pid` ended with `status` and left `value`: when it
    /// is the main process, that is the program's end, and its value is kept
    /// here, since the process itself is cleaned away.
    pub fn process_ended(&mut self, pid: PidId, status: i32, value: i64) {
        if pid == MAIN_PID {
            self.halt(status);
            self.main_value = Some(value);
        }
    }

    /// The value the main process ended with, or `None` while it has not
    /// ended.
    pub fn main_value(&self) -> Option<i64> {
        self.main_value
    }

    /// The status the program ended with, or `None` while it has not ended.
    pub fn halted(&self) -> Option<i32> {
        self.halted
    }

    /// The runnable processes in the order they will run.
    pub fn queued(&self) -> &VecDeque<PidId> {
        &self.run_queue
    }

    /// Schedule a wake-up for `pid` after `after`. The returned record's
    /// `timer` cancels it.
    pub fn schedule_timer(&mut self, pid: PidId, after: Duration) -> TimerArmed {
        let now = self.clock.now();
        let entry = self.timers.schedule(pid, now + after);
        TimerArmed {
            timer: entry.id,
            pid,
            armed: self.clock.since_epoch(now),
            deadline: self.clock.since_epoch(entry.deadline),
        }
    }

    /// Cancel a timer, returning what was cancelled. `None` when it already
    /// fired or never existed.
    pub fn cancel_timer(&mut self, id: TimerId) -> Option<TimerCancelled> {
        let entry = self.timers.cancel(id)?;
        Some(TimerCancelled {
            timer: entry.id,
            pid: entry.pid,
        })
    }

    /// The core's clock, for a test that lets time pass without a wait.
    #[cfg(test)]
    pub fn clock_mut_for_test(&mut self) -> &mut Clock {
        &mut self.clock
    }

    /// The earliest pending timer deadline.
    pub fn next_deadline(&self) -> Option<Instant> {
        self.timers.next_deadline()
    }
}

/// What a scheduler contributes to the shared loop.
pub trait Scheduler {
    fn core(&mut self) -> &mut SchedulingCore;

    /// The processes this scheduler runs.
    fn tasks(&mut self) -> &mut ProcTable;

    /// Send `msg` from `sender`, the running process, to `receiver`: a send to
    /// a process that has exited does nothing. The sender matches the message
    /// against the receiver's parked receive and gifts the result, and a hit
    /// makes the receiver runnable. A scheduler that keeps its receivers'
    /// parks elsewhere says how it matches.
    fn send(&mut self, sender: &mut Process, receiver: PidId, msg: Stored) {
        if sender.pid == receiver {
            self_send(sender, msg);
            return;
        }
        let Some(task) = self.tasks().get_ptr(receiver) else {
            return;
        };
        // SAFETY: the table keeps the receiver at its address, and nothing
        // below exits it.
        let task = unsafe { &mut *task };
        let probe = probe_sender(sender, task, msg);
        self.observe(RuntimeEvent::SendProbe(&probe));
        if probe.outcome == ProbeOutcome::Hit {
            self.core().make_runnable(receiver, &mut task.state);
        }
    }

    /// The timer `timer` that `pid` was waiting on has expired. A scheduler
    /// whose process is still waiting on that timer makes it runnable through
    /// its core; a stale timer, whose process a message already woke, is
    /// dropped.
    fn wake_expired(&mut self, pid: PidId, timer: TimerId);

    /// The core reports `event`. Every scheduler says what it does with each
    /// runtime event, even if that is nothing.
    fn observe(&mut self, event: RuntimeEvent<'_>);

    /// The process `process` has exited, its destructors have run and its
    /// exit has been observed: the scheduler frees what it holds for it. The
    /// process is not read after this call.
    fn retire(&mut self, process: &mut Process);

    /// Run the destructor closure `closure` of a freed resource on `process`
    /// with `payload`, the resource's integer as a word and its kind; the
    /// closure is a value-ref word. Only a driver can run
    /// fz code: compiled drivers enter the drain shim through the pinned
    /// register, the interpreter interprets the closure. The call returns when
    /// the destructor has finished.
    fn run_destructor(&mut self, process: &mut Process, closure: u64, payload: Stored);

    /// Collect `process`'s heap. A driver that holds heap values of `process`
    /// outside it, across the boundary, passes them as the `transient` roots
    /// of [`Process::collect`], which forwards them where they are held. The
    /// default holds none.
    fn collect_heap<'p>(&mut self, process: &'p mut Process) -> Collected<'p> {
        process.collect(&mut [])
    }
}

/// The step after every quantum, for every state, and the one place every
/// process's end passes through. How the quantum ended is decided once: a
/// process that runs on goes through `end_live_quantum`, a halted one through
/// `end_exited`.
pub fn end_quantum<S: Scheduler + ?Sized>(scheduler: &mut S, process: &mut Process) -> Disposition {
    match process.quantum_end() {
        Disposition::Requeue => {
            end_live_quantum(scheduler, process, CollectionBoundary::Yield);
            Disposition::Requeue
        }
        Disposition::Parked => {
            process.counters.parks = process.counters.parks.saturating_add(1);
            end_live_quantum(scheduler, process, CollectionBoundary::Park);
            Disposition::Parked
        }
        Disposition::Exited => {
            end_exited(scheduler, process);
            Disposition::Exited
        }
    }
}

/// End a quantum after which `process` runs on: collect at `boundary` when the
/// heap is due and observe the collection, clear the quantum's yield reasons,
/// trim the continuation region when the process parks or was collected, and
/// run every destructor the collection queued.
///
/// A yield that collects nothing leaves the region as it is, so a process that
/// only yields pays nothing for the trim (see `Region::trim` for what it holds
/// until then).
#[inline(always)]
fn end_live_quantum<S: Scheduler + ?Sized>(scheduler: &mut S, process: &mut Process, boundary: CollectionBoundary) {
    let collects = process.needs_boundary_gc();
    if collects {
        let collection = Collection {
            pid: process.pid,
            boundary,
        };
        let collected = scheduler.collect_heap(process);
        scheduler.observe(RuntimeEvent::Gc(collection, collected.stats(), collected.heap()));
    }
    process.clear_yield_reasons();
    if collects || boundary == CollectionBoundary::Park {
        process.region.trim();
    }
    drain_destructors(scheduler, process);
}

/// End `process`, which halted. It is not collected: it is marked Exited, its
/// exit reason is settled and its exit signals are sent (`end_signals`), and
/// then it releases every stub on its off-heap chain, since nothing is live.
/// Every destructor the exit queued then runs through `scheduler`,
/// `process.counters.dtors_dispatched` counts them, the exit is observed, and
/// the scheduler retires the process last.
///
/// A process exits once and ends quanta many times, so this is kept out of
/// `end_quantum`'s code.
#[cold]
#[inline(never)]
fn end_exited<S: Scheduler + ?Sized>(scheduler: &mut S, process: &mut Process) {
    process.clear_yield_reasons();
    process.region.trim();
    process.state = ProcessState::Exited;
    process.settle_exit_reason();
    // What the end does to other processes (monitors) is sent while the
    // reason's storage is whole: releasing the off-heap chain below drops
    // the binaries a reason holds.
    end_signals(scheduler, process);
    process.heap.release_resources_at_exit();
    drain_destructors(scheduler, process);
    let status = process.exit_status();
    scheduler.core().process_ended(process.pid, status, process.halt_value);
    scheduler.observe(RuntimeEvent::ProcessExited(process));
    scheduler.retire(process);
}

/// Run every queued destructor on `process`, oldest first. A destructor runs
/// to completion with a full reduction budget; one that yielded would
/// overwrite the process's own continuation, so that is a fault.
///
/// Inlined into `end_live_quantum`, which runs after nearly every quantum and
/// nearly always finds the queue empty, so that test costs no call.
#[inline(always)]
pub fn drain_destructors<S: Scheduler + ?Sized>(scheduler: &mut S, process: &mut Process) {
    while let Some((closure, payload)) = process.heap.pending_dtors.pop_front() {
        let payload = Stored::of_parts(payload, ValueKind::INT);
        let continuation = process.runnable_closure();
        process.reset_reduction_budget();
        scheduler.run_destructor(process, closure, payload);
        process.counters.dtors_dispatched += 1;
        assert_eq!(
            process.runnable_closure(),
            continuation,
            "a destructor must finish within one quantum; it yielded"
        );
    }
}

/// The next process to run, or `None` when the scheduler is idle (nothing is
/// runnable and no timer is pending) or the program has halted.
pub fn next_runnable<S: Scheduler + ?Sized>(scheduler: &mut S) -> Option<PidId> {
    loop {
        if scheduler.core().halted.is_some() {
            return None;
        }
        if scheduler.core().timers.next_deadline().is_some() {
            loop_boundary::wake_expired_timers(scheduler);
        }
        if let Some(pid) = scheduler.core().run_queue.pop_front() {
            return Some(pid);
        }
        loop_boundary::sleep_until_next_deadline(scheduler)?;
    }
}

/// Wake every process whose timer has expired.
pub(crate) fn wake_expired_timers<S: Scheduler + ?Sized>(scheduler: &mut S) {
    let now = scheduler.core().clock.now();
    let expired = scheduler.core().timers.drain_expired(now);
    for entry in expired {
        scheduler.observe(RuntimeEvent::TimerFired(TimerFired {
            timer: entry.id,
            pid: entry.pid,
        }));
        scheduler.wake_expired(entry.pid, entry.id);
    }
}

/// With nothing runnable, wait until the next timer is due. With no timer
/// pending the scheduler is idle: `None`.
pub(crate) fn sleep_until_next_deadline<S: Scheduler + ?Sized>(scheduler: &mut S) -> Option<()> {
    let deadline = scheduler.core().timers.next_deadline()?;
    let wait = deadline.saturating_duration_since(scheduler.core().clock.now());
    scheduler.observe(RuntimeEvent::SchedulerSlept(wait));
    scheduler.core().clock.wait(wait);
    Some(())
}

/// The `ExecCtx::timer_schedule` hook of scheduler type `S`. The context's
/// erased scheduler handle must point at an `S`.
pub fn timer_schedule_hook<S: Scheduler>() -> TimerScheduleHook {
    schedule_timer_on::<S>
}

/// The `ExecCtx::halt` hook of scheduler type `S`. The context's erased
/// scheduler handle must point at an `S`.
pub fn halt_hook<S: Scheduler>() -> HaltHook {
    halt_on::<S>
}

extern "C" fn halt_on<S: Scheduler>(scheduler: *mut (), status: i32) {
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    scheduler.core().halt(status);
}

/// The `ExecCtx::timer_cancel` hook of scheduler type `S`. The context's
/// erased scheduler handle must point at an `S`, or be null.
pub fn timer_cancel_hook<S: Scheduler>() -> TimerCancelHook {
    cancel_timer_on::<S>
}

extern "C" fn schedule_timer_on<S: Scheduler>(scheduler: *mut (), pid: u32, after_ms: u64) -> u64 {
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    let armed = scheduler.core().schedule_timer(pid, Duration::from_millis(after_ms));
    scheduler.observe(RuntimeEvent::TimerArmed(armed));
    armed.timer
}

extern "C" fn cancel_timer_on<S: Scheduler>(scheduler: *mut (), timer_id: u64) {
    if scheduler.is_null() {
        return;
    }
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    if let Some(cancelled) = scheduler.core().cancel_timer(timer_id) {
        scheduler.observe(RuntimeEvent::TimerCancelled(cancelled));
    }
}

#[cfg(test)]
#[path = "sched_core_test.rs"]
mod sched_core_test;
