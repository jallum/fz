//! fz-ul4.19.1 — Runtime + Worker pool + task scheduler.
//!
//! Concurrency model: libdispatch-style. Many fz processes (tasks)
//! serviced by a small native worker pool. Pool size for v1 ships at 1
//! (a single-threaded scheduler loop on the calling thread); the API
//! shape assumes task != thread so going to N>1 is a Scheduler-internals
//! change, not an architectural rewrite.
//!
//! A Process (defined in ir_codegen.rs by fz-ul4.11.32) is the task; the
//! Runtime owns each Process in a `ProcTable`. spawn()
//! creates a fresh Process bound to a CompiledModule and enqueues its
//! pid. `run_until_idle()` drains the ready queue.
//!
//! Yield points in v1:
//!   - HALT (entry fn returns, or the process fails): trampoline returns
//!     null; worker transitions task to Exited.
//!   - (post-.19.3) RECEIVE BLOCK: fz_receive sets state = Blocked and
//!     returns a sentinel that breaks the trampoline. Worker stops; send
//!     (.19.3) transitions Blocked -> Ready and re-enqueues.
//!
//! For v1 we ship pool size 1 (no OS-thread pool yet). The worker loop
//! runs on the calling thread. When pool size > 1 lands:
//!   - the core's run queue becomes contended (currently a plain VecDeque; will
//!     wrap in Mutex when threads matter).
//!   - Process needs Send (currently `Heap` holds Rc — will switch to
//!     Arc when threading lands).

use crate::fz_ir::FnId;
use crate::ir_codegen::{CompiledModule, PidId, Process, ProcessState};
use crate::telemetry::{Telemetry, TelemetryExt as _};
use fz_runtime::any_value::{AnyValueRef, Stored};
use fz_runtime::exec_ctx::{Argv, ExecCtx, NO_ARGV};
use fz_runtime::exit_signal::exit_hook;
use fz_runtime::link::{link_hook, unlink_hook};
use fz_runtime::monitor::{demonitor_hook, monitor_hook};
use fz_runtime::output::{FAULT_HOOK, OUTPUT_HOOK, OutputContext, OutputSink, STDOUT_OUTPUT, WARN_HOOK};
use fz_runtime::proc_table::ProcTable;
use fz_runtime::process::Disposition;
use fz_runtime::sched::{deliver_in_queue, fire_after_timer, mint_entry_thunk, mint_main_inner, spawn_copying_closure};
use fz_runtime::sched_core::{
    Scheduler, SchedulingCore, end_quantum, halt_hook, next_runnable, timer_cancel_hook, timer_schedule_hook,
};
use fz_runtime::target::call3;
use fz_runtime::telemetry::{
    ALLOC_SITE, EXECUTION_READY, GC, PROCESS_EXITED, RAISE, REUSE_SITE, RUN_ENDED, Raise, RaiseRecord, RunEnded,
    RuntimeEvent, SCHEDULER_SLEPT, SEND_PROBE, SIGNAL, TIMER_ARMED, TIMER_CANCELLED, TIMER_FIRED, report_sites,
};
use fz_runtime::timer::TimerId;
#[cfg(test)]
use std::cell::RefCell;
#[cfg(test)]
use std::rc::Rc;

/// Task scheduler bound to a single CompiledModule. v1 is single-worker /
/// single-threaded — `run_until_idle` drives all spawned tasks to
/// completion on the calling thread.
pub struct Runtime<'a, T: Telemetry + ?Sized> {
    compiled: &'a CompiledModule,
    /// Every live process by pid, and the shells of the exited ones.
    tasks: ProcTable,
    /// The run queue and timer wheel. `next_runnable` decides what runs next
    /// and when the runtime is idle.
    core: SchedulingCore,
    pool_outstanding_before_run: usize,

    /// Observability sink. The run loop emits `fz.runtime.process_exited`
    /// at each task exit, which is the seam tests observe
    /// instead of poking task internals.
    tel: &'a T,
    output: &'a dyn OutputSink,
    argv: &'a Argv,
}

#[cfg(test)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExitRecord {
    pub pid: PidId,
    pub halt_value: i64,
    pub bytes_used: usize,
    pub raises_delivered: u64,
    pub reduction_yields: u64,
    pub failed: bool,
    pub dtors_dispatched: u64,
    pub old_targets_copied: u64,
}

/// Raise `event` on the telemetry bus as the typed raw event hosts attach to.
pub fn emit_runtime_event<T: Telemetry + ?Sized>(tel: &T, event: RuntimeEvent<'_>) {
    match event {
        RuntimeEvent::ExecutionReady => tel.raw_event0(&EXECUTION_READY),
        RuntimeEvent::ProcessExited(process) => tel.raw_event2(&PROCESS_EXITED, &process.pid, process),
        RuntimeEvent::SchedulerSlept(wait) => tel.raw_event1(&SCHEDULER_SLEPT, &wait),
        RuntimeEvent::TimerArmed(armed) => tel.raw_event1(&TIMER_ARMED, &armed),
        RuntimeEvent::TimerFired(fired) => tel.raw_event1(&TIMER_FIRED, &fired),
        RuntimeEvent::TimerCancelled(cancelled) => tel.raw_event1(&TIMER_CANCELLED, &cancelled),
        RuntimeEvent::SendProbe(probe) => tel.raw_event1(&SEND_PROBE, probe),
        RuntimeEvent::Signal(signal) => tel.raw_event1(&SIGNAL, &signal),
        RuntimeEvent::Raise(raise) => {
            if tel.is_raw_event_enabled(&RAISE) {
                tel.raw_event1(&RAISE, &RaiseRecord::of(raise));
            }
        }
        RuntimeEvent::Gc(collection, stats, heap) => tel.raw_event3(&GC, &collection, stats, heap),
        RuntimeEvent::AllocSite(site) => tel.raw_event1(&ALLOC_SITE, site),
        RuntimeEvent::ReuseSite(site) => tel.raw_event1(&REUSE_SITE, site),
        RuntimeEvent::RunEnded(ended) => tel.raw_event1(&RUN_ENDED, &ended),
    }
}

/// The raise hook of a compiled run: every raise becomes a `fz.runtime.raise`
/// event on the runtime's telemetry.
unsafe extern "C" fn raise_hook_thunk<T: Telemetry + ?Sized>(
    scheduler: *mut (),
    kind: *const u8,
    kind_len: usize,
    name: *const u8,
    name_len: usize,
    depth: usize,
    stack_bytes: usize,
) {
    let rt = unsafe { &*(scheduler as *mut Runtime<'_, T>) };
    let record = unsafe { Raise::from_hook_args(kind, kind_len, name, name_len, depth, stack_bytes) };
    emit_runtime_event(rt.tel, RuntimeEvent::Raise(&record));
}

/// fz-ul4.23.10 scheduler-hook thunks. These are the extern "C" fns the
/// runtime crate dispatches through when fz_spawn / fz_send fire from
/// JIT'd code. They translate the raw-u32 hook ABI back into the
/// FnId/PidId newtypes Runtime expects and call the existing impls.
extern "C" fn spawn_hook_thunk<T: Telemetry + ?Sized>(
    sender: *mut Process,
    scheduler: *mut (),
    closure_bits: u64,
) -> u32 {
    spawn_closure_via::<T>(sender, scheduler, closure_bits)
}

extern "C" fn alive_hook_thunk<T: Telemetry + ?Sized>(scheduler: *mut (), pid: u32) -> bool {
    unsafe { &*(scheduler as *mut Runtime<'_, T>) }.tasks.get(pid).is_some()
}

extern "C" fn send_hook_thunk<T: Telemetry + ?Sized>(
    sender: *mut Process,
    scheduler: *mut (),
    receiver_pid: u32,
    msg_word: u64,
    msg_kind: u64,
) {
    assert!(
        !scheduler.is_null(),
        "send() called with no scheduler in the execution context"
    );
    assert!(!sender.is_null(), "send() called with no sender process");
    let rt = unsafe { &mut *(scheduler as *mut Runtime<'_, T>) };
    let msg = Stored {
        word: msg_word,
        kind: msg_kind,
    };
    rt.send(unsafe { &mut *sender }, receiver_pid, msg);
}

/// fz-ul4.29.5: called from fz_spawn (runtime FFI) to enqueue a new task
/// from a closure. Deep-copies the closure into the new task's heap and
/// records it as a pending closure entry for the child task's next quantum.
/// Panics outside a running Runtime.
pub fn spawn_closure_via<T: Telemetry + ?Sized>(sender: *mut Process, scheduler: *mut (), closure_bits: u64) -> PidId {
    assert!(
        !scheduler.is_null(),
        "spawn() called with no scheduler in the execution context"
    );
    let rt = unsafe { &mut *(scheduler as *mut Runtime<'_, T>) };
    rt.spawn_closure(sender, closure_bits)
}

impl<'a, T: Telemetry + ?Sized> Runtime<'a, T> {
    /// Create a Runtime bound to `compiled`. `workers` configures the pool
    /// size; v1 only supports 1 (panics otherwise so the limitation is
    /// loud, not silent).
    pub fn new(compiled: &'a CompiledModule, workers: usize, tel: &'a T) -> Self {
        assert!(
            workers == 1,
            "v1 only supports pool size 1; multi-worker is a follow-up to fz-ul4.19.1"
        );
        Self {
            compiled,
            tasks: ProcTable::new(),
            core: SchedulingCore::new(),
            pool_outstanding_before_run: fz_runtime::heap::pool_outstanding_blocks(),
            tel,
            output: &STDOUT_OUTPUT,
            argv: &NO_ARGV,
        }
    }

    pub fn with_output(mut self, output: &'a dyn OutputSink) -> Self {
        self.output = output;
        self
    }

    /// The command line `System.argv/0` reads for every task this runtime runs.
    pub fn with_argv(mut self, argv: &'a Argv) -> Self {
        self.argv = argv;
        self
    }

    /// The status the program ended with, once it has halted: a process called
    /// `System.halt/1`, or the main process ended. `None` for a run that went
    /// idle without halting.
    pub fn halted(&self) -> Option<i32> {
        self.core.halted()
    }

    /// Spawn a new task that begins execution at `fn_id` (which must take
    /// zero entry params — the typical "main" shape for v1). Returns the
    /// fresh pid. The task is enqueued immediately; `run_until_idle()`
    /// will drive it.
    pub fn spawn(&mut self, fn_id: FnId) -> PidId {
        // Every fn is Tail-CC, including main. Make the entry a closure: mint
        // a synthetic inner closure carrying the raw `(cont)` main fp (via
        // `fz_main_trampoline`), wrap it in an entry thunk, and queue that as
        // `runnable`. The scheduler resumes it through the one `fz_resume`
        // verb — the same path a spawned user closure takes.
        let process = unsafe { &mut *self.start_process() };
        let fp = self
            .compiled
            .fn_ptr(fn_id)
            .unwrap_or_else(|| panic!("no fn ptr for entry {}", fn_id.0));
        let halt_kind = self.compiled.fn_halt_kinds.get(&fn_id.0).copied().unwrap_or(0) as u16;
        let inner = mint_main_inner(&mut process.heap, self.compiled.main_trampoline_addr, fp, halt_kind);
        let thunk = mint_entry_thunk(&mut process.heap, self.compiled.entry_thunk_addr, inner);
        process.set_runnable_closure(thunk);
        self.queue_task(process)
    }

    /// A process in the registry under a fresh pid, not yet queued. It keeps
    /// its address until it exits.
    fn start_process(&mut self) -> *mut Process {
        self.compiled.spawn_process(&mut self.tasks)
    }

    /// Queue `task`, which the registry holds, to run; the scheduling core
    /// performs its transition to Ready. Returns its pid.
    fn queue_task(&mut self, task: &mut Process) -> PidId {
        self.core.make_runnable(task.pid, &mut task.state);
        task.pid
    }

    /// fz-ul4.29.5: spawn a task from a closure value owned by the
    /// currently-running process. Deep-copies the closure into the new
    /// task's heap, then stores it as a pending entry. The scheduler later
    /// dispatches that closure via fz_spawn_entry in the child task's quantum.
    pub fn spawn_closure(&mut self, sender: *mut Process, closure_ref_word: u64) -> PidId {
        assert!(!sender.is_null(), "spawn_closure: no sender process");
        let sender = unsafe { &*sender };
        let closure = AnyValueRef::from_raw_word(closure_ref_word).expect("spawn_closure: closure ref");
        let (process, copied) =
            spawn_copying_closure(&mut self.tasks, sender, closure).unwrap_or_else(|full| panic!("{full}"));
        let process = unsafe { &mut *process };
        copied
            .closure_addr()
            .expect("spawn_closure: copied closure must be a closure");

        // Wrap the copied closure in an entry thunk and queue it as
        // `runnable`; the scheduler resumes it via `fz_resume` on the next
        // quantum. The registry holds the child before it runs so a
        // cross-task send() during its quantum can find this pid.
        let thunk = mint_entry_thunk(&mut process.heap, self.compiled.entry_thunk_addr, copied);
        process.set_runnable_closure(thunk);
        self.queue_task(process)
    }

    /// Drive ready tasks until every task has halted or blocked.
    pub fn run_until_idle(&mut self) {
        // This Runtime is erased into the per-context dispatch table; its
        // callbacks re-narrow the handle to &mut Runtime.
        let self_ptr = self as *mut Runtime<'a, T> as *mut ();
        // Each task points at this stack-scoped dispatch table for the whole
        // quantum; no callback retains it.
        let output = OutputContext::new(self.output);
        let mut exec_ctx = ExecCtx {
            scheduler: self_ptr,
            output_context: output.as_ptr(),
            spawn: Some(spawn_hook_thunk::<T>),
            send: Some(send_hook_thunk::<T>),
            monitor: Some(monitor_hook::<Self>()),
            demonitor: Some(demonitor_hook::<Self>()),
            link: Some(link_hook::<Self>()),
            unlink: Some(unlink_hook::<Self>()),
            exit: Some(exit_hook::<Self>()),
            alive: Some(alive_hook_thunk::<T>),
            fault: Some(FAULT_HOOK),
            halt: Some(halt_hook::<Self>()),
            raise: Some(raise_hook_thunk::<T>),
            output: Some(OUTPUT_HOOK),
            warn: Some(WARN_HOOK),
            expand: None,
            timer_schedule: Some(timer_schedule_hook::<Self>()),
            timer_cancel: Some(timer_cancel_hook::<Self>()),
            argv: self.argv,
        };
        let ctx_ptr: *mut ExecCtx = &mut exec_ctx;
        while let Some(pid) = next_runnable(self) {
            let task = self.tasks.get_ptr(pid).expect("task in run_queue not in registry");
            // SAFETY: the registry keeps the process at its address until `end_quantum` retires it.
            let task = unsafe { &mut *task };
            task.state = ProcessState::Running;
            task.reset_reduction_budget();
            task.ctx = ctx_ptr;
            debug_assert!(!task.ctx.is_null(), "task.ctx installed before dispatch");
            // Gifts queued by senders become this heap's before any code
            // runs; a matched receive becomes the runnable closure here.
            deliver_in_queue(task, |event| self.observe(RuntimeEvent::Signal(event)));
            // A process a signal ended runs no code: the scheduler ends it.
            if !task.has_ended() {
                self.compiled.run_quantum(task);
            }
            match end_quantum(self, task) {
                Disposition::Requeue => {
                    self.queue_task(task);
                }
                // Parked on a receive: stays in the registry, not queued. A
                // send or the after-timer wakes it.
                Disposition::Parked => {}
                // Exited: the registry has already cleaned and freed it.
                Disposition::Exited => {}
            }
        }
    }
}

impl<T: Telemetry + ?Sized> Drop for Runtime<'_, T> {
    /// The registry keeps parked tasks until the runtime goes away; drop
    /// them and the waiting shells, then report what the pool still holds.
    fn drop(&mut self) {
        drop(std::mem::take(&mut self.tasks));
        report_sites(&self.compiled.node, |event| emit_runtime_event(self.tel, event));
        emit_runtime_event(
            self.tel,
            RuntimeEvent::RunEnded(RunEnded::sample(self.pool_outstanding_before_run)),
        );
    }
}

impl<T: Telemetry + ?Sized> Scheduler for Runtime<'_, T> {
    fn core(&mut self) -> &mut SchedulingCore {
        &mut self.core
    }

    fn tasks(&mut self) -> &mut ProcTable {
        &mut self.tasks
    }

    fn wake_expired(&mut self, pid: PidId, timer: TimerId) {
        if let Some(task) = self.tasks.get_mut(pid)
            && fire_after_timer(task, timer)
        {
            self.core.make_runnable(pid, &mut task.state);
        }
    }

    fn observe(&mut self, event: RuntimeEvent<'_>) {
        emit_runtime_event(self.tel, event);
    }

    fn retire(&mut self, process: &mut Process) {
        self.tasks.retire(process.pid);
    }

    /// Enter the destructor through `target::call3` so the pinned register holds
    /// this process: the destructor is real fz code and its closure BIFs
    /// (alloc_closure, ...) read the process from the pinned
    /// register, like every other scheduler-facing entry.
    fn run_destructor(&mut self, process: &mut Process, closure: u64, payload: Stored) {
        let process: *mut Process = process;
        let _ = unsafe {
            call3(
                self.compiled.drain_dtor_entry_addr,
                process,
                closure,
                payload.word,
                payload.kind,
            )
        };
    }
}

#[cfg(test)]
pub struct ProcessExitCapture {
    records: Rc<RefCell<Vec<ExitRecord>>>,
}

#[cfg(test)]
impl ProcessExitCapture {
    pub fn new() -> Self {
        Self {
            records: Rc::new(RefCell::new(Vec::new())),
        }
    }

    pub fn install(&self, telemetry: &crate::telemetry::ConfiguredTelemetry) {
        let records = Rc::clone(&self.records);
        telemetry.attach_raw_event2::<PidId, Process, _>(
            &["fz", "runtime", "process_exited"],
            move |_, _, _, pid, process| {
                records.borrow_mut().push(ExitRecord {
                    pid: *pid,
                    halt_value: process.halt_value,
                    bytes_used: process.heap.bytes_used(),
                    raises_delivered: process.counters.raises_delivered,
                    reduction_yields: process.counters.reduction_yields,
                    failed: process.ended_in_failure(),
                    dtors_dispatched: process.counters.dtors_dispatched,
                    old_targets_copied: process.heap.old_targets_copied(),
                });
            },
        );
    }

    pub fn by_pid(&self, pid: PidId) -> Option<ExitRecord> {
        self.records.borrow().iter().copied().find(|record| record.pid == pid)
    }

    pub fn last(&self) -> Option<ExitRecord> {
        self.records.borrow().last().copied()
    }
}

/// Collects what the program's reuse sites report at the end of its run.
#[cfg(test)]
pub struct ReuseSiteCapture {
    sites: Rc<RefCell<Vec<fz_runtime::reuse_site::ReuseSiteCount>>>,
}

#[cfg(test)]
impl ReuseSiteCapture {
    pub fn new() -> Self {
        Self {
            sites: Rc::new(RefCell::new(Vec::new())),
        }
    }

    pub fn install(&self, telemetry: &crate::telemetry::ConfiguredTelemetry) {
        let sites = Rc::clone(&self.sites);
        telemetry.attach_raw_event1::<fz_runtime::reuse_site::ReuseSiteCount, _>(&REUSE_SITE, move |_, _, _, site| {
            sites.borrow_mut().push(site.clone())
        });
    }

    /// What the program's reuses came to.
    pub fn retention(&self) -> fz_runtime::reuse_site::Retention {
        fz_runtime::reuse_site::Retention::sum(self.sites.borrow().iter())
    }
}

/// Collects what a program prints and the lines its uncaught raises end it
/// with. The output sink is a byte sink, so `lines()` is a view: the received
/// bytes split on `\n`, a trailing partial line being an entry of its own.
#[cfg(test)]
pub struct DbgCapture {
    bytes: Rc<RefCell<Vec<u8>>>,
    faults: Rc<RefCell<Vec<String>>>,
}

#[cfg(test)]
impl DbgCapture {
    pub fn new() -> Self {
        Self {
            bytes: Rc::new(RefCell::new(Vec::new())),
            faults: Rc::new(RefCell::new(Vec::new())),
        }
    }

    pub fn sink(&self) -> Box<dyn OutputSink> {
        Box::new(DbgSink {
            bytes: self.bytes.clone(),
            faults: self.faults.clone(),
        })
    }

    pub fn lines(&self) -> Vec<String> {
        let bytes = self.bytes.borrow();
        String::from_utf8_lossy(&bytes)
            .split_terminator('\n')
            .map(str::to_string)
            .collect()
    }

    /// The failure lines, one per process an uncaught raise ended.
    pub fn faults(&self) -> Vec<String> {
        self.faults.borrow().clone()
    }
}

#[cfg(test)]
impl OutputSink for DbgCapture {
    fn emit(&self, bytes: &[u8]) {
        self.bytes.borrow_mut().extend_from_slice(bytes);
    }

    fn fault(&self, line: &[u8]) {
        self.faults
            .borrow_mut()
            .push(String::from_utf8_lossy(line).into_owned());
    }
}

#[cfg(test)]
struct DbgSink {
    bytes: Rc<RefCell<Vec<u8>>>,
    faults: Rc<RefCell<Vec<String>>>,
}

#[cfg(test)]
impl OutputSink for DbgSink {
    fn emit(&self, bytes: &[u8]) {
        self.bytes.borrow_mut().extend_from_slice(bytes);
    }

    fn fault(&self, line: &[u8]) {
        self.faults
            .borrow_mut()
            .push(String::from_utf8_lossy(line).into_owned());
    }
}

#[cfg(test)]
#[path = "runtime_test.rs"]
mod runtime_test;
