//! Per-task execution context.
//!
//! `ExecCtx` is hung off every `Process` (via `Process.ctx`) so that the
//! per-task FFI fns (BIFs) reach scheduler services, the output context, and
//! runtime services through an **explicit pointer** rather than thread-local
//! singletons. Whichever scheduler owns the `Process` — the JIT `Runtime`, the
//! interpreter, or the AOT shim — builds one `ExecCtx` and points its
//! processes' `ctx` at it.
//!
//! The runtime crate cannot name the binary's `Runtime`, `Telemetry`, or
//! types (the staticlib does not link against the codegen crate — see
//! `scheduler_hooks`), so the scheduler handle and output context are
//! type-erased here and re-narrowed by the binary-side
//! callbacks, the same bridging the hook fn-pointers already do.
//!
//! This dispatch table replaces the old per-thread scheduler-hook slots with a
//! per-context value. Per-context, not per-thread, is what lets two schedulers
//! be live at once on one worker without clobbering each other.

use crate::process::Process;
use crate::scheduler_hooks::{
    AliveHook, DemonitorHook, ExitHook, ExpandHook, FaultHook, HaltHook, LinkHook, MonitorHook, OutputHook, RaiseHook,
    SendHook, SpawnHook, TimerCancelHook, TimerScheduleHook, UnlinkHook, WarnHook,
};
use std::ptr::{null, null_mut};

/// The program's command line: the tokens after the program's own name or
/// source path, each as the raw bytes the operating system handed over.
/// Owned by the driver that starts the program; `System.argv/0` reads it
/// through `ExecCtx::argv`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Argv(Vec<Vec<u8>>);

impl Argv {
    pub fn new(args: Vec<Vec<u8>>) -> Self {
        Self(args)
    }

    pub fn as_slice(&self) -> &[Vec<u8>] {
        &self.0
    }
}

/// The command line of a program whose driver supplied none.
pub static NO_ARGV: Argv = Argv(Vec::new());

/// The execution-context dispatch table for a running task. See module docs.
///
/// All pointers are type-erased and owned by the scheduler that built the
/// context; the context (and the things it points at) outlive any FFI call
/// made under the owning `Process`.
#[derive(Clone, Copy)]
pub struct ExecCtx {
    /// Type-erased scheduler handle — `*mut Runtime<'_>` on the JIT path, the
    /// AOT scheduler state on the AOT path. The callbacks below re-narrow it.
    pub scheduler: *mut (),
    /// Type-erased scheduler-owned context that receives `dbg`/print bytes.
    pub output_context: *const (),
    pub spawn: Option<SpawnHook>,
    pub send: Option<SendHook>,
    /// Where `Process.monitor/1` asks to hear when a process ends.
    pub monitor: Option<MonitorHook>,
    /// Where `Process.demonitor/1,2` gives a monitor up.
    pub demonitor: Option<DemonitorHook>,
    /// Where `Process.link/1` links to a process.
    pub link: Option<LinkHook>,
    /// Where `Process.unlink/1` gives a link up.
    pub unlink: Option<UnlinkHook>,
    /// Where `Process.exit/2` signals a process to exit.
    pub exit: Option<ExitHook>,
    pub fault: Option<FaultHook>,
    /// Where `Process.alive?/1` asks the scheduler's process table.
    pub alive: Option<AliveHook>,
    /// Where `System.halt/1` ends the program; `None` when the scheduler has
    /// no program to end.
    pub halt: Option<HaltHook>,
    /// Where `fz_panic` reports each raise before delivering it; `None` when
    /// the scheduler does not observe raises.
    pub raise: Option<RaiseHook>,
    pub output: Option<OutputHook>,
    /// Where `IO.warn` goes; reads `output_context` like `output` does.
    pub warn: Option<WarnHook>,
    /// Where a macro body asks the compiler to expand a macro call; reads
    /// `output_context` like `output` does. `None` when no compiler is
    /// running, which is every program that is not a macro.
    pub expand: Option<ExpandHook>,
    pub timer_schedule: Option<TimerScheduleHook>,
    pub timer_cancel: Option<TimerCancelHook>,
    /// The program's command line, owned by the driver. Null reads as `[]`:
    /// macros run at compile time on a context that carries none.
    pub argv: *const Argv,
}

impl ExecCtx {
    /// An empty context: no scheduler, no sink, no callbacks. Used as the
    /// inert default before a scheduler installs a real one.
    pub const fn empty() -> Self {
        Self {
            scheduler: null_mut(),
            output_context: null(),
            spawn: None,
            send: None,
            monitor: None,
            demonitor: None,
            link: None,
            unlink: None,
            exit: None,
            alive: None,
            fault: None,
            halt: None,
            raise: None,
            output: None,
            warn: None,
            expand: None,
            timer_schedule: None,
            timer_cancel: None,
            argv: null(),
        }
    }

    /// The program's arguments; empty when the driver supplied none.
    pub fn argv(&self) -> &[Vec<u8>] {
        if self.argv.is_null() {
            &[]
        } else {
            unsafe { &*self.argv }.as_slice()
        }
    }
}

impl Default for ExecCtx {
    fn default() -> Self {
        Self::empty()
    }
}

/// Schedule an after-timer through a process's execution context. Returns the
/// new `TimerId`, or `None` when the context wires no timer (e.g. a test that
/// doesn't stand up a scheduler) — the caller treats that as an indefinite park.
pub fn timer_schedule(process: &Process, pid: u32, after_ms: u64) -> Option<u64> {
    if process.ctx.is_null() {
        return None;
    }
    let ctx = unsafe { &*process.ctx };
    ctx.timer_schedule.map(|f| f(ctx.scheduler, pid, after_ms))
}

/// Cancel a previously scheduled after-timer through a process's context.
/// No-op when the context wires no timer.
pub fn timer_cancel(process: &Process, timer_id: u64) {
    if process.ctx.is_null() {
        return;
    }
    let ctx = unsafe { &*process.ctx };
    if let Some(f) = ctx.timer_cancel {
        f(ctx.scheduler, timer_id);
    }
}

#[cfg(test)]
#[path = "exec_ctx_test.rs"]
mod exec_ctx_test;
