//! Callback *type* definitions for the scheduler services the per-task FFI fns
//! (`fz_spawn`, `fz_send`, `fz_panic`, after-timers, dbg output) drive.
//!
//! Background: these services semantically belong to the runtime substrate (they
//! manipulate Process state), but the *scheduler* — `Runtime` in src/runtime.rs —
//! depends on `CompiledModule` (codegen-side, JIT-only). So `Runtime` stays in the
//! binary, and the runtime crate can't name it directly; the binary supplies
//! `extern "C"` callbacks that re-narrow a type-erased scheduler handle.
//!
//! Those callbacks no longer live in per-thread hook slots. Each one is a field
//! of the running task's [`crate::exec_ctx::ExecCtx`], installed by whichever
//! scheduler owns the Process and passed its erased scheduler handle explicitly.
//! Per-context, not per-thread, is what lets independent schedulers be live at
//! once. This module now only defines the callback fn-pointer *types* (the shape
//! of those ExecCtx fields) plus the `YIELD_PTR` sentinel.

use crate::any_value::Stored;
use crate::process::Process;

/// Non-pointer trampoline sentinel: fz_receive_attempt returns this when
/// the mailbox is empty so the JIT trampoline parks the task instead of
/// dispatching the returned ptr. 0x1 is never 16-aligned so it cannot
/// collide with a real heap pointer. (Defined here because both the scheduler
/// — in the binary's Runtime — and fz_receive_attempt
/// — in this crate — need it.)
pub const YIELD_PTR: u64 = 0x1;

/// fz_spawn FFI signature on the binary side. Takes the
/// closure_bits (AnyValue ptr) and returns the new pid. The hook handles
/// deep-copy of the closure into the new task's heap, dispatch via the
/// closure's code pointer to materialize the initial frame, and enqueue.
pub type SpawnHook = extern "C" fn(sender: *mut Process, scheduler: *mut (), closure_bits: u64) -> u32;

/// fz_send FFI signature on the binary side: takes receiver pid plus the
/// message as its word and kind (`Stored`), so a number is delivered without a
/// box. The binary's send_via_current_runtime handles the deep-copy into a gift
/// for the receiver and the wake-up.
pub type SendHook =
    extern "C" fn(sender: *mut Process, scheduler: *mut (), receiver_pid: u32, msg_word: u64, msg_kind: u64);

/// The monitor hook: `watcher`, the running process, monitors process `target`
/// under `reference`. The scheduler queues the request on the target, or
/// answers it at once when the target has ended.
pub type MonitorHook = extern "C" fn(watcher: *mut Process, scheduler: *mut (), target: u32, reference: u64);

/// The demonitor hook: `watcher`, the running process, stops monitoring under
/// `reference`.
pub type DemonitorHook = extern "C" fn(watcher: *mut Process, scheduler: *mut (), reference: u64);

/// The link hook: `caller`, the running process, links to process `target`.
/// Answers whether it did: it does not when `target` has ended and `caller`
/// does not trap exits.
pub type LinkHook = extern "C" fn(caller: *mut Process, scheduler: *mut (), target: u32) -> bool;

/// The unlink hook: `caller`, the running process, stops being linked to
/// process `target`.
pub type UnlinkHook = extern "C" fn(caller: *mut Process, scheduler: *mut (), target: u32);

/// The exit hook: `sender`, the running process, signals process `target` to exit
/// with the reason the word and kind give, a value on the sender's heap. Answers
/// whether the signal ended the sender itself.
pub type ExitHook =
    extern "C" fn(sender: *mut Process, scheduler: *mut (), target: u32, reason_word: u64, reason_kind: u64) -> bool;

/// The liveness hook: whether `pid` names a process that has not exited. A pid
/// names one process, so a pid whose slot a later process took is not alive.
pub type AliveHook = extern "C" fn(scheduler: *mut (), pid: u32) -> bool;

/// The fault sink: where a failing process's line goes. `fz_panic` renders
/// the line and passes it here with the context's scheduler handle and its
/// output context; the sink decides only the destination (the run's
/// `OutputSink` for a running program, a compile error for a macro). The bytes
/// are borrowed for the call.
pub type FaultHook = unsafe extern "C" fn(scheduler: *mut (), output: *const (), line_ptr: *const u8, line_len: usize);

/// The halt hook: `System.halt/1` reports the program's end here, with the
/// status it ends with. The scheduler records it and runs nothing after.
pub type HaltHook = extern "C" fn(scheduler: *mut (), status: i32);

pub type OutputHook = unsafe extern "C" fn(context: *const (), line_ptr: *const u8, line_len: usize);

/// The warning sink: receives one `IO.warn` as its message, the file it points
/// at (empty for no location) and the line in that file.
pub type WarnHook = unsafe extern "C" fn(
    context: *const (),
    message_ptr: *const u8,
    message_len: usize,
    file_ptr: *const u8,
    file_len: usize,
    line: u32,
);

/// The expansion hook: a macro body asks the compiler to expand the macro call
/// `ast` one step in the caller's scope, standing in `expansion_context` (0 an
/// expression, 1 a pattern, 2 a guard). The call and the answer are values
/// as a container stores them, a word and its kind. The answer is one of the
/// `ExpansionAnswer` codes; `answered_ast` receives the expanded code when the
/// answer is `EXPANDED`.
pub type ExpandHook =
    unsafe extern "C" fn(context: *const (), ast: Stored, expansion_context: i64, answered_ast: *mut Stored) -> u64;

/// The raise observer: `fz_panic` reports every raise here before deciding
/// where it goes, with the kind atom's text, the exception's name (empty when
/// the value is not an exception), and how many handlers were on the stack.
/// A depth of zero is an uncaught raise. `stack_bytes` is how far below the
/// running quantum's entry the raise happened, 0 when no quantum is running.
/// The bytes are borrowed for the call.
pub type RaiseHook = unsafe extern "C" fn(
    context: *mut (),
    kind_ptr: *const u8,
    kind_len: usize,
    name_ptr: *const u8,
    name_len: usize,
    depth: usize,
    stack_bytes: usize,
);

/// After-timer schedule hook. Called when a receive with a
/// positive timeout parks. Each scheduler owns its `SchedulingCore` (and its
/// `TimerWheel`), so the actual schedule lives there;
/// `sched_core::timer_schedule_hook` is the one implementation, instantiated
/// per scheduler type. Returns the fresh `TimerId` (u64) so the caller can
/// stash it on the park record for later cancellation.
pub type TimerScheduleHook = extern "C" fn(scheduler: *mut (), pid: u32, after_ms: u64) -> u64;

/// Counterpart cancel hook, fired when a sender-probe
/// matcher hit wakes the receiver before the timer expires. No-op when `timer_id` is unknown (already fired).
pub type TimerCancelHook = extern "C" fn(scheduler: *mut (), timer_id: u64);

// There are no per-thread scheduler-hook slots. Each callback
// lives on the running task's `ExecCtx` (see exec_ctx.rs) — per-context,
// not per-thread — so independent schedulers can be live at once. Only the
// callback *type* definitions above remain, as the shape of those ExecCtx fields.
