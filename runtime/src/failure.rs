//! A process raising: the one route every failure takes.
//!
//! `fz_panic`, `fz_throw` and `fz_exit` are the one route with a fixed kind,
//! behind `Kernel.panic/1`, `throw/1` and `exit/1`; `fz_panic_reason` is
//! `fz_panic` for a failure that has an Erlang reason beside its exception, the
//! one a `Term::Raise` with a reason compiles to, and
//! `fz_reraise` continues a raise a handler was delivered, with the kind and
//! reason it arrived with. A raise reports itself, then goes to
//! the innermost handler on the process's handler stack: a compiled handler is
//! a continuation template that becomes the process's delivered handler closure
//! applied to the raise, the way a receive outcome is materialized; an
//! interpreter handler reads the raise back from `Process::raised`. The physical
//! export returns either way; the caller unwinds to its quantum entry, which
//! resumes the delivered handler in the same quantum or hands the ended process
//! back to the scheduler.
//!
//! A raise no handler took ends the process, through `end_uncaught`. An
//! exception is a struct whose `__exception__` field is `true`, and its words
//! belong to its module, so an error that raises one is first handed to the
//! fallback handler the program registered (`fz_on_uncaught`): ordinary fz code,
//! which words the line from the exception's module and ends the process with
//! it (`fz_end_uncaught`). Every other uncaught raise, and one raised while
//! the fallback is running or in a process whose program registered none, such
//! as a macro the compiler is expanding, ends at once with the line the runtime
//! words itself: an exception that carries its words in a binary `message`
//! field prints as `** (Name) message`, and any other value the way Elixir
//! prints a raw Erlang error: `** (ErlangError) Erlang error: <value>`. In the
//! main process a throw prints `** (throw) <value>` and an exit `** (exit)
//! <reason>`, except an exit whose reason is a shutdown, which prints nothing.
//! Any other process reports as Elixir's logger does, and only for an error or
//! a throw (which Erlang words as the error `{:nocatch, value}`).
//!
//! The reason a process ends with is Elixir's: `{reason, stacktrace}` for an
//! error, `{{:nocatch, value}, stacktrace}` for a throw, the reason itself for
//! an exit. fz carries no stacktrace, so it is `[]`.
//!
//! `raise_exception` builds a struct of an exception's module from its fields
//! and raises it as an error, for a failure whose exception is chosen as the
//! process runs. Compiled code builds the struct itself when a decision raises
//! the exception Elixir raises for it, and raises it through `fz_panic`.

use crate::any_value::debug::render_value;
use crate::any_value::{AnyValue, AnyValueRef, Stored, ValueKind, closure_size, continuation_word_slot};
use crate::bits::{Bin, is_bitstring_like};
use crate::exec_ctx::ExecCtx;
use crate::handler_stack::Innermost;
use crate::heap::{list_head_stored, list_tail_stored};
use crate::ir_runtime::{fz_tuple_elem, fz_tuple_size};
use crate::module_name::ModuleName;
use crate::park::materialize_outcome_frame;
use crate::process::{ExitClass, Fallback, Process, Raised};
use crate::region::Region;
use crate::sched_core::MAIN_PID;
use crate::scheduler_hooks::FaultHook;
use std::io::Write as _;
use std::slice;

/// The field whose `true` marks a struct as an exception.
pub const EXCEPTION_FIELD: &str = "__exception__";

/// The three kinds of raise. They share one route: a handler receives the kind
/// as the atom named by `name`, beside the raised value and its reason.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RaiseKind {
    /// `raise`, `panic` and the runtime's own traps.
    Error,
    /// `throw`.
    Throw,
    /// `exit`.
    Exit,
}

impl RaiseKind {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Throw => "throw",
            Self::Exit => "exit",
        }
    }

    pub const ALL: [Self; 3] = [Self::Error, Self::Throw, Self::Exit];

    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.name() == name)
    }
}

/// The status an exit leaves its process with when the reason is a
/// shutdown, as Elixir's CLI reads it: `:normal` and `:shutdown` are 0,
/// `{:shutdown, status}` is `status` and any other `{:shutdown, _}` is 0.
/// Every other reason is not a shutdown.
fn shutdown_status(process: *mut Process, reason: AnyValue) -> Option<i32> {
    if atom_named(process, reason, "normal") || atom_named(process, reason, "shutdown") {
        return Some(0);
    }
    let AnyValue::HeapRef(tuple) = reason else {
        return None;
    };
    let word = tuple.raw_word();
    if fz_tuple_size(process, word) != 2 {
        return None;
    }
    let field = |index| fz_tuple_elem(process, word, index).value("a tuple field");
    if !atom_named(process, field(0), "shutdown") {
        return None;
    }
    Some(match field(1) {
        AnyValue::Int(status) => status as i32,
        _ => 0,
    })
}

/// The class of an exit with `reason`: `:normal` is normal, a shutdown reason
/// is a shutdown, and any other reason is an exit.
pub(crate) fn exit_class(process: *mut Process, reason: AnyValue) -> ExitClass {
    if atom_named(process, reason, "normal") {
        ExitClass::Normal
    } else if shutdown_status(process, reason).is_some() {
        ExitClass::Shutdown
    } else {
        ExitClass::Exit
    }
}

/// The status a process that ended with `reason` leaves the program when it is
/// the main process: what Elixir's command line makes of a normal or shutdown
/// ending, and 1 for any other. The process's class says which it was, because
/// an error's reason is a pair, `{:shutdown, stacktrace}` among them.
pub fn exit_status(process: &Process, reason: Stored) -> i32 {
    let class = process.exit_class;
    // The helpers only read the process: its atom table and the reason's tuple.
    let process = process as *const Process as *mut Process;
    match class {
        ExitClass::Normal => 0,
        ExitClass::Shutdown => shutdown_status(process, reason.value("exit_status")).unwrap_or(0),
        ExitClass::Error | ExitClass::Throw | ExitClass::Exit | ExitClass::Killed => 1,
    }
}

/// What Elixir's command line prints when the main process is ended by an exit
/// signal rather than by its own failure: `** (EXIT from #PID<0.N.G>) ` and
/// the reason as `Exception.format_exit/1` words it, where `#PID<0.N.G>` is the
/// main process itself. The command line then exits with status 1 whatever
/// the reason, `:normal` and a shutdown included.
pub(crate) fn signalled_main_line(process: *mut Process, reason: AnyValue) -> String {
    let main = unsafe { &*process };
    format!(
        "** (EXIT from #PID<0.{}.{}>) {}",
        crate::proc_table::pid_slot(main.pid),
        crate::proc_table::pid_generation(main.pid),
        format_exit(process, reason)
    )
}

/// The words for an exit reason: the atoms Elixir words by name, `shutdown: `
/// and its detail, an error or a throw that ended a process as the exception
/// it raised, and any other reason as the value it is.
fn format_exit(process: *mut Process, reason: AnyValue) -> String {
    if atom_named(process, reason, "normal") {
        return "normal".to_string();
    }
    if atom_named(process, reason, "shutdown") {
        return "shutdown".to_string();
    }
    if atom_named(process, reason, "killed") {
        return "killed".to_string();
    }
    if atom_named(process, reason, "noproc") {
        return NOPROC_WORDS.to_string();
    }
    let Some((first, second)) = pair(process, reason) else {
        return render_value(process, reason);
    };
    if atom_named(process, first, "shutdown") {
        return format!("shutdown: {}", render_value(process, second));
    }
    if second == AnyValue::EmptyList {
        if exception_name(process, first).is_some() {
            return format!(
                "an exception was raised:\n    {}",
                raise_line(process, RaiseKind::Error, first)
            );
        }
        if let Some((_, thrown)) = pair(process, first).filter(|(tag, _)| atom_named(process, *tag, "nocatch")) {
            return format!(
                "an exception was raised:\n    {}",
                raise_line(process, RaiseKind::Throw, thrown)
            );
        }
    }
    render_value(process, reason)
}

/// What Elixir says of `:noproc`.
const NOPROC_WORDS: &str = "no process: the process is not alive or there's no process currently associated with the given name, possibly because its application isn't started";

/// The line of a process that is not main when `kind` of `value` ended it.
fn raise_line(process: *mut Process, kind: RaiseKind, value: AnyValue) -> String {
    failure_line(process, kind, value, false).expect("an error and a throw have a line")
}

/// The two elements of a pair, `None` for any other value.
fn pair(process: *mut Process, value: AnyValue) -> Option<(AnyValue, AnyValue)> {
    let AnyValue::HeapRef(tuple) = value else {
        return None;
    };
    let word = tuple.raw_word();
    if fz_tuple_size(process, word) != 2 {
        return None;
    }
    let field = |index| fz_tuple_elem(process, word, index).value("a tuple field");
    Some((field(0), field(1)))
}

/// What a process prints when it ends by an uncaught raise of `kind` and
/// `value`, `None` when it ends silently.
///
/// The main process prints the line Elixir's command line prints: `** (Name)
/// message` for an error, `** (throw) value`, `** (exit) reason` unless the
/// reason is a shutdown. Any other process prints what Elixir's logger does
/// for an error, and a throw is the error `{:nocatch, value}`; an exit prints
/// nothing.
pub fn failure_line(process: *mut Process, kind: RaiseKind, value: AnyValue, main: bool) -> Option<String> {
    let rendered = value;
    match kind {
        RaiseKind::Error => Some(
            match exception_name(process, rendered).zip(exception_message(process, rendered)) {
                Some((name, message)) => format!("** ({}) {}", render_value(process, name), message),
                None => format!("** (ErlangError) Erlang error: {}", render_value(process, rendered)),
            },
        ),
        RaiseKind::Throw if main => Some(format!("** (throw) {}", render_value(process, rendered))),
        RaiseKind::Throw => Some(format!(
            "** (ErlangError) Erlang error: {{:nocatch, {}}}",
            render_value(process, rendered)
        )),
        RaiseKind::Exit if main => shutdown_status(process, value)
            .is_none()
            .then(|| format!("** (exit) {}", render_value(process, rendered))),
        RaiseKind::Exit => None,
    }
}

/// The exception's name atom, when `value` is an exception: a map, in either
/// layout, flagged `__exception__: true` whose `__struct__` is an atom. This is the one
/// judgement of what counts as an exception; `rescue` dispatches on its answer.
pub fn exception_name(process: *mut Process, value: AnyValue) -> Option<AnyValue> {
    let is_exception =
        exception_field(process, value, EXCEPTION_FIELD).is_some_and(|flag| atom_named(process, flag, "true"));
    let name = exception_field(process, value, "__struct__").filter(|name| name.kind() == ValueKind::ATOM)?;
    is_exception.then_some(name)
}

/// The text of the exception's `message` field, when it is a binary.
fn exception_message(process: *mut Process, value: AnyValue) -> Option<String> {
    binary_text(exception_field(process, value, "message")?)
}

/// One field of a map, in either layout, by atom key; `None` when `value` is
/// not a map or lacks it.
fn exception_field(process: *mut Process, value: AnyValue, name: &str) -> Option<AnyValue> {
    let AnyValue::HeapRef(value) = value else {
        return None;
    };
    let process = unsafe { process.as_mut()? };
    let key = AnyValue::atom(process.node.intern_atom(name));
    let layout = process.heap.map_layout(value)?;
    let field = process.heap.map_view_read(layout, Stored::of(key))?;
    Some(field.value("exception_field"))
}

fn atom_named(process: *mut Process, value: AnyValue, name: &str) -> bool {
    let AnyValue::Atom(id) = value else {
        return false;
    };
    !process.is_null() && unsafe { &*process }.node.atom_name(id).as_deref() == Some(name)
}

/// The text of a byte-aligned binary.
fn binary_text(value: AnyValue) -> Option<String> {
    let AnyValue::HeapRef(value) = value else {
        return None;
    };
    if !is_bitstring_like(value.raw_word()) {
        return None;
    }
    let binary = unsafe { Bin::of_binary(value.raw_word()) };
    if !binary.bit_len().is_multiple_of(8) {
        return None;
    }
    let bytes = binary.bytes();
    Some(String::from_utf8_lossy(bytes).into_owned())
}

/// The fault sink of a process whose failures are the program's own: its line
/// goes to stderr.
pub const STDERR_FAULT_HOOK: FaultHook = stderr_fault_hook;

unsafe extern "C" fn stderr_fault_hook(_scheduler: *mut (), _output: *const (), line: *const u8, len: usize) {
    let mut stderr = std::io::stderr().lock();
    let _ = stderr.write_all(unsafe { slice::from_raw_parts(line, len) });
    let _ = stderr.write_all(b"\n");
}

/// Raise `value` in the current process as an error: the primitive behind
/// `Kernel.panic/1`, and the one the runtime's own traps use.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_panic(process: *mut Process, value_word: u64, value_kind: u64) {
    raise(
        process,
        RaiseKind::Error,
        Stored {
            word: value_word,
            kind: value_kind,
        },
        None,
    );
}

/// Raise `value` in the current process as an error that has an Erlang
/// reason: the primitive a `Term::Raise` with a reason compiles to, and the one
/// the interpreter raises a `LastResort::Raise` through. A `catch :error, reason`
/// clause binds the reason; a `rescue` binds `value`.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_panic_reason(
    process: *mut Process,
    value_word: u64,
    value_kind: u64,
    reason_word: u64,
    reason_kind: u64,
) {
    raise(
        process,
        RaiseKind::Error,
        Stored {
            word: value_word,
            kind: value_kind,
        },
        Some(Stored {
            word: reason_word,
            kind: reason_kind,
        }),
    );
}

/// Raise the `ArgumentError` `unquote(value)` raises when `value` is not
/// quoted code, worded as Elixir's `elixir_quote:unquote/1` words it.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_unquote_raise(process: *mut Process, value_word: u64, value_kind: u64) {
    let value = Stored {
        word: value_word,
        kind: value_kind,
    }
    .value("fz_unquote_raise value");
    let message = format!(
        "tried to unquote invalid AST: {}\nDid you forget to escape term using Macro.escape/1?",
        render_value(process, value)
    );
    let message = text(process, &message);
    raise_exception(
        process,
        atom(process, "Elixir.ArgumentError"),
        &[("message", message)],
        None,
    );
}

/// Raise `value` in the current process as a throw: the primitive behind
/// `Kernel.throw/1`.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_throw(process: *mut Process, value_word: u64, value_kind: u64) {
    raise(
        process,
        RaiseKind::Throw,
        Stored {
            word: value_word,
            kind: value_kind,
        },
        None,
    );
}

/// Raise `reason` in the current process as an exit: the primitive behind
/// `Kernel.exit/1`.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_exit(process: *mut Process, reason_word: u64, reason_kind: u64) {
    raise(
        process,
        RaiseKind::Exit,
        Stored {
            word: reason_word,
            kind: reason_kind,
        },
        None,
    );
}

/// Keep the handler record just pushed as the program's bottom handler: the
/// handler a process with none of its own is delivered. The program's entry
/// calls this once, in the first process, after pushing the handler that
/// words an error nothing rescued. The copy keeps the record's captures, which
/// for that handler are only the continuation it would return to; the handler
/// never returns, and the copy clears the continuation, which lives on the
/// first process's heap.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_register_fallback_handler(process: *mut Process) {
    assert!(!process.is_null(), "fz_register_fallback_handler: no current process");
    let process = unsafe { &mut *process };
    let Innermost::Compiled(image) = process
        .handlers
        .innermost()
        .expect("fz_register_fallback_handler: the handler was just pushed")
    else {
        panic!("fz_register_fallback_handler: the handler is compiled");
    };
    let bytes = unsafe { closure_size(image) };
    let mut copy = vec![0u128; bytes.div_ceil(size_of::<u128>())].into_boxed_slice();
    // SAFETY: the record's image is `bytes` long, and the copy has room for them.
    unsafe {
        std::ptr::copy_nonoverlapping(image, copy.as_mut_ptr() as *mut u8, bytes);
        std::ptr::write(
            continuation_word_slot(copy.as_mut_ptr() as *const u8, 0),
            AnyValueRef::null().raw_word(),
        );
    }
    process.node.register_fallback(Fallback::Compiled(copy));
}

/// End the current process by the error the bottom handler is running for,
/// with `line` as the line it prints: the primitive behind
/// `Exception.__uncaught__/1`, which words the line from the exception's own
/// module. The process ends with the reason the error left pending.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_end_uncaught(process: *mut Process, line_ref: u64) {
    assert!(!process.is_null(), "fz_end_uncaught: no current process");
    let line = binary_text(value_from_word(line_ref, "fz_end_uncaught line")).expect("fz_end_uncaught: a binary line");
    let pending = unsafe { &*process };
    assert!(
        pending.fallback_running,
        "fz_end_uncaught: the bottom handler runs for an uncaught error"
    );
    let reason = pending
        .exit_reason
        .expect("fz_end_uncaught: the pending error has a reason");
    end_uncaught(process, ExitClass::Error, reason, Some(line));
}

/// End the process with `reason` as a `class` of ending, after `line` is
/// reported when there is one.
fn end_uncaught(process: *mut Process, class: ExitClass, reason: Stored, line: Option<String>) {
    if let Some(line) = line {
        report(process, &line);
    }
    unsafe { &mut *process }.end_with(class, reason);
}

/// The class and the reason a raise of `kind` ends its process with: an error
/// ends it with `{reason, []}`, a throw with `{{:nocatch, value}, []}` and an
/// exit with its reason.
fn ending(process: *mut Process, kind: RaiseKind, raised: Stored, reason: Stored) -> (ExitClass, Stored) {
    match kind {
        RaiseKind::Error => (ExitClass::Error, with_stacktrace(process, reason.value("ending"))),
        RaiseKind::Throw => {
            let nocatch = unsafe { &mut *process }
                .heap
                .alloc_tuple(&[atom(process, "nocatch"), raised.value("ending")]);
            (ExitClass::Throw, with_stacktrace(process, nocatch))
        }
        RaiseKind::Exit => (exit_class(process, raised.value("ending")), raised),
    }
}

/// `{reason, []}`: fz keeps no stacktrace, so the pair's second element is empty.
fn with_stacktrace(process: *mut Process, reason: AnyValue) -> Stored {
    Stored::of(
        unsafe { &mut *process }
            .heap
            .alloc_tuple(&[reason, AnyValue::EmptyList]),
    )
}

/// The local time of day as Elixir's logger writes it, `HH:MM:SS.mmm`.
fn logger_time() -> String {
    let mut now = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: both calls write only the structs they are handed.
    let local = unsafe {
        libc::clock_gettime(libc::CLOCK_REALTIME, &mut now);
        let mut local: libc::tm = std::mem::zeroed();
        libc::localtime_r(&now.tv_sec, &mut local);
        local
    };
    format!(
        "{:02}:{:02}:{:02}.{:03}",
        local.tm_hour,
        local.tm_min,
        local.tm_sec,
        now.tv_nsec / 1_000_000
    )
}

/// Hand `line` to the context's fault sink. A process that is not the main one
/// reports as Elixir's logger does: a blank line, the time and the process,
/// then the line.
pub(crate) fn report(process: *mut Process, line: &str) {
    let process = unsafe { &*process };
    assert!(!process.ctx.is_null(), "report: process has no execution context");
    let ctx = unsafe { &*process.ctx };
    let sink = ctx.fault.expect("report: fault sink installed");
    let line = match process.pid == MAIN_PID {
        true => line.to_string(),
        false => format!(
            "\n{} [error] Process #PID<0.{}.{}> raised an exception\n{line}",
            logger_time(),
            crate::proc_table::pid_slot(process.pid),
            crate::proc_table::pid_generation(process.pid)
        ),
    };
    unsafe { sink(ctx.scheduler, ctx.output_context, line.as_ptr(), line.len()) };
}

/// `System.halt/1`: end the program with `status`. The context's scheduler
/// records the end, and the calling process ends the way an uncaught raise ends
/// it, without the failure line and without a handler search: its `try` bodies,
/// `catch` clauses and `after` blocks never run, and the frames above unwind as
/// they do for a failed process.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_system_halt(process: *mut Process, status: i64) {
    assert!(!process.is_null(), "fz_system_halt: no current process");
    let process = unsafe { &mut *process };
    assert!(
        !process.ctx.is_null(),
        "fz_system_halt: process has no execution context"
    );
    let ctx = unsafe { &*process.ctx };
    let status = status as i32;
    let halt = ctx.halt.expect("fz_system_halt: halt hook installed");
    halt(ctx.scheduler, status);
    let normal = Stored::of(AnyValue::atom(process.node.normal_atom()));
    process.end_with(ExitClass::Normal, normal);
}

/// Continue the raise a handler was delivered: raise `value` with the kind
/// the handler received, as the atom `kind`, and the reason it received. The
/// compiler re-raises only what a handler was delivered, so a kind the runtime
/// never delivers is a fault in the compiler, not a program's error.
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub fn reraise(process: *mut Process, kind: AnyValue, value: Stored, reason: Stored) {
    assert!(!process.is_null(), "reraise: no current process");
    let node = unsafe { &*process }.node.clone();
    let name = match kind {
        AnyValue::Atom(id) => node.atom_name(id),
        _ => None,
    };
    let kind = name
        .as_deref()
        .and_then(RaiseKind::from_name)
        .unwrap_or_else(|| panic!("fz_reraise: the kind {name:?} is not one the runtime delivers"));
    raise(process, kind, value, Some(reason));
}

/// [`reraise`] for compiled code: `kind_ref` is the atom the handler received.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_reraise(
    process: *mut Process,
    kind_ref: u64,
    value_word: u64,
    value_kind: u64,
    reason_word: u64,
    reason_kind: u64,
) {
    reraise(
        process,
        value_from_word(kind_ref, "fz_reraise kind"),
        Stored {
            word: value_word,
            kind: value_kind,
        },
        Stored {
            word: reason_word,
            kind: reason_kind,
        },
    );
}

/// Report the raise to the context's raise observer, then deliver it to the
/// innermost handler: a compiled handler becomes the delivered closure applied
/// to `(kind, value, reason, name)`, an interpreter handler receives the same
/// four values through `Process::raised`. The reason is the one the raise
/// carries, or the raised value when it carries none. With no handler the raise
/// is uncaught ([`uncaught`]). The physical export returns, so each caller
/// unwinds itself: compiled code returns to its quantum entry, the interpreter
/// takes its raised or ended transition.
fn raise(process: *mut Process, kind: RaiseKind, raised: Stored, reason: Option<Stored>) {
    assert!(!process.is_null(), "raise: no current process");
    let process_ptr = process;
    let process = unsafe { &mut *process };
    assert!(!process.ctx.is_null(), "raise: process has no execution context");
    let ctx = unsafe { &*process.ctx };
    let value = raised.value("raise");
    let reason = reason.unwrap_or(raised);
    publish_to_handler(process, [value, reason.value("raise reason")]);
    let name = exception_name(process_ptr, value);
    let stack_marker = 0u8;
    let stack_bytes = match process.stack_base {
        0 => 0,
        base => base.saturating_sub(&stack_marker as *const u8 as usize),
    };
    report_raise(ctx, process, kind, name, process.handlers.depth(), stack_bytes);
    let Some(handler) = process.handlers.innermost() else {
        return uncaught(process_ptr, kind, raised, reason);
    };
    let kind = Stored::of(AnyValue::atom(process.node.intern_atom(kind.name())));
    let name = Stored::of(name.unwrap_or(AnyValue::nil_atom()));
    match handler {
        Innermost::Compiled(image) => {
            // SAFETY: a compiled record is a closure image the collector keeps current.
            let handler = unsafe { handler_frame(&mut process.region, image, &[kind, raised, reason, name]) };
            process.pop_handler();
            process.deliver_handler(
                AnyValueRef::from_heap_object(ValueKind::CLOSURE, handler).expect("handler closure ref"),
            );
            note_bottom_handler(process_ptr, image, reason);
        }
        Innermost::Interpreter => {
            process.pop_handler();
            process.raised = Some(Box::new(Raised {
                kind,
                value: raised,
                name,
                reason,
            }));
        }
    }
    process.counters.raises_delivered += 1;
}

/// The frame a delivered handler runs in, made from the handler's record
/// `image` and the four values a raise hands it.
///
/// When the handler's outer continuation is a frame of the region, the frames
/// made after it were made inside the `try` and are abandoned by the raise:
/// the handler's frame takes their place. When it is not (a body frame on the
/// heap, the program's halt, or the cleared continuation of the fallback
/// handler), nothing says how much of the region the raise abandoned, and the
/// handler's frame goes on top of what is there.
///
/// # Safety
///
/// `image` is a handler record's closure image, or the fallback handler's.
unsafe fn handler_frame(region: &mut Region, image: *mut u8, arguments: &[Stored]) -> *mut u8 {
    let outer = AnyValueRef::from_raw_word(unsafe { std::ptr::read(continuation_word_slot(image, 0)) });
    if let Ok(outer) = outer
        && !outer.is_literal()
        && let Ok(frame) = outer.closure_addr()
        && region.contains(frame as u64)
    {
        unsafe { region.retain_through(frame) };
    }
    unsafe { materialize_outcome_frame(region, image, 0, arguments) }
}

/// Mark what a raise hands its handler shared: the handler becomes a second
/// holder of values the raising code may still name, as a construction that
/// stores a value does, so neither holder updates it in place.
fn publish_to_handler(process: &mut Process, delivered: [AnyValue; 2]) {
    for value in delivered {
        if let AnyValue::HeapRef(heap_value) = value {
            process
                .heap
                .mark_published_ref_aliased(heap_value)
                .expect("a raised value is published");
        }
    }
}

/// What Elixir prints when asking `original`'s module for its message raised
/// `nested`: the original's name, then what was raised. The process still ends
/// with the original's reason.
fn unwordable_line(process: *mut Process, original: AnyValue, nested: AnyValue) -> String {
    let named = |value| exception_name(process, value).map(|name| render_value(process, name));
    let (nested_name, nested_message) = match (named(nested), exception_field(process, nested, "message")) {
        (Some(name), Some(message)) if binary_text(message).is_some() => (name, render_value(process, message)),
        _ => (
            "ErlangError".to_string(),
            format!("\"Erlang error: {}\"", render_value(process, nested)),
        ),
    };
    format!(
        "** ({}) got {nested_name} with message {nested_message} while retrieving Exception.message/1 for {}. Stacktrace:",
        named(original).unwrap_or_else(|| "ErlangError".to_string()),
        render_value(process, original),
    )
}

/// A raise delivered to the program's bottom handler, whether by the handler
/// stack or by [`uncaught`], leaves the process running it, with the error's
/// reason pending: a raise in it ends the process instead of coming back to it.
fn note_bottom_handler(process: *mut Process, image: *mut u8, reason: Stored) {
    let code = |image: *const u8| unsafe { *(image.add(8) as *const u64) };
    let bottom = unsafe { &*process }
        .node
        .fallback_image()
        .is_some_and(|fallback| code(fallback) == code(image));
    if bottom {
        pend_error(unsafe { &mut *process }, reason);
    }
}

/// Leave an error nothing took pending on `process`, as `{reason, []}`, the
/// reason it ends with once the fallback handler has worded it.
pub fn pend_error(process: &mut Process, reason: Stored) {
    let pending = with_stacktrace(process, reason.value("pend_error"));
    process.pend_error(pending);
}

/// A raise no handler took. An error goes to the program's bottom handler
/// when it has registered one and this process is not already running it: the
/// handler that words the error and ends the process, delivered as it is to
/// the first process. A raise while the bottom handler runs ends the process
/// with the reason already pending, and every other raise ends it here, with
/// the line the runtime words itself.
fn uncaught(process_ptr: *mut Process, kind: RaiseKind, raised: Stored, reason: Stored) {
    let process = unsafe { &mut *process_ptr };
    if kind == RaiseKind::Error && process.fallback_running {
        let pending = process.exit_reason.expect("a pending error has its reason");
        let line = unwordable_line(
            process_ptr,
            pending_exception(process_ptr, pending),
            raised.value("raise"),
        );
        end_uncaught(process_ptr, ExitClass::Error, pending, Some(line));
        return;
    }
    if kind == RaiseKind::Error && process.node.has_fallback() {
        pend_error(unsafe { &mut *process_ptr }, reason);
        let process = unsafe { &mut *process_ptr };
        let name = exception_name(process_ptr, raised.value("raise"));
        let kind = Stored::of(AnyValue::atom(process.node.intern_atom(kind.name())));
        let name = Stored::of(name.unwrap_or(AnyValue::nil_atom()));
        match process.node.fallback_image() {
            Some(image) => {
                // SAFETY: the node keeps the image whole for the program's life.
                let handler = unsafe { handler_frame(&mut process.region, image, &[kind, raised, reason, name]) };
                process.deliver_handler(
                    AnyValueRef::from_heap_object(ValueKind::CLOSURE, handler).expect("handler closure ref"),
                );
            }
            None => {
                process.raised = Some(Box::new(Raised {
                    kind,
                    value: raised,
                    name,
                    reason,
                }))
            }
        }
        process.counters.raises_delivered += 1;
        return;
    }
    let line = failure_line(process_ptr, kind, raised.value("raise"), process.pid == MAIN_PID);
    let (class, exit_reason) = ending(process_ptr, kind, raised, reason);
    end_uncaught(process_ptr, class, exit_reason, line);
}

/// The first element of a pending error's `{reason, []}`: what the error
/// raised, which is the exception itself when the raise carried no other reason.
fn pending_exception(process: *mut Process, pending: Stored) -> AnyValue {
    let AnyValue::HeapRef(pair) = pending.value("pending_exception") else {
        panic!("a pending error is a pair");
    };
    fz_tuple_elem(process, pair.raw_word(), 0).value("a pending error's reason")
}

/// Tell the context's raise observer about a raise: its kind, the exception's
/// name (empty for a value that is not an exception), and how many handlers
/// could receive it, and how many bytes of machine stack lie between the
/// quantum's entry and the raise.
fn report_raise(
    ctx: &ExecCtx,
    process: &Process,
    kind: RaiseKind,
    name: Option<AnyValue>,
    depth: usize,
    stack_bytes: usize,
) {
    let Some(observe) = ctx.raise else {
        return;
    };
    let name = name.and_then(|name| match name {
        AnyValue::Atom(id) => process.node.atom_name(id),
        _ => None,
    });
    let name = name.as_deref().unwrap_or_default();
    unsafe {
        observe(
            ctx.scheduler,
            kind.name().as_ptr(),
            kind.name().len(),
            name.as_ptr(),
            name.len(),
            depth,
            stack_bytes,
        )
    };
}

/// Raise the exception `name` with `fields` in the current process, as an
/// error, through the one route. `reason` is the Erlang reason the failure
/// declares, when it declares one.
pub fn raise_exception(process: *mut Process, name: AnyValue, fields: &[(&str, AnyValue)], reason: Option<AnyValue>) {
    let exception = exception(process, name, fields);
    raise(process, RaiseKind::Error, Stored::of(exception), reason.map(Stored::of));
}

/// Raise what Elixir raises when `receiver.function(..)` with `arity`
/// arguments finds nothing to call. A receiver that is no atom is an
/// `ArgumentError`. An atom is an `UndefinedFunctionError` carrying the module,
/// the function and the arity; `module_is_defined` says whether the atom names
/// a module that lacks the function or names no module at all.
pub fn raise_undefined_function(
    process: *mut Process,
    receiver: AnyValue,
    function: AnyValue,
    arity: i64,
    module_is_defined: bool,
) {
    let shown = render_value(process, receiver);
    if !matches!(receiver, AnyValue::Atom(_)) {
        let message = not_a_module_message(&shown, &render_value(process, function), arity);
        let message = text(process, &message);
        return raise_exception(
            process,
            atom(process, "Elixir.ArgumentError"),
            &[("message", message)],
            None,
        );
    }
    let called = format!("{shown}.{}/{arity}", atom_text(process, function));
    let message = if module_is_defined {
        format!("function {called} is undefined or private")
    } else if atom_named(process, receiver, "nil") {
        format!("function {called} is undefined")
    } else {
        format!("function {called} is undefined (module {shown} is not available)")
    };
    let message = text(process, &message);
    raise_exception(
        process,
        atom(process, "Elixir.UndefinedFunctionError"),
        &[
            ("module", receiver),
            ("function", function),
            ("arity", AnyValue::Int(arity)),
            ("reason", atom(process, "nil")),
            ("message", message),
        ],
        Some(atom(process, "undef")),
    );
}

fn not_a_module_message(receiver: &str, function: &str, arity: i64) -> String {
    if arity == 0 {
        format!(
            "you attempted to apply a function named {function} on {receiver}. If you are using Kernel.apply/3, \
             make sure the module is an atom. If you are using the dot syntax, such as module.function(), make \
             sure the left-hand side of the dot is an atom representing a module"
        )
    } else {
        format!(
            "you attempted to apply a function on {receiver}. Modules (the first argument of apply) must always \
             be an atom"
        )
    }
}

fn atom(process: *mut Process, name: &str) -> AnyValue {
    AnyValue::atom(unsafe { &*process }.node.intern_atom(name))
}

fn atom_text(process: *mut Process, value: AnyValue) -> String {
    let AnyValue::Atom(id) = value else {
        panic!("a function name is an atom, not {value:?}")
    };
    unsafe { &*process }
        .node
        .atom_name(id)
        .unwrap_or_else(|| panic!("atom {id} has no name"))
        .to_string()
}

fn text(process: *mut Process, text: &str) -> AnyValue {
    let process = unsafe { &mut *process };
    process.alloc_bitstring(text.as_bytes(), 8 * text.len() as u64)
}

/// A struct of the exception module `name` on the process heap: `fields` gives every field the module declares but the
/// `__exception__` mark, which is `true`. The module's struct is registered
/// with the heap before anything raises it.
fn exception(process: *mut Process, name: AnyValue, fields: &[(&str, AnyValue)]) -> AnyValue {
    let marked = atom(process, "true");
    let process = unsafe { &mut *process };
    let module = match name {
        AnyValue::Atom(id) => process.node.atom_name(id),
        _ => None,
    };
    let module = module
        .and_then(|name| ModuleName::from_atom_name(name.as_str()))
        .unwrap_or_else(|| panic!("an exception is named by its module's atom, not {name:?}"));
    let registry = process.heap.schemas_registry();
    let registry = registry.borrow();
    let schema_id = registry
        .named(&module)
        .unwrap_or_else(|| panic!("exception `{module}` is raised before its struct is registered"));
    let declared = registry.get(schema_id).field_names();
    assert_eq!(
        declared.len(),
        fields.len() + 1,
        "exception `{module}` is given each field it declares but `{EXCEPTION_FIELD}`"
    );
    let object = process.heap.alloc_struct(schema_id);
    for (index, field) in declared.iter().enumerate() {
        let value = if field == EXCEPTION_FIELD {
            marked
        } else {
            let given = fields.iter().find(|(name, _)| *name == field);
            given
                .unwrap_or_else(|| panic!("exception `{module}` is raised with no `{field}`"))
                .1
        };
        unsafe { process.heap.write_field(object, index, value) };
    }
    AnyValue::HeapRef(AnyValueRef::from_heap_object(ValueKind::STRUCT, object).expect("an exception struct ref"))
}

fn value_from_word(word: u64, context: &str) -> AnyValue {
    AnyValueRef::from_raw_word(word)
        .and_then(AnyValue::from_ref)
        .unwrap_or_else(|error| panic!("{context}: a value ref ({error:?})"))
}

/// Raise for a call `receiver.function(..)` that reached no function. The
/// receiver is any value, so it arrives as the word and kind a container
/// stores for it: a number receiver is as good a call as an atom. `modules_ref`
/// lists the atoms naming a module that lacks the function.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_raise_undefined_function(
    process: *mut Process,
    receiver_word: u64,
    receiver_kind: u64,
    function_ref: u64,
    arity: i64,
    modules_ref: u64,
) {
    let receiver = Stored {
        word: receiver_word,
        kind: receiver_kind,
    }
    .value("fz_raise_undefined_function receiver");
    let function = value_from_word(function_ref, "fz_raise_undefined_function function");
    let mut modules = AnyValueRef::from_raw_word(modules_ref).expect("fz_raise_undefined_function: a list ref");
    let mut module_is_defined = false;
    while !module_is_defined && !modules.is_empty_list() {
        let head = list_head_stored(modules).expect("fz_raise_undefined_function: a list of atoms");
        module_is_defined = head.value("fz_raise_undefined_function: a list of atoms") == receiver;
        modules = list_tail_stored(modules)
            .expect("fz_raise_undefined_function: a list tail")
            .heap_ref();
    }
    raise_undefined_function(process, receiver, function, arity, module_is_defined);
}

/// Raise what Elixir raises when `callee` is called with `args` and cannot run
/// them: for a function of another arity the Erlang reason `{:badarity,
/// {callee, args}}`, for any other value `{:badfun, callee}`. The exception is
/// an `ErlangError` holding the reason, which is also the reason a `catch`
/// receives, as `:erlang.error/1` raises the same term.
pub fn raise_bad_call(process: *mut Process, callee: AnyValue, args: &[AnyValue]) {
    let reason = bad_call_reason(process, callee, args);
    let name = atom(process, "Elixir.ErlangError");
    raise_exception(
        process,
        name,
        &[("original", reason), ("reason", AnyValue::nil_atom())],
        Some(reason),
    );
}

fn bad_call_reason(process: *mut Process, callee: AnyValue, args: &[AnyValue]) -> AnyValue {
    let (badfun, badarity) = (atom(process, "badfun"), atom(process, "badarity"));
    let heap = &mut unsafe { &mut *process }.heap;
    if callee.kind() != ValueKind::CLOSURE {
        return heap.alloc_tuple(&[badfun, callee]);
    }
    let listed = args.iter().rev().fold(AnyValue::EmptyList, |tail, arg| {
        let cell = heap.alloc_list_cons_any(*arg, tail);
        AnyValue::from_ref(cell).expect("a list cell")
    });
    let held = heap.alloc_tuple(&[callee, listed]);
    heap.alloc_tuple(&[badarity, held])
}

/// Raise for a call through a value that cannot run it. The callee is any
/// value, so it arrives as the word and kind a container stores for it, and the
/// `count` arguments as an array of such pairs, in the order they were given.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_raise_bad_call(
    process: *mut Process,
    callee_word: u64,
    callee_kind: u64,
    args: *const Stored,
    count: u64,
) {
    let callee = Stored {
        word: callee_word,
        kind: callee_kind,
    }
    .value("fz_raise_bad_call callee");
    let args = if count == 0 {
        &[]
    } else {
        // SAFETY: compiled code passes the address and length of the array it stored.
        unsafe { slice::from_raw_parts(args, count as usize) }
    };
    let args: Vec<AnyValue> = args.iter().map(|arg| arg.value("fz_raise_bad_call argument")).collect();
    raise_bad_call(process, callee, &args);
}

#[cfg(test)]
#[path = "failure_test.rs"]
mod failure_test;
