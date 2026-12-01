//! Runtime entry point for AOT-compiled fz binaries.
//!
//! AOT codegen emits a C-callable `main` that drives the cps-in-clif
//! execution model:
//!
//!   1. `proc = fz_aot_setup(atom_blob, atom_blob_len, entry_thunk_addr, argc, argv)`
//!   2. the schema and denotation registrations
//!   3. `exit = fz_aot_run_main(proc, main_fp, main_trampoline_addr, main_halt_kind)`
//!   4. `return exit`
//!
//! `fz_entry_thunk`, `fz_main_trampoline`, `fz_resume`, `fz_halt_cont_body`,
//! and the Tail-CC `fz_fn_<id>_<name>` bodies are emitted as Local symbols in the
//! same object, alongside the read-only halt continuation and static closure
//! data objects code addresses directly — the C main resolves each via `func_addr` and passes them
//! by raw pointer. No per-program dispatch / frame-size shim, no trampoline.
//! Every task is resumed through the one `fz_resume` verb: a spawned task's
//! `runnable` is an entry thunk; main's wraps a synthetic `fz_main_trampoline`
//! inner closure.
//!
//! Concurrency: a cooperative run-queue scheduler (fz-sched.1/2). Spawned
//! processes are enqueued and driven by `aot_run_queue_loop` in
//! `fz_aot_run_main`. `fz_receive_park_matched` decides a receive where it is reached and
//! parks the process (state = Blocked) only on a miss; `aot_send_hook` wakes blocked receivers through the
//! selective-receive probe path. This matches the JIT's `run_until_idle`
//! semantics.

use crate::any_value::{AnyValueRef, Stored};
use crate::counting::Counting;
use crate::exec_ctx::{Argv, ExecCtx};
use crate::exit_signal::exit_hook;
use crate::function_denotation::decode_closure_denotations;
use crate::heap::{Schema, SchemaRegistry, pool_outstanding_blocks};
use crate::layout_fingerprint::layout_mismatch;
use crate::link::{link_hook, unlink_hook};
use crate::loop_boundary;
use crate::monitor::{demonitor_hook, monitor_hook};
use crate::output::{OutputSink as _, STDOUT_OUTPUT};
use crate::pinned_abi::{call1, call3};
use crate::proc_table::ProcTable;
use crate::process::{AtomName, DEFAULT_REDUCTIONS_PER_QUANTUM, Disposition, Node, Process, ProcessState};
use crate::sched::{deliver_in_queue, fire_after_timer, mint_entry_thunk, mint_main_inner, spawn_copying_closure};
use crate::sched_core::{
    MAIN_PID, Scheduler, SchedulingCore, end_quantum, halt_hook, next_runnable, timer_cancel_hook, timer_schedule_hook,
};
use crate::site_table::{SiteTable, decode_sites};
use crate::telemetry::{RunEnded, RuntimeEvent, report_sites, write_line};
use crate::timer::TimerId;
use std::cell::RefCell;
use std::ffi::{CStr, c_char};
use std::fs::{File, OpenOptions};
use std::io::Write as _;
use std::process::abort;
use std::ptr::{null, read_unaligned};
use std::rc::Rc;
use std::slice::from_raw_parts;
use std::str::from_utf8;
use std::time::Instant;

// ----- AOT scheduler state -----

/// The whole scheduler state for one AOT run.
///
/// AOT has no binary `Runtime` to hang an `ExecCtx` off (the staticlib does
/// not link the codegen crate), so this struct *is* the AOT scheduler handle:
/// it owns the task table, scheduling core, pid counter, and the
/// C-convention to Tail-CC shim addresses, and it carries the per-run `ExecCtx`
/// dispatch table inline. Its `ctx.scheduler` points back at the struct, so
/// the spawn/send/timer hooks re-narrow that erased handle to `&mut
/// AotScheduler` — exactly as the JIT hooks re-narrow `ExecCtx.scheduler` to
/// `*mut Runtime`. Per-run (heap-owned), not per-thread: two AOT runs can be
/// live on one worker without clobbering each other.
///
/// `fz_aot_setup` boxes one of these and leaks it (`Box::into_raw`); every
/// task's `Process.ctx` points at the inline `ctx` field, reachable from the
/// process pointer the AOT C-main threads through the entry sequence.
/// `fz_aot_run_main` reclaims and drops the box at teardown — one drop frees
/// the tasks and the scheduling core.
pub(crate) struct AotScheduler {
    /// The block pool's outstanding count before main's process existed.
    pool_outstanding_before_run: usize,
    /// Where runtime events are written, when `FZ_LOG_TELEMETRY` names a file.
    log: Option<TelemetryLog>,
    /// All live processes, by pid, and the shells of the exited ones. Each
    /// `Process` keeps its address for its whole life, so raw `*mut Process`
    /// stay valid. The shared `SchemaRegistry` stays alive through these
    /// heaps' `Rc` clones — no separate scheduler-level anchor is needed.
    tasks: ProcTable,
    /// `fz_entry_thunk` body address captured at setup. Used to mint a fresh
    /// task's entry thunk (spawn / main) on its heap; the scheduler resumes
    /// every task through the one `fz_resume` verb.
    entry_thunk: *const u8,
    /// The run queue and timer wheel; `next_runnable` decides what runs next
    /// and when the program is idle.
    core: SchedulingCore,
    /// `fz_drain_dtor_entry(closure, payload)` shim address. Set by
    /// `fz_aot_set_drain_dtor_entry` after setup. `Scheduler::run_destructor`
    /// calls it once per pending dtor; the shim Tail-CC dispatches the
    /// closure body with a fresh halt-cont.
    drain_dtor_entry: *const u8,
    /// `fz_resume(cont)` shim address. Set by
    /// `fz_aot_set_resume_addr` after setup. The run-queue loop calls this to
    /// resume the task's `runnable` closure (a fresh entry thunk or a
    /// continuation); the shim reads the closure code pointer through the
    /// runtime ABI and tail-calls it. Bound values already live in its env.
    resume_addr: *const u8,
    /// The program's command line, copied from the C `main`'s `argv`. The
    /// dispatch table below points at it.
    argv: Argv,
    /// Per-run dispatch table. Its handles (Runtime/tel/module) stay null —
    /// AOT has none — and `scheduler` points back at this struct. Every AOT
    /// task points its `Process.ctx` here; the spawn/send/timer
    /// BIFs dispatch through it.
    ctx: ExecCtx,
}

/// End the program on a condition it cannot continue from.
fn fatal(message: &str) -> ! {
    eprintln!("fz: {message}");
    abort();
}

/// The environment variable naming the file a built binary appends its
/// runtime telemetry lines to.
const LOG_TELEMETRY_ENV: &str = "FZ_LOG_TELEMETRY";

/// An open telemetry file. Each event is one `write` of one whole line on the
/// unbuffered file, so a crash leaves only whole lines. `time_ns` counts from
/// `epoch`.
struct TelemetryLog {
    file: File,
    epoch: Instant,
    line: String,
}

impl TelemetryLog {
    /// Open the file `FZ_LOG_TELEMETRY` names, creating it if needed and
    /// appending to what is there. `None` when the variable is unset.
    fn from_env(epoch: Instant) -> Result<Option<Self>, String> {
        let Some(path) = std::env::var_os(LOG_TELEMETRY_ENV) else {
            return Ok(None);
        };
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .map_err(|error| format!("{LOG_TELEMETRY_ENV}={}: {error}", path.to_string_lossy()))?;
        Ok(Some(Self {
            file,
            epoch,
            line: String::new(),
        }))
    }

    fn write(&mut self, event: &RuntimeEvent<'_>) {
        self.line.clear();
        let time_ns = self.epoch.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        write_line(&mut self.line, time_ns, 0, 0, event);
        self.line.push('\n');
        if let Err(error) = self.file.write_all(self.line.as_bytes()) {
            eprintln!("{LOG_TELEMETRY_ENV}: write failed: {error}");
            std::process::exit(1);
        }
    }
}

/// Re-narrow a task's erased scheduler handle (`Process.ctx.scheduler`) to
/// the owning `AotScheduler`.
///
/// # Safety
/// `proc` must be a live AOT process whose `ctx` was wired by `fz_aot_setup`
/// (directly or via `dispatch_quantum`'s re-stamp).
unsafe fn sched_of(proc: *mut Process) -> *mut AotScheduler {
    let ctx = unsafe { (*proc).ctx };
    debug_assert!(!ctx.is_null(), "aot process has no ctx");
    let scheduler = unsafe { (*ctx).scheduler };
    debug_assert!(!scheduler.is_null(), "aot ctx has no scheduler");
    scheduler as *mut AotScheduler
}

/// The program's command line from the C `main(argc, argv)`: every argument
/// after the program name, as the bytes the OS passed.
///
/// # Safety
/// `argv` must point at `argc` NUL-terminated strings when `argc > 0`.
unsafe fn command_line(argc: i32, argv: *const *const c_char) -> Argv {
    let args = (1..argc.max(0) as usize)
        .map(|index| unsafe { CStr::from_ptr(*argv.add(index)) }.to_bytes().to_vec())
        .collect();
    Argv::new(args)
}

/// Decode an atom-name blob emitted by AOT codegen into a `Vec<String>`.
///
/// Format: NUL-terminated UTF-8 names filling `len - 1` bytes, then one more
/// NUL. Null pointer or empty blob yields an empty Vec.
///
/// The LENGTH is what bounds the scan, not the trailing NUL. Terminating on a
/// zero-length name instead makes an EMPTY ATOM NAME indistinguishable from
/// the end of the blob, so `:""` truncated the table and every atom interned
/// after it vanished -- `dbg(:hello)` printed `:atom_4` on the AOT door alone,
/// and `Atom.to_string` of any of them aborted the process. The renderer has
/// always known empty names exist (`any_value::debug::Renderer::atom`); the
/// encoding was the one place that assumed they do not.
fn parse_atom_blob(blob: *const u8, len: u32) -> Vec<AtomName> {
    let mut out = Vec::new();
    if blob.is_null() || len == 0 {
        return out;
    }
    // The final byte is the extra terminator; the names occupy everything
    // before it, each one NUL-terminated.
    let names = unsafe { from_raw_parts(blob, len as usize - 1) };
    for name in names.split(|byte| *byte == 0) {
        // `split` yields a trailing empty slice for the last separator, which
        // is the terminator of the last NAME rather than a name of its own.
        if name.as_ptr_range().end == names.as_ptr_range().end && name.is_empty() && !names.is_empty() {
            break;
        }
        out.push(AtomName::from(from_utf8(name).unwrap_or_default()));
    }
    out
}

struct BlobReader<'a> {
    bytes: &'a [u8],
    pos: usize,
    context: &'static str,
}

impl<'a> BlobReader<'a> {
    fn new(bytes: &'a [u8], context: &'static str) -> Self {
        Self { bytes, pos: 0, context }
    }

    fn read_u32(&mut self) -> u32 {
        let end = self.pos + 4;
        let Some(bytes) = self.bytes.get(self.pos..end) else {
            eprintln!("{}: truncated u32", self.context);
            abort();
        };
        let mut raw = [0u8; 4];
        raw.copy_from_slice(bytes);
        self.pos = end;
        u32::from_ne_bytes(raw)
    }

    fn read_string(&mut self) -> String {
        let len = self.read_u32() as usize;
        let end = self.pos + len;
        let Some(bytes) = self.bytes.get(self.pos..end) else {
            eprintln!("{}: truncated string", self.context);
            abort();
        };
        let value = from_utf8(bytes).unwrap_or_else(|_| {
            eprintln!("{}: invalid utf-8", self.context);
            abort();
        });
        self.pos = end;
        value.to_string()
    }

    fn finish(self) {
        if self.pos != self.bytes.len() {
            eprintln!("{}: trailing bytes", self.context);
            abort();
        }
    }
}

/// # Safety
/// `blob` must point at `len` readable bytes when `len > 0`.
unsafe fn blob_bytes<'a>(blob: *const u8, len: u32, context: &'static str) -> Option<&'a [u8]> {
    if len == 0 {
        return None;
    }
    if blob.is_null() {
        eprintln!("{context}: null blob with len > 0");
        abort();
    }
    Some(unsafe { from_raw_parts(blob, len as usize) })
}

fn parse_named_schema_blob(blob: *const u8, len: u32) -> Vec<(crate::module_name::ModuleName, Vec<String>)> {
    let Some(bytes) = (unsafe { blob_bytes(blob, len, "parse_named_schema_blob") }) else {
        return Vec::new();
    };
    let mut reader = BlobReader::new(bytes, "parse_named_schema_blob");
    let schema_count = reader.read_u32();
    let mut out = Vec::with_capacity(schema_count as usize);
    for _ in 0..schema_count {
        let segment_count = reader.read_u32();
        let segments = (0..segment_count).map(|_| reader.read_string()).collect();
        let name = crate::module_name::ModuleName::from_segments(segments);
        let field_count = reader.read_u32();
        let mut fields = Vec::with_capacity(field_count as usize);
        for _ in 0..field_count {
            fields.push(reader.read_string());
        }
        out.push((name, fields));
    }
    reader.finish();
    out
}

/// Exit status of a program linked with a runtime whose layout is not the one
/// it was compiled for: `EX_SOFTWARE`, an internal software error.
const LAYOUT_MISMATCH_EXIT: i32 = 70;

/// The C `main`'s first call: refuse to run when the runtime this program is
/// linked with is laid out differently from the one it was compiled for.
/// Compiled code would otherwise read and write the wrong fields.
#[unsafe(no_mangle)]
pub extern "C" fn fz_aot_check_layout(compiled: u64) {
    if let Some(message) = layout_mismatch(compiled) {
        eprintln!("{message}");
        std::process::exit(LAYOUT_MISMATCH_EXIT);
    }
}

/// AOT setup: create the main Process, register it in the AOT task table,
/// register the spawn-entry address,
/// install scheduler hooks, parse the atom blob. Returns the process pointer
/// for subsequent register/run calls. `atom_blob` may be null (program has no
/// atom literals); `atom_blob_len` bounds the scan — parsing used to terminate
/// on the double-NUL sentinel. `argc`/`argv` are the C `main`'s own; the
/// program sees everything after `argv[0]` through `System.argv/0`.
/// `counting` is the word of [`Counting`] names the program was built with.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_aot_setup(
    atom_blob: *const u8,
    atom_blob_len: u32,
    entry_thunk_addr: *const u8,
    argc: i32,
    argv: *const *const c_char,
    counting: u32,
) -> *mut Process {
    let epoch = Instant::now();
    let pool_outstanding_before_run = pool_outstanding_blocks();
    let log = match TelemetryLog::from_env(epoch) {
        Ok(log) => log,
        Err(message) => {
            eprintln!("cannot open telemetry log: {message}");
            std::process::exit(1);
        }
    };
    let schemas = Rc::new(RefCell::new(SchemaRegistry::new()));

    // The AOT run's node-global atom table, seeded from the program's atom
    // blob and shared (Rc) by every spawned process.
    // The counters it counts are the ones the program was built with.
    let counting = Counting::from_bits(counting).unwrap_or_else(|message| fatal(&message));
    let node = Rc::new(Node::new(parse_atom_blob(atom_blob, atom_blob_len)).with_counting(counting));
    let mut tasks = ProcTable::new();
    let main = tasks
        .spawn(node, schemas, DEFAULT_REDUCTIONS_PER_QUANTUM)
        .unwrap_or_else(|full| fatal(&full.to_string()));
    assert_eq!(unsafe { (*main).pid }, MAIN_PID, "the first process of a table is main");

    // Box and leak the scheduler so it outlives this call's stack frame and
    // stays reachable from `proc.ctx.scheduler` through the AOT C-main entry
    // sequence. `fz_aot_run_main` reclaims and drops it at teardown.
    //
    // Timer schedule/cancel hooks for `receive ... after N`.
    let sched = Box::into_raw(Box::new(AotScheduler {
        pool_outstanding_before_run,
        log,
        tasks,
        entry_thunk: entry_thunk_addr,
        core: SchedulingCore::new(),
        drain_dtor_entry: null(),
        resume_addr: null(),
        argv: unsafe { command_line(argc, argv) },
        ctx: ExecCtx {
            output: Some(crate::output::STDOUT_OUTPUT_HOOK),
            warn: Some(crate::output::STDOUT_WARN_HOOK),
            fault: Some(crate::failure::STDERR_FAULT_HOOK),
            halt: Some(halt_hook::<AotScheduler>()),
            spawn: Some(aot_spawn_hook),
            send: Some(aot_send_hook),
            monitor: Some(monitor_hook::<AotScheduler>()),
            demonitor: Some(demonitor_hook::<AotScheduler>()),
            link: Some(link_hook::<AotScheduler>()),
            unlink: Some(unlink_hook::<AotScheduler>()),
            exit: Some(exit_hook::<AotScheduler>()),
            alive: Some(aot_alive_hook),
            timer_schedule: Some(timer_schedule_hook::<AotScheduler>()),
            timer_cancel: Some(timer_cancel_hook::<AotScheduler>()),
            ..ExecCtx::empty()
        },
    }));

    // Wire the self-referential handles: ctx.scheduler points back at the
    // scheduler (the erased handle the hooks re-narrow); the root task's
    // ctx points at the inline dispatch table. Spawned children are stamped
    // at dispatch. Both targets are stable — the box never moves.
    unsafe {
        (*sched).ctx.scheduler = sched as *mut ();
        (*sched).ctx.argv = &(*sched).argv;
        (*main).ctx = &mut (*sched).ctx;
        main
    }
}

/// Register the program's tuple schemas with the AOT process,
/// in the order baked into the `fz_aot_tuple_arities` data symbol. Codegen
/// iterates arities in sorted order; this function registers in that same order
/// so the schema ids match what was iconst'd
/// into the emitted CLIF.
///
/// `arities` may be null (no tuples in program); `len` is the element
/// count (each element is a u32). When arities 1 and 3 are present, the
/// per-process bs reader caches are populated to bring AOT to parity with
/// JIT's CompiledModule wiring.
///
/// # Safety
/// `proc` must be a process produced by `fz_aot_setup`. `arities` must
/// point at `len` consecutive `u32`s when len > 0.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_aot_register_tuple_schemas(proc: *mut Process, arities: *const u32, len: u32) {
    assert!(!proc.is_null(), "fz_aot_register_tuple_schemas: null process");
    let process = unsafe { &mut *proc };
    if len > 0 {
        assert!(
            !arities.is_null(),
            "fz_aot_register_tuple_schemas: null arities with len > 0"
        );
        let registry = process.heap.schemas_registry();
        let mut reg = registry.borrow_mut();
        for i in 0..len {
            // Data section alignment isn't guaranteed on all platforms; read
            // unaligned so we don't trip the alignment check on aarch64-darwin.
            let arity = unsafe { read_unaligned(arities.add(i as usize)) };
            reg.tuple(arity as usize);
        }
    }
}

/// Register named source `defstruct` schemas with the AOT process in the
/// deterministic order codegen used when baking schema ids into CLIF.
///
/// # Safety
/// `proc` must be a process produced by `fz_aot_setup`. `blob` must point at
/// `len` bytes emitted by AOT codegen when len > 0.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_aot_register_named_schemas(proc: *mut Process, blob: *const u8, len: u32) {
    assert!(!proc.is_null(), "fz_aot_register_named_schemas: null process");
    let process = unsafe { &mut *proc };
    for (name, fields) in parse_named_schema_blob(blob, len) {
        process.heap.register_schema(Schema::named_struct(name, fields));
    }
}

/// Register the typed source denotations used to order closures in this AOT
/// program. The binary carrier preserves the denotation tree directly; no
/// rendered function label participates in identity or ordering.
///
/// # Safety
/// `proc` must be a process produced by `fz_aot_setup`. `blob` must point at
/// `len` bytes emitted by AOT codegen when `len > 0`.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_aot_register_closure_denotations(proc: *mut Process, blob: *const u8, len: u32) {
    assert!(!proc.is_null(), "fz_aot_register_closure_denotations: null process");
    if len == 0 {
        return;
    }
    let node = unsafe { &*proc }.node.clone();
    let bytes = unsafe { blob_bytes(blob, len, "fz_aot_register_closure_denotations") }.unwrap_or_default();
    let denotations = decode_closure_denotations(bytes).unwrap_or_else(|error| {
        eprintln!("fz_aot_register_closure_denotations: {error}");
        abort();
    });
    for (id, denotation) in denotations {
        node.register_closure_denotation(id, denotation);
    }
}

/// Name the linked program's sites and the counters its code increments.
///
/// # Safety
/// `proc` must be a process produced by `fz_aot_setup`. `counts` must point at
/// the counter words of every encoded site, alive for the program's whole run, and `blob`
/// at `len` bytes emitted by AOT codegen.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_aot_register_sites(proc: *mut Process, counts: *mut u64, blob: *const u8, len: u32) {
    assert!(!proc.is_null(), "fz_aot_register_sites: null process");
    let bytes = unsafe { blob_bytes(blob, len, "fz_aot_register_sites") }.unwrap_or_default();
    let sites = decode_sites(bytes).unwrap_or_else(|error| {
        eprintln!("fz_aot_register_sites: {error}");
        abort();
    });
    unsafe { &*proc }
        .node
        .register_sites(unsafe { SiteTable::new(sites, counts) });
}

/// Spawn hook. Starts a child process with the closure copied into its first
/// block, wraps it in an entry thunk, and enqueues the child — returning immediately to the caller. The run-queue loop in
/// fz_aot_run_main drives the child when the parent yields or halts.
extern "C" fn aot_spawn_hook(sender: *mut Process, scheduler: *mut (), closure_bits: u64) -> u32 {
    assert!(!sender.is_null(), "aot_spawn_hook: no sender process");
    // Touch the scheduler only through short raw-pointer scopes: `sender`
    // lives inside `sched.tasks`, so a long-lived `&mut *sched` would alias
    // the `&*parent` view below.
    let sched = scheduler as *mut AotScheduler;
    let entry_thunk_addr = unsafe { (*sched).entry_thunk };

    let parent = unsafe { &*sender };
    let closure = AnyValueRef::from_raw_word(closure_bits).expect("aot_spawn_hook: closure ref");
    let (child, copied) = spawn_copying_closure(&mut unsafe { &mut *sched }.tasks, parent, closure)
        .unwrap_or_else(|full| fatal(&full.to_string()));
    let child = unsafe { &mut *child };
    let pid = child.pid;
    copied
        .closure_addr()
        .expect("aot_spawn_hook: copied closure must be a closure");

    // Wrap the copied closure in an entry thunk queued as `runnable`; the
    // run-queue loop resumes it via `fz_resume`.
    let thunk = mint_entry_thunk(&mut child.heap, entry_thunk_addr, copied);
    child.set_runnable_closure(thunk);
    unsafe { (*sched).core.make_runnable(pid, &mut child.state) };

    pid
}

/// Liveness hook: whether `pid` names a process that has not exited.
extern "C" fn aot_alive_hook(scheduler: *mut (), pid: u32) -> bool {
    unsafe { (*(scheduler as *mut AotScheduler)).tasks.get(pid).is_some() }
}

/// Send hook: the scheduler's own `send`, which is a mailbox push for a
/// self-send and otherwise matches and copies on the sender, queues the gift on
/// the receiver and makes a matched receiver runnable.
extern "C" fn aot_send_hook(
    sender_ptr: *mut Process,
    scheduler: *mut (),
    receiver_pid: u32,
    msg_word: u64,
    msg_kind: u64,
) {
    let msg = Stored {
        word: msg_word,
        kind: msg_kind,
    };
    assert!(!sender_ptr.is_null(), "aot_send_hook: no sender process");
    unsafe { &mut *(scheduler as *mut AotScheduler) }.send(unsafe { &mut *sender_ptr }, receiver_pid, msg);
}

/// Run main and all spawned processes via the cooperative run-queue, then
/// tear down AOT scheduler state. Returns the program's exit status: 0 when
/// main completed, otherwise the status an uncaught raise left it with: 1, or
/// the shutdown status of an exit.
/// # Safety
/// `proc`, `main_fp`, `main_trampoline_addr` must be valid pointers produced
/// by AOT codegen and `fz_aot_setup`; `main_halt_kind` must match the entry
/// fn's computed halt seam kind. Called only from the AOT-emitted
/// C `main`; clippy's `not_unsafe_ptr_arg_deref` is silenced because
/// the C ABI signature is fixed.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn fz_aot_run_main(
    proc: *mut Process,
    main_fp: *const u8,
    main_trampoline_addr: *const u8,
    main_halt_kind: u32,
) -> i32 {
    assert!(!proc.is_null(), "fz_aot_run_main: null process");
    assert!(!main_fp.is_null(), "fz_aot_run_main: null main_fp");
    assert!(
        !main_trampoline_addr.is_null(),
        "fz_aot_run_main: null main_trampoline_addr"
    );

    let sched = unsafe { sched_of(proc) };
    let entry_thunk_addr = unsafe { (*sched).entry_thunk };

    // Make main a closure: a synthetic inner closure carrying the raw `(cont)`
    // main fp (via `fz_main_trampoline`), wrapped in an entry thunk queued as
    // `runnable`. The scheduler resumes it through the one `fz_resume` verb,
    // like any task; the inner closure carries the entry fn's halt_kind so the
    // thunk picks the matching halt continuation body.
    let process = unsafe { &mut *proc };
    let inner = mint_main_inner(&mut process.heap, main_trampoline_addr, main_fp, main_halt_kind as u16);
    let thunk = mint_entry_thunk(&mut process.heap, entry_thunk_addr, inner);
    process.set_runnable_closure(thunk);
    let node = Rc::clone(&process.node);
    unsafe {
        (*sched).core.make_runnable(MAIN_PID, &mut process.state);
    }

    unsafe { (*sched).observe(RuntimeEvent::ExecutionReady) };
    loop_boundary::run_queue_loop(sched);
    STDOUT_OUTPUT.flush();

    // The program's end decides its status: a `System.halt/1`, or main ending,
    // normally or by an uncaught raise whose line, if it has one, is already
    // on stderr. A run that went idle without halting ends with 0.
    let status = unsafe { (*sched).core.halted() }.unwrap_or(0);

    // Teardown: reclaim the leaked scheduler box. Its drop frees the live
    // processes, the table and the waiting shells, the timer wheel, and the
    // run-queue in one shot — replacing the per-thread-local clears the old code ran here.
    // The log outlives the scheduler so the pool census can follow the drop.
    let mut scheduler = unsafe { Box::from_raw(sched) };
    let log = scheduler.log.take();
    let before = scheduler.pool_outstanding_before_run;
    drop(scheduler);
    if let Some(mut log) = log {
        report_sites(&node, |event| log.write(&event));
        log.write(&RuntimeEvent::RunEnded(RunEnded::sample(before)));
    }
    status
}

/// Register the `fz_drain_dtor_entry` shim address. Called from
/// AOT-emitted C main after `fz_aot_setup`. The run-queue loop dispatches
/// each entry on `process.heap.pending_dtors` through this shim after a
/// collection and when a task exits.
///
/// # Safety
/// `proc` must be a process produced by `fz_aot_setup`. `addr` must be the
/// address of `fz_drain_dtor_entry` emitted by compile_with_backend, as
/// `extern "C" fn(closure: u64, payload: u64) -> i64`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fz_aot_set_drain_dtor_entry(proc: *mut Process, addr: *const u8) {
    unsafe { (*sched_of(proc)).drain_dtor_entry = addr };
}

/// Register the `fz_resume` shim address. Called from AOT-emitted
/// C main after `fz_aot_setup` and before `fz_aot_run_main`. The run-queue
/// loop resumes each task's `runnable` closure through this shim
/// (mirrors the JIT path in `src/ir_codegen.rs:335`).
///
/// # Safety
/// `proc` must be a process produced by `fz_aot_setup`. `addr` must be the
/// address of `fz_resume` emitted by compile_with_backend, as
/// `extern "C" fn(cont: u64) -> i64`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fz_aot_set_resume_addr(proc: *mut Process, addr: *const u8) {
    unsafe { (*sched_of(proc)).resume_addr = addr };
}

/// Shim addresses snapshotted off the scheduler once per `aot_run_queue_loop`
/// invocation, then threaded to `dispatch_quantum` so each iteration reads
/// them by value rather than re-deref the scheduler.
struct ShimAddrs {
    resume: *const u8,
}

/// Run one quantum for `pid`: resume its runnable closure, then let the
/// scheduling core end the quantum and requeue the process if it yielded.
/// Returns nothing; scheduler state is mutated in place.
fn dispatch_quantum(sched: *mut AotScheduler, pid: u32, addrs: &ShimAddrs) {
    let proc_ptr = unsafe { (*sched).tasks.get_ptr(pid) }.unwrap_or_else(|| {
        eprintln!("aot_run_queue_loop: pid {} not in tasks", pid);
        abort();
    });

    // Mark Running so a clean halt (no selective-receive park call) is
    // distinguishable from Blocked after dispatch.
    unsafe {
        (*proc_ptr).state = ProcessState::Running;
        (*proc_ptr).reset_reduction_budget();
        (*proc_ptr).ctx = &mut (*sched).ctx;
        debug_assert!(!(*proc_ptr).ctx.is_null(), "aot ctx installed");
    };
    // Gifts queued by senders become this heap's before any code runs; a
    // matched receive becomes the runnable closure here.
    deliver_in_queue(unsafe { &mut *proc_ptr }, |event| {
        unsafe { &mut *sched }.observe(RuntimeEvent::Signal(event))
    });
    if unsafe { &*proc_ptr }.has_ended() {
        // A signal ended the process: it runs no code, and the scheduler ends it.
        end_quantum(unsafe { &mut *sched }, unsafe { &mut *proc_ptr });
        return;
    }

    // One re-entry verb: resume the task's `runnable` closure (a fresh entry
    // thunk for a spawned task / main, or a continuation for a receive or
    // mid-flight wakeup). Bound args travel in the closure env.
    let closure = unsafe { (*proc_ptr).take_runnable_closure() }.expect("a dispatched process has a runnable closure");
    unsafe { &mut *proc_ptr }.run_quantum(closure, |process, closure| {
        let _ = unsafe { call1(addrs.resume, process, closure.raw_word()) };
    });
    let process = unsafe { &mut *proc_ptr };
    if end_quantum(unsafe { &mut *sched }, process) == Disposition::Requeue {
        unsafe { (*sched).core.make_runnable(pid, &mut process.state) };
    }
}

impl Scheduler for AotScheduler {
    fn core(&mut self) -> &mut SchedulingCore {
        &mut self.core
    }

    fn tasks(&mut self) -> &mut ProcTable {
        &mut self.tasks
    }

    fn wake_expired(&mut self, pid: u32, timer: TimerId) {
        if let Some(task) = self.tasks.get_mut(pid)
            && fire_after_timer(task, timer)
        {
            self.core.make_runnable(pid, &mut task.state);
        }
    }

    fn observe(&mut self, event: RuntimeEvent<'_>) {
        if let Some(log) = &mut self.log {
            log.write(&event);
        }
    }

    fn retire(&mut self, process: &mut Process) {
        self.tasks.retire(process.pid);
    }

    fn run_destructor(&mut self, process: &mut Process, closure: u64, payload: Stored) {
        assert!(
            !self.drain_dtor_entry.is_null(),
            "fz_aot_set_drain_dtor_entry must register the drain shim before a process runs"
        );
        let _ = unsafe { call3(self.drain_dtor_entry, process, closure, payload.word, payload.kind) };
    }
}

/// Cooperative run-queue loop. Drives all enqueued processes to
/// completion or Blocked state. Each iteration asks the scheduling core
/// for the next runnable pid, which waits out pending after-timers and
/// reports idle only when none remain, and dispatches one quantum.
///
/// Dispatch inside `dispatch_quantum`:
///   resume `runnable` through `fz_resume` — the one re-entry verb,
///      whether it holds a fresh-task entry thunk or a continuation.
pub(crate) fn aot_run_queue_loop(sched: *mut AotScheduler) {
    let addrs = unsafe {
        ShimAddrs {
            resume: (*sched).resume_addr,
        }
    };

    while let Some(pid) = next_runnable(unsafe { &mut *sched }) {
        dispatch_quantum(sched, pid, &addrs);
    }
}

#[cfg(test)]
#[path = "aot_shim_test.rs"]
mod aot_shim_test;
