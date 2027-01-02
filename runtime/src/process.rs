//! Per-task runtime state.
//!
//! Any execution path
//! (JIT, interp, AOT) can stand up a Process without dragging the codegen
//! module along. The Process owns the per-task heap and builders; the Runtime
//! in src/runtime.rs schedules Processes. FFI/BIF fns in src/ir_runtime.rs
//! receive their `*mut Process` explicitly — compiled code passes the pinned
//! register, the interpreter threads it as a parameter — so there is no
//! ambient current-process and two schedulers can be live at once.

use crate::alloc_site::{AllocSiteCount, RuntimeAllocCounts};
use crate::any_value::{ClosureDenotationId, Stored, ValueKind, bitstring_object_image, closure_header_word};
use crate::counting::Counting;
use crate::function_denotation::FunctionDenotation;
use crate::heap::{AllocStat, HeapAllocStats};
use crate::reuse_site::{Retention, ReuseKind, ReuseSiteCount, ReuseStat};
use crate::site_table::SiteTable;
use crate::term_hash::atom_key_hash;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::num::NonZeroU64;
use std::ptr::null_mut;
use std::rc::Rc;
use std::sync::Arc;

use crate::any_value::{AnyValue, AnyValueRef, ContinuationEdge, continuation_for_each_edge};
use crate::delivery::DeliveryCell;
use crate::exec_ctx::ExecCtx;
use crate::handler_stack::HandlerStack;
use crate::heap::{Collected, Generation, Heap, RootForwarder, Roots, SchemaRegistry};
use crate::mailbox::Mailbox;
use crate::park::ParkRecord;
use crate::region::Region;
use crate::relations::{ExitOutcome, Relations};
use crate::sched_core::MAIN_PID;

pub const DEFAULT_REDUCTIONS_PER_QUANTUM: i32 = 4000;
pub const YIELD_REASON_REDUCTIONS: u8 = 1 << 0;
pub const YIELD_REASON_EXPLICIT: u8 = 1 << 1;

/// How a quantum ended, and so what a scheduler does with the process next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disposition {
    /// The process yielded and is still runnable: queue it behind the others.
    Requeue,
    /// The process parked on a receive that found nothing: a send or its
    /// after-timer wakes it.
    Parked,
    /// The process halted; its heap and its resources are released, never
    /// collected.
    Exited,
}

/// The scheduler boundary that asked for a collection. A halting process is
/// released rather than collected, so an exit is not a boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollectionBoundary {
    /// The process ran out of budget and is still runnable.
    Yield,
    /// The process parked on a receive that found nothing.
    Park,
}

impl CollectionBoundary {
    pub fn as_str(self) -> &'static str {
        match self {
            CollectionBoundary::Yield => "yield",
            CollectionBoundary::Park => "park",
        }
    }
}

/// Which heap collection a scheduler boundary performed: the process it
/// collected and the boundary that asked. The collection's own facts are the
/// statistics its `Collected` holds and the blocks it left on the heap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Collection {
    pub pid: PidId,
    pub boundary: CollectionBoundary,
}

crate::stated_layout::stated_layout! {
/// Per-task runtime state. One Process per fz-level task; the scheduler hands
/// each running task's `*mut Process` to FFI fns explicitly — compiled code via
/// the pinned register, the interpreter as a threaded parameter — so there is
/// no ambient current-process.
///
/// A task is owned by exactly one worker at a time (scheduler invariant,
/// .19.1). FFI functions do not yield, so its explicit process pointer stays
/// valid for the duration of each call.
///
/// The members are in memory in the order written here. First come the words
/// compiled code and the scheduler read on every call, send and quantum, then
/// the mailbox, then the heap, whose tip a compiled allocation loads as one
/// pair of words and so must stay within a pair's reach of the process
/// (`process_abi`), then what a process touches rarely.
pub struct Process {
    /// Reductions left in the current scheduler quantum. Dispatch resets this
    /// to `reductions_per_quantum`; loop back edges and runtime work spend it.
    pub reductions_remaining: i32,
    /// Reductions granted to this process at each scheduler dispatch.
    pub reductions_per_quantum: i32,
    /// What the function behind the last cold entry answered
    /// (`crate::cold_entry`). The entry writes it and the compiled code that
    /// called the entry reads it straight after, so it holds nothing between
    /// calls and a collection does not look at it.
    pub cold_answer: u64,
    /// The node's word that holds where the atom key hashes begin, which
    /// compiled code reads to hash an atom key without a call.
    pub atom_key_hashes: *const *const u64,
    /// The node's word that holds where the atom name prefixes begin, which
    /// compiled code reads to order two atoms without a call.
    pub atom_name_prefixes: *const *const u64,
    /// The handlers a raise can reach, innermost on top. See [`HandlerStack`].
    pub handlers: HandlerStack,
    pub pid: PidId,
    /// Whether the code running must unwind to the quantum entry: the process
    /// ended, or a raise delivered a handler. Compiled code reads only this
    /// word after a call that may raise; it is `has_ended() ||
    /// delivered.is_some()`, kept so by `end_with`, `deliver_handler` and
    /// `run_quantum`.
    pub unwinding: bool,
    pub state: ProcessState,
    /// Compact reason bits pending for the next scheduler boundary. A yielding
    /// back edge sets the reduction bit, and the boundary consumes it via
    /// `finish_yield_report` and `end_quantum`. Collection timing is
    /// decided by the heap, not here: collection has no authority to force a
    /// scheduler yield. See `YIELD_REASON_*`.
    pub yield_reasons: u8,
    /// Which kind of ending `exit_reason` is, as the exit event names it.
    pub exit_class: ExitClass,
    /// Whether `exit_reason` is an error's reason the process has not yet
    /// ended with: the fallback handler is running to word the error, and
    /// `fz_end_uncaught` ends the process from that reason.
    pub fallback_running: bool,
    /// Whether an exit signal to this process becomes the message
    /// `{:EXIT, from, reason}` instead of ending it (`Process.flag(:trap_exit, _)`).
    /// `:kill` ends it either way.
    pub trap_exit: bool,
    /// Execution-context dispatch table for this task: scheduler services and
    /// output context, reached explicitly by BIFs instead of through
    /// thread-local singletons. Set by the owning scheduler (JIT
    /// `Runtime`, interpreter, or AOT shim) at each quantum entry; the pointee
    /// outlives any FFI call made under this process. Null until a scheduler
    /// installs one. The spawn/send/fault/timer/output BIFs dispatch
    /// through it, so two schedulers can be live at once.
    pub ctx: *mut ExecCtx,
    /// Node-global state shared by every Process in this execution context:
    /// the atom table and the per-fn frame-size table. Cloned (`Rc`) into each
    /// process, so spawn is a pointer copy, not a table copy. The atom table is
    /// shared and append-only across the context's processes — runtime atom
    /// interning is visible to every process, like the BEAM's node-global table.
    pub node: Rc<Node>,
    /// The one re-entry verb: a `(self)`-callable closure the scheduler
    /// resumes via the single `fz_resume` shim. It is either a continuation
    /// (halt continuation baked into its captures, from a receive hit or
    /// mid-flight yield) or a fresh-task entry thunk (capturing the inner
    /// entry closure; the thunk supplies the halt continuation and enters it
    /// on first resume). `None` means no work is queued.
    pub runnable: Option<ClosureRef>,
    /// The machine-stack address at which the running quantum began; 0 when no
    /// quantum is running. A raise measures its depth against it.
    pub stack_base: usize,
    /// The frames of this process's pending calls, which compiled code pushes
    /// and pops through the region's `top` word. See [`Region`].
    pub region: Region,
    pub mailbox: Mailbox,
    pub heap: Heap,
    /// The park record and the queue of gifts other processes made for this
    /// one, reachable only through its borrow.
    pub delivery: DeliveryCell,
    /// Why the process ended, once something ended it other than its function
    /// returning: the value Elixir gives an exit signal as its reason. A
    /// return leaves it empty until the scheduler's exit step settles it as
    /// `:normal` (`settle_exit_reason`). A collection forwards it.
    pub exit_reason: Option<Stored>,
    pub halt_value: i64,
    /// A raise waiting for the interpreter's handler frame. Set by `fz_panic`
    /// when the innermost handler is the interpreter's; the interpreter takes
    /// it when the panicking extern returns.
    pub raised: Option<Box<Raised>>,
    /// The monitors this process holds and the monitors on it, allocated when
    /// the first one is made. See [`Relations`].
    pub relations: Option<Box<Relations>>,
    /// What this life has counted about itself. See [`LifeCounters`].
    pub counters: LifeCounters,
    /// The compiled handler a raise just delivered: the materialized handler
    /// template, applied to `(kind, value, name)`. Unlike `runnable`, which
    /// means "queued for the scheduler", this slot is only ever filled while a
    /// quantum is unwinding to its entry; `run_quantum` resumes it before the
    /// quantum ends.
    pub delivered: Option<ClosureRef>,
}
}

/// What one life of a process counts about itself, for its exit event and
/// `Process.stats`. A new life starts every count at zero.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct LifeCounters {
    /// Cumulative raises this process delivered to a handler rather than
    /// failing on.
    pub raises_delivered: u64,

    /// Cumulative compiled-code mid-flight yields for this process. Each
    /// increment means native code built a scheduler-owned continuation
    /// closure and returned to the scheduler through `fz_yield_mid_flight_report`.
    pub scheduler_yields: u64,

    /// Cumulative reductions charged to this process.
    pub reductions_executed: u64,

    /// Cumulative yields caused by ordinary reduction-budget exhaustion.
    pub reduction_yields: u64,

    /// Cumulative quanta that ended with the process parked on a receive.
    pub parks: u64,

    /// Cumulative resource destructors the scheduler dispatched for this
    /// process, after collections and at exit.
    pub dtors_dispatched: u64,

    /// Heap margin sampled before the compiled yield slow path starts building
    /// its scheduler continuation. Zero means no active sample.
    pub pending_yield_continuation_margin_before_bytes: u64,

    /// Largest scheduler continuation allocation window observed at a
    /// mid-flight yield. This includes the closure and the
    /// materialized continuation state when the compiled slow path provides a
    /// begin sample.
    pub max_yield_continuation_bytes: u64,

    /// Lowest remaining in-block heap margin immediately before observed
    /// continuation materialization. Zero means no sample yet.
    pub min_yield_continuation_margin_before_bytes: u64,

    /// Lowest remaining in-block heap margin immediately after observed
    /// continuation materialization. Zero means no sample yet.
    pub min_yield_continuation_margin_after_bytes: u64,
}

/// The capacity of the first heap block of every new process: enough for a
/// process that receives a message or two and returns, and a block of its own
/// size in the pool's small classes.
pub const FIRST_BLOCK_BYTES: usize = 256;

/// The identifier a process table hands out at spawn: a slot and the
/// generation of that slot's occupant, packed in a `u32` (see
/// [`crate::proc_table`]). A pid names one process, never a later occupant of
/// its slot.
pub type PidId = u32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProcessState {
    /// Created and not yet queued.
    New,
    /// In the run queue. Only `SchedulingCore::make_runnable` writes this, so
    /// a process is queued exactly when it is Ready.
    Ready,
    /// Installed on a worker, executing a quantum.
    Running,
    /// Off the run queue, waiting to be made runnable: a receive that found no
    /// message, or a process kept alive between entries.
    Blocked,
    /// Halted; halt_value is final. Never runs again.
    Exited,
}

/// The receive-wait snapshot a parked process carries. This is the
/// scheduler-facing name for the receive-matching record; the matcher,
/// pinned values, clause bodies, and after-timer continuation all live on it.
pub type WaitState = ParkRecord;

/// A `(self)`-callable closure the scheduler can resume through the `fz_resume`
/// shim. It is a closure ref, so a closure the program ships as read-only data
/// keeps its literal bit. A `ClosureRef` always names a real closure to run,
/// so its word is never zero and an `Option<ClosureRef>` is one word that is
/// zero when empty: compiled code reads that word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosureRef(NonZeroU64);

impl ClosureRef {
    pub fn new(closure: AnyValueRef) -> Self {
        closure.closure_addr().expect("a runnable closure is a closure ref");
        assert!(
            !closure.is_empty_list() && !closure.addr().is_null(),
            "a runnable closure is not null"
        );
        Self(NonZeroU64::new(closure.raw_word()).expect("a closure ref word is not zero"))
    }

    pub fn as_ref(self) -> AnyValueRef {
        AnyValueRef::from_raw_word(self.0.get()).expect("a ClosureRef holds a valid ref word")
    }

    /// Forward the closure a collection moves, in place.
    fn forward(&mut self, forwarder: &mut RootForwarder<'_, '_>) {
        let mut closure = self.as_ref();
        forwarder.forward(&mut closure);
        *self = Self::new(closure);
    }
}

/// The references a process holds into its heap, in the order a collection
/// forwards them.
struct ProcessRoots<'a, T: Roots + ?Sized> {
    runnable: &'a mut Option<ClosureRef>,
    park_frame: Option<&'a mut AnyValueRef>,
    delivered: &'a mut Option<ClosureRef>,
    handlers: &'a mut HandlerStack,
    region: &'a Region,
    exit_reason: &'a mut Option<Stored>,
    transient: &'a mut T,
}

impl<T: Roots + ?Sized> Roots for ProcessRoots<'_, T> {
    fn forward_into(&mut self, forwarder: &mut RootForwarder<'_, '_>) {
        if let Some(closure) = self.runnable {
            closure.forward(forwarder);
        }
        if let Some(frame) = &mut self.park_frame {
            forwarder.forward(frame);
        }
        if let Some(closure) = self.delivered {
            closure.forward(forwarder);
        }
        self.handlers.for_each_edge(|edge| match edge {
            ContinuationEdge::Ref(slot) => unsafe { forwarder.forward_ref_word(slot) },
            ContinuationEdge::Pair(slot, kind) => unsafe { forwarder.forward_slot(slot, kind) },
        });
        // SAFETY: the region's live extents hold whole frames, which compiled code and the runtime wrote in full.
        let walk = unsafe {
            self.region.walk_frames(forwarder.generation(), |frame| {
                continuation_for_each_edge(frame, |edge| match edge {
                    ContinuationEdge::Ref(slot) => forwarder.forward_ref_word(slot),
                    ContinuationEdge::Pair(slot, kind) => forwarder.forward_slot(slot, kind),
                })
            })
        };
        forwarder.frames_walked(walk);
        if let Some(stored) = self.exit_reason {
            let kind = ValueKind::new(stored.kind as u8).expect("an exit reason is a value");
            unsafe { forwarder.forward_slot(&mut stored.word, kind) };
        }
        self.transient.forward_into(forwarder);
    }

    fn live_bytes_outside_heap(&self) -> usize {
        self.region.live_bytes()
    }
}

/// The program's bottom handler, which a process that has none of its own is
/// delivered: the handler its first process runs under.
pub enum Fallback {
    /// A copy of the compiled handler's record image, with the continuation
    /// it would return to cleared: the handler never returns. The words are
    /// 16-aligned like a heap object.
    Compiled(Box<[u128]>),
    /// The interpreter holds the handler as a frame, which it keeps itself.
    Interpreter,
}

/// How a process ended, as the exit event names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitClass {
    /// The function returned, or the process exited with `:normal`.
    Normal,
    /// The process exited with `:shutdown` or `{:shutdown, _}`.
    Shutdown,
    /// An error nothing caught.
    Error,
    /// A throw nothing caught.
    Throw,
    /// An exit with any other reason.
    Exit,
    /// Ended by an exit signal of `:kill`; the reason is `:killed`.
    Killed,
}

impl ExitClass {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Normal => "normal",
            Self::Shutdown => "shutdown",
            Self::Error => "error",
            Self::Throw => "throw",
            Self::Exit => "exit",
            Self::Killed => "killed",
        }
    }
}

/// A raise delivered to an interpreter handler, as the four values every
/// handler receives: the kind atom, the raised value, the exception's name
/// atom (`nil` when the value is not an exception), and the reason a `catch`
/// binds, which is the raised value itself when the raise declares none, each
/// as its word and kind. A raise is not a collector root: it is taken at once, so a collection
/// never finds one pending.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Raised {
    pub kind: Stored,
    pub value: Stored,
    pub name: Stored,
    pub reason: Stored,
}

/// The node-global atom table: text↔id, append-only. Seeded from a module's
/// compile-time atoms (ids 0..N, dense) and grown by runtime interning.
///
/// Atoms are integers once interned; the table is touched only at the
/// text↔index boundary (interning a new atom, rendering one to text). It keeps
/// both directions so each is O(1): `by_id` for id→text (dense `Vec`, since
/// atoms are append-only with no gaps — the next id is just `by_id.len()`),
/// and `by_name` for text→id so interning is a hash lookup, not a scan. The
/// BEAM shape (index array + interning hash table), scaled to one node.
///
/// Each atom also keeps the hash of its name, computed once when the atom is
/// interned. A term hash reads it, so it depends on the name and never on the
/// id, which follows the order atoms happened to be interned in.
///
/// Each atom keeps the first eight bytes of its name too, as a word. Atoms
/// order by name, and for most pairs that word settles the order without
/// either name being read.
pub struct AtomTable {
    by_id: Vec<AtomName>,
    key_hashes: Vec<u64>,
    name_prefixes: Vec<u64>,
    by_name: HashMap<AtomName, u32>,
    /// Where `key_hashes` begins, kept current as it grows. Compiled code
    /// reads an atom's key hash through this word (`Process::atom_key_hashes`),
    /// which stays where it is for the life of the node.
    key_hashes_at: *const u64,
    /// Where `name_prefixes` begins, kept current as it grows. Compiled code
    /// reads an atom's name prefix through this word
    /// (`Process::atom_name_prefixes`), which stays where it is for the life
    /// of the node.
    name_prefixes_at: *const u64,
}

/// The first eight bytes of a name as one big-endian word, a shorter name
/// padded with zeros. Two prefixes that differ order as their names do.
fn name_prefix(name: &str) -> u64 {
    let mut prefix = [0u8; 8];
    let taken = name.len().min(8);
    prefix[..taken].copy_from_slice(&name.as_bytes()[..taken]);
    u64::from_be_bytes(prefix)
}

/// An atom's text, shared by every owner of the name: a module's atom list,
/// the node's table and a reader holding it all point at one allocation.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AtomName(Arc<str>);

impl AtomName {
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::borrow::Borrow<str> for AtomName {
    fn borrow(&self) -> &str {
        &self.0
    }
}

impl From<&str> for AtomName {
    fn from(name: &str) -> Self {
        Self(Arc::from(name))
    }
}

impl std::ops::Deref for AtomName {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl PartialEq<str> for AtomName {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for AtomName {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl std::fmt::Display for AtomName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_str().fmt(f)
    }
}

impl std::fmt::Debug for AtomName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_str(), f)
    }
}

impl AtomTable {
    pub fn new(names: Vec<AtomName>) -> Self {
        let mut table = Self {
            by_id: Vec::with_capacity(names.len()),
            key_hashes: Vec::with_capacity(names.len()),
            name_prefixes: Vec::with_capacity(names.len()),
            by_name: HashMap::with_capacity(names.len()),
            key_hashes_at: std::ptr::null(),
            name_prefixes_at: std::ptr::null(),
        };
        for name in names {
            table.append(name);
        }
        table
    }

    /// Return the atom's id, allocating a fresh one (the next dense index) if
    /// the name is new. O(1).
    pub fn intern(&mut self, name: &str) -> u32 {
        match self.id_of(name) {
            Some(id) => id,
            None => self.append(AtomName::from(name)),
        }
    }

    /// Like `intern`, for a name already shared with another owner: a new name
    /// is appended as that same allocation.
    pub fn intern_shared(&mut self, name: &AtomName) -> u32 {
        match self.id_of(name) {
            Some(id) => id,
            None => self.append(name.clone()),
        }
    }

    fn append(&mut self, name: AtomName) -> u32 {
        let id = self.by_id.len() as u32;
        self.key_hashes.push(atom_key_hash(&name));
        self.key_hashes_at = self.key_hashes.as_ptr();
        self.name_prefixes.push(name_prefix(&name));
        self.name_prefixes_at = self.name_prefixes.as_ptr();
        self.by_id.push(name.clone());
        self.by_name.insert(name, id);
        id
    }

    /// The atom's id, or `None` if the name was never interned. O(1).
    fn id_of(&self, name: &str) -> Option<u32> {
        self.by_name.get(name).copied()
    }

    /// The atom's text, or `None` if `id` is out of range. O(1).
    pub fn name(&self, id: u32) -> Option<&AtomName> {
        self.by_id.get(id as usize)
    }

    /// The atom's key hash, or `None` if `id` is out of range. O(1).
    pub fn key_hash(&self, id: u32) -> Option<u64> {
        self.key_hashes.get(id as usize).copied()
    }
}

/// Node-global state shared by every Process in one execution context — a JIT
/// `Runtime`/`CompiledModule`, an interpreter instance, or an AOT run. The
/// smallest shared home a process points at; today it owns the atom table and
/// the closure denotations. Seeded from the linked module's compile-time
/// data and shared by `Rc` clone, so spawning a process copies a pointer rather
/// than cloning the tables. The obvious accretion point for later node-global
/// state (schemas, loaded code, pid allocation).
pub struct Node {
    /// The node-global atom table. Shared and append-only across the context's
    /// processes, so a runtime-interned atom has the same id in every process —
    /// the BEAM's node-global atom table, scaled to one execution context.
    /// Reached through `intern_atom` / `atom_name`, never
    /// directly, so the interior mutability stays an implementation detail.
    atoms: RefCell<AtomTable>,
    closure_denotations: RefCell<HashMap<ClosureDenotationId, ClosureOrigin>>,
    static_closures: RefCell<HashMap<StaticClosureKey, Box<StaticClosure>>>,
    static_bitstrings: RefCell<HashMap<StaticBitstringKey, Box<[StaticObjectChunk]>>>,
    /// The allocation and reuse sites of the module the node runs, once it
    /// is loaded.
    sites: RefCell<Option<SiteTable>>,
    /// Each named struct schema read as a map in this node's atoms, indexed
    /// by schema id.
    struct_readings: crate::heap::StructReadings,
    /// The counters the program counts. Fixed when the node is built.
    counting: Counting,
    /// What the runtime's own allocation sites have placed for the program,
    /// counted only while `counting` has memory on.
    pub runtime_allocs: RuntimeAllocCounts,
    /// The id of `:normal`, the reason a process that returns ends with;
    /// interned when the node is built so that no ending interns it.
    normal_atom: u32,
    /// The handler a process with none of its own is delivered, once the
    /// program has registered one.
    fallback: RefCell<Option<Fallback>>,
}

/// A bitstring literal's bytes and bit length; one object exists per key.
type StaticBitstringKey = (Box<[u8]>, u64);

/// Sixteen bytes of a read-only object the node owns, 16-aligned like a heap
/// object.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct StaticObjectChunk([u8; 16]);

/// What a zero-capture closure's header and code word say; one object exists
/// per key.
type StaticClosureKey = (ClosureDenotationId, u16, u64);

/// A zero-capture closure outside every process heap: the header word and the
/// code word, the whole of a heap closure with no captures. 16-aligned like a
/// heap object.
#[repr(C, align(16))]
struct StaticClosure([u64; 2]);

/// What the node keeps for a closure's denotation: its source origin, and the
/// hash of that origin, computed once at registration.
struct ClosureOrigin {
    origin: Arc<FunctionDenotation>,
    hash: u64,
}

impl Node {
    pub fn new(atoms: Vec<AtomName>) -> Self {
        let mut table = AtomTable::new(atoms);
        let normal_atom = table.intern("normal");
        Self {
            atoms: RefCell::new(table),
            normal_atom,
            closure_denotations: RefCell::new(HashMap::new()),
            static_closures: RefCell::new(HashMap::new()),
            static_bitstrings: RefCell::new(HashMap::new()),
            sites: RefCell::new(None),
            struct_readings: Default::default(),
            counting: Counting::NONE,
            runtime_allocs: RuntimeAllocCounts::default(),
            fallback: RefCell::new(None),
        }
    }

    /// This node counting what `counting` names.
    pub fn with_counting(mut self, counting: Counting) -> Self {
        self.counting = counting;
        self
    }

    /// The counters the node's program counts.
    #[inline]
    pub fn counted(&self) -> Counting {
        self.counting
    }

    pub fn normal_atom(&self) -> u32 {
        self.normal_atom
    }

    /// Register the handler a process with none of its own is delivered: the
    /// program's bottom handler. A program registers one, once.
    pub fn register_fallback(&self, fallback: Fallback) {
        let previous = self.fallback.borrow_mut().replace(fallback);
        assert!(previous.is_none(), "a node's fallback handler is registered once");
    }

    pub fn has_fallback(&self) -> bool {
        self.fallback.borrow().is_some()
    }

    /// The registered compiled handler's image, a closure whose captures are
    /// the ones a handler record holds, or `None` when the program is
    /// interpreted or registered none.
    pub fn fallback_image(&self) -> Option<*mut u8> {
        match self.fallback.borrow_mut().as_mut() {
            Some(Fallback::Compiled(image)) => Some(image.as_mut_ptr() as *mut u8),
            _ => None,
        }
    }

    /// Reads each named schema `schemas` has registered since the last call,
    /// so a struct of it answers map questions. The node and its registry are
    /// a pair: a node reads one registry.
    pub fn read_struct_schemas(&self, schemas: &SchemaRegistry) {
        self.struct_readings.read_registered(self, schemas);
    }

    pub(crate) fn struct_readings(&self) -> &crate::heap::StructReadings {
        &self.struct_readings
    }

    /// Name the loaded module's sites. A module is loaded once.
    pub fn register_sites(&self, sites: SiteTable) {
        let previous = self.sites.borrow_mut().replace(sites);
        assert!(previous.is_none(), "a node's sites are registered once");
    }

    /// Count one outcome at reuse site number `site` of the sites the node
    /// owns the counters of, when the program counts memory.
    pub fn count_reuse(&self, site: usize, hit: bool) {
        if self.counting.memory() {
            self.sites
                .borrow()
                .as_ref()
                .expect("a counting node has its sites")
                .count_reuse(site, hit);
        }
    }

    /// Every site that has placed an object, compiled and runtime, with what
    /// it placed. A program that does not count memory has none.
    pub fn alloc_site_counts(&self) -> Vec<AllocSiteCount> {
        if !self.counting.memory() {
            return Vec::new();
        }
        let sites = self.sites.borrow();
        let compiled = sites
            .iter()
            .flat_map(SiteTable::allocations)
            .map(|(site, allocs)| AllocSiteCount {
                function: site.function.clone(),
                kind: site.kind,
                placed: AllocStat {
                    allocs,
                    bytes: allocs * u64::from(site.bytes),
                },
            });
        let runtime = self.runtime_allocs.counted().map(|(site, placed)| AllocSiteCount {
            function: site.function().to_owned(),
            kind: site.kind(),
            placed,
        });
        compiled
            .chain(runtime)
            .filter(|count| count.placed.allocs > 0)
            .collect()
    }

    /// What every process of the program has allocated: the sum over each
    /// site's count and bytes, by kind. A program that does not count memory
    /// has no sites to sum, and a reader that shows the figure checks
    /// [`Node::counted`] first.
    pub fn alloc_stats(&self) -> HeapAllocStats {
        let mut stats = HeapAllocStats::default();
        for site in self.alloc_site_counts() {
            stats.add(site.kind, site.placed);
        }
        stats
    }

    /// Every site that has reused or replaced an object with what it did. A
    /// program that does not count memory has none.
    pub fn reuse_site_counts(&self) -> Vec<ReuseSiteCount> {
        if !self.counting.memory() {
            return Vec::new();
        }
        self.sites
            .borrow()
            .iter()
            .flat_map(SiteTable::reuses)
            .map(|(site, reused)| ReuseSiteCount {
                function: site.function.clone(),
                kind: site.kind,
                reused,
            })
            .filter(|count| count.reused.attempts() > 0)
            .collect()
    }

    /// What every process of the program has reused or replaced at the sites
    /// of `kind`.
    pub fn reuse_stats(&self, kind: ReuseKind) -> ReuseStat {
        let mut stat = ReuseStat::default();
        for site in self.reuse_site_counts().iter().filter(|site| site.kind == kind) {
            stat.add(site.reused);
        }
        stat
    }

    /// What every process of the program has reused or replaced, for lists
    /// and for structs. Tuple copies count with the structs.
    pub fn retention_stats(&self) -> Retention {
        Retention::sum(&self.reuse_site_counts())
    }

    /// The tables a bare `Process::new` carries: the atoms every linked
    /// program seeds first, and no code.
    pub fn empty() -> Self {
        Self::new(["nil", "true", "false"].map(AtomName::from).to_vec())
    }

    pub fn register_closure_denotation(&self, id: ClosureDenotationId, origin: Arc<FunctionDenotation>) {
        id.user_index();
        let mut origins = self.closure_denotations.borrow_mut();
        match origins.entry(id) {
            std::collections::hash_map::Entry::Occupied(existing) => {
                if !Arc::ptr_eq(&existing.get().origin, &origin) {
                    assert_eq!(
                        &existing.get().origin,
                        &origin,
                        "closure source denotations are immutable"
                    );
                }
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                let hash = origin.semantic_hash();
                entry.insert(ClosureOrigin { origin, hash });
            }
        }
    }

    pub fn compare_closure_denotations(&self, left: ClosureDenotationId, right: ClosureDenotationId) -> Ordering {
        left.user_index();
        right.user_index();
        let origins = self.closure_denotations.borrow();
        let left = &origins
            .get(&left)
            .expect("published closure must have a source denotation")
            .origin;
        let right = &origins
            .get(&right)
            .expect("published closure must have a source denotation")
            .origin;
        if Arc::ptr_eq(left, right) {
            Ordering::Equal
        } else {
            left.semantic_cmp(right)
        }
    }

    /// The hash of a closure's source denotation: equal for every id whose
    /// denotations compare equal, and read from the table, not recomputed.
    pub fn closure_denotation_hash(&self, id: ClosureDenotationId) -> u64 {
        id.user_index();
        self.closure_denotations
            .borrow()
            .get(&id)
            .expect("published closure must have a source denotation")
            .hash
    }

    /// The module atom and the name of the function a closure was made from,
    /// when it is a named function in a module: what `&Mod.fun/arity` spells.
    /// A lambda and a function outside every module have no such spelling.
    pub fn closure_module_and_name(&self, id: ClosureDenotationId) -> Option<(String, String)> {
        id.user_index();
        let origins = self.closure_denotations.borrow();
        let denotation = &origins
            .get(&id)
            .expect("published closure must have a source denotation")
            .origin;
        if denotation.is_generated() {
            return None;
        }
        let (module, name) = denotation.elixir_module_and_name();
        Some((module?, name))
    }

    #[cfg(test)]
    pub(crate) fn closure_denotation(&self, id: ClosureDenotationId) -> Arc<FunctionDenotation> {
        Arc::clone(
            &self
                .closure_denotations
                .borrow()
                .get(&id)
                .expect("registered denotation")
                .origin,
        )
    }

    /// The one read-only closure with no captures that carries `code_word` as
    /// its code, under `denotation` and `arity`. It lives as long as the node,
    /// outside every process heap, and its ref carries the literal bit: a
    /// collection leaves it in place and a deep copy shares it. Asking again
    /// returns the same ref.
    pub fn static_closure(&self, denotation: ClosureDenotationId, arity: u16, code_word: u64) -> AnyValueRef {
        let mut table = self.static_closures.borrow_mut();
        let object = table.entry((denotation, arity, code_word)).or_insert_with(|| {
            let mut object = Box::new(StaticClosure([0; 2]));
            object.0[0] = closure_header_word(denotation, 0, 0, arity);
            object.0[1] = code_word;
            object
        });
        let addr = &mut object.0 as *mut [u64; 2] as *mut u8;
        AnyValueRef::from_heap_object(ValueKind::CLOSURE, addr)
            .expect("a boxed object has an address")
            .literal()
    }

    /// The one read-only bitstring holding `bytes` as `bit_len` bits. Like a
    /// static closure it lives as long as the node, outside every process
    /// heap, and its ref carries the literal bit. Asking again returns the
    /// same ref.
    pub fn static_bitstring(&self, bytes: &[u8], bit_len: u64) -> AnyValueRef {
        let mut table = self.static_bitstrings.borrow_mut();
        let object = table.entry((bytes.into(), bit_len)).or_insert_with(|| {
            bitstring_object_image(bytes, bit_len)
                .as_chunks::<16>()
                .0
                .iter()
                .map(|chunk| StaticObjectChunk(*chunk))
                .collect()
        });
        AnyValueRef::from_heap_object(ValueKind::BITSTRING, object.as_mut_ptr().cast())
            .expect("a boxed object has an address")
            .literal()
    }

    /// Intern an atom into the node-global table, returning its id.
    pub fn intern_atom(&self, name: &str) -> u32 {
        self.atoms.borrow_mut().intern(name)
    }

    /// The atom's text, or `None` if `id` is unknown.
    pub fn atom_name(&self, id: u32) -> Option<AtomName> {
        self.atoms.borrow().name(id).cloned()
    }

    /// Intern a name its caller already shares: a new atom keeps that
    /// allocation instead of copying the text.
    pub fn intern_shared_atom(&self, name: &AtomName) -> u32 {
        self.atoms.borrow_mut().intern_shared(name)
    }

    /// The atom's key hash, kept in the table since the atom was interned.
    /// Published values always name registered atoms.
    pub fn atom_key_hash(&self, id: u32) -> u64 {
        debug_assert!(
            self.atoms.borrow().key_hash(id).is_some(),
            "published atom must be registered"
        );
        // SAFETY: the word at `atom_key_hashes_at` is where the hashes begin,
        // and a published atom's id is in the table.
        unsafe { *(*self.atom_key_hashes_at()).add(id as usize) }
    }

    /// The word that holds where the atom key hashes begin. It stays where it
    /// is while the node lives, as the hashes move when the table grows.
    fn atom_key_hashes_at(&self) -> *const *const u64 {
        unsafe { &raw const (*self.atoms.as_ptr()).key_hashes_at }
    }

    /// The word that holds where the atom name prefixes begin. It stays where
    /// it is while the node lives, as the prefixes move when the table grows.
    fn atom_name_prefixes_at(&self) -> *const *const u64 {
        unsafe { &raw const (*self.atoms.as_ptr()).name_prefixes_at }
    }

    /// Every atom's name in id order, shared with the table.
    pub fn atom_names(&self) -> Vec<AtomName> {
        self.atoms.borrow().by_id.clone()
    }

    /// Order two atoms by their names, the same atom being equal to itself
    /// without a lookup.
    pub fn cmp_atom_ids(&self, left_id: u32, right_id: u32) -> Ordering {
        if left_id == right_id {
            return Ordering::Equal;
        }
        self.cmp_atom_names(left_id, right_id)
    }

    /// The first eight bytes of the atom's name as one big-endian word, which
    /// orders two atoms whose prefixes differ as their names do.
    pub fn atom_name_prefix(&self, id: u32) -> u64 {
        *self
            .atoms
            .borrow()
            .name_prefixes
            .get(id as usize)
            .expect("published atom must be registered")
    }

    /// Order two atoms by their names. The stored name prefixes settle most
    /// pairs; the names are read only when the prefixes agree. Published
    /// values always name registered atoms.
    pub fn cmp_atom_names(&self, left_id: u32, right_id: u32) -> Ordering {
        let atoms = self.atoms.borrow();
        let prefix = |id: u32| {
            *atoms
                .name_prefixes
                .get(id as usize)
                .expect("published atom must be registered")
        };
        prefix(left_id)
            .cmp(&prefix(right_id))
            .then_with(|| atoms.by_id[left_id as usize].cmp(&atoms.by_id[right_id as usize]))
    }
}

impl Process {
    /// A process on a fresh shell. Builds the heap and field defaults.
    /// Per-spawn scheduler state (run state, mailbox, pending entries) stays
    /// at defaults for the spawner to set.
    pub fn with_node(
        node: Rc<Node>,
        schemas: Rc<RefCell<SchemaRegistry>>,
        pid: PidId,
        reductions_per_quantum: i32,
    ) -> Self {
        Self::fresh(node, schemas, pid, reductions_per_quantum)
    }

    /// Begin a new life on this shell: every field is what a fresh process
    /// has, and the shell's gift queue, mailbox and handler stack stay where
    /// they are, emptied, with the capacity they grew. Reuse names every other
    /// field of a fresh process, so a field added to the process is set the
    /// same way by construction and by reuse or the build fails.
    pub fn reuse(
        &mut self,
        node: Rc<Node>,
        schemas: Rc<RefCell<SchemaRegistry>>,
        pid: PidId,
        reductions_per_quantum: i32,
    ) {
        let Self {
            delivery: _,
            mailbox: _,
            handlers: _,
            heap: slot_heap,
            ctx: slot_ctx,
            halt_value: slot_halt_value,
            cold_answer: _,
            unwinding: slot_unwinding,
            exit_reason: slot_exit_reason,
            exit_class: slot_exit_class,
            fallback_running: slot_fallback_running,
            relations: slot_relations,
            trap_exit: slot_trap_exit,
            atom_key_hashes: slot_atom_key_hashes,
            atom_name_prefixes: slot_atom_name_prefixes,
            node: slot_node,
            pid: slot_pid,
            state: slot_state,
            runnable: slot_runnable,
            delivered: slot_delivered,
            raised: slot_raised,
            stack_base: slot_stack_base,
            region: _,
            counters: slot_counters,
            reductions_remaining: slot_reductions_remaining,
            reductions_per_quantum: slot_reductions_per_quantum,
            yield_reasons: slot_yield_reasons,
        } = self;
        *slot_heap = Heap::with_node(FIRST_BLOCK_BYTES, schemas, Rc::clone(&node));
        *slot_ctx = null_mut();
        *slot_halt_value = 0;
        *slot_unwinding = false;
        *slot_exit_reason = None;
        *slot_exit_class = ExitClass::Normal;
        *slot_fallback_running = false;
        *slot_relations = None;
        *slot_trap_exit = false;
        *slot_atom_key_hashes = node.atom_key_hashes_at();
        *slot_atom_name_prefixes = node.atom_name_prefixes_at();
        *slot_pid = pid;
        *slot_state = ProcessState::New;
        *slot_runnable = None;
        *slot_delivered = None;
        *slot_raised = None;
        *slot_stack_base = 0;
        *slot_counters = LifeCounters::default();
        *slot_reductions_remaining = reductions_per_quantum;
        *slot_reductions_per_quantum = reductions_per_quantum;
        *slot_yield_reasons = 0;
        *slot_node = node;
    }

    /// End this life while its heap is hot: every heap block returns to the
    /// pool, the off-heap chain is released, and the queued gifts, the
    /// mailbox and the handlers are dropped. The buffers that held them keep
    /// their capacity for the next life. Nothing of the process is read after
    /// this but what [`Process::reuse`] overwrites.
    pub fn vacate(&mut self) {
        self.delivery.get_mut().clear();
        self.mailbox.clear();
        self.handlers.clear();
        self.relations = None;
        self.region.retire();
        self.heap.release_all();
    }

    fn fresh(node: Rc<Node>, schemas: Rc<RefCell<SchemaRegistry>>, pid: PidId, reductions_per_quantum: i32) -> Self {
        Self {
            // A new process's tip is `FIRST_BLOCK_BYTES`, below the pool's table. Each
            // collection installs a tip sized to the young budget, which
            // follows the bytes the heap holds, up or down (`Heap::should_gc`).
            delivery: DeliveryCell::default(),
            heap: Heap::with_node(FIRST_BLOCK_BYTES, schemas, Rc::clone(&node)),
            ctx: null_mut(),
            halt_value: 0,
            cold_answer: 0,
            unwinding: false,
            exit_reason: None,
            exit_class: ExitClass::Normal,
            fallback_running: false,
            trap_exit: false,
            relations: None,
            atom_key_hashes: node.atom_key_hashes_at(),
            atom_name_prefixes: node.atom_name_prefixes_at(),
            node,
            pid,
            state: ProcessState::New,
            mailbox: Mailbox::default(),
            runnable: None,
            delivered: None,
            handlers: HandlerStack::default(),
            raised: None,
            stack_base: 0,
            region: Region::new(),
            counters: LifeCounters::default(),
            reductions_remaining: reductions_per_quantum,
            reductions_per_quantum,
            yield_reasons: 0,
        }
    }

    /// A process on a node of its own that counts memory, so what it places is
    /// observable. Tests build one; a program's heaps and processes are made on
    /// its node.
    #[cfg(any(test, feature = "test-support"))]
    pub fn new(schemas: Rc<RefCell<SchemaRegistry>>) -> Self {
        Self::with_node(
            Rc::new(Node::empty().with_counting(Counting::MEMORY)),
            schemas,
            0,
            DEFAULT_REDUCTIONS_PER_QUANTUM,
        )
    }

    /// Clear scheduler-owned pointers before handing this process back to a
    /// non-scheduler subsystem such as the quoted-source heap.
    pub fn detach_runtime_state(&mut self) {
        self.ctx = null_mut();
    }

    /// Forget that the process ended, for a process lent to run again: a macro
    /// expansion that failed left its reason, and the next entry runs on the
    /// same process.
    pub fn forget_ending(&mut self) {
        self.exit_reason = None;
        self.exit_class = ExitClass::Normal;
        self.fallback_running = false;
        self.unwinding = false;
    }

    /// Queue a `(self)`-callable closure (continuation or entry thunk) as the
    /// next thing to resume.
    pub fn set_runnable_closure(&mut self, closure: AnyValueRef) {
        self.runnable = Some(ClosureRef::new(closure));
    }

    /// Hand a raise's materialized handler to the quantum that is unwinding
    /// from the raise.
    pub fn deliver_handler(&mut self, handler: AnyValueRef) {
        self.delivered = Some(ClosureRef::new(handler));
        self.unwinding = true;
    }

    /// End the process with `reason`, a `class` of ending: the one place a
    /// process that is not returning ends. The code running unwinds to its
    /// quantum entry and the scheduler's exit step takes it from there.
    pub fn end_with(&mut self, class: ExitClass, reason: Stored) {
        self.exit_reason = Some(reason);
        self.exit_class = class;
        self.fallback_running = false;
        self.unwinding = true;
    }

    /// Note the error no handler took: its reason waits as the exit reason
    /// while the fallback handler words it, and the process has not ended.
    pub fn pend_error(&mut self, reason: Stored) {
        self.exit_reason = Some(reason);
        self.exit_class = ExitClass::Error;
        self.fallback_running = true;
    }

    /// This process's relations, made empty on first use.
    pub fn relations_mut(&mut self) -> &mut Relations {
        self.relations.get_or_insert_with(Box::default)
    }

    /// Answer an exit signal `from` the process `from`, whose `reason` is on
    /// this process's heap: `:kill` ends the process with `:killed`; a process
    /// that traps exits is sent `{:EXIT, from, reason}`; `:normal` from another
    /// process is ignored; any other reason ends the process with it. A process
    /// ended this way runs no code of its own: no handler, no `after`, no
    /// fallback report.
    pub fn apply_exit(&mut self, from: PidId, reason: Stored) -> ExitOutcome {
        if self.is_atom(reason, "kill") {
            let killed = Stored::of(AnyValue::atom(self.node.intern_atom("killed")));
            self.end_by_signal(ExitClass::Killed, killed);
            return ExitOutcome::Ended;
        }
        self.answer_trappable_exit(from, reason, from != self.pid)
    }

    /// Answer the end of a process `from` this one is linked to, with its
    /// `reason`: as `apply_exit` does, except that `:kill` is an ordinary
    /// reason here, which a process that traps exits receives, and that
    /// `:normal` is always ignored by a process that does not trap exits.
    pub fn apply_link_exit(&mut self, from: PidId, reason: Stored) -> ExitOutcome {
        self.answer_trappable_exit(from, reason, true)
    }

    /// The answer to an exit signal that is not `:kill`: a message when the
    /// process traps exits, else `:normal` is ignored when `ignores_normal`,
    /// and any other reason ends the process.
    fn answer_trappable_exit(&mut self, from: PidId, reason: Stored, ignores_normal: bool) -> ExitOutcome {
        if self.trap_exit {
            let tag = AnyValue::atom(self.node.intern_atom("EXIT"));
            let message = self.heap.alloc_tuple(&[
                tag,
                AnyValue::Opaque(ValueKind::PID, u64::from(from)),
                reason.value("an exit signal's reason"),
            ]);
            self.push_own_message(Stored::of(message));
            ExitOutcome::Message
        } else if ignores_normal && self.is_atom(reason, "normal") {
            ExitOutcome::Ignored
        } else {
            let class = crate::failure::exit_class(self, reason.value("an exit signal's reason"));
            self.end_by_signal(class, reason);
            ExitOutcome::Ended
        }
    }

    /// Whether `value` is the atom `name`.
    pub(crate) fn is_atom(&self, value: Stored, name: &str) -> bool {
        match value.value("an exit signal's reason") {
            AnyValue::Atom(id) => self.node.atom_name(id).as_deref() == Some(name),
            _ => false,
        }
    }

    /// End the process by a signal: it never runs again, so a receive it was
    /// parked in is given up, and the timer of that receive's `after` with it.
    /// The main process is reported as Elixir's command line reports it
    /// (`failure::signalled_main_line`) and fails the program whatever the
    /// reason, so its class is never a clean ending.
    fn end_by_signal(&mut self, class: ExitClass, reason: Stored) {
        let class = match class {
            ExitClass::Normal | ExitClass::Shutdown if self.pid == MAIN_PID => ExitClass::Exit,
            other => other,
        };
        if self.pid == MAIN_PID {
            let line = crate::failure::signalled_main_line(self, reason.value("an exit signal's reason"));
            crate::failure::report(self, &line);
        }
        self.end_with(class, reason);
        let park = self.delivery.get_mut().take_park();
        if let Some(timer) = park.and_then(|park| park.after_timer_id) {
            crate::exec_ctx::timer_cancel(self, timer);
        }
    }

    /// Put `message`, which is on this process's heap, in its own mailbox as a
    /// copy in a gift segment of its own, where a receive takes it.
    pub fn push_own_message(&mut self, message: Stored) {
        let (segment, copy) = crate::sched::gift_copy_one(&mut self.heap, message);
        self.mailbox.push(copy, segment);
    }

    /// Whether the process ended: its reason is final.
    pub fn has_ended(&self) -> bool {
        self.exit_reason.is_some() && !self.fallback_running
    }

    /// Give a process that returned its reason, `:normal`. Every other ending
    /// set its reason already.
    pub fn settle_exit_reason(&mut self) {
        if self.exit_reason.is_none() {
            self.exit_reason = Some(Stored::of(AnyValue::atom(self.node.normal_atom)));
        }
    }

    /// The status the program ends with when this process is its main one:
    /// what Elixir's command line makes of the reason, 0 for `:normal`,
    /// `:shutdown` and `{:shutdown, status}`'s own status, 1 for any other.
    pub fn exit_status(&self) -> i32 {
        match self.exit_reason {
            None => 0,
            Some(reason) => crate::failure::exit_status(self, reason),
        }
    }

    /// Whether a compiled raise delivered a handler the quantum has yet to run.
    pub fn has_delivered_handler(&self) -> bool {
        self.delivered.is_some()
    }

    /// Run one quantum starting at `first`. `resume` enters a closure and
    /// returns when the code unwinds to the quantum entry: because it yielded,
    /// parked, ended, failed, or delivered a raise to a handler. Only the last
    /// continues the quantum, with the handler, at once and on the same budget;
    /// every other way out hands the process back to the scheduler. This is the
    /// one place that answers whether the quantum continues.
    pub fn run_quantum(&mut self, first: AnyValueRef, mut resume: impl FnMut(&mut Process, AnyValueRef)) {
        let stack_marker = 0u8;
        self.stack_base = &stack_marker as *const u8 as usize;
        let mut closure = first;
        loop {
            resume(self, closure);
            let delivered = self.delivered.take();
            self.unwinding = self.has_ended();
            match delivered {
                Some(handler) => closure = handler.as_ref(),
                None => break,
            }
        }
        self.stack_base = 0;
    }

    /// Take the queued runnable closure, clearing the slot.
    pub fn take_runnable_closure(&mut self) -> Option<AnyValueRef> {
        self.runnable.take().map(ClosureRef::as_ref)
    }

    /// The queued runnable closure, if any, without clearing it.
    pub fn runnable_closure(&self) -> Option<AnyValueRef> {
        self.runnable.map(ClosureRef::as_ref)
    }

    /// Whether the process ended with a status other than 0: by an error, a
    /// throw, an exit nobody shuts down, or a shutdown that names a status.
    pub fn ended_in_failure(&self) -> bool {
        self.exit_status() != 0
    }

    /// Whether a `none`-returning call has ended this process's current
    /// work: it ended, or a raise is waiting for the interpreter's handler
    /// frame or for the fallback handler's run.
    pub fn diverged(&self) -> bool {
        self.exit_reason.is_some() || self.raised.is_some()
    }

    /// Enter an interpreted `try`: the next raise reaches the interpreter's
    /// handler frame first.
    pub fn push_interpreter_handler(&mut self) {
        self.handlers.push_interpreter();
    }

    /// Leave a `try` whose body completed: its handler can no longer be
    /// reached.
    pub fn pop_handler(&mut self) {
        self.handlers.pop();
    }

    pub fn reset_reduction_budget(&mut self) {
        // Dispatch resets budget and reasons together: each quantum starts with
        // a clean slate so a reason bit cannot outlive the quantum that set it.
        self.reductions_remaining = self.reductions_per_quantum;
        self.yield_reasons = 0;
    }

    pub fn finish_yield_report(&mut self, remaining_reductions: i32, reason: u8) {
        let burned = i64::from(self.reductions_per_quantum) - i64::from(remaining_reductions);
        self.reductions_remaining = remaining_reductions;
        if burned > 0 {
            self.counters.reductions_executed = self.counters.reductions_executed.saturating_add(burned as u64);
        }
        self.yield_reasons |= reason;
        if (self.yield_reasons & YIELD_REASON_REDUCTIONS) == YIELD_REASON_REDUCTIONS {
            self.counters.reduction_yields = self.counters.reduction_yields.saturating_add(1);
        }
    }

    pub fn clear_yield_reasons(&mut self) {
        self.yield_reasons = 0;
    }

    /// How the quantum a process just ran ended: still runnable, waiting on a
    /// receive, or halted.
    pub fn quantum_end(&self) -> Disposition {
        if self.has_ended() {
            return Disposition::Exited;
        }
        match self.state {
            ProcessState::Running if self.runnable.is_some() => Disposition::Requeue,
            ProcessState::Blocked => Disposition::Parked,
            _ => Disposition::Exited,
        }
    }

    /// Collect this process's heap. The roots are everything the process
    /// holds into its heap, forwarded where they live: the runnable closure, the
    /// park record's frame, a delivered handler, the values the compiled
    /// handlers of the `try` bodies the process is inside capture, the slots of
    /// every live frame of its continuation region (which no collection moves) and the
    /// caller's `transient` values. The mailbox is not a root: its messages wait
    /// in gift segments outside the heap. Each holds its forwarded value on
    /// return, and the statistics are in the returned collection.
    ///
    /// The delivery borrow is held throughout, so a sender cannot probe the
    /// park record while its closures and pinned values move. Gifts waiting in
    /// the in-queue are not roots (see `Heap::collect`).
    pub fn collect(&mut self, transient: &mut (impl Roots + ?Sized)) -> Collected<'_> {
        let generation = self.heap.next_generation();
        self.collect_generation(generation, transient)
    }

    /// Collect `generation` of this process's heap over the roots `collect`
    /// hands over, whatever the heap would choose.
    pub(crate) fn collect_generation(
        &mut self,
        generation: Generation,
        transient: &mut (impl Roots + ?Sized),
    ) -> Collected<'_> {
        assert!(
            self.raised.is_none(),
            "a collection ran between a raise and its handler: the raised value is not a root"
        );
        let mut delivery = self.delivery.borrow_mut();
        let mut roots = ProcessRoots {
            runnable: &mut self.runnable,
            park_frame: delivery.park_mut().map(|park| &mut park.frame),
            delivered: &mut self.delivered,
            handlers: &mut self.handlers,
            region: &self.region,
            exit_reason: &mut self.exit_reason,
            transient,
        };
        self.heap.collect_generation(generation, &mut roots)
    }

    pub fn needs_boundary_gc(&self) -> bool {
        self.heap.should_gc()
    }

    /// A copy of `bytes` as a binary of `bit_len` bits on this process's heap;
    /// see [`Heap::alloc_bitstring`].
    pub fn alloc_bitstring(&mut self, bytes: &[u8], bit_len: u64) -> AnyValue {
        let value = self.heap.alloc_bitstring(bytes, bit_len);
        self.end_quantum_when_binaries_due();
        value
    }

    /// A binary of `byte_len` bytes written in place by `fill`; see
    /// [`Heap::alloc_bitstring_with`].
    pub fn alloc_bitstring_with(
        &mut self,
        byte_len: usize,
        bit_len: u64,
        fill: impl FnOnce(&mut [std::mem::MaybeUninit<u8>]),
    ) -> AnyValue {
        let value = self.heap.alloc_bitstring_with(byte_len, bit_len, fill);
        self.end_quantum_when_binaries_due();
        value
    }

    /// A window of the binary `source`; see [`Heap::slice`].
    ///
    /// # Safety
    /// As [`Heap::slice`].
    pub unsafe fn slice(&mut self, source: u64, start_bit: u64, bit_len: u64) -> AnyValue {
        let value = unsafe { self.heap.slice(source, start_bit, bit_len) };
        self.end_quantum_when_binaries_due();
        value
    }

    /// `left` followed by `right_len` bytes `fill` writes; see
    /// [`Heap::alloc_concatenation`].
    ///
    /// # Safety
    /// As [`Heap::alloc_concatenation`].
    pub unsafe fn alloc_concatenation(
        &mut self,
        left_bytes: &[u8],
        left_view: Option<crate::bits::BinView>,
        right_len: usize,
        fill: impl FnOnce(&mut [std::mem::MaybeUninit<u8>]),
    ) -> AnyValue {
        let value = unsafe { self.heap.alloc_concatenation(left_bytes, left_view, right_len, fill) };
        self.end_quantum_when_binaries_due();
        value
    }

    /// A running process reaches the end of its quantum at its next reduction
    /// check, where the boundary collects. A process that makes large binaries
    /// would otherwise keep them alive, dead or not, for the whole quantum, so
    /// the allocation that brings its binary bytes to the budget spends the
    /// rest of the quantum. Only the heap's owner can end its quantum: a
    /// message copy allocates on the receiver's heap through `Heap` and leaves
    /// the receiver's quantum alone.
    fn end_quantum_when_binaries_due(&mut self) {
        if self.heap.binary_budget.is_due() {
            self.reductions_remaining = 0;
        }
    }

    pub fn begin_yield_continuation_allocation(&mut self, margin_before: usize) {
        if !self.heap.counts_memory {
            return;
        }
        self.counters.pending_yield_continuation_margin_before_bytes = margin_before as u64;
    }

    pub fn note_yield_continuation_allocation(&mut self, bytes: usize, margin_after: usize) {
        if !self.heap.counts_memory {
            return;
        }
        let observed_bytes = bytes as u64;
        let margin_after = margin_after as u64;
        let sampled_margin_before = self.counters.pending_yield_continuation_margin_before_bytes;
        self.counters.pending_yield_continuation_margin_before_bytes = 0;
        let margin_before = if sampled_margin_before == 0 {
            margin_after.saturating_add(observed_bytes)
        } else {
            sampled_margin_before
        };
        let bytes = margin_before.saturating_sub(margin_after).max(observed_bytes);
        self.counters.max_yield_continuation_bytes = self.counters.max_yield_continuation_bytes.max(bytes);
        self.counters.min_yield_continuation_margin_before_bytes =
            min_nonzero(self.counters.min_yield_continuation_margin_before_bytes, margin_before);
        self.counters.min_yield_continuation_margin_after_bytes =
            min_nonzero(self.counters.min_yield_continuation_margin_after_bytes, margin_after);
    }
}

fn min_nonzero(current: u64, candidate: u64) -> u64 {
    if current == 0 {
        candidate
    } else {
        current.min(candidate)
    }
}

// There is no ambient current-process. Every FFI/BIF receives its `*mut Process` explicitly
// (in the pinned register for compiled code, threaded as a parameter for the
// interpreter). This is what lets two schedulers be live at once on one thread.

#[cfg(test)]
#[path = "process_test.rs"]
mod process_test;
