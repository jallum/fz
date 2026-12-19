//! Backend interpreter for compiler2 programs.

use crate::fast_hash::HashMap;
use std::cell::RefCell;
use std::rc::Rc;

use crate::compiler2::transport::BoundValue;
use fz_runtime::counting::Counting;
use fz_runtime::heap::{RootForwarder, Roots, Schema, SchemaRegistry};
use fz_runtime::proc_table::ProcTable;
use fz_runtime::process::{AtomName, DEFAULT_REDUCTIONS_PER_QUANTUM, Node, Process, ProcessState};
use fz_runtime::reuse_site::{ReuseKind, ReuseSite};
use fz_runtime::sched_core::{MAIN_PID, SchedulingCore};
use fz_runtime::site_table::{Site, SiteTable};
use fz_runtime::timer::TimerId;

mod backend;
mod binop;
mod dispatch_exec;
mod extern_call;
mod prim;
mod value;

pub(crate) use backend::{encode_macro_entry_inputs, run_backend_entry_on_process, run_backend_main};
use binop::*;
#[cfg(test)]
pub(crate) use extern_call::{
    tests_support_dtor_fired, tests_support_dtor_last_payload, tests_support_dtor_reset, tests_support_lock,
    tests_support_resolved_symbol_addr, tests_support_stored_symbols, tests_support_test_dtor_addr,
};
use prim::*;
pub(crate) use value::AnyValue;
use value::*;

struct BackendContinuation {
    executable: Rc<crate::compiler2::BackendExecutable>,
    entry: crate::compiler2::ControlEntryId,
    parked: Parked,
}

/// What a continuation keeps until it resumes.
enum Parked {
    /// The frame a returned value resumes, holding what its entry reads.
    Resume(Frame),
    /// A `try` handler: reached by a raise, never by a value; the body pops
    /// it when it completes.
    Handler(HandlerCaptures),
}

/// A `try` handler's captures. Most bodies complete without raising, so the
/// handler's frame, one slot per value of its executable, is built only when
/// a raise reaches it.
struct HandlerCaptures {
    slots: usize,
    captures: smallvec::SmallVec<[(crate::compiler2::ValueId, BackendBoundValue); 4]>,
}

impl HandlerCaptures {
    fn into_frame(self) -> Frame {
        let mut frame = Frame::sized(self.slots);
        for (id, value) in self.captures {
            frame.insert(id, value);
        }
        frame
    }
}

type BackendBoundValue = BoundValue<AnyValue>;

/// The lane words of one transported value or call, held inline up to four.
pub(crate) type Lanes = smallvec::SmallVec<[AnyValue; 4]>;

/// The values a running executable holds, one slot per value id. The slot
/// count is the lowering's value count for the executable, so every id its
/// body names is in range; an insert outside the frame panics.
///
/// The frame also lists the slots written since it was last emptied, so
/// emptying it and walking what it holds cost what it holds, not the size of
/// the function. A slot is `None` until written; a written slot stays listed
/// (`Some`) until the frame is emptied, even when its value is taken, so no id
/// is listed twice.
pub(crate) struct Frame {
    slots: Vec<Option<Option<BackendBoundValue>>>,
    /// Reserved at the slot count, so recording a write never regrows it.
    written: Vec<crate::compiler2::ValueId>,
}

impl Frame {
    pub(crate) fn sized(count: usize) -> Self {
        let mut slots = Vec::with_capacity(count);
        slots.resize_with(count, || None);
        Self {
            slots,
            written: Vec::with_capacity(count),
        }
    }

    pub(crate) fn get(&self, id: crate::compiler2::ValueId) -> Option<&BackendBoundValue> {
        self.slots.get(id.as_u32() as usize)?.as_ref()?.as_ref()
    }

    pub(crate) fn insert(&mut self, id: crate::compiler2::ValueId, value: BackendBoundValue) {
        let slots = self.slots.len();
        let slot = self
            .slots
            .get_mut(id.as_u32() as usize)
            .unwrap_or_else(|| panic!("value {id:?} is outside a frame of {slots} slots"));
        if slot.is_none() {
            self.written.push(id);
        }
        *slot = Some(Some(value));
    }

    /// Removes the value held for `id`, leaving the slot empty.
    pub(crate) fn take(&mut self, id: crate::compiler2::ValueId) -> Option<BackendBoundValue> {
        self.slots.get_mut(id.as_u32() as usize)?.as_mut()?.take()
    }

    /// Empties every written slot; answers how many slots it walked.
    pub(crate) fn clear(&mut self) -> usize {
        let walked = self.written.len();
        for id in self.written.drain(..) {
            self.slots[id.as_u32() as usize] = None;
        }
        walked
    }

    /// Visits every value the frame holds.
    pub(crate) fn for_each_value_mut(&mut self, mut visit: impl FnMut(&mut BackendBoundValue)) {
        for id in &self.written {
            if let Some(Some(value)) = &mut self.slots[id.as_u32() as usize] {
                visit(value);
            }
        }
    }
}

enum BackendResumeEntry {
    Executable {
        executable: Rc<crate::compiler2::BackendExecutable>,
        args: Lanes,
        continuations: Vec<BackendContinuation>,
    },
    Entry {
        executable: Rc<crate::compiler2::BackendExecutable>,
        entry: crate::compiler2::ControlEntryId,
        env: Frame,
        continuations: Vec<BackendContinuation>,
    },
}

struct BackendParkRecord {
    executable: Rc<crate::compiler2::BackendExecutable>,
    entry: crate::compiler2::ControlEntryId,
    env: Frame,
    continuations: Vec<BackendContinuation>,
    /// The timer that wakes this receive's `after` entry; `None` when the
    /// receive has no positive timeout.
    after_timer: Option<TimerId>,
}

/// A parked receive's heap refs are the roots a collection of the parked
/// process forwards in place: its environment's and each continuation's.
impl Roots for BackendParkRecord {
    fn forward_into(&mut self, forwarder: &mut RootForwarder<'_, '_>) {
        let mut forward = |word: &mut AnyValue| {
            if let Some(heap_ref) = word.heap_ref_mut() {
                forwarder.forward(heap_ref);
            }
            if let Some(destination) = word.destination_mut() {
                unsafe { forwarder.forward_slot(destination, fz_runtime::any_value::ValueKind::DESTINATION) };
            }
        };
        let mut visit = |value: &mut BackendBoundValue| match value {
            BoundValue::Absent => {}
            BoundValue::Runtime(word) => forward(word),
            BoundValue::Transport { lanes, .. } => lanes.iter_mut().for_each(&mut forward),
        };
        self.env.for_each_value_mut(&mut visit);
        for continuation in &mut self.continuations {
            match &mut continuation.parked {
                Parked::Resume(frame) => frame.for_each_value_mut(&mut visit),
                Parked::Handler(handler) => handler.captures.iter_mut().for_each(|(_, value)| visit(value)),
            }
        }
    }
}

/// One per interpreted run, after every process has been torn down; carries
/// the `InterpRan` counts.
pub(crate) const INTERP_RAN: [&str; 3] = ["fz", "runtime", "interp_ran"];

/// What the interpreter did over one run, across every process of the run.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct InterpRan {
    /// Control entries run.
    pub(crate) entries: u64,
    /// Executables started, extern bodies included.
    pub(crate) calls: u64,
    /// Frames built, one per clause-backed executable started.
    pub(crate) frames: u64,
    /// Frame slots a continuation's frame walked to empty what it does not
    /// keep, and a handler's frame was made with when a raise reached it.
    pub(crate) slots_emptied: u64,
}

/// The reuse sites the interpreter counts at, in the order of the site
/// numbers `LIST_REUSE_SITE` and `STRUCT_REUSE_SITE`: the runtime functions it
/// calls to rebuild a list cell and a struct.
const REUSE_SITES: [(ReuseKind, &str); 2] = [
    (ReuseKind::List, "runtime::fz_list_reuse_or_cons_parts"),
    (ReuseKind::Struct, "runtime::fz_struct_reuse_or_copy"),
];
pub(crate) const LIST_REUSE_SITE: usize = 0;
pub(crate) const STRUCT_REUSE_SITE: usize = 1;

pub(crate) struct IrInterpRuntime {
    /// Every live process by pid, and the shells of the exited ones.
    tasks: ProcTable,
    schemas: Rc<RefCell<SchemaRegistry>>,
    /// The schema id of each struct the program declares, registered at load.
    named_schema_ids: HashMap<fz_runtime::module_name::ModuleName, u32>,
    /// The run queue and timer wheel.
    core: SchedulingCore,
    backend_resume: HashMap<u32, BackendResumeEntry>,
    backend_parked: HashMap<u32, BackendParkRecord>,
    node: Rc<Node>,
    current_proc: *mut Process,
    callback_error: Option<String>,
    /// Generated trampolines for C variadic calls, built on first use. They
    /// carry the machine code the interpreter calls out through, so the
    /// runtime that hands out a trampoline owns the module it lives in.
    variadic_trampolines: Option<Box<extern_call::VariadicTrampolines>>,
    counts: InterpRan,
    /// The handler of the program's entry, which a process with none of its
    /// own is delivered: its executable and the entry that runs the handler.
    fallback: Option<(
        Rc<crate::compiler2::BackendExecutable>,
        crate::compiler2::ControlEntryId,
    )>,
}

impl IrInterpRuntime {
    pub(crate) fn fresh() -> Self {
        Self {
            tasks: ProcTable::new(),
            schemas: Rc::new(RefCell::new(SchemaRegistry::new())),
            named_schema_ids: HashMap::default(),
            core: SchedulingCore::new(),
            backend_resume: HashMap::default(),
            backend_parked: HashMap::default(),
            node: Rc::new(Node::empty()),
            current_proc: std::ptr::null_mut(),
            callback_error: None,
            variadic_trampolines: None,
            fallback: None,
            counts: InterpRan::default(),
        }
    }

    pub(crate) fn fresh_with_atoms(atom_names: Vec<AtomName>, counting: Counting) -> Self {
        let mut runtime = Self::fresh();
        runtime.node = Rc::new(Node::new(atom_names).with_counting(counting));
        if counting.memory() {
            runtime.node.register_sites(SiteTable::owning(
                REUSE_SITES
                    .map(|(kind, function)| {
                        Site::Reuse(ReuseSite {
                            kind,
                            function: function.to_owned(),
                        })
                    })
                    .to_vec(),
            ));
        }
        let user_schemas = runtime.schemas();
        let main = Process::with_node(
            Rc::clone(&runtime.node),
            user_schemas,
            MAIN_PID,
            DEFAULT_REDUCTIONS_PER_QUANTUM,
        );
        let lent = runtime
            .tasks
            .lend(Box::new(main))
            .unwrap_or_else(|full| panic!("{full}"));
        assert_eq!(lent, MAIN_PID, "the first process of a table is main");
        runtime
    }

    pub(crate) fn with_process<'a>(mut process: Process, atom_names: impl Iterator<Item = &'a AtomName>) -> Self {
        for atom in atom_names {
            process.node.intern_shared_atom(atom);
        }
        let mut runtime = Self::fresh();
        runtime.node = Rc::clone(&process.node);
        runtime.schemas = process.heap.schemas_registry();
        process.state = ProcessState::New;
        process.forget_ending();
        process.detach_runtime_state();
        let lent = runtime
            .tasks
            .lend(Box::new(process))
            .unwrap_or_else(|full| panic!("{full}"));
        assert_eq!(lent, MAIN_PID, "the first process of a table is main");
        runtime
    }

    pub(crate) fn take_process(&mut self, pid: u32) -> Option<Process> {
        self.tasks.take(pid).map(|process| {
            let proc_ptr: *mut Process = (&*process) as *const Process as *mut Process;
            if self.current_proc == proc_ptr {
                self.current_proc = std::ptr::null_mut();
            }
            let mut process = *process;
            process.detach_runtime_state();
            process
        })
    }

    fn variadic_trampolines(&mut self) -> &mut extern_call::VariadicTrampolines {
        self.variadic_trampolines
            .get_or_insert_with(|| Box::new(extern_call::VariadicTrampolines::new()))
    }

    #[inline]
    pub(crate) fn cur_proc(&self) -> *mut Process {
        debug_assert!(!self.current_proc.is_null(), "cur_proc outside a quantum");
        self.current_proc
    }

    fn schemas(&self) -> Rc<RefCell<SchemaRegistry>> {
        self.schemas.clone()
    }

    /// Registers each of `schemas`, the program's structs, so a map that
    /// spells one is named by it before any code builds one.
    fn register_struct_schemas<'a>(
        &mut self,
        schemas: impl Iterator<Item = (&'a fz_runtime::module_name::ModuleName, &'a Vec<String>)>,
    ) {
        let mut registry = self.schemas.borrow_mut();
        for (name, fields) in schemas {
            let id = registry.register(Schema::named_struct(name.clone(), fields.iter().cloned()));
            self.named_schema_ids.insert(name.clone(), id);
        }
        self.node.read_struct_schemas(&registry);
    }

    fn named_schema_id(&self, module: &fz_runtime::module_name::ModuleName) -> Result<u32, String> {
        self.named_schema_ids
            .get(module)
            .copied()
            .ok_or_else(|| format!("internal error: the program lacks the struct `{module}`"))
    }

    fn named_schema_ids(&self) -> &HashMap<fz_runtime::module_name::ModuleName, u32> {
        &self.named_schema_ids
    }

    fn process_ptr(&mut self, pid: u32) -> Option<*mut Process> {
        self.tasks.get_ptr(pid)
    }

    fn set_process_state(&mut self, pid: u32, state: ProcessState) {
        if let Some(process) = self.tasks.get_mut(pid) {
            process.state = state;
        }
    }

    /// Queue `pid` to run; the scheduling core performs its transition to Ready.
    fn make_runnable(&mut self, pid: u32) {
        if let Some(process) = self.tasks.get_mut(pid) {
            self.core.make_runnable(pid, &mut process.state);
        }
    }

    fn process_ref(&self, pid: u32) -> Option<&Process> {
        self.tasks.get(pid)
    }

    fn record_callback_error(&mut self, error: String) {
        if self.callback_error.is_none() {
            self.callback_error = Some(error);
        }
    }

    pub(super) fn take_callback_error(&mut self) -> Option<String> {
        self.callback_error.take()
    }
}

fn value_to_halt(proc: *mut Process, v: AnyValue) -> i64 {
    match v {
        AnyValue::Null => 0,
        AnyValue::Int(i) => i,
        AnyValue::Opaque(_, word) => word as i64,
        AnyValue::Float(f) => f.to_bits() as i64,
        AnyValue::Atom(v) => v as i64,
        AnyValue::EmptyList => 0,
        AnyValue::FnRef(..) => v.value(proc).expect("materialize fn ref halt value").raw() as i64,
        AnyValue::Ref(v) => v.raw().raw_word() as i64,
    }
}
