//! A scheduler of plain processes for the tests that drive signals between
//! them: it runs no code and remembers the signal events it was told about and
//! the lines its processes reported.

use crate::any_value::Stored;
use crate::exec_ctx::ExecCtx;
use crate::heap::SchemaRegistry;
use crate::proc_table::ProcTable;
use crate::process::{DEFAULT_REDUCTIONS_PER_QUANTUM, Node, PidId, Process};
use crate::sched_core::{Scheduler, SchedulingCore};
use crate::telemetry::{RuntimeEvent, SignalEvent};
use std::cell::RefCell;
use std::rc::Rc;

/// A scheduler of plain processes that remembers the signal events it was
/// told about.
pub(crate) struct Table {
    pub core: SchedulingCore,
    pub tasks: ProcTable,
    /// What every process shares, as the processes of one program do.
    node: Rc<Node>,
    schemas: Rc<RefCell<SchemaRegistry>>,
    pub signals: Vec<SignalEvent>,
    /// The lines the processes reported, as a fault sink receives them. Boxed so
    /// that the sink's context keeps its address when the table moves.
    #[allow(clippy::box_collection)]
    pub reports: Box<Vec<String>>,
    ctx: Box<ExecCtx>,
}

unsafe extern "C" fn record_report(context: *mut (), _output: *const (), line: *const u8, len: usize) {
    // SAFETY: the context is the table's `reports`, and the sink is handed `len` bytes at `line`.
    let reports = unsafe { &mut *(context as *mut Vec<String>) };
    let line = unsafe { std::slice::from_raw_parts(line, len) };
    reports.push(String::from_utf8_lossy(line).into_owned());
}

impl Scheduler for Table {
    fn core(&mut self) -> &mut SchedulingCore {
        &mut self.core
    }

    fn tasks(&mut self) -> &mut ProcTable {
        &mut self.tasks
    }

    fn wake_expired(&mut self, _pid: PidId, _timer: crate::timer::TimerId) {}

    fn observe(&mut self, event: RuntimeEvent<'_>) {
        if let RuntimeEvent::Signal(signal) = event {
            self.signals.push(signal);
        }
    }

    fn retire(&mut self, process: &mut Process) {
        self.tasks.retire(process.pid);
    }

    fn run_destructor(&mut self, _process: &mut Process, _closure: u64, _payload: Stored) {}
}

impl Table {
    pub fn new() -> Self {
        let mut reports = Box::new(Vec::new());
        let ctx = Box::new(ExecCtx {
            scheduler: &mut *reports as *mut Vec<String> as *mut (),
            fault: Some(record_report),
            ..ExecCtx::empty()
        });
        Self {
            core: SchedulingCore::new(),
            tasks: ProcTable::new(),
            node: Rc::new(Node::empty()),
            schemas: Rc::new(RefCell::new(SchemaRegistry::new())),
            signals: Vec::new(),
            reports,
            ctx,
        }
    }

    /// A process in the table, as a spawn leaves one.
    pub fn spawn(&mut self) -> &'static mut Process {
        let process = self
            .tasks
            .spawn(
                Rc::clone(&self.node),
                Rc::clone(&self.schemas),
                DEFAULT_REDUCTIONS_PER_QUANTUM,
            )
            .expect("a test table has room");
        // SAFETY: the table keeps the process at its address until it exits or the table drops.
        let process = unsafe { &mut *process };
        process.ctx = &mut *self.ctx;
        process
    }

    /// The process `pid` names, or `None` once it has exited.
    pub fn get(&mut self, pid: PidId) -> Option<&'static mut Process> {
        // SAFETY: as in `spawn`.
        self.tasks.get_ptr(pid).map(|process| unsafe { &mut *process })
    }
}
