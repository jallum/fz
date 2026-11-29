//! A scheduler of plain processes for the tests that drive signals between
//! them: it runs no code and remembers the signal events it was told about.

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

    fn run_destructor(&mut self, _process: &mut Process, _closure: u64, _payload: u64) {}
}

impl Table {
    pub fn new() -> Self {
        Self {
            core: SchedulingCore::new(),
            tasks: ProcTable::new(),
            node: Rc::new(Node::empty()),
            schemas: Rc::new(RefCell::new(SchemaRegistry::new())),
            signals: Vec::new(),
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
        unsafe { &mut *process }
    }

    /// The process `pid` names, or `None` once it has exited.
    pub fn get(&mut self, pid: PidId) -> Option<&'static mut Process> {
        // SAFETY: as in `spawn`.
        self.tasks.get_ptr(pid).map(|process| unsafe { &mut *process })
    }
}
