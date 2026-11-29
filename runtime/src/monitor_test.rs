use super::*;
use crate::bits::Bin;
use crate::heap::SchemaRegistry;
use crate::proc_table::{ProcTable, pid_slot};
use crate::process::{DEFAULT_REDUCTIONS_PER_QUANTUM, ExitClass, Node, ProcessState};
use crate::relations::Signal;
use crate::sched::{deliver_in_queue, drain_in_queue};
use crate::sched_core::{SchedulingCore, end_quantum};
use crate::telemetry::SignalPhase;
use std::cell::RefCell;
use std::rc::Rc;

/// A scheduler of plain processes that remembers the signal events it was
/// told about.
struct Table {
    core: SchedulingCore,
    tasks: ProcTable,
    /// What every process shares, as the processes of one program do.
    node: Rc<Node>,
    schemas: Rc<RefCell<SchemaRegistry>>,
    signals: Vec<SignalEvent>,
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
    fn new() -> Self {
        Self {
            core: SchedulingCore::new(),
            tasks: ProcTable::new(),
            node: Rc::new(Node::empty()),
            schemas: Rc::new(RefCell::new(SchemaRegistry::new())),
            signals: Vec::new(),
        }
    }

    /// A process in the table, as a spawn leaves one.
    fn spawn(&mut self) -> &'static mut Process {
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
    fn get(&mut self, pid: PidId) -> Option<&'static mut Process> {
        // SAFETY: as in `spawn`.
        self.tasks.get_ptr(pid).map(|process| unsafe { &mut *process })
    }
}

/// Everything queued on `process` since its last dispatch, applied as a
/// dispatch applies it. Returns the signals it applied.
fn dispatch(process: &mut Process) -> Vec<Signal> {
    let mut applied = Vec::new();
    let mut delivery = process.delivery.borrow_mut();
    let matched = drain_in_queue(
        &mut delivery,
        &mut process.heap,
        &mut process.mailbox,
        &mut process.relations,
        |signal| applied.push(signal),
    );
    assert!(matched.is_none(), "no process here is parked");
    drop(delivery);
    applied
}

/// The kinds of gift queued on `process`, oldest first: a message or a signal.
fn queued(process: &Process) -> Vec<String> {
    process
        .delivery
        .borrow()
        .queued_gifts()
        .map(|gift| match &gift.payload {
            GiftPayload::Message(_) => "message".to_string(),
            GiftPayload::Match { .. } => "match".to_string(),
            GiftPayload::Signal(signal) => signal.kind.name().to_string(),
        })
        .collect()
}

/// The elements of a tuple message.
fn elements(process: &mut Process, message: Stored) -> Vec<AnyValue> {
    let AnyValue::HeapRef(tuple) = message.value("a message") else {
        panic!("the message is a tuple");
    };
    let word = tuple.raw_word();
    (0..fz_tuple_size(process, word))
        .map(|index| {
            let field = AnyValueRef::from_raw_word(fz_tuple_elem(process, word, index)).expect("a field ref");
            AnyValue::from_ref(field).expect("a field value")
        })
        .collect()
}

fn atom_named(process: &Process, value: AnyValue) -> String {
    let AnyValue::Atom(id) = value else {
        panic!("{value:?} is no atom");
    };
    process.node.atom_name(id).expect("an atom has a name").to_string()
}

/// Intent: asking to monitor a live process queues a signal on it, in the
/// order of its sender's messages, wakes no one, and leaves the watcher
/// holding the monitor.
#[test]
fn a_monitor_of_a_live_process_queues_a_signal_that_wakes_no_one() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();

    monitor(&mut table, watcher, target.pid, 41);

    assert_eq!(queued(target), ["monitor"]);
    assert!(table.core.queued().is_empty(), "a signal wakes no one");
    assert_eq!(target.state, ProcessState::New);
    assert_eq!(watcher.relations.as_mut().unwrap().release(41), Some(target.pid));
    assert_eq!(
        table.signals,
        [SignalEvent::sent(
            Signal {
                kind: SignalKind::Monitor,
                reference: 41,
                from: watcher.pid
            },
            target.pid
        )]
    );
}

/// Intent: the target applies a monitor signal to its own relations at its
/// next drain, and reports it handled.
#[test]
fn the_target_applies_a_monitor_signal_when_it_drains_its_queue() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();
    monitor(&mut table, watcher, target.pid, 41);
    assert!(target.relations.is_none(), "the target has not looked yet");

    let applied = dispatch(target);

    assert_eq!(applied.len(), 1);
    assert_eq!(
        target.relations.as_mut().unwrap().drain_watchers().collect::<Vec<_>>(),
        [(41, watcher.pid)]
    );
}

/// Intent: a monitor of a process that has exited is answered to the watcher
/// at once, as `{:DOWN, ref, :process, pid, :noproc}` in its own mailbox,
/// and holds nothing.
#[test]
fn a_monitor_of_an_exited_process_is_answered_noproc_in_the_watchers_own_mailbox() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let gone = table.spawn();
    let gone_pid = gone.pid;
    table.tasks.retire(gone_pid);

    monitor(&mut table, watcher, gone_pid, 41);

    assert!(watcher.relations.is_none());
    let message = watcher.mailbox.front().expect("the answer is waiting");
    let fields = elements(watcher, message);
    assert_eq!(atom_named(watcher, fields[0]), "DOWN");
    assert_eq!(fields[1], AnyValue::Opaque(ValueKind::REF, 41));
    assert_eq!(atom_named(watcher, fields[2]), "process");
    assert_eq!(fields[3], AnyValue::Opaque(ValueKind::PID, u64::from(gone_pid)));
    assert_eq!(atom_named(watcher, fields[4]), "noproc");
    assert!(table.signals.is_empty(), "no signal was sent to anyone");
}

/// Intent: a process that monitors itself holds nothing and hears nothing.
#[test]
fn a_process_that_monitors_itself_holds_nothing_and_is_told_nothing() {
    let mut table = Table::new();
    let watcher = table.spawn();

    monitor(&mut table, watcher, watcher.pid, 41);

    assert!(watcher.relations.is_none());
    assert!(watcher.mailbox.is_empty());
    assert_eq!(queued(watcher), Vec::<String>::new());
}

/// Intent: demonitor releases the monitor the caller holds and queues the
/// request on its target; a reference the caller holds nothing under, once or
/// twice, queues nothing.
#[test]
fn demonitor_releases_a_held_monitor_once_and_ignores_the_rest() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();
    monitor(&mut table, watcher, target.pid, 41);
    dispatch(target);

    demonitor(&mut table, watcher, 41);
    demonitor(&mut table, watcher, 41);
    demonitor(&mut table, watcher, 99);

    assert_eq!(queued(target), ["demonitor"]);
    dispatch(target);
    assert_eq!(target.relations.as_mut().unwrap().drain_watchers().count(), 0);
}

/// Intent: flushing removes the `:DOWN` of the one monitor named and leaves
/// every other message, including another monitor's `:DOWN`, in order.
#[test]
fn flush_removes_only_the_down_of_the_named_monitor() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let gone = table.spawn();
    let gone_pid = gone.pid;
    table.tasks.retire(gone_pid);
    monitor(&mut table, watcher, gone_pid, 1);
    monitor(&mut table, watcher, gone_pid, 2);
    monitor(&mut table, watcher, gone_pid, 3);
    assert_eq!(watcher.mailbox.len(), 3);

    flush_down(watcher, 2);

    let refs: Vec<AnyValue> = watcher
        .mailbox
        .messages()
        .collect::<Vec<_>>()
        .into_iter()
        .map(|message| elements(watcher, message)[1])
        .collect();
    assert_eq!(
        refs,
        [AnyValue::Opaque(ValueKind::REF, 1), AnyValue::Opaque(ValueKind::REF, 3)]
    );
    flush_down(watcher, 2);
    assert_eq!(watcher.mailbox.len(), 2, "a second flush finds nothing");
}

/// Ends `process` the way the scheduler does after its quantum.
fn end(table: &mut Table, process: &mut Process, class: ExitClass, reason: AnyValue) {
    process.end_with(class, Stored::of(reason));
    process.state = ProcessState::Running;
    assert_eq!(end_quantum(table, process), crate::process::Disposition::Exited);
}

/// Intent: a process that ends sends each watcher `:DOWN` with its reason as
/// an ordinary message, behind the messages it sent that watcher earlier, and
/// then the signal that releases the watcher's hold; the watcher is not
/// woken by it.
#[test]
fn an_ending_process_sends_each_watcher_down_behind_its_earlier_messages() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();
    let (target_pid, watcher_pid) = (target.pid, watcher.pid);
    monitor(&mut table, watcher, target_pid, 41);
    dispatch(target);
    table.signals.clear();
    let earlier = AnyValue::atom(target.node.intern_atom("earlier"));
    table.send(target, watcher_pid, Stored::of(earlier));
    let reason = AnyValue::atom(target.node.intern_atom("bye"));

    end(&mut table, target, ExitClass::Exit, reason);

    assert_eq!(queued(watcher), ["message", "message", "down"]);
    assert!(table.core.queued().is_empty(), "no one was woken");
    dispatch(watcher);
    assert!(
        watcher.relations.as_mut().unwrap().release(41).is_none(),
        "the down signal released the hold"
    );
    let first = watcher.mailbox.get(0).unwrap();
    assert_eq!(first, Stored::of(earlier));
    let down = elements(watcher, watcher.mailbox.get(1).unwrap());
    assert_eq!(atom_named(watcher, down[0]), "DOWN");
    assert_eq!(down[1], AnyValue::Opaque(ValueKind::REF, 41));
    assert_eq!(down[3], AnyValue::Opaque(ValueKind::PID, u64::from(target_pid)));
    assert_eq!(atom_named(watcher, down[4]), "bye");
    let sent: Vec<_> = table
        .signals
        .iter()
        .filter(|event| event.phase == SignalPhase::Sent)
        .map(|event| (event.signal.kind, event.signal.from, event.to))
        .collect();
    assert_eq!(sent, [(SignalKind::Down, target_pid, watcher_pid)]);
}

/// Intent: a `:DOWN` read after the process that sent it is gone, its heap
/// returned and its slot taken by a new process, still carries its reason,
/// including a heap term and a binary large enough to live off the heap.
#[test]
fn a_down_outlives_the_heap_of_the_process_that_sent_it_and_the_reuse_of_its_slot() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();
    let (target_pid, watcher_pid) = (target.pid, watcher.pid);
    monitor(&mut table, watcher, target_pid, 41);
    dispatch(target);
    let big = target.alloc_bitstring(&[b'x'; 200], 1600);
    let reason = target.heap.alloc_tuple(&[AnyValue::int(7), big]);

    end(&mut table, target, ExitClass::Exit, reason);
    let taken = loop {
        let successor = table.spawn();
        let scribble = successor.heap.alloc_tuple(&[AnyValue::int(-1), AnyValue::int(-1)]);
        assert!(matches!(scribble, AnyValue::HeapRef(_)));
        if pid_slot(successor.pid) == pid_slot(target_pid) {
            break successor.pid;
        }
    };

    assert!(table.get(target_pid).is_none(), "the pid names no one");
    assert_ne!(taken, target_pid);
    dispatch(watcher);
    let down = elements(watcher, watcher.mailbox.get(0).expect("the :DOWN"));
    let AnyValue::HeapRef(carried) = down[4] else {
        panic!("the reason is a tuple");
    };
    let reason_elements = elements(watcher, Stored::of(AnyValue::HeapRef(carried)));
    assert_eq!(reason_elements[0], AnyValue::int(7));
    let AnyValue::HeapRef(text) = reason_elements[1] else {
        panic!("the reason carries a binary");
    };
    // SAFETY: the binary is a live value of the mailbox's message.
    let binary = unsafe { Bin::of_binary(text.raw_word()) };
    assert_eq!(binary.bytes(), [b'x'; 200]);
    assert_eq!(watcher_pid, watcher.pid);
}

/// Intent: a process that watched others tells each it no longer does when it
/// ends, so a long-lived target keeps no record of watchers that are gone.
#[test]
fn an_ending_watcher_gives_up_the_monitors_it_held() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();
    let (target_pid, watcher_pid) = (target.pid, watcher.pid);
    monitor(&mut table, watcher, target_pid, 41);
    dispatch(target);

    end(&mut table, watcher, ExitClass::Normal, AnyValue::int(0));

    assert_eq!(queued(target), ["demonitor"]);
    dispatch(target);
    assert_eq!(target.relations.as_mut().unwrap().drain_watchers().count(), 0);
    assert!(table.get(watcher_pid).is_none());
}

/// Intent: a monitor that reached a process after its last dispatch and
/// before it ended is answered like any other: the watcher hears `:DOWN`.
#[test]
fn a_monitor_still_queued_when_the_process_ends_is_answered() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();
    let target_pid = target.pid;
    monitor(&mut table, watcher, target_pid, 41);
    assert_eq!(queued(target), ["monitor"]);

    end(&mut table, target, ExitClass::Normal, AnyValue::int(0));

    assert_eq!(queued(watcher), ["message", "down"]);
    assert!(table.signals.iter().any(|event| event.phase == SignalPhase::Handled
        && event.signal.kind == SignalKind::Monitor
        && event.to == target_pid));
}

/// Intent: a process that never monitors and is never monitored does no work
/// for relations at its end: it allocates nothing and sends nothing.
#[test]
fn a_process_without_relations_allocates_nothing_for_them_when_it_ends() {
    let mut table = Table::new();
    let process = table.spawn();
    process.end_with(ExitClass::Normal, Stored::of(AnyValue::int(0)));

    let ((), allocations) = crate::alloc_probe::allocations_during(|| end_signals(&mut table, process));

    assert_eq!(allocations, 0);
    assert!(process.relations.is_none());
    assert!(table.signals.is_empty());
}

/// Intent: a dispatch applies the signals before any code runs, and the
/// scheduler hears each as handled.
#[test]
fn deliver_in_queue_reports_each_signal_it_applies() {
    let mut table = Table::new();
    let watcher = table.spawn();
    let target = table.spawn();
    monitor(&mut table, watcher, target.pid, 41);
    table.signals.clear();

    let pid = target.pid;
    deliver_in_queue(target, |signal| {
        table.signals.push(SignalEvent::handled(signal, pid));
    });

    assert_eq!(
        table.signals,
        [SignalEvent::handled(
            Signal {
                kind: SignalKind::Monitor,
                reference: 41,
                from: watcher.pid
            },
            target.pid
        )]
    );
}
