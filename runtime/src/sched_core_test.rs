use super::*;
use crate::any_value::{
    AnyValue, AnyValueRef, ClosureDenotationId, EMPTY_LIST, Stored, ValueKind, closure_addr_from_tagged,
    closure_capture_set, list_addr_from_tagged,
};
use crate::clock::Clock;
use crate::heap::GcStats;
use crate::heap::{Heap, SchemaRegistry};
use crate::process::{CollectionBoundary, Disposition, ExitClass, ProcessState};
use crate::resource::{ResourceHandle, alloc_resource};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// A timer event as the scheduler observed it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TimerEvent {
    Armed(TimerArmed),
    Fired(TimerFired),
    Cancelled(TimerCancelled),
}

/// A collection as a scheduler observed it: who, at which boundary, and what
/// it measured.
#[derive(Clone, Copy, Debug)]
struct ObservedCollection {
    boundary: CollectionBoundary,
    stats: GcStats,
}

/// A scheduler whose only behaviour is to record what the shared loop asks of
/// it. It keeps a state word per pid so the core has something to transition.
struct Recording {
    core: SchedulingCore,
    tasks: ProcTable,
    states: HashMap<PidId, ProcessState>,
    wakes_process: bool,
    woken: Vec<(PidId, TimerId)>,
    slept: Vec<Duration>,
    timer_events: Vec<TimerEvent>,
    collections: Vec<ObservedCollection>,
    /// The pid and `dtors_dispatched` of each process at the moment its exit
    /// was observed.
    exits: Vec<(PidId, u64)>,
    /// The pids the scheduler was asked to retire, in order.
    retired: Vec<PidId>,
    destructors: Vec<(u64, Stored)>,
}

impl Recording {
    fn new() -> Self {
        Self {
            core: SchedulingCore::with_clock(Clock::manual()),
            tasks: ProcTable::new(),
            states: HashMap::new(),
            wakes_process: true,
            woken: Vec::new(),
            slept: Vec::new(),
            timer_events: Vec::new(),
            collections: Vec::new(),
            exits: Vec::new(),
            retired: Vec::new(),
            destructors: Vec::new(),
        }
    }

    /// Ask the core to make `pid` runnable from whatever state it last had; a
    /// pid never seen before starts out New.
    fn make_runnable(&mut self, pid: PidId) -> bool {
        let state = self.states.entry(pid).or_insert(ProcessState::New);
        self.core.make_runnable(pid, state)
    }

    fn state(&self, pid: PidId) -> ProcessState {
        self.states[&pid]
    }
}

impl Scheduler for Recording {
    fn core(&mut self) -> &mut SchedulingCore {
        &mut self.core
    }

    fn tasks(&mut self) -> &mut ProcTable {
        &mut self.tasks
    }

    fn wake_expired(&mut self, pid: PidId, timer: TimerId) {
        self.woken.push((pid, timer));
        if self.wakes_process {
            self.make_runnable(pid);
        }
    }

    fn observe(&mut self, event: RuntimeEvent<'_>) {
        match event {
            RuntimeEvent::SchedulerSlept(wait) => self.slept.push(wait),
            RuntimeEvent::Gc(collection, stats, _) => self.collections.push(ObservedCollection {
                boundary: collection.boundary,
                stats: *stats,
            }),
            RuntimeEvent::ProcessExited(process) => self.exits.push((process.pid, process.counters.dtors_dispatched)),
            RuntimeEvent::TimerArmed(armed) => self.timer_events.push(TimerEvent::Armed(armed)),
            RuntimeEvent::TimerFired(fired) => self.timer_events.push(TimerEvent::Fired(fired)),
            RuntimeEvent::TimerCancelled(cancelled) => self.timer_events.push(TimerEvent::Cancelled(cancelled)),
            RuntimeEvent::ExecutionReady
            | RuntimeEvent::SendProbe(_)
            | RuntimeEvent::Signal(_)
            | RuntimeEvent::Raise(_)
            | RuntimeEvent::AllocSite(_)
            | RuntimeEvent::ReuseSite(_)
            | RuntimeEvent::RunEnded(_) => {}
        }
    }

    fn retire(&mut self, process: &mut Process) {
        self.retired.push(process.pid);
    }

    fn run_destructor(&mut self, _process: &mut Process, closure: u64, payload: Stored) {
        self.destructors.push((closure, payload));
    }
}

fn ms(n: u64) -> Duration {
    Duration::from_millis(n)
}

fn queued(s: &Recording) -> Vec<PidId> {
    s.core.queued().iter().copied().collect()
}

#[test]
fn a_blocked_process_woken_once_is_queued_once_and_marked_ready() {
    let mut s = Recording::new();
    s.states.insert(7, ProcessState::Blocked);

    assert!(s.make_runnable(7), "this wake is the one that made it runnable");
    assert_eq!(s.state(7), ProcessState::Ready);
    assert_eq!(queued(&s), vec![7]);
}

#[test]
fn a_second_wake_of_a_ready_process_does_not_queue_it_again() {
    let mut s = Recording::new();
    s.states.insert(7, ProcessState::Blocked);
    assert!(s.make_runnable(7));

    assert!(!s.make_runnable(7), "already queued: nothing newly runnable");
    assert_eq!(queued(&s), vec![7]);
    assert_eq!(next_runnable(&mut s), Some(7));
    assert_eq!(next_runnable(&mut s), None, "two wakes, one run");
}

#[test]
fn repeated_wakes_leave_the_queue_order_unchanged() {
    let mut s = Recording::new();
    for pid in [3, 1, 2] {
        s.states.insert(pid, ProcessState::Blocked);
    }

    s.make_runnable(3);
    s.make_runnable(1);
    s.make_runnable(3);
    s.make_runnable(2);
    s.make_runnable(1);

    assert_eq!(queued(&s), vec![3, 1, 2]);
}

#[test]
fn a_new_process_is_queued_by_its_first_wake() {
    let mut s = Recording::new();
    s.states.insert(4, ProcessState::New);

    assert!(s.make_runnable(4));
    assert_eq!(s.state(4), ProcessState::Ready);
    assert_eq!(queued(&s), vec![4]);
}

#[test]
fn a_running_process_that_yields_is_queued_behind_the_others() {
    let mut s = Recording::new();
    s.states.insert(1, ProcessState::Running);
    s.states.insert(2, ProcessState::Blocked);
    s.make_runnable(2);

    assert!(s.make_runnable(1));
    assert_eq!(s.state(1), ProcessState::Ready);
    assert_eq!(queued(&s), vec![2, 1]);
}

#[test]
fn an_exited_process_is_never_queued() {
    let mut s = Recording::new();
    s.states.insert(9, ProcessState::Exited);

    assert!(!s.make_runnable(9));
    assert_eq!(s.state(9), ProcessState::Exited);
    assert!(queued(&s).is_empty());
}

#[test]
fn an_empty_core_is_idle_without_sleeping() {
    let mut s = Recording::new();
    assert_eq!(next_runnable(&mut s), None);
    assert!(s.slept.is_empty());
}

#[test]
fn runnable_processes_come_out_in_queue_order_and_then_idle() {
    let mut s = Recording::new();
    s.make_runnable(3);
    s.make_runnable(1);
    s.make_runnable(2);
    assert_eq!(next_runnable(&mut s), Some(3));
    assert_eq!(next_runnable(&mut s), Some(1));
    assert_eq!(next_runnable(&mut s), Some(2));
    assert_eq!(next_runnable(&mut s), None);
    assert!(s.slept.is_empty(), "a runnable queue never sleeps");
}

#[test]
fn a_core_with_no_timer_pending_never_asks_the_time() {
    let mut s = Recording::new();
    s.make_runnable(1);
    s.make_runnable(2);

    assert_eq!(next_runnable(&mut s), Some(1));
    assert_eq!(next_runnable(&mut s), Some(2));
    assert_eq!(next_runnable(&mut s), None);

    assert_eq!(
        s.core.clock_mut_for_test().reads(),
        0,
        "with no timer armed there is no deadline to compare the time against"
    );
}

#[test]
fn a_pending_timer_keeps_the_core_from_idling_until_it_fires() {
    let mut s = Recording::new();
    s.states.insert(7, ProcessState::Blocked);
    let timer = s.core.schedule_timer(7, ms(20)).timer;

    assert_eq!(
        next_runnable(&mut s),
        Some(7),
        "the timer's process runs once it expires"
    );

    assert_eq!(s.woken, vec![(7, timer)]);
    assert_eq!(s.state(7), ProcessState::Ready, "the wake went through the core");
    assert_eq!(s.slept.len(), 1, "one sleep is reported for one timer wait");
    assert_eq!(s.slept, vec![ms(20)], "the core waited out the whole deadline, once");
    assert_eq!(next_runnable(&mut s), None, "idle once the timer is spent");
}

#[test]
fn a_timer_firing_for_a_process_a_message_already_queued_does_not_queue_it_twice() {
    let mut s = Recording::new();
    s.states.insert(7, ProcessState::Blocked);
    s.core.schedule_timer(7, ms(5));
    s.make_runnable(7);

    assert_eq!(next_runnable(&mut s), Some(7), "the message's wake runs first");
    assert!(s.slept.is_empty(), "no sleep while something can run");
    assert_eq!(
        next_runnable(&mut s),
        None,
        "the late timer finds it Ready and queues nothing"
    );
    assert_eq!(s.woken.len(), 1, "the timer still expired and was offered");
}

#[test]
fn a_cancelled_timer_does_not_hold_the_core_open() {
    let mut s = Recording::new();
    let timer = s.core.schedule_timer(7, ms(10_000)).timer;
    s.core.cancel_timer(timer);

    assert_eq!(next_runnable(&mut s), None);
    assert!(s.slept.is_empty());
    assert!(s.woken.is_empty());
}

#[test]
fn a_timer_whose_process_is_already_awake_is_not_queued() {
    let mut s = Recording::new();
    s.wakes_process = false;
    s.core.schedule_timer(7, ms(5));

    assert_eq!(next_runnable(&mut s), None);
    assert_eq!(s.woken.len(), 1);
    assert_eq!(s.slept.len(), 1, "the stale timer was still waited for, then dropped");
}

#[test]
fn runnable_work_runs_before_a_pending_timer_is_waited_for() {
    let mut s = Recording::new();
    s.core.schedule_timer(9, ms(15));
    s.make_runnable(1);

    assert_eq!(next_runnable(&mut s), Some(1));
    assert!(s.slept.is_empty(), "no sleep while something can run");
    assert_eq!(next_runnable(&mut s), Some(9));
    assert_eq!(s.slept.len(), 1);
}

#[test]
fn staggered_timers_wake_in_deadline_order() {
    let mut s = Recording::new();
    s.core.schedule_timer(1, ms(40));
    s.core.schedule_timer(2, ms(10));

    assert_eq!(next_runnable(&mut s), Some(2));
    assert_eq!(next_runnable(&mut s), Some(1));
    assert_eq!(next_runnable(&mut s), None);
    assert_eq!(s.slept.len(), 2);
}

/// The scheduler blocks once, until the timer's deadline, instead of spinning:
/// the lone timeout is one clock wait of exactly its length, one firing, and
/// nothing else observed. Every door (JIT `Runtime`, interpreter adapter, AOT
/// `AotScheduler`) reaches the clock only through `next_runnable`, so this
/// is the assertion for all three.
#[test]
fn a_lone_timeout_waits_once_until_exactly_its_deadline_and_does_not_spin() {
    let mut s = Recording::new();
    s.states.insert(7, ProcessState::Blocked);
    let armed = s.core.schedule_timer(7, ms(20));
    let armed_at = s.core.clock_mut_for_test().now();

    assert_eq!(next_runnable(&mut s), Some(7));

    assert_eq!(s.slept, vec![ms(20)], "one wait, as long as the timeout");
    assert_eq!(
        s.core.clock_mut_for_test().now(),
        armed_at + ms(20),
        "the clock stopped at the deadline, not before and not after"
    );
    assert_eq!(
        s.timer_events,
        vec![TimerEvent::Fired(TimerFired {
            timer: armed.timer,
            pid: 7
        })],
        "one firing and no other wake between arm and fire"
    );
    assert_eq!(s.woken.len(), 1, "the process is woken once");
}

#[test]
fn a_message_that_cancels_the_timer_means_the_core_never_waits() {
    let mut s = Recording::new();
    s.states.insert(7, ProcessState::Blocked);
    let handle = &mut s as *mut Recording as *mut ();
    let timer = timer_schedule_hook::<Recording>()(handle, 7, 60_000);
    let armed_at = s.core.clock_mut_for_test().now();
    s.make_runnable(7);
    timer_cancel_hook::<Recording>()(handle, timer);

    assert_eq!(next_runnable(&mut s), Some(7));
    assert_eq!(next_runnable(&mut s), None, "nothing pends once the timer is cancelled");

    assert!(s.slept.is_empty(), "no wait for a cancelled timer");
    assert_eq!(s.core.clock_mut_for_test().now(), armed_at, "no time passed");
    assert!(s.woken.is_empty(), "the timer never fired");
}

#[test]
fn a_timer_is_reported_armed_with_its_deadline_then_fired_when_it_expires() {
    let mut s = Recording::new();
    s.states.insert(7, ProcessState::Blocked);
    let armed = s.core.schedule_timer(7, ms(20));
    assert_eq!(
        armed.deadline,
        ms(20),
        "the deadline is measured from the clock's start"
    );

    assert_eq!(next_runnable(&mut s), Some(7));

    assert_eq!(
        s.timer_events,
        vec![TimerEvent::Fired(TimerFired {
            timer: armed.timer,
            pid: 7
        })],
        "the core reports the firing; the hook reports the arming"
    );
}

#[test]
fn timers_fire_in_the_order_of_their_deadlines_not_of_their_arming() {
    let mut s = Recording::new();
    let slow = s.core.schedule_timer(1, ms(80));
    let fast = s.core.schedule_timer(2, ms(20));
    assert!(fast.deadline < slow.deadline);

    assert_eq!(next_runnable(&mut s), Some(2));
    assert_eq!(next_runnable(&mut s), Some(1));

    let fired: Vec<TimerId> = s
        .timer_events
        .iter()
        .filter_map(|event| match event {
            TimerEvent::Fired(fired) => Some(fired.timer),
            _ => None,
        })
        .collect();
    assert_eq!(fired, vec![fast.timer, slow.timer]);
}

#[test]
fn two_timers_that_expire_while_the_core_waits_fire_nearest_deadline_first() {
    let mut s = Recording::new();
    let slow = s.core.schedule_timer(1, ms(80));
    let fast = s.core.schedule_timer(2, ms(20));
    s.core.clock_mut_for_test().wait(ms(100));

    assert_eq!(
        next_runnable(&mut s),
        Some(2),
        "both are overdue; the nearer wakes first"
    );
    assert_eq!(next_runnable(&mut s), Some(1));
    assert!(s.slept.is_empty(), "overdue timers need no sleep");
    assert_eq!(
        s.timer_events,
        vec![
            TimerEvent::Fired(TimerFired {
                timer: fast.timer,
                pid: 2
            }),
            TimerEvent::Fired(TimerFired {
                timer: slow.timer,
                pid: 1
            }),
        ]
    );
}

#[test]
fn the_timer_hooks_report_arming_and_a_real_cancellation_only() {
    let mut s = Recording::new();
    let handle = &mut s as *mut Recording as *mut ();

    let id = timer_schedule_hook::<Recording>()(handle, 4, 10_000);
    timer_cancel_hook::<Recording>()(handle, id);
    timer_cancel_hook::<Recording>()(handle, id);

    assert_eq!(
        s.timer_events,
        vec![
            TimerEvent::Armed(TimerArmed {
                timer: id,
                pid: 4,
                armed: Duration::ZERO,
                deadline: ms(10_000)
            }),
            TimerEvent::Cancelled(TimerCancelled { timer: id, pid: 4 }),
        ],
        "the second cancel finds nothing and reports nothing"
    );
}

#[test]
fn the_timer_hooks_schedule_and_cancel_through_the_scheduler_handle() {
    let mut s = Recording::new();
    let handle = &mut s as *mut Recording as *mut ();

    let id = timer_schedule_hook::<Recording>()(handle, 4, 10_000);
    assert!(s.core.next_deadline().is_some());
    timer_cancel_hook::<Recording>()(handle, id);
    assert!(s.core.next_deadline().is_none());
    timer_cancel_hook::<Recording>()(std::ptr::null_mut(), id);
}

#[test]
fn a_halt_stops_the_loop_with_work_still_runnable_and_timers_pending() {
    let mut s = Recording::new();
    s.make_runnable(1);
    s.core.schedule_timer(9, ms(15));
    s.core.halt(4);

    assert_eq!(next_runnable(&mut s), None);
    assert!(s.slept.is_empty(), "a halted program does not wait for timers");
    assert_eq!(s.core.halted(), Some(4));
}

#[test]
fn the_first_halt_is_the_programs_end() {
    let mut core = SchedulingCore::new();
    assert_eq!(core.halted(), None);
    core.halt(4);
    core.halt(0);
    assert_eq!(core.halted(), Some(4));
}

#[test]
fn only_the_main_process_ending_is_the_programs_end() {
    let mut core = SchedulingCore::new();
    core.process_ended(MAIN_PID + 1, 7, 70);
    assert_eq!(core.halted(), None, "a child ending leaves the program running");
    assert_eq!(core.main_value(), None);
    core.process_ended(MAIN_PID, 3, 30);
    assert_eq!(core.halted(), Some(3));
    assert_eq!(core.main_value(), Some(30), "the core keeps what main ended with");
}

#[test]
fn the_halt_hook_records_the_end_through_the_scheduler_handle() {
    let mut s = Recording::new();
    let handle = &mut s as *mut Recording as *mut ();

    halt_hook::<Recording>()(handle, 44);

    assert_eq!(s.core.halted(), Some(44));
}

/// Main's end is recorded by the one post-quantum step, so every driver that
/// ends a quantum through it learns the program's status the same way.
#[test]
fn the_main_process_exiting_through_end_quantum_is_the_programs_end() {
    let mut scheduler = Recording::new();
    let mut main = new_process();
    main.state = ProcessState::Running;
    main.pid = MAIN_PID;
    main.end_with(ExitClass::Error, Stored::of(AnyValue::int(0)));
    let mut child = new_process();
    child.state = ProcessState::Running;
    child.pid = MAIN_PID + 1;

    end_quantum(&mut scheduler, &mut child);
    assert_eq!(scheduler.core.halted(), None, "a child ending is not the program's end");
    end_quantum(&mut scheduler, &mut main);
    assert_eq!(scheduler.core.halted(), Some(1), "an error is status 1");
}

// ===== end_quantum ==========================================================

fn new_process() -> Process {
    Process::new(Rc::new(RefCell::new(SchemaRegistry::new())))
}

fn int_list(heap: &mut Heap, head: i64) -> AnyValueRef {
    let bits = heap.alloc_list_cons_slot(AnyValue::int(head), EMPTY_LIST);
    AnyValueRef::from_heap_object(ValueKind::LIST, list_addr_from_tagged(bits).expect("list addr")).expect("list ref")
}

/// A closure capturing `value`, as a destructor or a continuation does.
fn closure_ref_capturing(process: &mut Process, value: AnyValue) -> AnyValueRef {
    let bits = process.heap.alloc_closure_slots(ClosureDenotationId::user(0), 0, 1, 0);
    let closure = closure_addr_from_tagged(bits).expect("closure addr");
    unsafe { closure_capture_set(closure, 0, value) };
    AnyValueRef::from_heap_object(ValueKind::CLOSURE, closure).expect("closure ref")
}

/// Make a resource whose destructor is the literal closure whose code word is
/// `code`, and return the stub's value so a caller can keep it reachable.
fn make_resource(process: &mut Process, payload: u64, code: u64) -> AnyValue {
    let destructor = process.heap.node.static_closure(ClosureDenotationId::user(0), 1, code);
    let stub = alloc_resource(&mut process.heap, ResourceHandle::new(payload, destructor.raw_word()));
    AnyValue::heap_ptr(stub.as_raw(), ValueKind::RESOURCE)
}

fn make_yielding(process: &mut Process) {
    let runnable = closure_ref_capturing(process, AnyValue::int(0));
    process.set_runnable_closure(runnable);
    process.state = ProcessState::Running;
}

fn allocate_until_due(process: &mut Process) {
    while !process.needs_boundary_gc() {
        int_list(&mut process.heap, 0);
    }
}

/// The code word of the destructor closure the scheduler handed to the
/// driver: which literal closure was dispatched.
fn code_of(closure: u64) -> u64 {
    let closure = AnyValueRef::from_raw_word(closure)
        .expect("closure ref")
        .closure_addr()
        .expect("closure");
    unsafe { crate::any_value::closure_fn_ptr(closure) }
}

fn payload_of(payload: Stored) -> i64 {
    assert_eq!(payload.kind, u64::from(ValueKind::INT.tag()));
    payload.word as i64
}

/// A collection reports the objects it copied: a yielding process whose
/// runnable closure captures a three-cell list keeps four objects across the
/// boundary collection, however much garbage the quantum left behind.
#[test]
fn a_collection_reports_the_objects_it_copied() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    let mut list = EMPTY_LIST;
    for head in 0..3 {
        list = process.heap.alloc_list_cons_slot(AnyValue::int(head), list);
    }
    let list = AnyValueRef::from_heap_object(ValueKind::LIST, list_addr_from_tagged(list).expect("list addr"))
        .expect("list ref");
    let runnable = closure_ref_capturing(&mut process, AnyValue::HeapRef(list));
    process.set_runnable_closure(runnable);
    process.state = ProcessState::Running;
    allocate_until_due(&mut process);

    end_quantum(&mut scheduler, &mut process);

    let [collection] = scheduler.collections[..] else {
        panic!(
            "a heap past its threshold is collected once: {:?}",
            scheduler.collections
        );
    };
    assert_eq!(
        collection.stats.copied_objects, 4,
        "the closure and the three cells of the list it captures survive; the garbage does not"
    );
}

/// A resource whose last reference died in the heap a collection just moved
/// still has its destructor run, at the same boundary as the collection.
#[test]
fn a_resource_freed_by_a_collection_has_its_destructor_dispatched_at_the_boundary() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    make_yielding(&mut process);
    make_resource(&mut process, 77, 4242);
    allocate_until_due(&mut process);

    let disposition = end_quantum(&mut scheduler, &mut process);

    assert_eq!(disposition, Disposition::Requeue);
    let [collection] = scheduler.collections[..] else {
        panic!(
            "a heap past its threshold is collected once: {:?}",
            scheduler.collections
        );
    };
    assert_eq!(collection.boundary, CollectionBoundary::Yield);
    assert_eq!(scheduler.destructors.len(), 1, "one dead resource, one dispatch");
    let (closure, payload) = scheduler.destructors[0];
    assert_eq!(
        code_of(closure),
        4242,
        "the dispatched closure is the resource's own destructor"
    );
    assert_eq!(payload_of(payload), 77);
    assert_eq!(process.counters.dtors_dispatched, 1);
    assert!(process.heap.pending_dtors.is_empty());
    assert_eq!(
        (process.heap.off_heap_head, process.heap.off_heap_old_head),
        (0, 0),
        "the dead stub left the chains"
    );
}

/// A collection reports the bytes the process allocated since the last one and
/// the budget they reached: on a heap with nothing old, the budget floor.
#[test]
fn a_collection_reports_the_young_bytes_it_was_due_at_and_its_budget() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    make_yielding(&mut process);
    allocate_until_due(&mut process);
    let allocated = process.heap.young_bytes() as u64;

    end_quantum(&mut scheduler, &mut process);

    let [collection] = &scheduler.collections[..] else {
        panic!("a heap past its budget is collected once: {:?}", scheduler.collections);
    };
    assert_eq!(collection.stats.young_bytes, allocated, "the bytes the trigger counted");
    assert_eq!(
        collection.stats.young_budget, 4096,
        "the budget floor, with nothing old"
    );
    assert!(collection.stats.young_bytes >= collection.stats.young_budget);
}

/// Every quantum that ends parked on a receive is counted, and a yield is not.
#[test]
fn a_quantum_that_ends_parked_counts_one_park() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    make_yielding(&mut process);
    end_quantum(&mut scheduler, &mut process);
    assert_eq!(process.counters.parks, 0, "a yield is not a park");

    process.state = ProcessState::Blocked;
    end_quantum(&mut scheduler, &mut process);
    end_quantum(&mut scheduler, &mut process);
    assert_eq!(process.counters.parks, 2);
}

/// The queue holds the raw payload, no heap word, and dispatch hands it on as
/// an integer's word and kind: the process heap allocates nothing for it.
#[test]
fn a_queued_raw_payload_is_dispatched_as_an_integer() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    let destructor = process.heap.node.static_closure(ClosureDenotationId::user(0), 1, 11);
    process.heap.pending_dtors.push_back((destructor.raw_word(), 0xfeed));
    let bytes_before = process.heap.bytes_used();

    drain_destructors(&mut scheduler, &mut process);

    let [(closure, payload)] = scheduler.destructors[..] else {
        panic!("one queued destructor is one dispatch: {:?}", scheduler.destructors);
    };
    assert_eq!(closure, destructor.raw_word());
    assert_eq!(payload_of(payload), 0xfeed);
    assert_eq!(process.heap.bytes_used(), bytes_before, "dispatch allocates nothing");
    assert!(process.heap.pending_dtors.is_empty());
}

/// A resource the process still holds is not dead: the collection keeps its
/// stub on the chain and no destructor runs.
#[test]
fn a_resource_the_process_still_holds_survives_the_collection_undisturbed() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    let stub = make_resource(&mut process, 5, 1);
    let runnable = closure_ref_capturing(&mut process, stub);
    process.set_runnable_closure(runnable);
    process.state = ProcessState::Running;
    allocate_until_due(&mut process);

    end_quantum(&mut scheduler, &mut process);

    assert_eq!(scheduler.collections.len(), 1);
    assert!(scheduler.destructors.is_empty());
    assert_ne!(
        process.heap.off_heap_old_head, 0,
        "the live stub stays on the old chain"
    );
    assert_eq!(process.heap.off_heap_head, 0);
    assert_eq!(process.counters.dtors_dispatched, 0);
}

/// A halting process has every resource's destructor dispatched and is marked
/// Exited, with no collection.
#[test]
fn a_halted_process_dispatches_the_destructor_of_every_resource_it_held() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    process.state = ProcessState::Running;
    make_resource(&mut process, 10, 1);
    make_resource(&mut process, 20, 2);
    assert!(!process.needs_boundary_gc());

    let disposition = end_quantum(&mut scheduler, &mut process);

    assert_eq!(disposition, Disposition::Exited);
    assert!(
        scheduler.collections.is_empty(),
        "exit sweeps the chain without a to-space"
    );
    assert_eq!(process.state, ProcessState::Exited);
    let dispatched: Vec<(u64, i64)> = scheduler
        .destructors
        .iter()
        .map(|&(closure, payload)| (code_of(closure), payload_of(payload)))
        .collect();
    assert_eq!(
        dispatched,
        vec![(2, 20), (1, 10)],
        "newest resource first, as the chain runs"
    );
    assert_eq!(process.counters.dtors_dispatched, 2);
}

/// The exit is observed once the process's destructors have run, so the
/// record the observer reads counts the ones the exit itself dispatched.
#[test]
fn an_exit_is_observed_after_its_destructors_have_run() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    process.state = ProcessState::Running;
    process.pid = 6;
    make_resource(&mut process, 10, 1);
    make_resource(&mut process, 20, 2);

    end_quantum(&mut scheduler, &mut process);

    assert_eq!(scheduler.exits, vec![(6, 2)]);
}

/// Intent: an exit ends with the scheduler retiring the process, after its
/// exit was observed and never for a process that only parked or yielded.
#[test]
fn an_exit_retires_the_process_and_a_park_does_not() {
    let mut scheduler = Recording::new();
    let mut parked = new_process();
    parked.pid = 5;
    parked.state = ProcessState::Blocked;
    let mut exiting = new_process();
    exiting.pid = 6;
    exiting.state = ProcessState::Running;

    end_quantum(&mut scheduler, &mut parked);
    assert!(scheduler.retired.is_empty());
    end_quantum(&mut scheduler, &mut exiting);

    assert_eq!(scheduler.retired, vec![6]);
    assert_eq!(scheduler.exits, vec![(6, 0)], "the exit was observed before the retire");
}

/// A halting process is not collected, even when its heap is due: its
/// resources are still released by the exit sweep and each destructor runs
/// exactly once.
#[test]
fn a_halting_process_is_not_collected_yet_runs_each_destructor_once() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    process.state = ProcessState::Running;
    make_resource(&mut process, 9, 3);
    allocate_until_due(&mut process);
    assert!(process.needs_boundary_gc());

    let disposition = end_quantum(&mut scheduler, &mut process);

    assert_eq!(disposition, Disposition::Exited);
    assert!(
        scheduler.collections.is_empty(),
        "an exit collects nothing, however due the heap is"
    );
    assert_eq!(scheduler.destructors.len(), 1);
    assert_eq!(process.counters.dtors_dispatched, 1);
}

/// A process parked on a receive is trimmed and kept: the destructor of a
/// resource it dropped runs, the process itself is left for a wake-up.
#[test]
fn a_parked_process_runs_destructors_but_is_not_exited() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    process.state = ProcessState::Blocked;
    make_resource(&mut process, 3, 8);
    allocate_until_due(&mut process);

    let disposition = end_quantum(&mut scheduler, &mut process);

    assert_eq!(disposition, Disposition::Parked);
    assert_eq!(scheduler.collections.len(), 1);
    assert_eq!(scheduler.collections[0].boundary, CollectionBoundary::Park);
    assert!(scheduler.exits.is_empty(), "a park is not an exit");
    assert_eq!(scheduler.destructors.len(), 1);
    assert_eq!(process.state, ProcessState::Blocked);
}

/// A resource whose cleanup an owner claimed has no destructor to run.
#[test]
fn a_claimed_resource_dispatches_no_destructor() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    process.state = ProcessState::Running;
    let stub = make_resource(&mut process, 1, 1);
    let stub = unsafe { crate::resource::ResourceStub::from_raw(stub.heap_addr().expect("stub addr")) };
    assert!(stub.claim());

    end_quantum(&mut scheduler, &mut process);

    assert!(scheduler.destructors.is_empty());
    assert_eq!(process.counters.dtors_dispatched, 0);
}

/// A destructor that yields would overwrite the process's own continuation, so
/// the core faults instead of continuing.
#[test]
#[should_panic(expected = "a destructor must finish within one quantum")]
fn a_destructor_that_yields_is_a_fault() {
    struct Yielding(Recording);
    impl Scheduler for Yielding {
        fn core(&mut self) -> &mut SchedulingCore {
            self.0.core()
        }
        fn tasks(&mut self) -> &mut ProcTable {
            self.0.tasks()
        }
        fn wake_expired(&mut self, pid: PidId, timer: TimerId) {
            self.0.wake_expired(pid, timer);
        }
        fn observe(&mut self, event: RuntimeEvent<'_>) {
            self.0.observe(event);
        }
        fn retire(&mut self, process: &mut Process) {
            self.0.retire(process);
        }
        fn run_destructor(&mut self, process: &mut Process, _closure: u64, _payload: Stored) {
            let continuation = closure_ref_capturing(process, AnyValue::int(1));
            process.set_runnable_closure(continuation);
        }
    }
    let mut process = new_process();
    process.state = ProcessState::Running;
    make_resource(&mut process, 1, 1);

    end_quantum(&mut Yielding(Recording::new()), &mut process);
}

/// A claimed resource that a collection finds dead is released without a
/// destructor, and the collection does not need its closure.
#[test]
fn a_claimed_resource_freed_by_a_collection_dispatches_no_destructor() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    make_yielding(&mut process);
    let stub = make_resource(&mut process, 1, 1);
    let stub = unsafe { crate::resource::ResourceStub::from_raw(stub.heap_addr().expect("stub addr")) };
    assert!(stub.claim());
    allocate_until_due(&mut process);

    end_quantum(&mut scheduler, &mut process);

    assert_eq!(scheduler.collections.len(), 1);
    assert!(scheduler.destructors.is_empty());
    assert_eq!(process.heap.off_heap_head, 0);
}

const BINARY_BYTES: usize = 100_000;

/// Make a shared binary of `BINARY_BYTES` through the process, as compiled code
/// does, and drop it.
fn make_dead_binary(process: &mut Process) -> AnyValue {
    process.alloc_bitstring_with(BINARY_BYTES, (BINARY_BYTES * 8) as u64, |dest| {
        dest.fill(std::mem::MaybeUninit::new(7));
    })
}

/// A process that makes binaries and drops them owes a collection by the bytes
/// they hold off-heap, though its heap stays a few hundred bytes.
#[test]
fn a_process_making_dead_binaries_is_collected_once_their_bytes_reach_the_binary_budget() {
    let mut process = new_process();
    make_yielding(&mut process);

    make_dead_binary(&mut process);
    make_dead_binary(&mut process);
    assert!(!process.needs_boundary_gc(), "200,000 binary bytes are under 256 KiB");

    make_dead_binary(&mut process);
    assert!(
        process.needs_boundary_gc(),
        "300,000 binary bytes are over 256 KiB, with the heap itself far under its budget"
    );

    let mut scheduler = Recording::new();
    end_quantum(&mut scheduler, &mut process);

    let [collection] = &scheduler.collections[..] else {
        panic!("one collection: {:?}", scheduler.collections);
    };
    assert_eq!(collection.stats.young_binary_bytes, 3 * BINARY_BYTES as u64);
    assert_eq!(collection.stats.binary_budget, 256 * 1024);
    assert!(
        collection.stats.young_bytes < collection.stats.young_budget,
        "the heap rule did not make this collection due"
    );
    assert_eq!(process.heap.binary_budget.young_binary_bytes(), 0);
    assert!(!process.needs_boundary_gc(), "the dead binaries are gone");
}

/// The budget after a collection is the binary bytes the heap holds: a process
/// that keeps a large binary is not collected for each one it makes after.
#[test]
fn the_binary_budget_follows_the_binary_bytes_the_heap_holds() {
    let mut process = new_process();
    make_yielding(&mut process);
    let kept = process.alloc_bitstring_with(2 * 1024 * 1024, 2 * 1024 * 1024 * 8, |dest| {
        dest.fill(std::mem::MaybeUninit::new(1));
    });
    let mut roots = [kept.ref_word()];

    process.heap.collect_stats(&mut roots);

    assert_eq!(process.heap.binary_budget.held_binary_bytes(), 2 * 1024 * 1024);
    assert_eq!(process.heap.binary_budget.budget(), 2 * 1024 * 1024);
}

/// The allocation that brings the binary bytes to the budget spends the rest of
/// the quantum, so the collection runs at the boundary and not after a quantum
/// of further binaries.
#[test]
fn the_quantum_ends_at_the_allocation_that_reaches_the_binary_budget() {
    let mut process = new_process();
    make_yielding(&mut process);
    process.reset_reduction_budget();
    let budget = process.reductions_remaining;

    make_dead_binary(&mut process);
    make_dead_binary(&mut process);
    assert_eq!(
        process.reductions_remaining, budget,
        "under the budget the quantum is whole"
    );

    make_dead_binary(&mut process);
    assert_eq!(
        process.reductions_remaining, 0,
        "the crossing allocation ended the quantum"
    );
}

/// A message copy lands on the receiver's heap and counts toward its budget,
/// but it is not an allocation by the process that is running, so no quantum is
/// cut.
#[test]
fn a_binary_made_on_a_heap_without_going_through_its_process_cuts_no_quantum() {
    let mut process = new_process();
    process.reset_reduction_budget();
    let budget = process.reductions_remaining;

    for _ in 0..3 {
        process
            .heap
            .alloc_bitstring_with(BINARY_BYTES, (BINARY_BYTES * 8) as u64, |dest| {
                dest.fill(std::mem::MaybeUninit::new(7));
            });
    }

    assert_eq!(process.reductions_remaining, budget);
    assert!(
        process.needs_boundary_gc(),
        "the binary bytes still make a collection due"
    );
}

/// Push six-word frames until the region holds three chunks, then release back
/// to the first of them: the process went two chunk boundaries deep and came
/// back. Returns with the three chunks still held.
fn go_two_chunks_deep_and_back(process: &mut Process) {
    let shape = crate::any_value::ContinuationShape {
        words: 6,
        refs: 0,
        pairs: 0,
    };
    let push = |process: &mut Process| {
        let at = process.region.push(shape.size());
        // SAFETY: `at` is a fresh frame of `shape.size()` bytes; the header and
        // the six raw words make it whole.
        unsafe {
            (at as *mut u64).write(shape.header_word(0));
            for word in 0..6 {
                crate::any_value::continuation_word_slot(at, word).write(word as u64);
            }
        }
        at
    };
    push(process);
    let mut first_past_the_base = None;
    while process.region.chunk_count() < 3 {
        let at = push(process);
        first_past_the_base.get_or_insert(at);
    }
    process
        .region
        .release(first_past_the_base.expect("reaching a third chunk pushes past the first frame"));
    assert_eq!(
        process.region.chunk_count(),
        3,
        "a release moves the top and frees no chunk"
    );
}

/// A process that parks gives back the chunks its frames no longer reach: it
/// keeps the chunk its top is in and one spare.
#[test]
fn a_parked_process_holds_its_live_chunk_and_one_spare() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    go_two_chunks_deep_and_back(&mut process);
    process.state = ProcessState::Blocked;

    assert_eq!(end_quantum(&mut scheduler, &mut process), Disposition::Parked);

    assert!(scheduler.collections.is_empty(), "no collection was due");
    assert_eq!(
        process.region.chunk_count(),
        2,
        "the park trims to the live chunk and one spare"
    );
}

/// A yield does not trim, so a process that only yields pays nothing for it.
/// What it went deep for stays held until its next collection, which trims.
#[test]
fn a_yielding_process_keeps_its_chunks_until_its_next_collection() {
    let mut scheduler = Recording::new();
    let mut process = new_process();
    make_yielding(&mut process);
    go_two_chunks_deep_and_back(&mut process);

    assert_eq!(end_quantum(&mut scheduler, &mut process), Disposition::Requeue);
    assert!(scheduler.collections.is_empty(), "no collection was due");
    assert_eq!(process.region.chunk_count(), 3, "a yield does not trim");

    allocate_until_due(&mut process);
    assert_eq!(end_quantum(&mut scheduler, &mut process), Disposition::Requeue);
    assert_eq!(scheduler.collections.len(), 1, "the heap was due");
    assert_eq!(process.region.chunk_count(), 2, "the collection trims");
}
