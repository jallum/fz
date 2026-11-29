use super::*;
use crate::process::{Disposition, ExitClass, ProcessState};
use crate::relations::ExitOutcome;
use crate::sched::{GiftPayload, drain_in_queue};
use crate::sched_core::end_quantum;
use crate::signal_table::Table;
use crate::telemetry::{SignalEvent, SignalPhase};

/// Everything queued on `process` since its last dispatch, applied as a
/// dispatch applies it.
fn dispatch(process: &mut Process) {
    assert!(drain_in_queue(process, |_| {}).is_none(), "no process here is parked");
}

/// The kinds of gift queued on `process`, oldest first.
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

fn atom(process: &Process, name: &str) -> AnyValue {
    AnyValue::atom(process.node.intern_atom(name))
}

/// Ends `process` the way the scheduler does after its quantum.
fn end(table: &mut Table, process: &mut Process, class: ExitClass, reason: AnyValue) {
    process.end_with(class, Stored::of(reason));
    process.state = ProcessState::Running;
    assert_eq!(end_quantum(table, process), Disposition::Exited);
}

/// A link of `a` to `b`, both applied.
fn linked(table: &mut Table) -> (&'static mut Process, &'static mut Process) {
    let a = table.spawn();
    let b = table.spawn();
    assert!(link(table, a, b.pid));
    dispatch(b);
    (a, b)
}

/// The signals sent, as kind, sender and receiver.
fn sent(table: &Table) -> Vec<(&'static str, PidId, PidId)> {
    table
        .signals
        .iter()
        .filter(|event| event.phase == SignalPhase::Sent)
        .map(|event| (event.signal.kind.name(), event.signal.from, event.to))
        .collect()
}

/// Intent: linking queues a signal on the other process, wakes no one, and
/// leaves the caller recording its own end; the other process records its end
/// only when it drains its queue.
#[test]
fn a_link_queues_a_signal_that_wakes_no_one_and_the_target_records_its_end_on_its_own_turn() {
    let mut table = Table::new();
    let a = table.spawn();
    let b = table.spawn();

    assert!(link(&mut table, a, b.pid));

    assert_eq!(queued(b), ["link"]);
    assert!(table.core.queued().is_empty(), "a signal wakes no one");
    assert!(a.relations.as_ref().unwrap().is_linked(b.pid));
    assert!(b.relations.is_none(), "the target has not looked yet");
    dispatch(b);
    assert!(b.relations.as_ref().unwrap().is_linked(a.pid));
    assert_eq!(sent(&table), [("link", a.pid, b.pid)]);
}

/// Intent: a process that links to itself, or to a process it is already
/// linked to, changes nothing and sends nothing.
#[test]
fn linking_to_oneself_or_again_changes_nothing() {
    let mut table = Table::new();
    let (a, b) = linked(&mut table);
    table.signals.clear();

    assert!(link(&mut table, a, a.pid));
    assert!(link(&mut table, a, b.pid));

    assert!(table.signals.is_empty());
    assert!(queued(a).is_empty() && queued(b).is_empty());
}

/// Intent: a caller that does not trap exits is refused a link to a process
/// that has ended, and holds nothing.
#[test]
fn a_link_to_an_ended_process_is_refused_to_a_caller_that_does_not_trap_exits() {
    let mut table = Table::new();
    let a = table.spawn();
    let gone = table.spawn();
    let gone_pid = gone.pid;
    table.tasks.retire(gone_pid);

    assert!(!link(&mut table, a, gone_pid));

    assert!(a.relations.is_none());
    assert!(a.mailbox.front().is_none());
    assert!(table.signals.is_empty());
}

/// Intent: a caller that traps exits is told at once, in its own mailbox, that
/// the process it linked to is gone: `{:EXIT, pid, :noproc}`.
#[test]
fn a_link_to_an_ended_process_is_answered_noproc_to_a_caller_that_traps_exits() {
    let mut table = Table::new();
    let a = table.spawn();
    a.trap_exit = true;
    let gone = table.spawn();
    let gone_pid = gone.pid;
    table.tasks.retire(gone_pid);

    assert!(link(&mut table, a, gone_pid));

    assert!(a.relations.is_none());
    let message = a.mailbox.front().expect("the answer is waiting");
    let AnyValue::HeapRef(tuple) = message.value("a message") else {
        panic!("the answer is a tuple");
    };
    let mut field = |index| {
        let word = crate::ir_runtime::fz_tuple_elem(a, tuple.raw_word(), index);
        AnyValue::from_ref(crate::any_value::AnyValueRef::from_raw_word(word).unwrap()).unwrap()
    };
    let (tag, from, reason) = (field(0), field(1), field(2));
    assert_eq!(tag, atom(a, "EXIT"));
    assert_eq!(from, AnyValue::Opaque(ValueKind::PID, u64::from(gone_pid)));
    assert_eq!(reason, atom(a, "noproc"));
}

/// Intent: unlinking forgets the caller's end at once and queues a signal that
/// makes the other process forget its end; one that is not linked, or has
/// ended, changes nothing.
#[test]
fn unlinking_removes_both_ends_and_one_that_is_not_linked_changes_nothing() {
    let mut table = Table::new();
    let (a, b) = linked(&mut table);
    table.signals.clear();

    unlink(&mut table, a, b.pid);
    unlink(&mut table, a, b.pid);

    assert!(!a.relations.as_ref().unwrap().is_linked(b.pid));
    assert_eq!(queued(b), ["unlink"]);
    dispatch(b);
    assert!(!b.relations.as_ref().unwrap().is_linked(a.pid));
    assert_eq!(sent(&table), [("unlink", a.pid, b.pid)]);
}

/// Intent: a process that ends with a reason other than `:normal` ends the
/// process it is linked to, behind the messages it sent that process earlier,
/// and wakes it so that it can be ended; the link is then over on both sides.
#[test]
fn an_ending_process_signals_its_link_behind_its_earlier_messages_and_wakes_it() {
    let mut table = Table::new();
    let (a, b) = linked(&mut table);
    a.state = ProcessState::Blocked;
    let earlier = atom(b, "earlier");
    table.send(b, a.pid, Stored::of(earlier));
    table.signals.clear();

    end(&mut table, b, ExitClass::Exit, atom(b, "bye"));

    assert_eq!(queued(a), ["message", "link_exit", "unlink"]);
    assert_eq!(table.core.queued(), &[a.pid]);
    dispatch(a);
    assert!(a.has_ended());
    assert_eq!(a.exit_class, ExitClass::Exit);
}

/// Intent: `:normal` is ignored by a linked process that does not trap exits,
/// wakes no one, and still ends the link.
#[test]
fn a_normal_ending_leaves_a_linked_process_alone_and_wakes_no_one() {
    let mut table = Table::new();
    let (a, b) = linked(&mut table);
    a.state = ProcessState::Blocked;

    end(&mut table, b, ExitClass::Normal, atom(b, "normal"));

    assert!(table.core.queued().is_empty());
    let mut outcomes = Vec::new();
    drain_in_queue(a, |event| outcomes.push((event.signal.kind.name(), event.outcome)));
    assert_eq!(outcomes, [("link_exit", Some(ExitOutcome::Ignored)), ("unlink", None)]);
    assert!(!a.has_ended());
    assert!(!a.relations.as_ref().unwrap().is_linked(b.pid));
}

/// Intent: a linked process that traps exits is sent `{:EXIT, pid, reason}` as
/// the message an ordinary send makes, for every reason: `:kill` as an
/// ordinary reason is not turned into `:killed`.
#[test]
fn a_trapping_link_is_sent_the_reason_as_a_message_and_kill_stays_kill() {
    let mut table = Table::new();
    let (a, b) = linked(&mut table);
    a.trap_exit = true;

    end(&mut table, b, ExitClass::Exit, atom(b, "kill"));

    assert_eq!(queued(a), ["message", "unlink"]);
    assert!(table.signals.iter().any(|event| event.phase == SignalPhase::Handled
        && event.signal.kind.name() == "link_exit"
        && event.outcome == Some(ExitOutcome::Message)));
}

/// Intent: a reason of `:kill` that a process ended with is an ordinary reason
/// along a link: a linked process that does not trap exits ends with `:kill`
/// itself, not `:killed`.
#[test]
fn kill_along_a_link_ends_a_plain_link_with_kill_not_killed() {
    let mut table = Table::new();
    let (a, b) = linked(&mut table);

    end(&mut table, b, ExitClass::Exit, atom(b, "kill"));
    dispatch(a);

    assert!(a.has_ended());
    assert_eq!(a.exit_reason.unwrap().value("reason"), atom(a, "kill"));
    assert_eq!(a.exit_class, ExitClass::Exit);
}

/// Intent: a process that ends after unlinking sends its former link nothing,
/// and one that ends while the unlink is still queued on it does not signal
/// the process that unlinked.
#[test]
fn an_unlinked_process_is_not_signalled_when_the_other_ends() {
    let mut table = Table::new();
    let (a, b) = linked(&mut table);
    unlink(&mut table, a, b.pid);
    table.signals.clear();

    end(&mut table, b, ExitClass::Exit, atom(b, "bye"));

    assert!(queued(a).is_empty(), "the unlink was applied before b signalled");
    assert!(sent(&table).is_empty());
}

/// Intent: when a linked chain ends at one end, each process that ends by the
/// signal signals the next, so every process of the chain ends with the reason.
#[test]
fn a_chain_of_links_ends_with_the_reason_of_its_first_process() {
    let mut table = Table::new();
    let a = table.spawn();
    let b = table.spawn();
    let c = table.spawn();
    link(&mut table, a, b.pid);
    link(&mut table, b, c.pid);
    dispatch(b);
    dispatch(c);

    end(&mut table, c, ExitClass::Exit, atom(c, "deep"));
    dispatch(b);
    assert!(b.has_ended());
    b.state = ProcessState::Running;
    end_quantum(&mut table, b);
    dispatch(a);

    assert!(a.has_ended());
    assert_eq!(a.exit_reason.unwrap().value("reason"), atom(a, "deep"));
}

/// Intent: a process that never links does no work for links at its end.
#[test]
fn a_process_that_never_links_sends_no_link_signal_when_it_ends() {
    let mut table = Table::new();
    let a = table.spawn();
    end(&mut table, a, ExitClass::Exit, atom(a, "bye"));
    assert!(
        table
            .signals
            .iter()
            .all(|event: &SignalEvent| event.signal.kind.name() != "link_exit")
    );
}
