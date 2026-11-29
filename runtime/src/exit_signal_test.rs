use super::*;
use crate::process::{ExitClass, ProcessState};
use crate::sched::drain_in_queue;
use crate::sched_core::end_quantum;
use crate::signal_table::Table;

fn atom(process: &Process, name: &str) -> Stored {
    Stored::of(AnyValue::atom(process.node.intern_atom(name)))
}

fn reason_name(process: &Process) -> String {
    let AnyValue::Atom(id) = process.exit_reason.expect("it ended").value("a reason") else {
        panic!("the reason is an atom");
    };
    process.node.atom_name(id).expect("an atom has a name").to_string()
}

/// Intent: `:kill` ends a process that traps exits as it ends one that does
/// not, with `:killed`, and wakes it so that it can be ended.
#[test]
fn kill_ends_a_process_that_traps_exits_with_killed_and_wakes_it() {
    let mut table = Table::new();
    let sender = table.spawn();
    let target = table.spawn();
    target.trap_exit = true;
    target.state = ProcessState::Blocked;
    let reason = atom(sender, "kill");

    assert!(!exit(&mut table, sender, target.pid, reason));
    assert_eq!(table.core.queued(), &[target.pid]);
    drain_in_queue(target, |_| {});

    assert!(target.has_ended());
    assert_eq!(target.exit_class, ExitClass::Killed);
    assert_eq!(reason_name(target), "killed");
}

/// Intent: `:normal` from another process leaves a process that does not trap
/// exits as it is, and wakes no one.
#[test]
fn normal_from_another_process_is_ignored_and_wakes_no_one() {
    let mut table = Table::new();
    let sender = table.spawn();
    let target = table.spawn();
    target.state = ProcessState::Blocked;

    exit(&mut table, sender, target.pid, atom(sender, "normal"));
    assert!(table.core.queued().is_empty());
    let mut outcomes = Vec::new();
    drain_in_queue(target, |event| outcomes.push(event.outcome));

    assert_eq!(outcomes, [Some(ExitOutcome::Ignored)]);
    assert!(!target.has_ended());
}

/// Intent: any other reason ends a process that does not trap exits with that
/// reason, and the signals behind it in the queue wait for its end to answer.
#[test]
fn another_reason_ends_the_process_and_stops_the_drain() {
    let mut table = Table::new();
    let sender = table.spawn();
    let target = table.spawn();
    target.state = ProcessState::Blocked;

    exit(&mut table, sender, target.pid, atom(sender, "boom"));
    exit(&mut table, sender, target.pid, atom(sender, "again"));
    let mut outcomes = Vec::new();
    drain_in_queue(target, |event| outcomes.push(event.outcome));

    assert_eq!(outcomes, [Some(ExitOutcome::Ended)]);
    assert_eq!(reason_name(target), "boom");
    assert_eq!(target.exit_class, ExitClass::Exit);
    assert_eq!(target.delivery.borrow().queued_gifts().count(), 1, "the second waits");
    end_quantum(&mut table, target);
    assert!(
        table
            .signals
            .iter()
            .any(|event| event.outcome == Some(ExitOutcome::Ignored))
    );
}

/// Intent: a process that traps exits is sent `{:EXIT, from, reason}` as an
/// ordinary message, and no signal is queued on it.
#[test]
fn a_trapping_process_is_sent_a_message_and_no_signal() {
    let mut table = Table::new();
    let sender = table.spawn();
    let target = table.spawn();
    target.trap_exit = true;

    exit(&mut table, sender, target.pid, atom(sender, "boom"));
    assert_eq!(target.delivery.borrow().queued_gifts().count(), 1);
    drain_in_queue(target, |_| {});

    assert_eq!(target.mailbox.len(), 1);
    assert!(!target.has_ended());
    assert_eq!(table.signals.len(), 1);
    assert_eq!(table.signals[0].outcome, Some(ExitOutcome::Message));
}

/// Intent: a process that signals itself answers at once: it ends before its
/// next expression, and `:normal` ends it too.
#[test]
fn a_process_that_exits_itself_ends_at_once_even_for_normal() {
    let mut table = Table::new();
    let _main = table.spawn();
    let process = table.spawn();
    let reason = atom(process, "normal");

    assert!(exit(&mut table, process, process.pid, reason));

    assert!(process.has_ended());
    assert_eq!(process.exit_class, ExitClass::Normal);
    assert!(table.reports.is_empty(), "a process that is not main reports nothing");
}

/// Intent: the main process that a signal ends, even with `:normal`, reports
/// itself as Elixir's command line does and fails the program; the same signal
/// ends another process without a word.
#[test]
fn a_main_process_ended_by_a_signal_reports_it_and_fails_even_for_normal() {
    let mut table = Table::new();
    let main = table.spawn();
    let reason = atom(main, "normal");

    assert!(exit(&mut table, main, main.pid, reason));

    assert_eq!(table.reports.as_slice(), ["** (EXIT from #PID<0.1.0>) normal"]);
    assert_eq!(main.exit_class, ExitClass::Exit);
    assert_eq!(main.exit_status(), 1);
}

/// Intent: a signal for a process that has ended is dropped, and wakes no one.
#[test]
fn a_signal_to_a_process_that_is_gone_does_nothing() {
    let mut table = Table::new();
    let sender = table.spawn();
    let gone = table.spawn();
    let pid = gone.pid;
    table.tasks.retire(pid);

    assert!(!exit(&mut table, sender, pid, atom(sender, "kill")));
    assert!(table.core.queued().is_empty());
    assert!(table.signals.is_empty());
}
