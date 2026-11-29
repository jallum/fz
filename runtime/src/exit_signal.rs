//! Exit signals: `Process.exit/2`, sent from one process to another.
//!
//! The reason is a value, so it is copied into a gift segment on the sender's
//! heap and queued on the target as a signal, through the same in-queue a
//! message takes. The target answers it when it next drains the queue
//! (`Process::apply_exit`). The only decision the sender makes about its target
//! is whether to wake it:
//!
//! - `:kill` ends the target, so it wakes.
//! - A target that traps exits is sent `{:EXIT, sender, reason}` as the
//!   ordinary message it would become, so it wakes exactly as that send would
//!   wake it, and a parked receive that does not match it stays parked.
//! - `:normal` leaves a target that does not trap exits as it is, so it wakes
//!   no one.
//! - Any other reason ends the target, so it wakes.
//!
//! A process that exits itself answers the signal at once, so that its end
//! takes effect before its next expression.

use crate::any_value::{AnyValue, Stored, ValueKind};
use crate::process::{PidId, Process};
use crate::relations::{ExitOutcome, Signal, SignalKind};
use crate::sched::{Gift, GiftPayload, gift_copy_one};
use crate::sched_core::Scheduler;
use crate::scheduler_hooks::ExitHook;
use crate::telemetry::{RuntimeEvent, SignalEvent};

/// `sender`, the running process, signals `target` to exit with `reason`, a
/// value on the sender's heap. Answers whether the signal ended `sender`
/// itself, which then unwinds before its next expression. A target that has
/// ended is not signalled.
pub fn exit<S: Scheduler + ?Sized>(scheduler: &mut S, sender: &mut Process, target: PidId, reason: Stored) -> bool {
    let signal = Signal {
        kind: SignalKind::Exit(reason),
        from: sender.pid,
    };
    if target == sender.pid {
        let outcome = sender.apply_exit(sender.pid, reason);
        scheduler.observe(RuntimeEvent::Signal(SignalEvent::handled(
            signal,
            target,
            Some(outcome),
        )));
        return outcome == ExitOutcome::Ended;
    }
    let Some(task) = scheduler.tasks().get_ptr(target) else {
        return false;
    };
    // SAFETY: the table keeps the process at its address, and nothing here exits it.
    let task = unsafe { &mut *task };
    let kill = is_atom(sender, reason, "kill");
    if task.trap_exit && !kill {
        send_as_message(scheduler, sender, task.pid, signal);
        return false;
    }
    queue(scheduler, sender, task, reason);
    if kill || !is_atom(sender, reason, "normal") {
        scheduler.core().make_runnable(target, &mut task.state);
    }
    false
}

/// `{:EXIT, sender, reason}` goes to `target` as an ordinary send does.
fn send_as_message<S: Scheduler + ?Sized>(scheduler: &mut S, sender: &mut Process, target: PidId, signal: Signal) {
    let SignalKind::Exit(reason) = signal.kind else {
        unreachable!("an exit signal");
    };
    let tag = AnyValue::atom(sender.node.intern_atom("EXIT"));
    let from = AnyValue::Opaque(ValueKind::PID, u64::from(sender.pid));
    let message = sender
        .heap
        .alloc_tuple(&[tag, from, reason.value("an exit signal's reason")]);
    scheduler.send(sender, target, Stored::of(message));
    scheduler.observe(RuntimeEvent::Signal(SignalEvent::handled(
        signal,
        target,
        Some(ExitOutcome::Message),
    )));
}

/// Copy `reason` into a gift on the sender's heap and queue it on `task`.
fn queue<S: Scheduler + ?Sized>(scheduler: &mut S, sender: &mut Process, task: &Process, reason: Stored) {
    let (segment, copied) = gift_copy_one(&mut sender.heap, reason);
    let signal = Signal {
        kind: SignalKind::Exit(copied),
        from: sender.pid,
    };
    task.delivery.borrow_mut().push_gift(Gift {
        segment,
        payload: GiftPayload::Signal(signal),
    });
    scheduler.observe(RuntimeEvent::Signal(SignalEvent::sent(signal, task.pid)));
}

fn is_atom(process: &Process, value: Stored, name: &str) -> bool {
    match value.value("an exit signal's reason") {
        AnyValue::Atom(id) => process.node.atom_name(id).as_deref() == Some(name),
        _ => false,
    }
}

/// The `ExecCtx::exit` hook of scheduler type `S`. The context's erased
/// scheduler handle must point at an `S`.
pub fn exit_hook<S: Scheduler>() -> ExitHook {
    exit_on::<S>
}

extern "C" fn exit_on<S: Scheduler>(
    sender: *mut Process,
    scheduler: *mut (),
    target: u32,
    reason_word: u64,
    reason_kind: u64,
) -> bool {
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    let reason = Stored {
        word: reason_word,
        kind: reason_kind,
    };
    exit(scheduler, unsafe { &mut *sender }, target, reason)
}

#[cfg(test)]
#[path = "exit_signal_test.rs"]
mod exit_signal_test;
