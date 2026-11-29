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
//!
//! The end of a linked process reaches the process it is linked to the same
//! way ([`link_exit`]), as the signal `LinkExit`: the reason is an ordinary one,
//! so `:kill` is neither untrappable nor turned into `:killed` there.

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
    if target == sender.pid {
        let signal = Signal {
            kind: SignalKind::Exit(reason),
            from: sender.pid,
        };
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
    let kill = sender.is_atom(reason, "kill");
    if task.trap_exit && !kill {
        send_as_message(scheduler, sender, task.pid, SignalKind::Exit, reason);
        return false;
    }
    queue(scheduler, sender, task, SignalKind::Exit, reason);
    if kill || !sender.is_atom(reason, "normal") {
        scheduler.core().make_runnable(target, &mut task.state);
    }
    false
}

/// `ended`, the process whose end is being signalled, tells `target`, which it
/// was linked to, that it ended with `reason`. The signal is the one
/// `exit` sends, except that `:kill` is an ordinary reason: a target that traps
/// exits is sent `{:EXIT, ended, reason}`, and any other reason but `:normal`
/// ends one that does not. A target that has ended is not signalled.
pub fn link_exit<S: Scheduler + ?Sized>(scheduler: &mut S, ended: &mut Process, target: PidId, reason: Stored) {
    let Some(task) = scheduler.tasks().get_ptr(target) else {
        return;
    };
    // SAFETY: the table keeps the process at its address, and nothing here exits it.
    let task = unsafe { &mut *task };
    if task.trap_exit {
        send_as_message(scheduler, ended, task.pid, SignalKind::LinkExit, reason);
        return;
    }
    queue(scheduler, ended, task, SignalKind::LinkExit, reason);
    if !ended.is_atom(reason, "normal") {
        scheduler.core().make_runnable(target, &mut task.state);
    }
}

/// `{:EXIT, sender, reason}` goes to `target` as an ordinary send does, and the
/// signal `kind` it stands for is reported handled with the outcome `message`.
fn send_as_message<S: Scheduler + ?Sized>(
    scheduler: &mut S,
    sender: &mut Process,
    target: PidId,
    kind: fn(Stored) -> SignalKind,
    reason: Stored,
) {
    let tag = AnyValue::atom(sender.node.intern_atom("EXIT"));
    let from = AnyValue::Opaque(ValueKind::PID, u64::from(sender.pid));
    let message = sender
        .heap
        .alloc_tuple(&[tag, from, reason.value("an exit signal's reason")]);
    scheduler.send(sender, target, Stored::of(message));
    let signal = Signal {
        kind: kind(reason),
        from: sender.pid,
    };
    scheduler.observe(RuntimeEvent::Signal(SignalEvent::handled(
        signal,
        target,
        Some(ExitOutcome::Message),
    )));
}

/// Copy `reason` into a gift on the sender's heap and queue it on `task` as the
/// signal `kind` makes of it.
fn queue<S: Scheduler + ?Sized>(
    scheduler: &mut S,
    sender: &mut Process,
    task: &Process,
    kind: fn(Stored) -> SignalKind,
    reason: Stored,
) {
    let (segment, copied) = gift_copy_one(&mut sender.heap, reason);
    let signal = Signal {
        kind: kind(copied),
        from: sender.pid,
    };
    task.delivery.borrow_mut().push_gift(Gift {
        segment,
        payload: GiftPayload::Signal(signal),
    });
    scheduler.observe(RuntimeEvent::Signal(SignalEvent::sent(signal, task.pid)));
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
