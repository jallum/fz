//! Monitors: asking to hear when another process ends, and telling those that
//! asked.
//!
//! A request is a signal queued on the process it names, through the same
//! gift queue a message takes, so it keeps its place among that sender's
//! messages; the target applies it to its own [`Relations`](crate::relations::Relations) when it next
//! drains the queue and is not woken for it. When a process ends,
//! [`end_signals`] sends each watcher `{:DOWN, reference, :process, pid, reason}`
//! as an ordinary message, after every message the process sent earlier, and
//! then the `down` signal that ends the watcher's hold on the monitor. A
//! monitor of a process that is gone is answered at once, with the reason
//! `:noproc`.

use crate::any_value::{AnyValue, AnyValueRef, Stored, ValueKind};
use crate::ir_runtime::{fz_tuple_elem, fz_tuple_size};
use crate::link::end_link;
use crate::process::{PidId, Process};
use crate::relations::{ExitOutcome, MonitorRef, Signal, SignalKind};
use crate::sched::{Gift, GiftPayload, self_send};
use crate::sched_core::Scheduler;
use crate::scheduler_hooks::{DemonitorHook, MonitorHook};
use crate::telemetry::{RuntimeEvent, SignalEvent};

/// `watcher`, the running process, monitors `target` under `reference`. A
/// process monitoring itself is never told anything, so it holds nothing.
pub fn monitor<S: Scheduler + ?Sized>(scheduler: &mut S, watcher: &mut Process, target: PidId, reference: MonitorRef) {
    if target == watcher.pid {
        return;
    }
    let signal = Signal {
        kind: SignalKind::Monitor(reference),
        from: watcher.pid,
    };
    if send_signal(scheduler, signal, target) {
        watcher.relations_mut().hold(reference, target);
    } else {
        let reason = noproc(watcher);
        let down = down_message(watcher, reference, target, reason);
        self_send(watcher, Stored::of(down));
    }
}

/// `watcher`, the running process, stops holding the monitor `reference`. A
/// reference it holds none of, one whose process has ended, or one it has
/// already released changes nothing.
pub fn demonitor<S: Scheduler + ?Sized>(scheduler: &mut S, watcher: &mut Process, reference: MonitorRef) {
    let Some(target) = watcher
        .relations
        .as_mut()
        .and_then(|relations| relations.release(reference))
    else {
        return;
    };
    let signal = Signal {
        kind: SignalKind::Demonitor(reference),
        from: watcher.pid,
    };
    send_signal(scheduler, signal, target);
}

/// Remove from `process`'s mailbox the `:DOWN` of the monitor `reference`, if
/// it is there. The process is running, so nothing can add one meanwhile.
pub fn flush_down(process: &mut Process, reference: MonitorRef) {
    let process_ptr: *mut Process = process;
    let found = process
        .mailbox
        .first_match::<_, std::convert::Infallible>(|message| {
            Ok(is_down_of(process_ptr, message, reference).then_some(()))
        })
        .unwrap_or_else(|never| match never {});
    if let Some((index, ())) = found {
        process.mailbox.discard(index);
    }
}

/// What the end of `process` does to the others: the signals pending on it are
/// answered, every process watching it hears `:DOWN`, every process linked to
/// it hears its exit reason, and every process it watched is told it no longer
/// does. A process that never made or received a monitor or a link has nothing
/// to do.
pub fn end_signals<S: Scheduler + ?Sized>(scheduler: &mut S, process: &mut Process) {
    apply_pending_signals(scheduler, process);
    let Some(mut relations) = process.relations.take() else {
        return;
    };
    let pid = process.pid;
    for (reference, watcher) in relations.drain_watchers() {
        announce_down(scheduler, process, reference, watcher);
    }
    for target in relations.drain_links() {
        end_link(scheduler, process, target);
    }
    for (reference, target) in relations.drain_holds() {
        let signal = Signal {
            kind: SignalKind::Demonitor(reference),
            from: pid,
        };
        send_signal(scheduler, signal, target);
    }
}

/// Apply the signals still queued on `process`: a monitor that arrived after
/// its last dispatch is answered like any other, and an exit signal changes
/// nothing, the process being gone. Messages queued with them
/// go with the process.
fn apply_pending_signals<S: Scheduler + ?Sized>(scheduler: &mut S, process: &mut Process) {
    let pid = process.pid;
    let mut delivery = process.delivery.borrow_mut();
    while let Some(Gift { payload, .. }) = delivery.pop_gift() {
        if let GiftPayload::Signal(signal) = payload {
            let outcome = match signal.kind {
                SignalKind::Exit(_) | SignalKind::LinkExit(_) => Some(ExitOutcome::Ignored),
                _ => {
                    process.relations.get_or_insert_with(Box::default).apply(signal);
                    None
                }
            };
            scheduler.observe(RuntimeEvent::Signal(SignalEvent::handled(signal, pid, outcome)));
        }
    }
}

/// Tell `watcher` that `process` has ended: the `:DOWN` message, and then the
/// signal that releases the watcher's monitor. A watcher that has ended too
/// hears nothing.
fn announce_down<S: Scheduler + ?Sized>(
    scheduler: &mut S,
    process: &mut Process,
    reference: MonitorRef,
    watcher: PidId,
) {
    let reason = process.exit_reason.expect("a process that ended has its reason");
    let down = down_message(process, reference, process.pid, reason.value("an exit reason"));
    scheduler.send(process, watcher, Stored::of(down));
    let signal = Signal {
        kind: SignalKind::Down(reference),
        from: process.pid,
    };
    send_signal(scheduler, signal, watcher);
}

/// Queue `signal` on `to` and report it; `false` when `to` has ended. The
/// receiver is not woken.
pub(crate) fn send_signal<S: Scheduler + ?Sized>(scheduler: &mut S, signal: Signal, to: PidId) -> bool {
    let Some(task) = scheduler.tasks().get_ptr(to) else {
        return false;
    };
    // SAFETY: the table keeps the process at its address, and nothing here exits it.
    let task = unsafe { &*task };
    task.delivery.borrow_mut().push_gift(Gift {
        segment: crate::heap::GiftSegment::empty(),
        payload: GiftPayload::Signal(signal),
    });
    scheduler.observe(RuntimeEvent::Signal(SignalEvent::sent(signal, to)));
    true
}

/// `{:DOWN, reference, :process, pid, reason}` on `process`'s heap.
fn down_message(process: &mut Process, reference: MonitorRef, pid: PidId, reason: AnyValue) -> AnyValue {
    let atom = |name: &str| AnyValue::atom(process.node.intern_atom(name));
    let elements = [
        atom("DOWN"),
        AnyValue::Opaque(ValueKind::REF, reference),
        atom("process"),
        AnyValue::Opaque(ValueKind::PID, u64::from(pid)),
        reason,
    ];
    process.heap.alloc_tuple(&elements)
}

fn noproc(process: &Process) -> AnyValue {
    AnyValue::atom(process.node.intern_atom("noproc"))
}

/// Whether `message` is the `:DOWN` of the monitor `reference`.
fn is_down_of(process: *mut Process, message: Stored, reference: MonitorRef) -> bool {
    let AnyValue::HeapRef(tuple) = message.value("a message in the mailbox") else {
        return false;
    };
    let word = tuple.raw_word();
    if fz_tuple_size(process, word) != DOWN_ARITY {
        return false;
    }
    let field = |index| {
        AnyValueRef::from_raw_word(fz_tuple_elem(process, word, index))
            .ok()
            .and_then(|field| AnyValue::from_ref(field).ok())
    };
    let tag = field(0);
    let is_down =
        matches!(tag, Some(AnyValue::Atom(id)) if unsafe { &*process }.node.atom_name(id).as_deref() == Some("DOWN"));
    is_down && field(1) == Some(AnyValue::Opaque(ValueKind::REF, reference))
}

const DOWN_ARITY: i64 = 5;

/// The `ExecCtx::monitor` hook of scheduler type `S`. The context's erased
/// scheduler handle must point at an `S`.
pub fn monitor_hook<S: Scheduler>() -> MonitorHook {
    monitor_on::<S>
}

/// The `ExecCtx::demonitor` hook of scheduler type `S`. The context's erased
/// scheduler handle must point at an `S`.
pub fn demonitor_hook<S: Scheduler>() -> DemonitorHook {
    demonitor_on::<S>
}

extern "C" fn monitor_on<S: Scheduler>(watcher: *mut Process, scheduler: *mut (), target: u32, reference: u64) {
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    monitor(scheduler, unsafe { &mut *watcher }, target, reference);
}

extern "C" fn demonitor_on<S: Scheduler>(watcher: *mut Process, scheduler: *mut (), reference: u64) {
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    demonitor(scheduler, unsafe { &mut *watcher }, reference);
}

#[cfg(test)]
#[path = "monitor_test.rs"]
mod monitor_test;
