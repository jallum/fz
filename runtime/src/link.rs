//! Links: two processes that end together unless one of them traps exits.
//!
//! Both ends of a link record it in their [`Relations`](crate::relations::Relations).
//! The caller of `Process.link/1` records its own end and queues a `link`
//! signal on the other process, which records its end when it next drains its
//! queue; `Process.unlink/1` forgets the caller's end and queues an `unlink`
//! signal the same way. Neither signal wakes anyone, and each keeps its place
//! among the sender's messages. A link to a process that is gone is answered at
//! once: a caller that traps exits is sent `{:EXIT, pid, :noproc}`, and one
//! that does not is refused, so that `Process.link/1` raises.
//!
//! When a process ends, [`end_link`] tells each process it is linked to, as
//! [`exit_signal::link_exit`](crate::exit_signal::link_exit) does, and then
//! sends the `unlink` signal that ends the other process's record of the link.

use crate::any_value::{AnyValue, Stored, ValueKind};
use crate::exit_signal::link_exit;
use crate::monitor::send_signal;
use crate::process::{PidId, Process};
use crate::relations::{Signal, SignalKind};
use crate::sched::self_send;
use crate::sched_core::Scheduler;
use crate::scheduler_hooks::{LinkHook, UnlinkHook};

/// `caller`, the running process, links to `target`. Answers whether it
/// succeeded: it fails only when `target` is gone and `caller` does not trap
/// exits. A process linking to itself, or to a process it is linked to,
/// changes nothing.
pub fn link<S: Scheduler + ?Sized>(scheduler: &mut S, caller: &mut Process, target: PidId) -> bool {
    if target == caller.pid || caller.relations.as_ref().is_some_and(|held| held.is_linked(target)) {
        return true;
    }
    let signal = Signal {
        kind: SignalKind::Link,
        from: caller.pid,
    };
    if send_signal(scheduler, signal, target) {
        caller.relations_mut().link(target);
        true
    } else if caller.trap_exit {
        let tag = AnyValue::atom(caller.node.intern_atom("EXIT"));
        let from = AnyValue::Opaque(ValueKind::PID, u64::from(target));
        let reason = AnyValue::atom(caller.node.intern_atom("noproc"));
        let message = caller.heap.alloc_tuple(&[tag, from, reason]);
        self_send(caller, Stored::of(message));
        true
    } else {
        false
    }
}

/// `caller`, the running process, stops being linked to `target`. A process it
/// is not linked to, or that has ended, changes nothing. An `{:EXIT, ..}`
/// message the link had already put in the caller's mailbox stays there.
pub fn unlink<S: Scheduler + ?Sized>(scheduler: &mut S, caller: &mut Process, target: PidId) {
    if !caller.relations.as_mut().is_some_and(|held| held.unlink(target)) {
        return;
    }
    let signal = Signal {
        kind: SignalKind::Unlink,
        from: caller.pid,
    };
    send_signal(scheduler, signal, target);
}

/// `process` has ended: tell `target`, which it was linked to, with its exit
/// reason, and then that the link is over.
pub fn end_link<S: Scheduler + ?Sized>(scheduler: &mut S, process: &mut Process, target: PidId) {
    let reason = process.exit_reason.expect("a process that ended has its reason");
    link_exit(scheduler, process, target, reason);
    let signal = Signal {
        kind: SignalKind::Unlink,
        from: process.pid,
    };
    send_signal(scheduler, signal, target);
}

/// The `ExecCtx::link` hook of scheduler type `S`. The context's erased
/// scheduler handle must point at an `S`.
pub fn link_hook<S: Scheduler>() -> LinkHook {
    link_on::<S>
}

/// The `ExecCtx::unlink` hook of scheduler type `S`. The context's erased
/// scheduler handle must point at an `S`.
pub fn unlink_hook<S: Scheduler>() -> UnlinkHook {
    unlink_on::<S>
}

extern "C" fn link_on<S: Scheduler>(caller: *mut Process, scheduler: *mut (), target: u32) -> bool {
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    link(scheduler, unsafe { &mut *caller }, target)
}

extern "C" fn unlink_on<S: Scheduler>(caller: *mut Process, scheduler: *mut (), target: u32) {
    let scheduler = unsafe { &mut *(scheduler as *mut S) };
    unlink(scheduler, unsafe { &mut *caller }, target);
}

#[cfg(test)]
#[path = "link_test.rs"]
mod link_test;
