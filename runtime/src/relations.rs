//! What a process holds toward other processes, and the signals that change it.
//!
//! A process that never monitors and is never monitored has no `Relations`:
//! the record is allocated on first use and a process pays one null check for
//! it at exit. A request for a relation travels as a [`Signal`] queued on the
//! process it names, and that process applies the signal to its own record
//! when it drains its in-queue, so a record is only ever written by its owner.

use crate::any_value::Stored;
use crate::process::PidId;

/// A monitor's reference: the word of the `ref` value `Process.monitor/1`
/// returns.
pub type MonitorRef = u64;

/// What a signal asks of the process it reaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignalKind {
    /// `from` monitors the receiver under this reference: remember to tell it
    /// when the receiver ends.
    Monitor(MonitorRef),
    /// `from` no longer monitors the receiver under this reference: forget it.
    Demonitor(MonitorRef),
    /// The receiver's monitor of `from` under this reference is over, because
    /// `from` ended and said so: forget that it holds it.
    Down(MonitorRef),
    /// `from` asks the receiver to exit with this reason, which is stored in
    /// the gift segment the signal travels with.
    Exit(Stored),
}

impl SignalKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::Monitor(_) => "monitor",
            Self::Demonitor(_) => "demonitor",
            Self::Down(_) => "down",
            Self::Exit(_) => "exit",
        }
    }

    /// The monitor this signal is about; an exit signal is about none.
    pub fn reference(self) -> Option<MonitorRef> {
        match self {
            Self::Monitor(reference) | Self::Demonitor(reference) | Self::Down(reference) => Some(reference),
            Self::Exit(_) => None,
        }
    }
}

/// What a process did with an exit signal it received.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExitOutcome {
    /// The signal ended the process.
    Ended,
    /// The process traps exits, so the signal became a message.
    Message,
    /// The signal changed nothing: `:normal` from another process.
    Ignored,
}

impl ExitOutcome {
    pub fn name(self) -> &'static str {
        match self {
            Self::Ended => "ended",
            Self::Message => "message",
            Self::Ignored => "ignored",
        }
    }
}

/// A request or notice one process sends another about a relation between them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Signal {
    pub kind: SignalKind,
    /// The process that sent the signal.
    pub from: PidId,
}

/// The monitors a process holds and the monitors on it, each by reference.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Relations {
    /// The monitors this process holds: reference and the process monitored.
    holds: Vec<(MonitorRef, PidId)>,
    /// The monitors on this process: reference and the process watching.
    watchers: Vec<(MonitorRef, PidId)>,
}

impl Relations {
    /// Apply a relation signal that reached the owner of this record. An exit
    /// signal is not about a relation: the owner's process answers it.
    pub fn apply(&mut self, signal: Signal) {
        match signal.kind {
            SignalKind::Monitor(reference) => self.watchers.push((reference, signal.from)),
            SignalKind::Demonitor(reference) => self.watchers.retain(|(held, _)| *held != reference),
            SignalKind::Down(reference) => {
                self.release(reference);
            }
            SignalKind::Exit(_) => unreachable!("an exit signal is answered by the process, not its relations"),
        }
    }

    /// Record that this process monitors `target` under `reference`.
    pub fn hold(&mut self, reference: MonitorRef, target: PidId) {
        self.holds.push((reference, target));
    }

    /// Forget the monitor `reference` this process holds, answering the
    /// process it watched, or `None` when it holds none.
    pub fn release(&mut self, reference: MonitorRef) -> Option<PidId> {
        let index = self.holds.iter().position(|(held, _)| *held == reference)?;
        Some(self.holds.swap_remove(index).1)
    }

    /// The processes this process monitors, with the monitor's reference. The
    /// record forgets them.
    pub fn drain_holds(&mut self) -> impl Iterator<Item = (MonitorRef, PidId)> + '_ {
        self.holds.drain(..)
    }

    /// The processes watching this one, with the monitor's reference, in the
    /// order they began. The record forgets them.
    pub fn drain_watchers(&mut self) -> impl Iterator<Item = (MonitorRef, PidId)> + '_ {
        self.watchers.drain(..)
    }
}

#[cfg(test)]
#[path = "relations_test.rs"]
mod relations_test;
