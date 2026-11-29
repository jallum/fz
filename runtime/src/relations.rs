//! What a process holds toward other processes, and the signals that change it.
//!
//! A process that never monitors and is never monitored has no `Relations`:
//! the record is allocated on first use and a process pays one null check for
//! it at exit. A request for a relation travels as a [`Signal`] queued on the
//! process it names, and that process applies the signal to its own record
//! when it drains its in-queue, so a record is only ever written by its owner.

use crate::process::PidId;

/// A monitor's reference: the word of the `ref` value `Process.monitor/1`
/// returns.
pub type MonitorRef = u64;

/// What a signal asks of the process it reaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignalKind {
    /// `from` monitors the receiver: remember to tell it when the receiver ends.
    Monitor,
    /// `from` no longer monitors the receiver: forget it.
    Demonitor,
    /// The receiver's monitor of `from` is over, because `from` ended and said
    /// so: forget that it holds it.
    Down,
}

impl SignalKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::Monitor => "monitor",
            Self::Demonitor => "demonitor",
            Self::Down => "down",
        }
    }
}

/// A request or notice one process sends another about a relation between them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Signal {
    pub kind: SignalKind,
    pub reference: MonitorRef,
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
    /// Apply a signal that reached the owner of this record.
    pub fn apply(&mut self, signal: Signal) {
        match signal.kind {
            SignalKind::Monitor => self.watchers.push((signal.reference, signal.from)),
            SignalKind::Demonitor => self.watchers.retain(|(reference, _)| *reference != signal.reference),
            SignalKind::Down => {
                self.release(signal.reference);
            }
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
