//! The runtime events a scheduler reports and the one writer that renders them.
//!
//! The scheduling core raises each event through [`crate::sched_core::Scheduler::observe`],
//! so every scheduler is asked about every event and says what it does with it.
//! [`write_line`] is the single rendering of an event as a JSONL line; a host
//! that keeps a telemetry bus raises the matching typed raw event, and any sink
//! that writes the line calls the same function.

use crate::alloc_site::AllocSiteCount;
use crate::heap::{Footprint, GcStats, Heap, pool_footprint, pool_outstanding_blocks, pool_total_cached_blocks};
use crate::process::{Collection, PidId, Process};
use crate::relations::{ExitOutcome, Signal};
use crate::reuse_site::ReuseSiteCount;
use crate::sched::{ProbeOutcome, SendProbe};
use crate::timer::TimerId;
use std::fmt::Write as _;
use std::time::Duration;

/// The boundary between compiling a program and running it.
pub const EXECUTION_READY: [&str; 3] = ["fz", "runtime", "execution_ready"];
/// One per task exit; carries the pid and the live `Process`.
pub const PROCESS_EXITED: [&str; 3] = ["fz", "runtime", "process_exited"];
/// One each time the scheduling core sleeps for a pending timer; carries the
/// `Duration` it is about to wait.
pub const SCHEDULER_SLEPT: [&str; 3] = ["fz", "runtime", "scheduler_slept"];
/// One per receive-after timer a scheduler arms; carries the `TimerArmed`.
pub const TIMER_ARMED: [&str; 4] = ["fz", "runtime", "timer", "armed"];
/// One per timer whose deadline passed; carries the `TimerFired`.
pub const TIMER_FIRED: [&str; 4] = ["fz", "runtime", "timer", "fired"];
/// One per timer cancelled before its deadline; carries the `TimerCancelled`.
pub const TIMER_CANCELLED: [&str; 4] = ["fz", "runtime", "timer", "cancelled"];
/// One per cross-process send; carries the `SendProbe` the sender's probe made.
pub const SEND_PROBE: [&str; 4] = ["fz", "runtime", "send", "probe"];
/// One per signal a process sends and one per signal its receiver applies;
/// carries the `SignalEvent`.
pub const SIGNAL: [&str; 3] = ["fz", "runtime", "signal"];
/// One per heap collection a scheduler boundary performs; carries the
/// `Collection`, the `GcStats` the collection wrote and the `Heap` whose
/// blocks it left (see `Heap::collected_blocks`).
pub const GC: [&str; 3] = ["fz", "runtime", "gc"];
/// One per run, after every process has been torn down; carries the `RunEnded`
/// pool census.
pub const RUN_ENDED: [&str; 3] = ["fz", "runtime", "run_ended"];
pub const ALLOC_SITE: [&str; 3] = ["fz", "runtime", "alloc_site"];
pub const REUSE_SITE: [&str; 3] = ["fz", "runtime", "reuse_site"];

/// One per raise, before the runtime decides where it goes; carries the `Raise`.
pub const RAISE: [&str; 3] = ["fz", "runtime", "raise"];

/// One raise as the runtime saw it: its kind (`error` for `raise`/`panic`),
/// the exception's name (empty for a value that is not an exception), and how
/// many handlers were on the stack. Depth zero is an uncaught raise. The stack
/// bytes are the machine stack between the quantum's entry and the raise. The
/// kind and the name borrow the hook's bytes, which the writer reads as UTF-8,
/// lossily.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Raise<'a> {
    pub kind: &'a [u8],
    pub exception: &'a [u8],
    pub handler_depth: usize,
    pub stack_bytes: usize,
}

impl<'a> Raise<'a> {
    /// Build the record from the raise hook's borrowed arguments.
    ///
    /// # Safety
    /// `kind`/`name` must point at `kind_len`/`name_len` readable bytes that
    /// outlive `'a`.
    pub unsafe fn from_hook_args(
        kind: *const u8,
        kind_len: usize,
        name: *const u8,
        name_len: usize,
        depth: usize,
        stack_bytes: usize,
    ) -> Self {
        Self {
            kind: unsafe { std::slice::from_raw_parts(kind, kind_len) },
            exception: unsafe { std::slice::from_raw_parts(name, name_len) },
            handler_depth: depth,
            stack_bytes,
        }
    }
}

/// A [`Raise`] kept past the hook that reported it, as the typed raw event
/// hosts attach to: the kind and the exception decoded as text. It is made only
/// when a host listens.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RaiseRecord {
    pub kind: String,
    pub exception: String,
    pub handler_depth: usize,
    pub stack_bytes: usize,
}

impl RaiseRecord {
    pub fn of(raise: &Raise<'_>) -> Self {
        Self {
            kind: String::from_utf8_lossy(raise.kind).into_owned(),
            exception: String::from_utf8_lossy(raise.exception).into_owned(),
            handler_depth: raise.handler_depth,
            stack_bytes: raise.stack_bytes,
        }
    }

    /// The raise this record was made from, borrowing its text.
    pub fn as_raise(&self) -> Raise<'_> {
        Raise {
            kind: self.kind.as_bytes(),
            exception: self.exception.as_bytes(),
            handler_depth: self.handler_depth,
            stack_bytes: self.stack_bytes,
        }
    }
}

/// A timer a scheduler armed for `pid`. `armed` and `deadline` are how long
/// after the scheduler's clock began the timer was armed and expires, so the
/// timers of one run compare with each other whatever the load on the machine,
/// and `deadline - armed` is the timeout the receive asked for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TimerArmed {
    pub timer: TimerId,
    pub pid: PidId,
    pub armed: Duration,
    pub deadline: Duration,
}

/// A timer whose deadline passed, reported just before its process is woken.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TimerFired {
    pub timer: TimerId,
    pub pid: PidId,
}

/// A timer removed before its deadline, because a message woke its process.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TimerCancelled {
    pub timer: TimerId,
    pub pid: PidId,
}

/// Where in its life a signal was observed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignalPhase {
    /// The sender queued it on the receiver.
    Sent,
    /// The receiver applied it to its relations.
    Handled,
}

impl SignalPhase {
    pub fn name(self) -> &'static str {
        match self {
            Self::Sent => "sent",
            Self::Handled => "handled",
        }
    }
}

/// A signal at one phase of its life, with the process it was sent to. A
/// handled exit signal also says what the process did with it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignalEvent {
    pub signal: Signal,
    pub phase: SignalPhase,
    pub to: PidId,
    pub outcome: Option<ExitOutcome>,
}

impl SignalEvent {
    pub fn sent(signal: Signal, to: PidId) -> Self {
        Self {
            signal,
            phase: SignalPhase::Sent,
            to,
            outcome: None,
        }
    }

    pub fn handled(signal: Signal, to: PidId, outcome: Option<ExitOutcome>) -> Self {
        Self {
            signal,
            phase: SignalPhase::Handled,
            to,
            outcome,
        }
    }
}

/// What the block pool holds once a run has torn down every process.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunEnded {
    /// Blocks handed out and not returned when the run began.
    pub pool_outstanding_before_run: usize,
    /// The same count once every process has been torn down. Equal to
    /// `pool_outstanding_before_run` means the run returned every block it took.
    pub pool_outstanding_after_run: usize,
    /// Blocks resting in the pool's free lists.
    pub pool_cached_blocks: usize,
    /// The thread's bytes once every process has been torn down: in use, idle,
    /// and the most that were ever in use.
    pub footprint: Footprint,
}

impl RunEnded {
    /// The census now, against the outstanding count sampled when the run began.
    pub fn sample(pool_outstanding_before_run: usize) -> Self {
        Self {
            pool_outstanding_before_run,
            pool_outstanding_after_run: pool_outstanding_blocks(),
            pool_cached_blocks: pool_total_cached_blocks(),
            footprint: pool_footprint(),
        }
    }
}

/// One thing a scheduler reports about a run.
#[derive(Clone, Copy)]
pub enum RuntimeEvent<'a> {
    ExecutionReady,
    ProcessExited(&'a Process),
    SchedulerSlept(Duration),
    TimerArmed(TimerArmed),
    TimerFired(TimerFired),
    TimerCancelled(TimerCancelled),
    SendProbe(&'a SendProbe),
    Signal(SignalEvent),
    Raise(&'a Raise<'a>),
    Gc(Collection, &'a GcStats, &'a Heap),
    /// What one allocation site placed during the run.
    AllocSite(&'a AllocSiteCount),
    /// What one reuse site did during the run.
    ReuseSite(&'a ReuseSiteCount),
    RunEnded(RunEnded),
}

impl RuntimeEvent<'_> {
    pub fn name(&self) -> &'static [&'static str] {
        match self {
            RuntimeEvent::ExecutionReady => &EXECUTION_READY,
            RuntimeEvent::ProcessExited(_) => &PROCESS_EXITED,
            RuntimeEvent::SchedulerSlept(_) => &SCHEDULER_SLEPT,
            RuntimeEvent::TimerArmed(_) => &TIMER_ARMED,
            RuntimeEvent::TimerFired(_) => &TIMER_FIRED,
            RuntimeEvent::TimerCancelled(_) => &TIMER_CANCELLED,
            RuntimeEvent::SendProbe(_) => &SEND_PROBE,
            RuntimeEvent::Signal(_) => &SIGNAL,
            RuntimeEvent::Raise(_) => &RAISE,
            RuntimeEvent::Gc(..) => &GC,
            RuntimeEvent::AllocSite(..) => &ALLOC_SITE,
            RuntimeEvent::ReuseSite(..) => &REUSE_SITE,
            RuntimeEvent::RunEnded(_) => &RUN_ENDED,
        }
    }
}

/// Append `event` to `out` as one JSON object (no trailing newline): the
/// envelope every telemetry line shares, then the event's metadata.
pub fn write_line(out: &mut String, time_ns: u64, span_id: u64, parent_span_id: u64, event: &RuntimeEvent<'_>) {
    out.push_str("{\"name\":[");
    for (position, segment) in event.name().iter().enumerate() {
        if position > 0 {
            out.push(',');
        }
        write!(out, "\"{segment}\"").unwrap();
    }
    write!(
        out,
        "],\"time_ns\":{time_ns},\"kind\":\"event\",\"span_id\":{span_id},\"parent_span_id\":{parent_span_id},\"measurements\":{{}},\"metadata\":{{"
    )
    .unwrap();
    write_metadata(out, event);
    out.push_str("}}");
}

fn write_metadata(out: &mut String, event: &RuntimeEvent<'_>) {
    match event {
        RuntimeEvent::ExecutionReady => {}
        RuntimeEvent::ProcessExited(process) => write_process_exited(out, process),
        RuntimeEvent::SchedulerSlept(wait) => {
            let wait_ns = wait.as_nanos().min(u64::MAX as u128);
            write!(out, "\"wait_ns\":{wait_ns}").unwrap();
        }
        RuntimeEvent::TimerArmed(armed) => {
            let armed_ns = armed.armed.as_nanos().min(u64::MAX as u128);
            let deadline_ns = armed.deadline.as_nanos().min(u64::MAX as u128);
            write!(
                out,
                "\"timer\":{},\"pid\":{},\"armed_ns\":{armed_ns},\"deadline_ns\":{deadline_ns}",
                armed.timer, armed.pid
            )
            .unwrap();
        }
        RuntimeEvent::TimerFired(fired) => write!(out, "\"timer\":{},\"pid\":{}", fired.timer, fired.pid).unwrap(),
        RuntimeEvent::TimerCancelled(cancelled) => {
            write!(out, "\"timer\":{},\"pid\":{}", cancelled.timer, cancelled.pid).unwrap()
        }
        RuntimeEvent::SendProbe(probe) => {
            let outcome = match probe.outcome {
                ProbeOutcome::Hit => "hit",
                ProbeOutcome::Miss => "miss",
            };
            write!(
                out,
                "\"outcome\":\"{outcome}\",\"receiver\":{},\"reductions\":{},\"gift_bytes\":{},\"gift_blocks\":{},\"gift_roots\":{}",
                probe.receiver, probe.reductions, probe.gift_bytes, probe.gift_blocks, probe.gift_roots
            )
            .unwrap();
        }
        RuntimeEvent::Signal(event) => {
            write!(
                out,
                "\"kind\":\"{}\",\"phase\":\"{}\",\"from\":{},\"to\":{}",
                event.signal.kind.name(),
                event.phase.name(),
                event.signal.from,
                event.to,
            )
            .unwrap();
            match event.signal.kind.reference() {
                Some(reference) => write!(out, ",\"ref\":{reference}").unwrap(),
                None => out.push_str(",\"ref\":null"),
            }
            if let Some(outcome) = event.outcome {
                write!(out, ",\"outcome\":\"{}\"", outcome.name()).unwrap();
            }
        }
        RuntimeEvent::Raise(raise) => {
            write!(
                out,
                "\"kind\":\"{}\",\"exception\":\"{}\",\"handler_depth\":{},\"stack_bytes\":{}",
                String::from_utf8_lossy(raise.kind),
                String::from_utf8_lossy(raise.exception),
                raise.handler_depth,
                raise.stack_bytes
            )
            .unwrap();
        }
        RuntimeEvent::Gc(collection, stats, heap) => write_collection(out, *collection, stats, heap),
        RuntimeEvent::AllocSite(site) => {
            out.push_str("\"function\":");
            write_json_string(out, &site.function);
            write!(
                out,
                ",\"object\":\"{}\",\"allocs\":{},\"bytes\":{}",
                site.kind.as_str(),
                site.placed.allocs,
                site.placed.bytes
            )
            .unwrap();
        }
        RuntimeEvent::ReuseSite(site) => {
            out.push_str("\"function\":");
            write_json_string(out, &site.function);
            write!(
                out,
                ",\"object\":\"{}\",\"hits\":{},\"misses\":{}",
                site.kind.as_str(),
                site.reused.hits,
                site.reused.misses
            )
            .unwrap();
        }
        RuntimeEvent::RunEnded(ended) => {
            write!(
                out,
                "\"pool_outstanding_before_run\":{},\"pool_outstanding_after_run\":{},\"pool_cached_blocks\":{},\"in_use_bytes\":{},\"idle_bytes\":{},\"peak_in_use_bytes\":{},\"trims\":{},\"pages_given_back\":{}",
                ended.pool_outstanding_before_run,
                ended.pool_outstanding_after_run,
                ended.pool_cached_blocks,
                ended.footprint.in_use_bytes,
                ended.footprint.idle_bytes,
                ended.footprint.peak_in_use_bytes,
                ended.footprint.trims,
                ended.footprint.pages_given_back
            )
            .unwrap();
        }
    }
}

/// A collection's fields: what it measured and counted, then what the writer
/// computes from the blocks it left and from the thread's pool, as it stands
/// once the from-space is released.
fn write_collection(out: &mut String, collection: Collection, stats: &GcStats, heap: &Heap) {
    let blocks = heap.collected_blocks();
    let footprint = blocks.footprint_once_released(pool_footprint());
    write!(
        out,
        "\"pid\":{},\"boundary\":\"{}\",\"generation\":\"{}\",\"copied_objects\":{},\"scanned_objects\":{},\"copied_cells\":{},\"copied_bytes\":{},\"live_bytes\":{},\"young_bytes\":{},\"young_budget\":{},\"received_bytes\":{},\"young_binary_bytes\":{},\"binary_budget\":{},\"from_space_capacity_bytes\":{},\"blocks_released\":{},\"to_space_guess_bytes\":{},\"to_space_capacity_bytes\":{},\"blocks_after\":{},\"open_holes\":{},\"root_frames\":{},\"root_frames_passed_over\":{},\"stub_visits\":{},\"in_use_bytes\":{},\"idle_bytes\":{}",
        collection.pid,
        collection.boundary.as_str(),
        stats.generation.as_str(),
        stats.copied_objects,
        stats.scanned_objects,
        stats.copied_cells,
        stats.copied_bytes,
        stats.live_bytes,
        stats.young_bytes,
        stats.young_budget,
        stats.received_bytes,
        stats.young_binary_bytes,
        stats.binary_budget,
        blocks.from_space_capacity_bytes(),
        blocks.blocks_released(),
        stats.to_space_guess_bytes,
        blocks.to_space_capacity_bytes(),
        stats.blocks_after,
        stats.open_holes,
        stats.root_frames,
        stats.root_frames_passed_over,
        stats.stub_visits,
        footprint.in_use_bytes,
        footprint.idle_bytes
    )
    .unwrap();
    for (name, counts) in [
        ("stubs_made", &stats.stubs_made),
        ("binrefs_made", &stats.binrefs_made),
        ("stubs_survived", &stats.stubs_survived),
    ] {
        write!(out, ",\"{name}\":").unwrap();
        if heap.counts_memory {
            counts.write_json(out);
        } else {
            out.push_str(DISABLED);
        }
    }
}

/// What a counter that is off reads as, in place of a number.
const DISABLED: &str = "\"disabled\"";

/// `figure` as a JSON number, or as disabled when its counter is off.
fn write_figure(out: &mut String, figure: u64, counted: bool) {
    if counted {
        write!(out, "{figure}").unwrap();
    } else {
        out.push_str(DISABLED);
    }
}

/// The process is nested as an opaque value, the shape every host sink gives a
/// live runtime object it cannot render field by field.
fn write_process_exited(out: &mut String, process: &Process) {
    let counted = process.heap.counts_memory;
    write!(
        out,
        "\"pid\":{},\"process\":{{\"opaque_type\":\"{}\",\"bytes_used\":{},\"binaries_shared\":",
        process.pid,
        std::any::type_name::<Process>(),
        process.heap.bytes_used(),
    )
    .unwrap();
    write_figure(out, process.heap.binaries_shared(), counted);
    write!(
        out,
        ",\"raises_delivered\":{},\"reduction_yields\":{},\"parks\":{},\"dtors_dispatched\":{},\"old_targets_copied\":",
        process.counters.raises_delivered,
        process.counters.reduction_yields,
        process.counters.parks,
        process.counters.dtors_dispatched,
    )
    .unwrap();
    write_figure(out, process.heap.old_targets_copied(), counted);
    write!(
        out,
        ",\"region_peak_chunks\":{},\"region_peak_bytes\":{},\"region_live_bytes\":{},\"halt_value\":{},\"exit\":\"{}\"}}",
        process.region.peak_chunks(),
        process.region.peak_bytes(),
        process.region.live_bytes(),
        process.halt_value,
        process.exit_class.name()
    )
    .unwrap();
}

#[cfg(test)]
#[path = "telemetry_test.rs"]
mod telemetry_test;

/// `text` as a JSON string.
fn write_json_string(out: &mut String, text: &str) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Report every site of `node`'s program that placed an object, and every
/// site that reused or replaced one, during the run.
pub fn report_sites(node: &crate::process::Node, mut report: impl FnMut(RuntimeEvent<'_>)) {
    for site in node.alloc_site_counts() {
        report(RuntimeEvent::AllocSite(&site));
    }
    for site in node.reuse_site_counts() {
        report(RuntimeEvent::ReuseSite(&site));
    }
}
