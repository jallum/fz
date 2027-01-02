use crate::fast_hash::{HashMap, HashSet};
use std::cell::{Ref, RefCell};
use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::fmt::Debug;
use std::hash::Hash;

use crate::agenda::Agenda;
use crate::deps::{DependencyIndex, UnresolvedWait};
use crate::facts::{
    ClaimShape, ContentMovement, FactChange, FactMovement, FactState, FactTable, FactUse, Publisher, SemanticOrd,
};
use crate::groups::Groups;
use crate::ordered_set::OrderedSet;
use crate::waits::{Answerer, StandingWaits};

/// Reads dependency state from its owner without copying it into the fact table.
/// `None` selects a scheduler-owned fact. `Some` selects external ownership,
/// including when that dependency has no current value.
pub trait ExternalDependencyStates<F> {
    fn external_state(&self, key: &F) -> Option<FactState>;

    /// Whether the owner of `key` may still settle it once the agenda has
    /// drained and nothing else moves.
    fn answers_after_drain(&self, _key: &F) -> bool {
        true
    }
}

pub struct NoExternalDependencyStates;

impl<F> ExternalDependencyStates<F> for NoExternalDependencyStates {
    fn external_state(&self, _key: &F) -> Option<FactState> {
        None
    }
}

/// The reasons a client names for starting work. The engine never inspects
/// one: it stores it with the job's agenda entry, charges it to the tally when
/// the job runs, and hands it back through the tally's `Index`.
pub trait ClientReason: Copy + Debug {
    /// The fixed-size counters the tally keeps for the client's reasons: an
    /// array with one slot per reason.
    type Counts: Copy + Default + Eq + Debug + AsRef<[u64]> + AsMut<[u64]>;

    /// This reason's position in `Counts`.
    fn slot(self) -> usize;

    /// The reason's spelling in telemetry.
    fn name(self) -> &'static str;
}

/// Why a job entered the agenda. This is observation-only: it never changes
/// which job runs or in what order, it only tags each work-start.
///
/// The engine itself originates one reason; every other reason is the
/// client's, carried as `Client`.
///
/// - `ChangedRevisionWake`: `Scheduler::complete`'s wake propagation re-runs
///   a job whose fact subscription (read or wait) just changed. Readers wake
///   because their ground moved, never because a producer pushed them by name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WorkStart<R> {
    ChangedRevisionWake,
    Client(R),
}

impl<R> From<R> for WorkStart<R> {
    fn from(reason: R) -> Self {
        WorkStart::Client(reason)
    }
}

impl<R: ClientReason> WorkStart<R> {
    /// The reason's spelling in telemetry.
    pub fn name(self) -> &'static str {
        match self {
            WorkStart::ChangedRevisionWake => "changed_revision_wake",
            WorkStart::Client(reason) => reason.name(),
        }
    }
}

/// What queued a job: the cause its agenda entry carries from the request that
/// placed it until the job is popped. A job requested while already queued keeps
/// the first request's cause.
///
/// - `Requested`: a client asked for the job, naming a reason.
/// - `Woken`: a subscriber wake queued it, and names the fact use whose change
///   made the job ready.
/// - `DeadWait`: the drain found a changed input and a wait that cannot
///   resolve. The job must recompute its dependencies once its gates hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StartCause<R, F> {
    Requested(WorkStart<R>),
    Woken(FactUse<F>),
    DeadWait(FactUse<F>),
}

impl<R: Copy, F> StartCause<R, F> {
    /// The reason the work-start ledger counts this cause under.
    pub fn reason(&self) -> WorkStart<R> {
        match self {
            StartCause::Requested(reason) => *reason,
            StartCause::Woken(_) | StartCause::DeadWait(_) => WorkStart::ChangedRevisionWake,
        }
    }

    /// The fact use whose change woke the job, for a wake.
    pub fn woken_by(&self) -> Option<&FactUse<F>> {
        match self {
            StartCause::Requested(_) => None,
            StartCause::Woken(cause) | StartCause::DeadWait(cause) => Some(cause),
        }
    }
}

/// A job popped off the agenda, with the cause that queued it.
pub type PoppedJob<P, F> = (<P as Publisher>::Run, StartCause<<P as Publisher>::Reason, F>);

/// Why the pop gate parked a popped job without running it. A job that misses
/// both a read and a standing wait is parked as `Read`.
///
/// - `Gate`: a fact the job cannot start without is not yet present.
/// - `Read`: an answer the job's last run read is being derived again.
/// - `StandingWait`: an answer the job waits on is being derived again, and
///   none of its reads is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ParkCause {
    Gate,
    Read,
    StandingWait,
}

impl ParkCause {
    /// Every park cause, in the order telemetry spells them.
    pub const TELEMETRY_ORDER: [ParkCause; 3] = [ParkCause::Gate, ParkCause::Read, ParkCause::StandingWait];

    /// The cause's spelling in telemetry.
    pub fn name(self) -> &'static str {
        match self {
            ParkCause::Gate => "gate",
            ParkCause::Read => "read",
            ParkCause::StandingWait => "standing_wait",
        }
    }
}

/// How many popped jobs the pop gate parked, by why it parked them.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ParkTally([u64; 3]);

impl std::ops::Index<ParkCause> for ParkTally {
    type Output = u64;

    fn index(&self, cause: ParkCause) -> &u64 {
        &self.0[cause as usize]
    }
}

impl std::ops::IndexMut<ParkCause> for ParkTally {
    fn index_mut(&mut self, cause: ParkCause) -> &mut u64 {
        &mut self.0[cause as usize]
    }
}

impl ParkTally {
    /// Every park, whatever its cause.
    pub fn total(&self) -> u64 {
        self.0.iter().sum()
    }

    pub fn delta_since(self, earlier: Self) -> Self {
        let mut delta = self;
        for (slot, before) in delta.0.iter_mut().zip(earlier.0) {
            *slot = slot
                .checked_sub(before)
                .expect("cumulative park counters cannot move backwards");
        }
        delta
    }

    pub fn add(&mut self, other: Self) {
        for (slot, added) in self.0.iter_mut().zip(other.0) {
            *slot += added;
        }
    }
}

const ENGINE_REASONS: usize = 1;

/// A scheduler's cumulative work-start attribution: how many jobs entered
/// the agenda under each `WorkStart`, read as `tally[reason]`. Carried out of
/// the scheduler as a single value so a client can record and emit the full
/// breakdown without reaching back into the scheduler.
pub struct WorkStartTally<R: ClientReason> {
    engine: [u64; ENGINE_REASONS],
    client: R::Counts,
}

// The traits below are written out because a derive would also demand them of
// `R`, when only `R::Counts` is stored.
impl<R: ClientReason> Clone for WorkStartTally<R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<R: ClientReason> Copy for WorkStartTally<R> {}

impl<R: ClientReason> Default for WorkStartTally<R> {
    fn default() -> Self {
        Self {
            engine: [0; ENGINE_REASONS],
            client: R::Counts::default(),
        }
    }
}

impl<R: ClientReason> PartialEq for WorkStartTally<R> {
    fn eq(&self, other: &Self) -> bool {
        self.engine == other.engine && self.client == other.client
    }
}

impl<R: ClientReason> Eq for WorkStartTally<R> {}

impl<R: ClientReason> Debug for WorkStartTally<R> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkStartTally")
            .field("engine", &self.engine)
            .field("client", &self.client)
            .finish()
    }
}

impl<R: ClientReason> std::ops::Index<WorkStart<R>> for WorkStartTally<R> {
    type Output = u64;

    fn index(&self, reason: WorkStart<R>) -> &u64 {
        match reason {
            WorkStart::ChangedRevisionWake => &self.engine[0],
            WorkStart::Client(reason) => &self.client.as_ref()[reason.slot()],
        }
    }
}

impl<R: ClientReason> std::ops::IndexMut<WorkStart<R>> for WorkStartTally<R> {
    fn index_mut(&mut self, reason: WorkStart<R>) -> &mut u64 {
        match reason {
            WorkStart::ChangedRevisionWake => &mut self.engine[0],
            WorkStart::Client(reason) => &mut self.client.as_mut()[reason.slot()],
        }
    }
}

impl<R: ClientReason> WorkStartTally<R> {
    /// A tally holding exactly the given counts; every other reason is zero.
    pub fn of(counts: &[(WorkStart<R>, u64)]) -> Self {
        let mut tally = Self::default();
        for &(reason, count) in counts {
            tally[reason] = count;
        }
        tally
    }

    /// Every run this tally has ever charged, summed across every reason.
    /// `Scheduler::record_run_start` charges exactly one reason the moment
    /// each job is popped and committed to run, so this total is also the
    /// number of runs the scheduler has completed.
    pub fn total(&self) -> u64 {
        self.engine.iter().chain(self.client.as_ref()).sum()
    }

    pub fn delta_since(self, earlier: Self) -> Self {
        let mut delta = self;
        for (slot, before) in delta.slots_mut().zip(earlier.slots()) {
            *slot = slot
                .checked_sub(before)
                .expect("cumulative work-start counters cannot move backwards");
        }
        delta
    }

    pub fn add(&mut self, other: Self) {
        for (slot, added) in self.slots_mut().zip(other.slots()) {
            *slot += added;
        }
    }

    fn slots(&self) -> impl Iterator<Item = u64> + '_ {
        self.engine.iter().chain(self.client.as_ref()).copied()
    }

    fn slots_mut(&mut self) -> impl Iterator<Item = &mut u64> {
        self.engine.iter_mut().chain(self.client.as_mut())
    }
}

/// How the agenda's door answered one request to queue a job.
///
/// `Started`: `Agenda::enqueue` transitioned the job from absent to pending,
/// and the request's reason names the new entry.
///
/// `AlreadyPending`: the job was already queued by an earlier request, so the
/// request joined that entry and left its reason in place. A wake can find a
/// job already pending more than once in one `complete` call, once per
/// additional cause; each is its own record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Admission {
    Started,
    AlreadyPending,
}

/// Every request to queue a job, counted at the one door by the reason it
/// named, together with what became of the entries it started.
///
/// - `requested = started + already_pending`: each request either places a
///   new entry on the agenda or finds the job already there.
/// - `started = ran + reparked + retracted`: each entry leaves the agenda by
///   running (`Scheduler::record_run_start`), by being parked again at the pop
///   gate without running (`Scheduler::record_reparked`), or by being taken
///   off the agenda when a wait it was queued on stopped holding. Entries
///   still queued are in none, so the identity holds once the agenda is
///   drained.
///
/// - `parked.total() = reparked.total()`: `reparked` counts each parked entry
///   under the reason that queued it; `parked` counts the same entries under why
///   the pop gate parked them.
///
/// `ran` is the work; `already_pending` and `reparked` are churn.
pub struct WorkLedger<R: ClientReason> {
    pub ran: WorkStartTally<R>,
    pub started: WorkStartTally<R>,
    pub already_pending: WorkStartTally<R>,
    pub reparked: WorkStartTally<R>,
    pub retracted: WorkStartTally<R>,
    pub parked: ParkTally,
}

impl<R: ClientReason> Clone for WorkLedger<R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<R: ClientReason> Copy for WorkLedger<R> {}

impl<R: ClientReason> Default for WorkLedger<R> {
    fn default() -> Self {
        Self {
            ran: WorkStartTally::default(),
            started: WorkStartTally::default(),
            already_pending: WorkStartTally::default(),
            reparked: WorkStartTally::default(),
            retracted: WorkStartTally::default(),
            parked: ParkTally::default(),
        }
    }
}

impl<R: ClientReason> PartialEq for WorkLedger<R> {
    fn eq(&self, other: &Self) -> bool {
        self.tallies() == other.tallies() && self.parked == other.parked
    }
}

impl<R: ClientReason> Eq for WorkLedger<R> {}

impl<R: ClientReason> Debug for WorkLedger<R> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkLedger")
            .field("ran", &self.ran)
            .field("started", &self.started)
            .field("already_pending", &self.already_pending)
            .field("reparked", &self.reparked)
            .field("retracted", &self.retracted)
            .field("parked", &self.parked)
            .finish()
    }
}

impl<R: ClientReason> WorkLedger<R> {
    /// How many requests named `reason`, whatever the door answered.
    pub fn requested(&self, reason: WorkStart<R>) -> u64 {
        self.started[reason] + self.already_pending[reason]
    }

    pub fn delta_since(self, earlier: Self) -> Self {
        Self {
            ran: self.ran.delta_since(earlier.ran),
            started: self.started.delta_since(earlier.started),
            already_pending: self.already_pending.delta_since(earlier.already_pending),
            reparked: self.reparked.delta_since(earlier.reparked),
            retracted: self.retracted.delta_since(earlier.retracted),
            parked: self.parked.delta_since(earlier.parked),
        }
    }

    pub fn add(&mut self, other: Self) {
        self.ran.add(other.ran);
        self.started.add(other.started);
        self.already_pending.add(other.already_pending);
        self.reparked.add(other.reparked);
        self.retracted.add(other.retracted);
        self.parked.add(other.parked);
    }

    fn tallies(&self) -> [WorkStartTally<R>; 5] {
        [
            self.ran,
            self.started,
            self.already_pending,
            self.reparked,
            self.retracted,
        ]
    }
}

/// One attributable wake: `cause` is the fact use whose change made `job`
/// re-enter (or attempt to re-enter) the agenda, `admission` says whether
/// that attempt was the job's new work start or found it already pending,
/// and `shift` carries the same ground-shift-vs-ascent classification
/// `complete` computed for `cause`. Wake order is preserved (the order
/// `enqueue_dependents` visited causes), and a single job can carry more
/// than one `Wake` in the same `AppliedStep` — one per cause that touched
/// it.
#[derive(Debug, Clone)]
pub struct Wake<J, F> {
    pub cause: FactUse<F>,
    pub job: J,
    pub admission: Admission,
    pub shift: bool,
}

#[derive(Debug, Clone)]
pub struct AppliedStep<J, F> {
    pub changed: Vec<FactChange<F>>,
    pub movements: Vec<FactMovement<F>>,
    /// Every wake this completion caused, in wake order, each carrying its
    /// own cause and admission (see `Wake`).
    pub wakes: Vec<Wake<J, F>>,
    pub blocked: Vec<FactUse<F>>,
    /// How many publishers the drain arbiter's cone walks checked for
    /// dirtiness or an open group; zero for every step that is not an
    /// arbitration.
    pub publishers_checked: usize,
}

enum DependentMovement<'a, J> {
    Ascent,
    Shift,
    RestartedBy(&'a J),
}

impl<J> From<ContentMovement> for DependentMovement<'_, J> {
    fn from(movement: ContentMovement) -> Self {
        match movement {
            ContentMovement::Ascent => Self::Ascent,
            ContentMovement::Shift => Self::Shift,
        }
    }
}

/// What draining a wave of fact changes produced: the wakes it caused, in wake
/// order, and the movements it published.
type DispatchedWave<J, F> = (Vec<Wake<J, F>>, Vec<FactMovement<F>>);

/// One answer: the reads it stands on and the facts it owns. Concluding one
/// replaces both; the publisher's previous claims it no longer lists are
/// retracted.
#[derive(Debug, Clone)]
pub struct DerivationEffects<P, F> {
    pub publisher: P,
    pub reads: HashSet<FactUse<F>>,
    pub outputs: Vec<F>,
    pub changed: Vec<F>,
}

/// One job run: the answers it reached, in emission order, and the waits that
/// stopped it. A run that finished lists the job's own publisher among them;
/// a run with standing waits has not reached that answer yet, so the job's own
/// publisher keeps its claims dirty while every other answer it reached stands.
#[derive(Debug, Clone)]
pub struct CompletionEffects<P: Publisher, F> {
    pub derivations: Vec<DerivationEffects<P, F>>,
    pub waits: StandingWaits<F, P::Run>,
    /// The job's ground is gone and it concluded without running: every
    /// fact it answers and does not publish is known not to exist, and its
    /// waiters hear that (`Scheduler::answered_absent`).
    pub retired: bool,
}

impl<P: Publisher, F: Eq + Hash> CompletionEffects<P, F> {
    /// The shape of a job that answers one question per run.
    pub fn single(
        publisher: P,
        reads: HashSet<FactUse<F>>,
        waits: StandingWaits<F, P::Run>,
        outputs: Vec<F>,
        changed: Vec<F>,
    ) -> Self {
        Self {
            derivations: vec![DerivationEffects {
                publisher,
                reads,
                outputs,
                changed,
            }],
            waits,
            retired: false,
        }
    }
}

/// The pending fact changes of one dispatch wave. The next change is the one
/// with the smallest key; changes with equal keys leave newest first. That
/// order is what makes two compiles of one root run the same jobs in the same
/// sequence, so it is a function of the keys and of arrival alone.
pub(super) struct FactChangeQueue<'c, F, Ctx> {
    heap: BinaryHeap<QueuedChange<'c, F, Ctx>>,
    arrivals: u64,
    ctx: &'c Ctx,
}

struct QueuedChange<'c, F, Ctx> {
    change: FactChange<F>,
    arrival: u64,
    ctx: &'c Ctx,
}

impl<'c, F, Ctx> FactChangeQueue<'c, F, Ctx> {
    pub(super) fn new(ctx: &'c Ctx) -> Self {
        Self {
            heap: BinaryHeap::new(),
            arrivals: 0,
            ctx,
        }
    }
}

impl<F: SemanticOrd<Ctx>, Ctx> FactChangeQueue<'_, F, Ctx> {
    pub(super) fn pop(&mut self) -> Option<FactChange<F>> {
        self.heap.pop().map(|queued| queued.change)
    }
}

impl<F: SemanticOrd<Ctx>, Ctx> Extend<FactChange<F>> for FactChangeQueue<'_, F, Ctx> {
    fn extend<I: IntoIterator<Item = FactChange<F>>>(&mut self, changes: I) {
        for change in changes {
            self.heap.push(QueuedChange {
                change,
                arrival: self.arrivals,
                ctx: self.ctx,
            });
            self.arrivals += 1;
        }
    }
}

/// The heap pops its greatest entry, so the entry that must leave first has
/// the smallest key and, among equal keys, the latest arrival.
impl<F: SemanticOrd<Ctx>, Ctx> Ord for QueuedChange<'_, F, Ctx> {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .change
            .key
            .semantic_cmp(&self.change.key, self.ctx)
            .then_with(|| self.arrival.cmp(&other.arrival))
    }
}

impl<F: SemanticOrd<Ctx>, Ctx> PartialOrd for QueuedChange<'_, F, Ctx> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<F: SemanticOrd<Ctx>, Ctx> PartialEq for QueuedChange<'_, F, Ctx> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl<F: SemanticOrd<Ctx>, Ctx> Eq for QueuedChange<'_, F, Ctx> {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FatalError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DriveOutcome<J, F> {
    DependencyFailed { dependency: F },
    Resolved,
    Unresolved { waits: Vec<UnresolvedWait<J, F>> },
    Fatal { job: J },
    TimedOut { jobs_ran: u64, pending_jobs: usize },
}

#[derive(Debug, Clone, Copy)]
enum ReadFinality {
    Pending(usize),
    Quiescent(usize),
}

impl ReadFinality {
    fn count(self) -> usize {
        match self {
            Self::Pending(count) | Self::Quiescent(count) => count,
        }
    }

    fn is_pending(self) -> bool {
        matches!(self, Self::Pending(_))
    }

    fn after_edge(self, became_quiet: bool) -> Self {
        if !became_quiet {
            return Self::Pending(self.count() + 1);
        }
        let count = self.count().saturating_sub(1);
        match self {
            Self::Pending(_) => Self::Pending(count),
            Self::Quiescent(_) => Self::Quiescent(count),
        }
    }
}

/// The facts whose quiet state moved between a snapshot and now, by direction.
struct QuietFlips<F> {
    became_quiet: Vec<F>,
    became_unquiet: Vec<F>,
}

#[derive(Debug)]
pub struct Scheduler<P: Publisher, F> {
    agenda: Agenda<P::Run, StartCause<P::Reason, F>>,
    /// The jobs whose last run failed, each with the cause that queued it. A
    /// failed run says nothing, so a job stays here until something it read
    /// moves or `retry_failed_beneath` finds a question standing on it.
    failed: HashMap<P::Run, StartCause<P::Reason, F>>,
    facts: FactTable<P, F>,
    deps: DependencyIndex<P, F>,
    /// Jobs whose ground shifted: a fact they read changed in a way that can
    /// invalidate their claims. A rebased job's next conclusion replaces its
    /// cumulative store values instead of joining, and its content changes
    /// propagate as shifts in turn. Cleared on conclusion; kept while waiting.
    rebased: HashSet<P>,
    /// The jobs whose ground moved since they last ran: a read they hold
    /// moved, or a wait they stand on became met. A moved job's waits may be
    /// stale, so the drain may start one that stands on a dead wait. Entered
    /// by the movement, left when the job is popped or completes.
    moved: HashSet<P::Run>,
    /// How many of each JOB's recorded reads currently name a fact that
    /// is NOT quiet, with the drain's quiescence certificate where one exists.
    /// A new unquiet edge revokes that certificate; quiet edges decrement the
    /// real count without erasing another input's pending movement. This is the reader half of
    /// transitive finality; the fact half is `FactSlot::unfinal_publishers`,
    /// keyed by the same publisher identity. An absent entry means zero.
    read_finality: HashMap<P, ReadFinality>,
    /// Every request to queue a job, counted at the door by reason, and the
    /// fate of the entries they started. Observation-only — see `WorkStart`
    /// and `WorkLedger`.
    ledger: WorkLedger<P::Reason>,
    /// The groups of jobs that conclude together (see `groups`). Partner
    /// detection and joining are separate operations through a shared
    /// reference, so the groups sit behind a `RefCell`.
    groups: RefCell<Groups<P::Run>>,
}

/// The jobs the partnerships a reader found are to put in one group.
#[derive(Debug)]
pub struct PartnerJoins<J>(Vec<J>);

impl<J> Default for PartnerJoins<J> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<P, F> Default for Scheduler<P, F>
where
    P: Publisher,
    F: Clone + Eq + Hash + ClaimShape + Debug,
{
    fn default() -> Self {
        Self::new()
    }
}

impl<P, F> Scheduler<P, F>
where
    P: Publisher,
    F: Clone + Eq + Hash + ClaimShape + Debug,
{
    pub(crate) fn dependency_state(&self, key: &F, external: &impl ExternalDependencyStates<F>) -> FactState {
        external.external_state(key).unwrap_or_else(|| self.facts.state(key))
    }

    fn dependency_is_quiet(&self, key: &F, external: &impl ExternalDependencyStates<F>) -> bool {
        external
            .external_state(key)
            .map_or_else(|| self.facts.is_quiet(key), |state| state.settled)
    }

    /// Whether `reader`'s `wait` is met: the fact satisfies it, or the job
    /// that answers it has answered that the fact is absent
    /// (`answered_absent`).
    fn wait_is_met(
        &self,
        reader: &P::Run,
        wait: &FactUse<F>,
        answerer: Answerer<&P::Run>,
        external: &impl ExternalDependencyStates<F>,
    ) -> bool {
        self.dependency_satisfies(wait, external) || self.answered_absent(wait.fact(), answerer, reader)
    }

    /// Whether `answerer` retired without `key` and that answer has reached
    /// `reader`: a read of it is a read of a known absence, not a wait.
    pub fn retired_without_for(&self, answerer: &P::Run, key: &F, reader: &P::Run) -> bool {
        self.answered_absent(key, Answerer::Job(answerer), reader)
    }

    /// The job that answers `key` retired without it (`has_concluded_without`),
    /// and its group does not withhold that answer
    /// from `reader`: a member of the answerer's group hears it at once, any
    /// other reader once the group closes, just as with a published answer
    /// (`is_concluded_for`). An answerer that has not concluded has not
    /// answered yet, and the wait stays unmet: an unknown is never read as
    /// absent.
    fn answered_absent(&self, key: &F, answerer: Answerer<&P::Run>, reader: &P::Run) -> bool {
        let Answerer::Job(producer) = answerer else {
            return false;
        };
        self.has_concluded_without(key, producer) && !self.groups.borrow().withholds_from(producer, Some(reader))
    }

    /// `producer` answers `key`, its last completion was a retirement
    /// (`CompletionEffects::retired`), and that answer still stands: nothing
    /// publishes the fact, and `producer` is not queued to run again, left no
    /// wait standing, and claims no output for `key`. A conclusion that merely
    /// did not publish `key` has not answered it: a partner still climbing may
    /// publish it next, so only a retirement is a known absence.
    fn has_concluded_without(&self, key: &F, producer: &P::Run) -> bool {
        self.deps.is_retired(producer)
            && self.facts.publishers(key).next().is_none()
            && !self.deps.blocked(producer)
            && !self.agenda.contains(producer)
            && !self
                .deps
                .derivations_of(producer)
                .iter()
                .any(|publisher| self.deps.output_keys(publisher).contains(key))
    }

    pub(crate) fn dependency_satisfies(&self, usage: &FactUse<F>, external: &impl ExternalDependencyStates<F>) -> bool {
        let state = self.dependency_state(usage.fact(), external);
        match usage {
            FactUse::Current(_) => state.revision.is_some(),
            FactUse::Concluded(key) => self.dependency_is_concluded(key, external),
            FactUse::Settled(_) => state.revision.is_some() && state.settled,
        }
    }

    /// Present with no publisher still deriving it, whatever group the
    /// reader is in. This is the wake test, deliberately weaker than
    /// `is_concluded_for`: a reader outside an open group wakes the moment the
    /// fact settles, runs, asks `is_concluded_for` again and parks if the group
    /// is still climbing. Waking only once the reader's own answer is `true`
    /// would leave such a reader parked until the group closes, and a group
    /// that waits on that reader never closes. A join is the one event that
    /// can make `is_concluded_for` true with no fact changing, and
    /// `wake_moved_waiters` answers it. An external dependency has no
    /// publishers here, so for it concluded and settled are one.
    fn dependency_is_concluded(&self, key: &F, external: &impl ExternalDependencyStates<F>) -> bool {
        external.external_state(key).map_or_else(
            || self.facts.is_locally_settled(key),
            |state| state.revision.is_some() && state.settled,
        )
    }

    pub fn complete_ordered<Ctx>(
        &mut self,
        job: &P::Run,
        effects: CompletionEffects<P, F>,
        ctx: &Ctx,
    ) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        self.complete_ordered_with_external(job, effects, &NoExternalDependencyStates, ctx)
    }

    pub fn settle_quiescent_ordered<Ctx>(&mut self, facts: &[F], ctx: &Ctx) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        self.settle_quiescent_ordered_with_external(facts, &NoExternalDependencyStates, ctx)
    }

    /// Deliver authoritative external movements through the same finality and wake graph as facts.
    pub fn apply_external_changes_ordered<Ctx>(
        &mut self,
        mut changes: Vec<FactChange<F>>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        changes.sort_by(|left, right| left.key.semantic_cmp(&right.key, ctx));
        let mut pending = changes.clone();
        for change in &changes {
            assert!(
                external.external_state(&change.key).is_some(),
                "external movement must name an external dependency"
            );
            if change.readiness_changed() {
                self.propagate_quiet_wave(vec![change.key.clone()], change.new_settled, &mut pending, ctx);
            }
        }
        let (wakes, movements) = self.dispatch_changes(pending, None, external, ctx);
        AppliedStep {
            changed: changes,
            movements,
            wakes,
            blocked: Vec::new(),
            publishers_checked: 0,
        }
    }

    pub fn new() -> Self {
        Self {
            agenda: Agenda::new(),
            failed: HashMap::default(),
            facts: FactTable::new(),
            deps: DependencyIndex::new(),
            rebased: HashSet::default(),
            moved: HashSet::default(),
            read_finality: HashMap::default(),
            ledger: WorkLedger::default(),
            groups: RefCell::default(),
        }
    }

    /// The cumulative runs, per reason of the entry that led to each.
    pub fn work_start_tally(&self) -> WorkStartTally<P::Reason> {
        self.ledger.ran
    }

    /// The cumulative request accounting; see `WorkLedger`.
    pub fn work_ledger(&self) -> WorkLedger<P::Reason> {
        self.ledger
    }

    /// Whether any answer this job owns stood on ground that shifted since it
    /// last concluded. The job re-runs as a whole, so this is the question a
    /// re-demand asks. A shifted job that is not on the ready frontier stays
    /// rebased, unqueued, until it runs.
    pub fn rebased(&self, job: &P::Run) -> bool {
        self.deps
            .derivations_of(job)
            .iter()
            .any(|publisher| self.rebased.contains(publisher))
    }

    /// Withdraws the selected producers and their subscriptions. A subsequent
    /// demand can start each as a fresh producer, including one parked before
    /// its first publication.
    pub fn retire_jobs<Ctx>(
        &mut self,
        select: impl Fn(&P::Run) -> bool,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> Vec<FactMovement<F>>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        let mut jobs = self
            .deps
            .recorded_runs()
            .chain(self.agenda.queued_jobs())
            .filter(|job| select(job))
            .cloned()
            .collect::<Vec<_>>();
        jobs.sort_by(|left, right| left.semantic_cmp(right, ctx));
        jobs.dedup();
        let mut movements = Vec::new();
        for job in jobs {
            if let Some(cause) = self.agenda.remove(&job) {
                self.ledger.retracted[cause.reason()] += 1;
            }
            let effects = CompletionEffects {
                derivations: Vec::new(),
                waits: Default::default(),
                retired: false,
            };
            movements.extend(
                self.complete_ordered_with_external(&job, effects, external, ctx)
                    .movements,
            );
            self.deps.forget_concluded_run(&job);
        }
        movements
    }

    pub fn pending_jobs(&self) -> usize {
        self.agenda.len()
    }

    pub fn facts(&self) -> &FactTable<P, F> {
        &self.facts
    }

    /// The reads that make `publisher` unfinal: those naming a fact that can
    /// still move. An answer the scheduler counts final (none of its reads
    /// unquiet, or the drain's arbiter certified it) has none. The reads come
    /// in the storage's order, which is unspecified; a caller that needs a
    /// stable order imposes one.
    pub fn unquiet_reads<'a>(
        &'a self,
        publisher: &P,
        external: &'a impl ExternalDependencyStates<F>,
    ) -> impl Iterator<Item = &'a FactUse<F>> {
        let reads = if self.is_unfinal(publisher) {
            self.deps.reads(publisher)
        } else {
            None
        };
        reads
            .into_iter()
            .flatten()
            .filter(move |read| !self.dependency_is_quiet(read.fact(), external))
    }

    /// Every fact this job claims, answer by answer in publication order. A
    /// fact claimed by two of the job's answers appears once per answer.
    pub fn output_keys(&self, job: &P::Run) -> impl Iterator<Item = &F> {
        self.deps
            .derivations_of(job)
            .iter()
            .flat_map(|publisher| self.deps.output_keys(publisher).iter())
    }

    /// Every answer this job owns with the reads it stands on, in emission
    /// order.
    pub fn derivation_reads(&self, job: &P::Run) -> impl Iterator<Item = (&P, &HashSet<FactUse<F>>)> {
        self.deps
            .derivations_of(job)
            .iter()
            .filter_map(|publisher| Some((publisher, self.deps.reads(publisher)?)))
    }

    /// Every fact use this job read, across every answer it owns.
    pub fn reads(&self, job: &P::Run) -> impl Iterator<Item = &FactUse<F>> {
        self.derivation_reads(job).flat_map(|(_, reads)| reads)
    }

    pub fn has_dependency_consumers(&self, key: &F) -> bool {
        self.deps.has_consumers(key)
    }

    /// Every fact use this job depends on: what each of its answers read, plus
    /// the waits that stopped its last run.
    pub fn dependency_uses(&self, job: &P::Run) -> impl Iterator<Item = &FactUse<F>> {
        self.reads(job).chain(self.deps.waits_for(job).uses())
    }

    #[cfg(test)]
    pub fn unfinal_reads(&self, job: &P) -> usize {
        self.read_finality
            .get(job)
            .filter(|state| state.is_pending())
            .map_or(0, |state| state.count())
    }

    pub fn has_unresolved(&self) -> bool {
        self.deps.has_unresolved()
    }

    /// Whether `job` has ever completed a run: it concluded (reads are
    /// recorded, even empty) or blocked (waits are standing). A job that has
    /// run is reachable by the graph's own wakes; a never-run job has no wake
    /// source, so only a fresh demand can start it.
    pub fn has_run(&self, job: &P::Run) -> bool {
        self.deps.has_run(job)
    }

    /// Whether `job` is waiting in the agenda for its turn to run.
    pub fn is_queued(&self, job: &P::Run) -> bool {
        self.agenda.contains(job)
    }

    /// Whether `job`'s most recent completion left waits standing.
    pub fn blocked(&self, job: &P::Run) -> bool {
        self.deps.blocked(job)
    }

    /// The waits `job`'s most recent completion left standing.
    pub fn waits_for(&self, job: &P::Run) -> &StandingWaits<F, P::Run> {
        self.deps.waits_for(job)
    }

    pub fn waited_settled_facts(&self) -> Vec<F> {
        self.deps.waited_settled_facts()
    }

    /// Whether `producer`'s answer and `reader`'s are one fixpoint: the
    /// reader's own, or one whose producer waits, through standing waits, on
    /// the reader. Between two members of one group that is `waits_reach`.
    /// Otherwise a wait path from the producer's group to the reader makes the
    /// two partners; the jobs of that path, the producer and the reader are
    /// added to `joins`, to be put in one group once every question the
    /// reader asks together has been answered (`join_partners`). The query
    /// itself changes nothing, so no answer depends on the one asked before.
    pub fn partnership(&self, producer: &P::Run, reader: &P::Run, joins: &mut PartnerJoins<P::Run>) -> bool {
        if producer == reader {
            return true;
        }
        let groups = self.groups.borrow();
        match groups.group_of(producer) {
            Some(group) if Some(group) == groups.group_of(reader) => {
                return self.deps.waits_reach(producer, reader);
            }
            None if self.deps.waits_for(producer).is_empty() => return false,
            _ => {}
        }
        let starts = groups.members_or_self(producer);
        let Some(path) = groups.wait_path(starts, reader, |job| self.deps.waits_for(job)) else {
            return false;
        };
        joins.0.extend(path);
        joins.0.push(producer.clone());
        joins.0.push(reader.clone());
        true
    }

    /// Puts every job `partnership` found in one open group, merging each
    /// group any of them already belongs to. All the questions of one reader
    /// share the reader, so their joins are one union whatever the order.
    pub fn join_partners(&self, joins: PartnerJoins<P::Run>) {
        if !joins.0.is_empty() {
            self.groups.borrow_mut().join(joins.0);
        }
    }

    /// The members of the open group containing `job`, if it belongs to one.
    /// Release the borrow before joining partners.
    pub fn open_group_members(&self, job: &P::Run) -> Option<Ref<'_, [P::Run]>> {
        Ref::filter_map(self.groups.borrow(), |groups| groups.open_members(job)).ok()
    }

    /// Checks a client invariant on each group, including closed groups.
    #[cfg(debug_assertions)]
    pub fn assert_group_members(&self, predicate: impl Fn(&[P::Run]) -> bool) {
        for members in self.groups.borrow().member_sets() {
            assert!(predicate(members), "client invariant failed for group {members:?}");
        }
    }

    /// Whether `key` has concluded for a reader outside every group that
    /// publishes it: locally settled, and no publisher in a group still open.
    pub fn is_concluded(&self, key: &F) -> bool {
        let groups = self.groups.borrow();
        self.facts.is_locally_settled(key)
            && self
                .facts
                .publishers(key)
                .all(|publisher| !groups.withholds_from(publisher.run(), None))
    }

    /// Whether `key` has concluded for `reader`. A member of the publisher's
    /// group asks only that the fact be locally settled; any other reader
    /// asks `is_concluded`.
    pub fn is_concluded_for(&self, reader: &P::Run, key: &F) -> bool {
        let groups = self.groups.borrow();
        self.facts.is_locally_settled(key)
            && self
                .facts
                .publishers(key)
                .all(|publisher| !groups.withholds_from(publisher.run(), Some(reader)))
    }

    /// The standing waits of `reader` that do not hold for it. A wake is
    /// deliberately weaker than this question (`dependency_is_concluded`), so
    /// whoever pops a woken job asks this before running it.
    pub fn unheld_waits<'a>(&'a self, reader: &'a P::Run, joins: &mut PartnerJoins<P::Run>) -> Vec<&'a FactUse<F>> {
        self.deps
            .waits_for(reader)
            .iter()
            .filter(|(wait, answerer)| !self.wait_holds_for(reader, wait, *answerer, joins))
            .map(|(wait, _)| wait)
            .collect()
    }

    /// Whether `wait` holds for `reader`. A `Concluded` wait holds when the
    /// answering job is the reader's partner, whose answer is one fixpoint
    /// with the reader's own and is read however unfinished, or when the fact
    /// has concluded for the reader (`is_concluded_for`). Any other wait is a
    /// question the wake asked already.
    fn wait_holds_for(
        &self,
        reader: &P::Run,
        wait: &FactUse<F>,
        answerer: Answerer<&P::Run>,
        joins: &mut PartnerJoins<P::Run>,
    ) -> bool {
        let FactUse::Concluded(key) = wait else {
            return true;
        };
        self.answerer_exempts_concluded_wait(reader, answerer, joins)
            || self.is_concluded_for(reader, key)
            || self.answered_absent(key, answerer, reader)
    }

    /// Whether the answerer alone meets a `Concluded` wait: an external owner
    /// answers by moving the fact, and a partner's answer is one fixpoint with
    /// the reader's own.
    fn answerer_exempts_concluded_wait(
        &self,
        reader: &P::Run,
        answerer: Answerer<&P::Run>,
        joins: &mut PartnerJoins<P::Run>,
    ) -> bool {
        match answerer {
            Answerer::External => true,
            Answerer::Job(producer) => self.partnership(producer, reader, joins),
            Answerer::Nobody => false,
        }
    }

    /// The answers that keep `wait` from holding for `reader`, in the
    /// storage's order, which is unspecified (a caller that needs a stable
    /// order imposes one); empty when it holds. The arms are those of `wait_holds_for`, and
    /// where a wait is met by the fact table alone, those of `satisfies`:
    ///
    /// - `Current`: met by presence, so nothing holds it back.
    /// - `Concluded`: nothing when its answerer is external or the reader's
    ///   partner; else the publishers queued to re-run or paused, and those
    ///   whose open group withholds the fact from `reader`
    ///   (`is_concluded_for`).
    /// - `Settled`: the publishers queued to re-run or paused, and those
    ///   reading a fact that can still move.
    ///
    /// The answerer is the one `reader` recorded for `wait`; a use it did not
    /// record has none (`Answerer::Nobody`). That is the right answer for a
    /// product's question: a product traversal's question is not a job, so it
    /// cannot be anyone's partner, and `Nobody` errs toward listing holders,
    /// never toward hiding one.
    ///
    /// The query changes nothing: partnership found here is discarded rather
    /// than joined (`join_partners`), so group membership is as it was.
    pub fn holding_back(&self, reader: &P::Run, wait: &FactUse<F>) -> Vec<&P> {
        match wait {
            FactUse::Current(_) => Vec::new(),
            FactUse::Concluded(key) => {
                let answerer = self
                    .deps
                    .waits_for(reader)
                    .iter()
                    .find_map(|(recorded, answerer)| (recorded == wait).then_some(answerer))
                    .unwrap_or(Answerer::Nobody);
                if self.answerer_exempts_concluded_wait(reader, answerer, &mut PartnerJoins::default()) {
                    return Vec::new();
                }
                let groups = self.groups.borrow();
                self.facts
                    .publishers(key)
                    .filter(|publisher| {
                        self.facts.publisher_is_dirty(key, publisher)
                            || groups.withholds_from(publisher.run(), Some(reader))
                    })
                    .collect()
            }
            FactUse::Settled(key) => self
                .facts
                .publishers(key)
                .filter(|publisher| {
                    self.facts.publisher_is_dirty(key, publisher) || {
                        let unfinal = self.facts.publisher_is_unfinal(key, publisher);
                        debug_assert!(
                            !unfinal || self.is_unfinal(publisher),
                            "a fact's slot lists {publisher:?} unfinal but its reads are not pending"
                        );
                        unfinal
                    }
                })
                .collect(),
        }
    }

    /// Every standing wait in the semantic order owned by `ctx`.
    pub fn unresolved<Ctx>(&self, ctx: &Ctx) -> Vec<UnresolvedWait<P::Run, F>>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        self.deps.unresolved(ctx)
    }

    /// Enqueues `job`, naming `reason` as its entry's cause when this
    /// demand is the one that places the entry on the agenda. Returns
    /// whether the job was newly enqueued (`false` means it was already
    /// pending and this call joined that entry, leaving its own reason in
    /// place).
    pub fn enqueue(&mut self, job: P::Run, reason: impl Into<WorkStart<P::Reason>>) -> bool {
        let reason = reason.into();
        self.admit(job, reason, || StartCause::Requested(reason)) == Admission::Started
    }

    /// The one door: every request to queue a job passes here and is counted
    /// under its reason as started or already pending. Only a new entry
    /// needs to own its cause.
    fn admit(
        &mut self,
        job: P::Run,
        reason: WorkStart<P::Reason>,
        cause: impl FnOnce() -> StartCause<P::Reason, F>,
    ) -> Admission {
        if !self.agenda.enqueue(job.clone(), cause) {
            self.ledger.already_pending[reason] += 1;
            return Admission::AlreadyPending;
        }
        self.failed.remove(&job);
        self.ledger.started[reason] += 1;
        self.groups.get_mut().reopen(&job);
        Admission::Started
    }

    /// The next queued job and the cause that queued it. Whoever commits to
    /// running the job hands the cause to `record_run_start`; whoever parks it
    /// instead hands it to `record_reparked`.
    pub fn pop(&mut self) -> Option<PoppedJob<P, F>> {
        let popped = self.agenda.pop()?;
        // The job has its turn, to run or to be parked again: either way the
        // movement that queued it is handled, and the drain must not start it
        // for that movement a second time.
        self.moved.remove(&popped.0);
        Some(popped)
    }

    /// Charges a popped job's cause as a run. Called exactly once a job is
    /// popped and found genuinely runnable; a pop that turns up a missing gate
    /// or missing answer is `record_reparked` instead.
    pub fn record_run_start(&mut self, cause: &StartCause<P::Reason, F>) {
        self.ledger.ran[cause.reason()] += 1;
    }

    /// Sets aside `job`, whose run failed and changed nothing.
    pub fn set_aside_failed(&mut self, (job, cause): PoppedJob<P, F>) {
        self.failed.insert(job, cause);
    }

    pub fn has_failed(&self, job: &P::Run) -> bool {
        self.failed.contains_key(job)
    }

    /// Queues again every failed job an answer to one of `facts` stands on,
    /// under the cause that queued it before, and returns how many. Each fact
    /// comes with the job that answers it, if one is known. The walk goes from
    /// a fact to the jobs that answer or publish it, and from a job to the
    /// waits it stands on and the reads that can still move.
    pub fn retry_failed_beneath(&mut self, facts: impl IntoIterator<Item = (F, Option<P::Run>)>) -> usize {
        if self.failed.is_empty() {
            return 0;
        }
        let mut pending = facts.into_iter().collect::<Vec<_>>();
        let mut seen_facts = HashSet::default();
        let mut seen_jobs = HashSet::default();
        let mut retried = Vec::new();
        while let Some((fact, answerer)) = pending.pop() {
            if let Some(job) = answerer {
                self.step_beneath(&job, &mut seen_jobs, &mut retried, &mut pending);
            }
            if seen_facts.insert(fact.clone()) {
                let publishers = self.facts.publishers(&fact).map(|publisher| publisher.run().clone());
                for job in publishers.collect::<Vec<_>>() {
                    self.step_beneath(&job, &mut seen_jobs, &mut retried, &mut pending);
                }
            }
        }
        let count = retried.len();
        for job in retried {
            let cause = self.failed.remove(&job).expect("a retried job had failed");
            self.admit(job, cause.reason(), || cause);
        }
        count
    }

    /// Queues every failed job again, for a drive no request narrows.
    pub fn retry_every_failed(&mut self) -> usize {
        let failed = std::mem::take(&mut self.failed);
        let count = failed.len();
        for (job, cause) in failed {
            self.admit(job, cause.reason(), || cause);
        }
        count
    }

    fn step_beneath(
        &self,
        job: &P::Run,
        seen: &mut HashSet<P::Run>,
        retried: &mut Vec<P::Run>,
        pending: &mut Vec<(F, Option<P::Run>)>,
    ) {
        if !seen.insert(job.clone()) {
            return;
        }
        if self.has_failed(job) {
            retried.push(job.clone());
            return;
        }
        pending.extend(self.deps.waits_for(job).iter().map(|(wait, answerer)| {
            let answerer = match answerer {
                Answerer::Job(producer) => Some(producer.clone()),
                Answerer::External | Answerer::Nobody => None,
            };
            (wait.fact().clone(), answerer)
        }));
        pending.extend(
            self.reads(job)
                .filter(|read| !self.facts.is_quiet(read.fact()))
                .map(|read| (read.fact().clone(), None)),
        );
    }

    /// Charges a popped job's cause as parked again, and `park` as why: the
    /// job was popped, found not runnable, and waits without running.
    pub fn record_reparked(&mut self, cause: &StartCause<P::Reason, F>, park: ParkCause) {
        self.ledger.reparked[cause.reason()] += 1;
        self.ledger.parked[park] += 1;
    }

    /// Leaves `job` waiting on `waits` without running it, as a run that
    /// found those answers missing would have. A parked wait on an external
    /// answerer counts as unmet and live, which is what it is: the answerer
    /// recorded with the wait says whether it can ever be answered.
    pub fn wait_without_running(&mut self, job: P::Run, waits: StandingWaits<F, P::Run>) {
        self.assert_no_current_wait_already_met(&job, &waits, &NoExternalDependencyStates);
        self.deps.replace_waits(job, waits);
    }

    /// A `Current` wait on a fact that is already present asks a question the
    /// world has answered: no movement will ever satisfy it again, so no wake
    /// comes. Such a run read the fact instead of waiting on it. `Concluded`
    /// and `Settled` waits may be met locally and still parked, so only
    /// `Current` waits are held to this. It scans every completion's waits,
    /// so it runs in debug builds only; a release build meets the same fault
    /// at the drain, where `assert_no_ready_job_is_asleep` names the job.
    fn assert_no_current_wait_already_met(
        &self,
        job: &P::Run,
        waits: &StandingWaits<F, P::Run>,
        external: &impl ExternalDependencyStates<F>,
    ) {
        let met = waits
            .uses()
            .find(|usage| matches!(usage, FactUse::Current(_)) && self.dependency_satisfies(usage, external));
        debug_assert!(
            met.is_none(),
            "a completion waits on a Current fact that is already met (job {job:?}, wait {met:?}); it should read the fact"
        );
    }

    /// Concluding replaces reads and claims; waiting extends them and leaves
    /// every owned claim dirty. One completion dispatches one ordered wave.
    pub fn complete_ordered_with_external<Ctx>(
        &mut self,
        job: &P::Run,
        effects: CompletionEffects<P, F>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        self.complete_with_ground_shifts(Vec::new(), job, effects, external, ctx)
    }

    /// Complete a run that also retracted values derived around a cycle
    /// (see `FactTable::shift_value`). Notify their readers in the same wave
    /// as the conclusion.
    pub fn complete_with_ground_shifts<Ctx>(
        &mut self,
        mut shifts: Vec<F>,
        job: &P::Run,
        effects: CompletionEffects<P, F>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        assert!(
            effects
                .derivations
                .iter()
                .flat_map(|derivation| derivation.outputs.iter().chain(&derivation.changed))
                .all(|key| external.external_state(key).is_none()),
            "external dependencies cannot be published as scheduler facts"
        );
        let waiting = !effects.waits.is_empty();
        let retired = effects.retired;
        assert!(
            !(retired && waiting),
            "a retired job concludes without running, so it leaves no wait standing: {job:?}"
        );
        let own = P::of_run(job);
        let mut blocked = effects.waits.uses().cloned().collect::<Vec<_>>();
        blocked.sort_by(|left, right| left.semantic_cmp(right, ctx));
        self.assert_no_current_wait_already_met(job, &effects.waits, external);
        self.deps.replace_waits(job.clone(), effects.waits);
        self.deps.record_retired(job.clone(), retired);

        let previously_owned = self.deps.derivations_of(job).clone();
        let mut pending_changes = Vec::new();
        let mut moved_wakes = Vec::new();
        self.wake_moved_waiters(&mut pending_changes, &mut moved_wakes, external, ctx);
        let mut conclusions = Vec::new();
        let mut listed = OrderedSet::default();
        for mut derivation in effects.derivations {
            // The job's own answer is the one a standing wait leaves
            // unfinished; every other answer this run reached is complete.
            let concluding = !(waiting && derivation.publisher == own);
            derivation.outputs.sort_by(|left, right| left.semantic_cmp(right, ctx));
            derivation.changed.sort_by(|left, right| left.semantic_cmp(right, ctx));
            if concluding {
                self.deps
                    .replace_reads(derivation.publisher.clone(), std::mem::take(&mut derivation.reads));
            } else {
                self.deps
                    .union_reads(derivation.publisher.clone(), std::mem::take(&mut derivation.reads));
            }
            // Only a conclusion has re-derived the standing claims from
            // shifted ground.
            let rebased = if concluding {
                self.rebased.remove(&derivation.publisher)
            } else {
                self.rebased.contains(&derivation.publisher)
            };
            self.refresh_finality(&derivation.publisher, &mut pending_changes, external, ctx);
            let unfinal = self.is_unfinal(&derivation.publisher);
            listed.insert(derivation.publisher.clone());
            conclusions.push((derivation, concluding, rebased, unfinal));
        }

        // Answers this job owned and this run did not reach. A conclusion
        // walked the whole job, so what it does not list is refuted and
        // retracted; a run that is still waiting has simply not got there, so
        // those claims stand, dirty, until it does.
        let unreached = previously_owned
            .iter()
            .filter(|publisher| !listed.contains(publisher))
            .cloned()
            .collect::<Vec<_>>();

        let mut touched = OrderedSet::default();
        for (derivation, ..) in &conclusions {
            touched.extend(derivation.outputs.iter().cloned());
            touched.extend(self.deps.output_keys(&derivation.publisher).iter().cloned());
        }
        for publisher in &unreached {
            touched.extend(self.deps.output_keys(publisher).iter().cloned());
        }
        let quiet_before = self.quiet_snapshot(&touched);

        shifts.sort_by(|left, right| left.semantic_cmp(right, ctx));
        shifts.dedup();
        let mut changed: Vec<_> = shifts.iter().map(|key| self.facts.shift_value(key)).collect();
        for (mut derivation, concluding, rebased, unfinal) in conclusions {
            if !shifts.is_empty() {
                derivation
                    .changed
                    .retain(|key| shifts.binary_search_by(|shift| shift.semantic_cmp(key, ctx)).is_err());
            }
            let publisher = derivation.publisher;
            if concluding {
                let previous_keys = self.deps.output_keys(&publisher);
                let concluded = self.facts.replace_outputs_after_run(
                    &publisher,
                    previous_keys,
                    derivation.outputs,
                    derivation.changed,
                    unfinal,
                    rebased,
                );
                self.deps.replace_outputs(publisher.clone(), concluded.output_keys);
                changed.extend(concluded.changed);
            } else {
                let extended = self.facts.extend_outputs_after_run(
                    &publisher,
                    derivation.outputs,
                    derivation.changed,
                    unfinal,
                    rebased,
                );
                let claims = self.deps.extend_outputs(&publisher, extended.output_keys);
                let dirtied = self.facts.mark_dirty(&publisher, claims);
                changed.extend(extended.changed);
                pending_changes.extend(dirtied);
            }
        }

        for publisher in &unreached {
            let previous_keys = self.deps.output_keys(publisher);
            if waiting {
                pending_changes.extend(self.facts.mark_dirty(publisher, previous_keys));
                continue;
            }
            let retracted =
                self.facts
                    .replace_outputs_after_run(publisher, previous_keys, Vec::new(), Vec::new(), false, true);
            changed.extend(retracted.changed);
            self.deps.forget(publisher);
            self.rebased.remove(publisher);
            self.read_finality.remove(publisher);
        }

        let owned = if waiting {
            previously_owned.into_iter().chain(listed).collect::<OrderedSet<P>>()
        } else {
            listed
        };
        self.deps.replace_derivations(job.clone(), owned);

        pending_changes.extend(changed.iter().cloned());
        let flips = self.quiet_flips(&touched, quiet_before);
        self.propagate_quiet_flips(flips, &mut pending_changes, ctx);
        let ground_shifts = (!shifts.is_empty()).then_some((shifts.as_slice(), job));
        let (dispatched, mut movements) = self.dispatch_changes(pending_changes, ground_shifts, external, ctx);
        let mut wakes = moved_wakes;
        wakes.extend(dispatched);
        let (released, released_retirements) = self.close_group_if_idle(job, ctx);
        if !released.is_empty() {
            let (more_wakes, more_movements) = self.dispatch_changes(released, None, external, ctx);
            wakes.extend(more_wakes);
            movements.extend(more_movements);
        }
        let mut absence_changes = Vec::new();
        let retirements = retired.then(|| job.clone()).into_iter().chain(released_retirements);
        for answerer in retirements {
            self.wake_waiters_on_retirement(&answerer, &mut absence_changes, &mut wakes, external, ctx);
        }
        if !absence_changes.is_empty() {
            let (more_wakes, more_movements) = self.dispatch_changes(absence_changes, None, external, ctx);
            wakes.extend(more_wakes);
            movements.extend(more_movements);
        }
        // What its own completion moved is not new ground for it.
        self.moved.remove(job);
        AppliedStep {
            changed,
            movements,
            wakes,
            blocked,
            publishers_checked: 0,
        }
    }

    /// Closes `job`'s group when this completion left none of its members
    /// queued or waiting, and reports each fact of the group that a job is
    /// parked on a `Concluded` wait for and that thereby concluded, so
    /// readers outside the group hear it once. The other members that retired
    /// are returned, so their absences reach outside readers the same way.
    fn close_group_if_idle<Ctx>(&mut self, job: &P::Run, ctx: &Ctx) -> (Vec<FactChange<F>>, Vec<P::Run>)
    where
        F: SemanticOrd<Ctx>,
    {
        let Some(group) = self
            .groups
            .get_mut()
            .close_if_idle(job, |member| self.agenda.contains(member) || self.deps.blocked(member))
        else {
            return (Vec::new(), Vec::new());
        };
        let retirements = self
            .groups
            .borrow()
            .members_or_self(job)
            .iter()
            .filter(|member| *member != job && self.deps.is_retired(member))
            .cloned()
            .collect();
        let mut concluded: Vec<F> = self
            .deps
            .concluded_waits()
            .filter(|key| {
                let groups = self.groups.borrow();
                self.facts
                    .publishers(key)
                    .any(|publisher| groups.group_of(publisher.run()) == Some(group))
                    && self.is_concluded(key)
            })
            .cloned()
            .collect();
        concluded.sort_by(|left, right| left.semantic_cmp(right, ctx));
        let changes = concluded.iter().map(|key| self.facts.report_conclusion(key)).collect();
        (changes, retirements)
    }

    /// Drains a wave of fact changes into wakes. An ascent re-runs readers,
    /// who join. A ground shift additionally rebases them: a retraction, a
    /// replacing fact's content change, or any change concluded by a rebased
    /// publisher can invalidate what readers derived.
    ///
    /// A `Concluded` dependent hears a movement only once no publisher is
    /// still deriving the fact: content that moves while a publisher is
    /// deriving reaches it when that publisher concludes, as one movement.
    ///
    /// A readiness-only change (a finality flip, or a dirty/clean flip) moves
    /// no content, so it reaches only the jobs parked on a `Settled` wait for
    /// the fact: they proceed once it is settled. A completed `Settled`
    /// subscriber already holds the value, and re-running it at an unchanged
    /// revision would derive the same thing, so it is neither enqueued nor
    /// dirtied. Sending the flip to `Current` subscribers would recompute a
    /// formula whose input content never moved, which is the one-line "fix"
    /// fz-kdt.44 measured and rejected.
    fn dispatch_changes<Ctx>(
        &mut self,
        changes: Vec<FactChange<F>>,
        ground_shifts: Option<(&[F], &P::Run)>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> DispatchedWave<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        let mut wakes = Vec::new();
        let mut moved_keys = Vec::new();
        let mut pending_changes = FactChangeQueue::new(ctx);
        for change in changes {
            if self.reaches_no_one(&change) {
                moved_keys.push(change.key);
            } else {
                pending_changes.extend(std::iter::once(change));
            }
        }
        // Dependents can append more movements while this wave drains, so the
        // typed minimum is selected again at every pop.
        while let Some(mut change) = pending_changes.pop() {
            let restarting = ground_shifts.and_then(|(keys, completing)| {
                (!change.key.is_cumulative()
                    && keys.binary_search_by(|key| key.semantic_cmp(&change.key, ctx)).is_ok()
                    && self
                        .facts
                        .publishers(&change.key)
                        .any(|publisher| publisher.run() != completing))
                .then_some(completing)
            });
            // A publisher can complete on the shifted revision before the
            // shift reaches dispatch. Hold that conclusion as well.
            if restarting.is_some() && change.new_concluded {
                self.facts.withhold_conclusion(&mut change);
            }

            let content = change.content_movement();
            if let Some(movement) = content {
                let restarting = restarting.filter(|_| movement == ContentMovement::Shift);
                self.enqueue_dependents(
                    FactUse::current(change.key.clone()),
                    restarting.map_or_else(|| movement.into(), DependentMovement::RestartedBy),
                    &mut pending_changes,
                    &mut wakes,
                    external,
                    ctx,
                );
            } else if change.old_revision.is_none() && change.new_revision.is_some() {
                // A cumulative fact's appearance at bottom moves no content,
                // but it SATISFIES a `Current` wait (presence is the wait's
                // whole question). Waiters only: subscribers read the value,
                // and the value they would re-read is the same nothing.
                self.wake_satisfied_waiters(
                    FactUse::current(change.key.clone()),
                    &mut pending_changes,
                    &mut wakes,
                    external,
                    ctx,
                );
            }
            if let Some(movement) = change.concluded_movement() {
                self.enqueue_dependents(
                    FactUse::concluded(change.key.clone()),
                    movement.into(),
                    &mut pending_changes,
                    &mut wakes,
                    external,
                    ctx,
                );
            } else if change.conclusion_changed() && change.new_concluded {
                // Concluding again with nothing moved tells a reader nothing
                // new, but it satisfies a `Concluded` wait.
                self.wake_satisfied_waiters(
                    FactUse::concluded(change.key.clone()),
                    &mut pending_changes,
                    &mut wakes,
                    external,
                    ctx,
                );
            }
            if let Some(movement) = content {
                self.enqueue_dependents(
                    FactUse::settled(change.key.clone()),
                    movement.into(),
                    &mut pending_changes,
                    &mut wakes,
                    external,
                    ctx,
                );
            } else if restarting.is_none() && change.readiness_changed() {
                // The shift checks these waiters after reopening its publishers.
                // A completion on the same revision cannot settle them first.
                self.wake_satisfied_waiters(
                    FactUse::settled(change.key.clone()),
                    &mut pending_changes,
                    &mut wakes,
                    external,
                    ctx,
                );
            }
            moved_keys.push(change.key);
        }
        moved_keys.sort_by(|left, right| left.semantic_cmp(right, ctx));
        moved_keys.dedup();
        let movements = moved_keys
            .into_iter()
            .map(|key| FactMovement {
                state: self.dependency_state(&key, external),
                key,
            })
            .collect();
        (wakes, movements)
    }

    /// Whether dispatching this change can wake nothing and enqueue nothing:
    /// it moves readiness only, and no job waits for the fact to settle.
    ///
    /// The bypass is exact because dispatch only removes waiters. A wake takes
    /// the waiter out of the index and enqueues its job; no step of dispatch
    /// adds a wait or a subscription. So a change with no `Settled` waiter on
    /// its fact cannot gain one during the wave, and the typed minimum would
    /// pop it, find nothing to wake, and record only its key as moved.
    fn reaches_no_one(&self, change: &FactChange<F>) -> bool {
        change.is_readiness_only() && !self.deps.has_waiter(&FactUse::settled(change.key.clone()))
    }

    /// The drain arbiter.
    ///
    /// Counting alone can never finalize a CYCLE. Take `A <-> B`, each fact
    /// published by a job that reads the other: once both publishers are
    /// clean, A's count still holds B and B's count still holds A, and no
    /// local rule can lower either. The counts are correct — the fixed point
    /// they describe is simply wrong once nothing is left to run.
    ///
    /// So at a drain, and only at a drain, the agenda itself decides. With no
    /// runnable job, the only publisher that could still move a fact is one
    /// paused on a wait. Waking it later dirties its claims and
    /// unfinalizes its readers through the ordinary path, so a fact is
    /// certified only once the walk of its transitive read ground finds no
    /// dirty publisher and no unsettled external product beneath it; every
    /// unquiet fact that walk visited is certified along with it. The
    /// transitive rule is what holds DURING the ascent; the drain is where it
    /// is discharged.
    ///
    /// That makes drain finality optimistic in precisely the way settledness
    /// has always been optimistic: a waiter woken here may publish something
    /// that re-moves the cone, and its readers re-wake through the normal
    /// movement path and re-run. Arbitration starts only from the requested
    /// facts, and each certified publisher retains its real read count under
    /// a quiescence certificate and finalizes its own claims together.
    /// Ordinary quiet propagation carries that ownership decision downstream;
    /// independent publishers stay untouched.
    pub fn settle_quiescent_ordered_with_external<Ctx>(
        &mut self,
        facts: &[F],
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        let mut changes = Vec::new();
        let mut publishers_checked = 0;
        if self.agenda.is_empty() {
            for fact in facts {
                self.settle_quiescent_fact(fact, &mut changes, &mut publishers_checked, external, ctx);
            }
        }
        let (wakes, movements) = self.dispatch_changes(changes.clone(), None, external, ctx);
        AppliedStep {
            changed: changes,
            movements,
            wakes,
            blocked: Vec::new(),
            publishers_checked,
        }
    }

    fn settle_quiescent_fact<Ctx>(
        &mut self,
        fact: &F,
        changes: &mut Vec<FactChange<F>>,
        publishers_checked: &mut usize,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        if self.facts.is_quiet(fact) || !self.facts.is_locally_settled(fact) {
            return;
        }
        let Some(mut publishers) = self.quiescent_cone(fact, publishers_checked, external) else {
            return;
        };
        // The walk proved every unquiet fact in the cone final by the same
        // argument, so certify their publishers: leaving the members unfinal
        // would re-arbitrate each at a later drain and wake their readers
        // again. The sort keeps the emitted change order deterministic.
        publishers.sort_by(|left, right| left.semantic_cmp(right, ctx));
        for publisher in publishers {
            let keys = self.deps.output_keys(&publisher);
            let quiet_before = self.quiet_snapshot(keys);
            if let Some(state) = self.read_finality.get_mut(&publisher) {
                *state = ReadFinality::Quiescent(state.count());
            }
            for key in keys {
                if let Some(change) = self.facts.set_publisher_unfinal(key, &publisher, false) {
                    changes.push(change);
                }
            }
            let flips = self.quiet_flips(keys, quiet_before);
            self.propagate_quiet_flips(flips, changes, ctx);
        }
    }

    /// The distinct publishers of the unquiet facts beneath this one, when
    /// nothing there can still move; `None` when something can. Each publisher
    /// is checked once, however many of its facts the cone holds. The walk
    /// follows every publisher's reads down to quiet ground and stops on a
    /// dirty publisher or an unsettled external product. A dirty publisher is a
    /// job that has not re-run since its own ground moved, or one still waiting
    /// for a fact nobody has produced yet; either way the facts above it are
    /// clean only because that run has not happened. A quiet fact ends the
    /// walk: nothing beneath a quiet fact moves. A cycle of clean publishers is
    /// therefore final, and a partial accumulation over an undiscovered layer
    /// is not.
    fn quiescent_cone(
        &self,
        fact: &F,
        publishers_checked: &mut usize,
        external: &impl ExternalDependencyStates<F>,
    ) -> Option<Vec<P>> {
        let mut pending = vec![fact];
        let mut seen = HashSet::default();
        let mut walked = HashSet::default();
        let mut cone = Vec::new();
        while let Some(key) = pending.pop() {
            if !seen.insert(key) {
                continue;
            }
            if let Some(state) = external.external_state(key) {
                if !state.settled {
                    return None;
                }
                continue;
            }
            if self.facts.is_quiet(key) {
                continue;
            }
            if !self.facts.is_locally_settled(key) {
                return None;
            }
            for publisher in self.facts.publishers(key) {
                if !walked.insert(publisher) {
                    continue;
                }
                cone.push(publisher.clone());
                *publishers_checked += 1;
                if self.groups.borrow().is_in_open_group(publisher.run()) {
                    return None;
                }
                if let Some(reads) = self.deps.reads(publisher) {
                    pending.extend(reads.iter().map(FactUse::fact));
                }
            }
        }
        Some(cone)
    }

    /// Whether something this job read can still move.
    fn is_unfinal(&self, publisher: &P) -> bool {
        self.read_finality
            .get(publisher)
            .is_some_and(|state| state.is_pending())
    }

    fn count_unfinal_reads(&self, publisher: &P, external: &impl ExternalDependencyStates<F>) -> usize {
        self.deps.reads(publisher).map_or(0, |reads| {
            reads
                .iter()
                .filter(|read| !self.dependency_is_quiet(read.fact(), external))
                .count()
        })
    }

    fn set_unfinal_reads(&mut self, publisher: &P, count: usize) {
        self.set_read_finality(publisher, ReadFinality::Pending(count));
    }

    fn set_read_finality(&mut self, publisher: &P, state: ReadFinality) {
        if state.count() == 0 {
            self.read_finality.remove(publisher);
        } else {
            self.read_finality.insert(publisher.clone(), state);
        }
    }

    fn quiet_snapshot(&self, keys: &OrderedSet<F>) -> Vec<bool> {
        keys.iter().map(|key| self.facts.is_quiet(key)).collect()
    }

    /// Recomputes one job's unfinal-read count from its current read
    /// set and carries a flip into every fact THAT job publishes. The
    /// wholesale recount is what makes read replacement safe: the count is a
    /// function of the read set, so a replaced, unioned, or emptied read set
    /// cannot leave it stale.
    fn refresh_finality<Ctx>(
        &mut self,
        publisher: &P,
        changes: &mut Vec<FactChange<F>>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        let count = self.count_unfinal_reads(publisher, external);
        let was_unfinal = self.is_unfinal(publisher);
        self.set_unfinal_reads(publisher, count);
        if (count > 0) == was_unfinal {
            return;
        }
        let keys = self.deps.output_keys(publisher);
        let quiet_before = self.quiet_snapshot(keys);
        for key in keys {
            if let Some(change) = self.facts.set_publisher_unfinal(key, publisher, count > 0) {
                changes.push(change);
            }
        }
        let flips = self.quiet_flips(keys, quiet_before);
        self.propagate_quiet_flips(flips, changes, ctx);
    }

    /// The facts of `keys` whose quiet state differs from the `quiet_before`
    /// snapshot. It reads only the fact table, so `keys` may stay borrowed
    /// from the dependency index.
    fn quiet_flips(&self, keys: &OrderedSet<F>, quiet_before: Vec<bool>) -> QuietFlips<F> {
        let mut flips = QuietFlips {
            became_quiet: Vec::new(),
            became_unquiet: Vec::new(),
        };
        for (key, was_quiet) in keys.iter().zip(quiet_before) {
            match (was_quiet, self.facts.is_quiet(key)) {
                (false, true) => flips.became_quiet.push(key.clone()),
                (true, false) => flips.became_unquiet.push(key.clone()),
                _ => {}
            }
        }
        flips
    }

    /// Carries the two sign-uniform waves a quiet snapshot's flips imply.
    fn propagate_quiet_flips<Ctx>(&mut self, flips: QuietFlips<F>, changes: &mut impl Extend<FactChange<F>>, ctx: &Ctx)
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        self.propagate_quiet_wave(flips.became_unquiet, false, changes, ctx);
        self.propagate_quiet_wave(flips.became_quiet, true, changes, ctx);
    }

    /// Edge-triggered transitive finality. `seeds` have just flipped quiet
    /// state; every JOB reading one of them gains or loses an unfinal
    /// read, and a job that flips takes its co-outputs with it.
    /// A job reading `f` at several readiness levels is adjusted once per use,
    /// matching the fact uses counted by `count_unfinal_reads`.
    ///
    /// The wave is sign-uniform — a fact that just went unquiet can only make
    /// readers unquiet — so every count moves one way, every node flips at
    /// most once, and the walk is exactly the affected cone. There is no
    /// sweep, no inventory and no epoch: the only nodes visited are the ones
    /// whose answer changed.
    fn propagate_quiet_wave<Ctx>(
        &mut self,
        seeds: Vec<F>,
        became_quiet: bool,
        changes: &mut impl Extend<FactChange<F>>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        let mut frontier = seeds;
        while let Some(fact) = frontier.pop() {
            for reader in self.deps.readers_of(&fact, ctx) {
                let was_unfinal = self.is_unfinal(&reader);
                let previous = self
                    .read_finality
                    .get(&reader)
                    .copied()
                    .unwrap_or(ReadFinality::Pending(0));
                self.set_read_finality(&reader, previous.after_edge(became_quiet));
                let is_unfinal = self.is_unfinal(&reader);
                if is_unfinal == was_unfinal {
                    continue;
                }
                for key in self.deps.output_keys(&reader) {
                    let was_quiet = self.facts.is_quiet(key);
                    if let Some(change) = self.facts.set_publisher_unfinal(key, &reader, is_unfinal) {
                        changes.extend(std::iter::once(change));
                    }
                    if self.facts.is_quiet(key) != was_quiet {
                        frontier.push(key.clone());
                    }
                }
            }
        }
    }

    /// The changed-revision wake path: a subscriber's fact use changed, so it
    /// re-enters the agenda under `WorkStart::ChangedRevisionWake` --
    /// the one work-start reason that is never passed in by a caller, since
    /// it names the wake mechanism itself, not an external demand. Records
    /// one `Wake` attributing `job` to `cause`, whatever the admission —
    /// there is no dedupe on the wake itself, since a distinct cause is a
    /// distinct attribution even when it lands on an already-pending job.
    /// This call names the entry's reason only when it is the one placing
    /// the entry on the agenda; a cause that lands on an already-pending job
    /// leaves that job's earlier reason in place.
    fn enqueue_step(
        &mut self,
        job: P::Run,
        cause: &FactUse<F>,
        wake: impl FnOnce(FactUse<F>) -> StartCause<P::Reason, F>,
        shift: bool,
        wakes: &mut Vec<Wake<P::Run, F>>,
    ) {
        let admission = self.admit(job.clone(), WorkStart::ChangedRevisionWake, || wake(cause.clone()));
        wakes.push(Wake {
            cause: cause.clone(),
            job,
            admission,
            shift,
        });
    }

    fn enqueue_dependents<Ctx>(
        &mut self,
        fact_use: FactUse<F>,
        movement: DependentMovement<'_, P::Run>,
        pending_changes: &mut impl Extend<FactChange<F>>,
        wakes: &mut Vec<Wake<P::Run, F>>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        let mut subscribers = self.deps.subscribers(&fact_use, ctx);
        // Retracting a replacing value invalidates every other claim on it.
        // Their publishers use the same admission path as readers.
        if let DependentMovement::RestartedBy(completing) = movement {
            subscribers.extend(
                self.facts
                    .publishers(fact_use.fact())
                    .filter(|publisher| publisher.run() != completing)
                    .cloned(),
            );
            subscribers.sort_by(|left, right| left.semantic_cmp(right, ctx));
            subscribers.dedup();
        }
        if !subscribers.is_empty() {
            let shift = !matches!(movement, DependentMovement::Ascent);
            for job in self.reopen_subscribers(subscribers, shift, pending_changes, ctx) {
                if self.is_ready(&job, external) {
                    self.enqueue_step(job, &fact_use, StartCause::Woken, shift, wakes);
                }
            }
        }

        self.wake_satisfied_waiters(fact_use, pending_changes, wakes, external, ctx);
    }

    /// Reopens the answers `subscribers` hold and returns their jobs, each
    /// once. A job that is not on the ready frontier keeps its answers
    /// reopened and its ground shifted but is not queued: the waiter path
    /// starts it when its waits are met, or a demand does.
    fn reopen_subscribers<Ctx>(
        &mut self,
        subscribers: Vec<P>,
        shift: bool,
        pending_changes: &mut impl Extend<FactChange<F>>,
        ctx: &Ctx,
    ) -> OrderedSet<P::Run>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        // A movement reopens exactly the answers that read it, and wakes the
        // job that gives them once: the run is what re-derives them, so one
        // movement is one work start. An answer of the same job that did not
        // read this fact is not in question -- re-deriving it will say what it
        // already says -- and dirtying it anyway would reopen, on every wake,
        // the very thing a concluded answer is for.
        let mut woken = OrderedSet::default();
        for publisher in subscribers {
            if shift {
                self.rebased.insert(publisher.clone());
            }
            self.moved.insert(publisher.run().clone());
            self.dirty_claims(&publisher, pending_changes, ctx);
            woken.insert(publisher.run().clone());
        }
        woken
    }

    /// A job is on the ready frontier when every standing wait is met. A job
    /// that is not waits for its producers; the drain decides, once the work
    /// is done, whether one of them will never answer
    /// (`start_dead_waiters_ordered_with_external`).
    fn is_ready<'a>(&'a self, job: &'a P::Run, external: &'a impl ExternalDependencyStates<F>) -> bool {
        self.unmet_waits(job, external).next().is_none()
    }

    /// The drain's one decision about deadness, made once the work is done:
    /// while any producer is still queued an edge can come alive again, so only
    /// here is a dead edge final. Starts every job that is blocked, not queued,
    /// stands on a dead wait and whose ground moved since it last ran, in
    /// semantic order, naming that wait as the cause. A read that moved or a
    /// wait that became met means its other waits may be stale: on re-running
    /// it may take a path that no longer needs the dead one, and only a run
    /// can recompute them. Every candidate is judged
    /// before any is started, so one's start never makes another's edge live.
    pub fn start_dead_waiters_ordered<Ctx>(&mut self, ctx: &Ctx) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        self.start_dead_waiters_ordered_with_external(&NoExternalDependencyStates, ctx)
    }

    pub fn start_dead_waiters_ordered_with_external<Ctx>(
        &mut self,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> AppliedStep<P::Run, F>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        if self.groups.get_mut().has_open_group()
            && let Some(step) = self.wake_new_partners(external, ctx)
        {
            return step;
        }

        let mut producer_dead = HashMap::default();
        let mut dead = self
            .moved
            .iter()
            .filter(|job| self.deps.blocked(job) && !self.agenda.contains(job))
            .filter_map(|job| {
                let cause = self
                    .unmet_waits(job, external)
                    .filter(|(wait, answerer)| self.is_dead_wait(wait.fact(), *answerer, &mut producer_dead, external))
                    .map(|(wait, _)| wait)
                    .min_by(|left, right| left.semantic_cmp(right, ctx))?;
                Some((job.clone(), cause.clone()))
            })
            .collect::<Vec<_>>();
        dead.sort_by(|left, right| left.0.semantic_cmp(&right.0, ctx));
        let mut wakes = Vec::new();
        for (job, cause) in dead {
            self.enqueue_step(job, &cause, StartCause::DeadWait, false, &mut wakes);
        }
        AppliedStep {
            changed: Vec::new(),
            movements: Vec::new(),
            wakes,
            blocked: Vec::new(),
            publishers_checked: 0,
        }
    }

    /// A new wait path can make an outside reader a partner while its fact
    /// and group stay put. An ordinary wake has no movement to announce.
    fn wake_new_partners<Ctx>(
        &mut self,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) -> Option<AppliedStep<P::Run, F>>
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        let mut partner_waiters = self
            .deps
            .blocked_jobs()
            .filter(|job| !self.agenda.contains(job))
            .filter_map(|job| {
                let cause = self
                    .deps
                    .waits_for(job)
                    .iter()
                    .filter_map(|(wait, answerer)| {
                        (matches!((wait, answerer), (FactUse::Concluded(_), Answerer::Job(_)))
                            && !self.is_concluded_for(job, wait.fact()))
                        .then_some(wait)
                    })
                    .min_by(|left, right| left.semantic_cmp(right, ctx))?;
                self.is_runnable_at_drain(job, external)
                    .then(|| (job.clone(), cause.clone()))
            })
            .collect::<Vec<_>>();
        if partner_waiters.is_empty() {
            return None;
        }
        partner_waiters.sort_by(|left, right| left.0.semantic_cmp(&right.0, ctx));
        let mut pending_changes = Vec::new();
        let mut wakes = Vec::new();
        for (job, cause) in partner_waiters {
            self.wake_if_satisfied(job, &cause, &mut pending_changes, &mut wakes, external, ctx);
        }
        let (dispatched, movements) = self.dispatch_changes(pending_changes, None, external, ctx);
        wakes.extend(dispatched);
        Some(AppliedStep {
            changed: Vec::new(),
            movements,
            wakes,
            blocked: Vec::new(),
            publishers_checked: 0,
        })
    }

    /// The wake test on its own lets a reader retry before a producer group
    /// concludes. At a silent drain use the same standing-wait check as pop
    /// as well, without joining any groups.
    fn is_runnable_at_drain(&self, job: &P::Run, external: &impl ExternalDependencyStates<F>) -> bool {
        let mut joins = PartnerJoins::default();
        self.deps.waits_for(job).iter().all(|(wait, answerer)| {
            self.wait_is_met(job, wait, answerer, external) && self.wait_holds_for(job, wait, answerer, &mut joins)
        })
    }

    /// What a silent drain leaves must be at rest. A job that is blocked and
    /// not queued must have a wait still unmet: one with every wait met was
    /// never woken, and nothing will ever wake it. A dirty claim must also
    /// have a queued or blocked publisher. The first check runs in every
    /// build: it runs once per drain, and a job asleep with its waits met is
    /// work the compile would otherwise leave undone without a word. The
    /// second reads the table's dirty claims, which only debug builds keep, so
    /// it runs in debug builds only.
    pub fn assert_no_ready_job_is_asleep(&self, external: &impl ExternalDependencyStates<F>) {
        assert!(
            self.deps
                .blocked_jobs()
                .filter(|job| !self.agenda.contains(job) && !self.has_failed(job))
                .all(|job| !self.is_runnable_at_drain(job, external)),
            "a blocked job is satisfied-and-asleep: {:?}",
            self.deps
                .blocked_jobs()
                .filter(|job| !self.agenda.contains(job) && self.is_runnable_at_drain(job, external))
                .map(|job| (job, self.deps.waits_for(job).iter().collect::<Vec<_>>()))
                .collect::<Vec<_>>()
        );

        #[cfg(debug_assertions)]
        for (key, publisher) in self.facts.dirty_claims() {
            let job = publisher.run();
            debug_assert!(
                self.agenda.contains(job) || self.deps.blocked(job) || self.has_failed(job),
                "dirty fact {key:?} has a publisher neither queued, blocked nor failed: {publisher:?}"
            );
        }
    }

    /// A blocked job's wait never stands on a producer that has never run and
    /// is not queued: recording a wait demands its producer, and nothing takes
    /// a demanded producer off the agenda without running it. Examines the
    /// blocked jobs only, and only in debug builds.
    pub fn assert_no_blocked_job_stands_on_an_unstarted_producer(&self) {
        debug_assert!(
            self.deps.blocked_jobs().all(|job| {
                self.deps
                    .waits_for(job)
                    .producers()
                    .all(|producer| self.has_run(producer) || self.is_queued(producer) || self.has_failed(producer))
            }),
            "a blocked job stands on a producer nothing has demanded: {:?}",
            self.deps
                .blocked_jobs()
                .flat_map(|job| self
                    .deps
                    .waits_for(job)
                    .producers()
                    .map(move |producer| (job, producer)))
                .filter(|(_, producer)| !self.has_run(producer) && !self.is_queued(producer))
                .collect::<Vec<_>>()
        );
    }

    /// Every blocked job is listed in the waiter index, so a drive that ends
    /// with jobs blocked can name what each waits on (`unresolved`). Examines
    /// the blocked jobs only, and only in debug builds.
    pub fn assert_every_blocked_job_is_waited(&self) {
        debug_assert!(
            self.deps.blocked_jobs().all(|job| self.deps.is_waited(job)),
            "a blocked job is missing from the waiter index: {:?}",
            self.deps
                .blocked_jobs()
                .filter(|job| !self.deps.is_waited(job))
                .collect::<Vec<_>>()
        );
    }

    /// A wait is dead when nothing will answer it unless something else moves
    /// first: nobody names an answer, its producer finished without one, its
    /// producer is dead (`is_dead_edge`), or its external owner says it has
    /// stopped too.
    fn is_dead_wait<'a>(
        &'a self,
        fact: &F,
        answerer: Answerer<&'a P::Run>,
        producer_dead: &mut HashMap<&'a P::Run, bool>,
        external: &'a impl ExternalDependencyStates<F>,
    ) -> bool {
        match answerer {
            Answerer::Nobody => true,
            Answerer::External => !external.answers_after_drain(fact),
            Answerer::Job(producer) => {
                self.finished_without(fact, producer) || self.is_dead_edge(producer, producer_dead, external)
            }
        }
    }

    /// `producer` has run, will not run again as things stand, and published
    /// no `fact`. At a drain no partner is climbing that could still add it.
    fn finished_without(&self, fact: &F, producer: &P::Run) -> bool {
        self.has_run(producer)
            && !self.agenda.contains(producer)
            && !self.deps.blocked(producer)
            && self.facts.publishers(fact).next().is_none()
    }

    /// A producer is dead when its last run failed, or when it is not queued
    /// and is itself blocked on a dead wait or on a cycle of waits. A queued,
    /// never-run or concluded producer keeps its edge live.
    fn is_dead_edge<'a>(
        &'a self,
        producer: &'a P::Run,
        producer_dead: &mut HashMap<&'a P::Run, bool>,
        external: &'a impl ExternalDependencyStates<F>,
    ) -> bool {
        if self.has_failed(producer) {
            return true;
        }
        if self.agenda.contains(producer) || !self.deps.blocked(producer) {
            return false;
        }
        if let Some(dead) = producer_dead.get(producer) {
            return *dead;
        }
        // Reaching an unfinished producer closes a cycle of unmet waits.
        producer_dead.insert(producer, true);
        let dead = self
            .unmet_waits(producer, external)
            .any(|(wait, answerer)| self.is_dead_wait(wait.fact(), answerer, producer_dead, external));
        producer_dead.insert(producer, dead);
        dead
    }

    /// The standing waits of `job` that no fact yet satisfies, each with the
    /// job that answers it.
    fn unmet_waits<'a>(
        &'a self,
        job: &'a P::Run,
        external: &'a impl ExternalDependencyStates<F>,
    ) -> impl Iterator<Item = (&'a FactUse<F>, Answerer<&'a P::Run>)> {
        self.deps
            .waits_for(job)
            .iter()
            .filter(move |(wait, answerer)| !self.wait_is_met(job, wait, *answerer, external))
    }

    /// The waiter half of a movement's dispatch, on its own so a PRESENCE
    /// appearance can reach it without the subscriber half: `satisfies` and
    /// the wake path must never disagree. A `Current` wait is satisfied by
    /// presence (`revision.is_some()`), so a cumulative fact appearing at
    /// bottom satisfies it while moving no content -- the waiter must still
    /// run, or it is satisfied-and-asleep forever (fz-kdt.84 review).
    ///
    /// Satisfying a wait is never a shift: a waiter has not consumed the fact
    /// it waits for. One that also read it is a subscriber, and the
    /// subscriber half has already carried the shift.
    fn wake_satisfied_waiters<Ctx>(
        &mut self,
        fact_use: FactUse<F>,
        pending_changes: &mut impl Extend<FactChange<F>>,
        wakes: &mut Vec<Wake<P::Run, F>>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        let met = self.dependency_satisfies(&fact_use, external);
        for job in self.deps.waiters(&fact_use, ctx) {
            if met {
                self.moved.insert(job.clone());
            }
            self.wake_if_satisfied(job, &fact_use, pending_changes, wakes, external, ctx);
        }
    }

    /// Wakes `job` for `cause` when every wait it stands on is satisfied; a
    /// job still missing another answer stays parked.
    fn wake_if_satisfied<Ctx>(
        &mut self,
        job: P::Run,
        cause: &FactUse<F>,
        pending_changes: &mut impl Extend<FactChange<F>>,
        wakes: &mut Vec<Wake<P::Run, F>>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        let waits = self.deps.waits_for(&job);
        if waits.last_unmet.is_none() && self.agenda.contains(&job) {
            return;
        }
        let unmet = waits.find_unmet(|wait, answerer| self.wait_is_met(&job, wait, answerer, external));
        if waits.last_unmet != unmet {
            self.deps.record_wait_check(&job, unmet);
        }
        if unmet.is_some() {
            return;
        }
        // A standing wait belongs to the job's own answer, so satisfying
        // it reopens that answer and no other.
        let own = P::of_run(&job);
        self.dirty_claims(&own, pending_changes, ctx);
        self.enqueue_step(job, cause, StartCause::Woken, false, wakes);
    }

    /// Wakes the jobs waiting on facts that retired `job` answers and does
    /// not publish, when its answer reaches them (`answered_absent`): at its
    /// retirement, and for readers outside its group again when the group
    /// closes. An absence changes no fact, so no fact change reaches them.
    fn wake_waiters_on_retirement<Ctx>(
        &mut self,
        job: &P::Run,
        pending_changes: &mut impl Extend<FactChange<F>>,
        wakes: &mut Vec<Wake<P::Run, F>>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        let mut waiting = self.deps.waits_answered_by(job);
        waiting.sort_by(|(left, left_wait), (right, right_wait)| {
            left.semantic_cmp(right, ctx)
                .then_with(|| left_wait.semantic_cmp(right_wait, ctx))
        });
        for (waiter, wait) in waiting {
            if self.answered_absent(wait.fact(), Answerer::Job(job), &waiter) {
                self.wake_if_satisfied(waiter, &wait, pending_changes, wakes, external, ctx);
            }
        }
    }

    /// A join or merge can put a parked reader and the publisher of a fact it
    /// waits `Concluded` on into one group, whichever of the two moved, and a
    /// member asks only that the fact be locally settled. No fact changed, so
    /// no change will announce it: each moved job, and each job parked on a
    /// fact a moved job publishes, whose `Concluded` waits all hold for it
    /// now and whose other waits are satisfied too, is woken here, naming a
    /// wait it stood on.
    fn wake_moved_waiters<Ctx>(
        &mut self,
        pending_changes: &mut impl Extend<FactChange<F>>,
        wakes: &mut Vec<Wake<P::Run, F>>,
        external: &impl ExternalDependencyStates<F>,
        ctx: &Ctx,
    ) where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
        F: SemanticOrd<Ctx>,
    {
        for job in self.jobs_a_move_may_have_answered(ctx) {
            let mut concluded = self
                .deps
                .waits_for(&job)
                .uses()
                .filter(|wait| matches!(wait, FactUse::Concluded(_)))
                .cloned()
                .collect::<Vec<_>>();
            concluded.sort_by(|left, right| left.semantic_cmp(right, ctx));
            let held = concluded.iter().all(|wait| self.is_concluded_for(&job, wait.fact()));
            if let Some(cause) = concluded.first().filter(|_| held) {
                self.wake_if_satisfied(job, cause, pending_changes, wakes, external, ctx);
            }
        }
    }

    /// The jobs moved since the last call, each followed by the readers parked
    /// on a fact it publishes: the two ends of every `Concluded` wait a move
    /// can have brought into one group.
    fn jobs_a_move_may_have_answered<Ctx>(&mut self, ctx: &Ctx) -> OrderedSet<P::Run>
    where
        P::Run: SemanticOrd<Ctx>,
    {
        let mut jobs = OrderedSet::default();
        for moved in self.groups.get_mut().take_moved() {
            let readers = self
                .deps
                .derivations_of(&moved)
                .iter()
                .flat_map(|publisher| self.deps.output_keys(publisher).iter())
                .flat_map(|key| self.deps.waiters(&FactUse::Concluded(key.clone()), ctx))
                .collect::<Vec<_>>();
            jobs.insert(moved);
            jobs.extend(readers);
        }
        jobs
    }

    /// A fact that stopped being concluded no longer satisfies the `Concluded`
    /// waits on it, so a job queued on one would pop only to be parked again.
    /// Each such job leaves the agenda by the waiter index and is parked right
    /// here on what the pop would have recorded (`retraction_waits`): the fact's
    /// next conclusion wakes it, and its edges in the wait graph exist from the
    /// moment the fact reopens, whichever order the agenda pops in.
    fn retract_queued_readers_of(&mut self, changes: &[FactChange<F>]) {
        for change in changes
            .iter()
            .filter(|change| change.old_concluded && !change.new_concluded)
        {
            let wait = FactUse::Concluded(change.key.clone());
            let queued = self
                .deps
                .waiters_of(&wait)
                .filter(|job| self.agenda.contains(job))
                .cloned()
                .collect::<Vec<_>>();
            for job in queued {
                let mut joins = PartnerJoins::default();
                let waits = self.retraction_waits(&job, &mut joins);
                self.join_partners(joins);
                if waits.is_empty() {
                    continue;
                }
                let Some(cause) = self.agenda.remove(&job) else {
                    continue;
                };
                self.ledger.retracted[cause.reason()] += 1;
                self.deps.replace_waits(job, waits);
            }
        }
    }

    /// The waits a retracted job stands on: its standing waits that no longer
    /// hold, then the `Concluded` answers its last run read that no longer
    /// hold for it and that one job publishes. A read of a fact nobody
    /// publishes is no edge of the wait graph; the pop records it if it still
    /// matters.
    fn retraction_waits(&self, job: &P::Run, joins: &mut PartnerJoins<P::Run>) -> StandingWaits<F, P::Run> {
        let mut waits = self
            .deps
            .waits_for(job)
            .iter()
            .filter(|(wait, answerer)| !self.wait_holds_for(job, wait, *answerer, joins))
            .map(|(wait, answerer)| (wait.clone(), answerer.cloned()))
            .collect::<Vec<_>>();
        for read in self.reads(job) {
            let FactUse::Concluded(key) = read else {
                continue;
            };
            let mut publishers = self.facts.publishers(key);
            let (Some(publisher), None) = (publishers.next(), publishers.next()) else {
                continue;
            };
            let answerer = Answerer::Job(publisher.run().clone());
            let recorded = waits.iter().any(|(wait, _)| wait == read);
            if !recorded && !self.wait_holds_for(job, read, answerer.as_ref(), joins) {
                waits.push((read.clone(), answerer));
            }
        }
        waits.into_iter().collect()
    }

    /// Marks every fact this answer claims dirty and carries the resulting
    /// unquiet flips down the cone. A reopened answer stops being final for
    /// everyone downstream of it, not just for its own readers.
    fn dirty_claims<Ctx>(&mut self, publisher: &P, pending_changes: &mut impl Extend<FactChange<F>>, ctx: &Ctx)
    where
        P: SemanticOrd<Ctx>,
        P::Run: SemanticOrd<Ctx>,
    {
        let keys = self.deps.output_keys(publisher);
        let quiet_before = self.quiet_snapshot(keys);
        let dirtied = self.facts.mark_dirty(publisher, keys);
        let flips = self.quiet_flips(keys, quiet_before);
        self.retract_queued_readers_of(&dirtied);
        pending_changes.extend(dirtied);
        self.propagate_quiet_flips(flips, pending_changes, ctx);
    }
}

#[cfg(test)]
#[path = "scheduler_test.rs"]
mod scheduler_test;
