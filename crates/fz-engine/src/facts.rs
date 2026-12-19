use crate::fast_hash::{HashMap, HashSet};
use crate::ordered_set::OrderedSet;
use crate::scheduler::ClientReason;
use std::cmp::Ordering;
use std::fmt::Debug;
use std::hash::Hash;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FactReadiness {
    Current,
    Concluded,
    Settled,
}

/// The content algebra of a fact key. A **cumulative** fact's content is a
/// monotone join maintained by its store — between ground shifts it only
/// grows, so a content change is an ascent. A **replacing** fact's content
/// overwrites, so any content change can invalidate what readers derived
/// from it. This declares how content composes; it orders nothing.
pub trait ClaimShape {
    fn is_cumulative(&self) -> bool;
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FactUse<F> {
    /// Present: any publisher claims it, even one still deriving it.
    Current(F),
    /// Present, and no publisher is still deriving it. A reader in this use
    /// never sees a claim a waiting publisher has made on the way to its
    /// answer; it sees the answer.
    Concluded(F),
    /// Concluded, and nothing any publisher read can still move.
    Settled(F),
}

impl<F> FactUse<F> {
    pub fn current(fact: F) -> Self {
        Self::Current(fact)
    }

    pub fn concluded(fact: F) -> Self {
        Self::Concluded(fact)
    }

    pub fn settled(fact: F) -> Self {
        Self::Settled(fact)
    }

    /// One use of `fact` at each readiness level.
    pub fn every_use(fact: F) -> [Self; 3]
    where
        F: Clone,
    {
        [
            Self::current(fact.clone()),
            Self::concluded(fact.clone()),
            Self::settled(fact),
        ]
    }

    pub fn fact(&self) -> &F {
        match self {
            Self::Current(fact) | Self::Concluded(fact) | Self::Settled(fact) => fact,
        }
    }

    pub fn into_fact(self) -> F {
        match self {
            Self::Current(fact) | Self::Concluded(fact) | Self::Settled(fact) => fact,
        }
    }

    pub fn readiness(&self) -> FactReadiness {
        match self {
            Self::Current(_) => FactReadiness::Current,
            Self::Concluded(_) => FactReadiness::Concluded,
            Self::Settled(_) => FactReadiness::Settled,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactChange<F> {
    pub key: F,
    pub old_revision: Option<u64>,
    pub new_revision: Option<u64>,
    pub old_settled: bool,
    pub new_settled: bool,
    pub old_concluded: bool,
    pub new_concluded: bool,
    content_movement: Option<ContentMovement>,
    concluded_movement: Option<ContentMovement>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ContentMovement {
    Ascent,
    Shift,
}

impl<F> FactChange<F> {
    pub fn replacing(
        key: F,
        old_revision: Option<u64>,
        new_revision: Option<u64>,
        old_settled: bool,
        new_settled: bool,
    ) -> Self {
        let content_movement = if old_revision.unwrap_or(0) == new_revision.unwrap_or(0) {
            None
        } else if old_revision.is_none() {
            Some(ContentMovement::Ascent)
        } else {
            Some(ContentMovement::Shift)
        };
        Self {
            key,
            old_revision,
            new_revision,
            old_settled,
            new_settled,
            old_concluded: old_settled,
            new_concluded: new_settled,
            content_movement,
            concluded_movement: content_movement,
        }
    }

    /// Whether what a `Current` reader can see moved.
    ///
    /// Absent and present-at-bottom read the same, so `None` <-> `Some(0)` is
    /// not a content movement in either direction: appearing at bottom
    /// announces a publisher, and a bottom claim's retraction takes away
    /// nothing anyone could have read. Only a cumulative fact is ever minted
    /// at 0 (`appearance_revision`), so every replacing fact's appearance and
    /// retraction still moves — `Some(n > 0)` <-> `None` included.
    pub fn content_changed(&self) -> bool {
        self.content_movement.is_some()
    }

    pub(crate) fn content_movement(&self) -> Option<ContentMovement> {
        self.content_movement
    }

    /// What a `Concluded` reader hears: everything that moved while a
    /// publisher was still deriving the fact, as one movement once none is.
    pub(crate) fn concluded_movement(&self) -> Option<ContentMovement> {
        self.concluded_movement
    }

    /// A change whose only possible audience is a `Settled` waiter: no content
    /// moved, no `Concluded` reader hears anything, and the fact did not appear.
    pub(crate) fn is_readiness_only(&self) -> bool {
        self.content_movement.is_none()
            && self.concluded_movement.is_none()
            && !(self.old_revision.is_none() && self.new_revision.is_some())
            && !(self.conclusion_changed() && self.new_concluded)
    }

    pub fn readiness_changed(&self) -> bool {
        self.old_settled != self.new_settled
    }

    /// Whether the fact gained or lost its last publisher still deriving it.
    pub fn conclusion_changed(&self) -> bool {
        self.old_concluded != self.new_concluded
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FactState {
    pub revision: Option<u64>,
    pub settled: bool,
}

impl FactState {
    pub fn projected<F>(self, fact: &FactUse<F>) -> Self {
        match fact {
            FactUse::Current(_) | FactUse::Concluded(_) => Self {
                revision: self.revision,
                settled: false,
            },
            FactUse::Settled(_) => self,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactMovement<F> {
    pub key: F,
    pub state: FactState,
}

#[derive(Debug, Clone)]
pub struct FactReplace<F> {
    pub changed: Vec<FactChange<F>>,
    /// The keys this job now publishes, in the order the job emitted them.
    /// Each key appears once, and the scheduler dispatches the changes they
    /// cause smallest typed key first (`FactChangeQueue`), so this order is
    /// not the wake order: it is the order of the reported `changed` list.
    pub output_keys: OrderedSet<F>,
}

/// Who owns a claim. One job run answers one question per derivation it
/// reaches, and each answer stands on its own reads, so each is its own
/// publisher. A job that answers a single question per run is its own
/// publisher and `Run` is the job itself.
///
/// The split is what lets a run give an answer and keep deriving: standing
/// waits belong to the job, so they leave the job's OWN publisher unfinished
/// while the answers it already reached are complete.
pub trait Publisher: Clone + Eq + Hash + Debug {
    /// The job whose run produces this answer. The agenda, standing waits and
    /// every wake name this; reads, claims and finality name the publisher.
    type Run: Clone + Eq + Hash + Debug;

    /// The reasons this client names for starting a run, beyond the ones the
    /// engine originates itself.
    type Reason: ClientReason;

    /// The job this answer came from.
    fn run(&self) -> &Self::Run;

    /// The publisher of the job's own answer, the one a standing wait leaves
    /// deriving.
    fn of_run(run: &Self::Run) -> Self;
}

/// One fact: the set of PUBLISHERS that currently claim it, plus its revision.
/// Each publisher is the job owning the claim and its reads. State facts
/// (ModuleDefined, FunctionDefined, …) have one authority publisher; demand
/// facts (Activation, Executable) are held by every demander and stay present
/// until the last one drops. The revision is set by `appearance_revision` when
/// the fact gains its first publisher — a fresh one for a replacing fact, 0 for
/// a cumulative one claimed with no content — and takes a fresh one each time
/// any publisher signals `changed = true`. Fresh revisions come from the
/// table's one counter (`Revisions`), so a revision names one content of the
/// fact for the life of the table, across retractions too. Retraction (no
/// publishers remain) is represented as `revision() = None`.
///
/// Three separate questions (fz-kdt.44):
///
/// - **present** — any publisher claims it;
/// - **locally settled** — present and no publisher is queued to re-run;
/// - **settled** — locally settled AND no publisher is itself reading a fact
///   that can still move. `unfinal_publishers` is the second half: the
///   scheduler marks a publisher unfinal while any fact that publisher read is
///   not quiet, so finality is a property of the whole upstream cone rather
///   than of one hop.
///
/// All three sets use the same job identity. A job's co-outputs share its
/// reads, cleanliness, and finality.
///
/// A fact is **quiet** when nothing can move it: no dirty publisher and no
/// unfinal one. An absent fact is quiet — nobody is deriving it, so reading it
/// makes no reader unfinal. A reader of the absent key wakes on the fact's
/// first CONTENT movement, which for a replacing fact is its appearance and
/// for a cumulative one is its first claim carrying evidence; if the publisher
/// that claimed the key at bottom is still deriving, the key is unquiet and
/// that reader unfinalises through the ordinary wave.
#[derive(Debug, Clone)]
struct FactSlot<P> {
    publishers: HashSet<P>,
    dirty_publishers: HashSet<P>,
    unfinal_publishers: HashSet<P>,
    revision: u64,
    /// Content that moved while a publisher was deriving the fact, which its
    /// `Concluded` readers have not heard yet.
    unheard_by_concluded: Option<ContentMovement>,
}

impl<P> Default for FactSlot<P> {
    fn default() -> Self {
        Self {
            publishers: HashSet::default(),
            dirty_publishers: HashSet::default(),
            unfinal_publishers: HashSet::default(),
            revision: 0,
            unheard_by_concluded: None,
        }
    }
}

impl<P> FactSlot<P> {
    fn revision(&self) -> Option<u64> {
        if self.publishers.is_empty() {
            None
        } else {
            Some(self.revision)
        }
    }

    fn is_locally_settled(&self) -> bool {
        !self.publishers.is_empty() && self.dirty_publishers.is_empty()
    }

    /// What `Concluded` readers hear of `movement`: nothing while a publisher
    /// is still deriving the fact, and once none is, everything that moved
    /// since they last heard, as one movement.
    fn movement_for_concluded_readers(&mut self, movement: Option<ContentMovement>) -> Option<ContentMovement> {
        let unheard = join_movements(self.unheard_by_concluded.take(), movement);
        if self.publishers.is_empty() || self.is_locally_settled() {
            unheard
        } else {
            self.unheard_by_concluded = unheard;
            None
        }
    }

    fn is_quiet(&self) -> bool {
        self.dirty_publishers.is_empty() && self.unfinal_publishers.is_empty()
    }

    fn is_settled(&self) -> bool {
        self.is_locally_settled() && self.unfinal_publishers.is_empty()
    }
}

#[derive(Debug)]
pub struct FactTable<P, F> {
    slots: HashMap<F, FactSlot<P>>,
    dirty_keys: DirtyKeys<F>,
    revisions: Revisions,
}

impl<P, F> Default for FactTable<P, F> {
    fn default() -> Self {
        Self {
            slots: HashMap::default(),
            dirty_keys: DirtyKeys::default(),
            revisions: Revisions::default(),
        }
    }
}

/// The keys with a dirty publisher. Only the debug drain check reads them
/// (`FactTable::dirty_claims`), so release builds keep none.
#[derive(Debug)]
struct DirtyKeys<F> {
    #[cfg(debug_assertions)]
    keys: HashSet<F>,
    #[cfg(not(debug_assertions))]
    keys: std::marker::PhantomData<F>,
}

impl<F> Default for DirtyKeys<F> {
    fn default() -> Self {
        Self {
            keys: Default::default(),
        }
    }
}

impl<F: Clone + Eq + Hash> DirtyKeys<F> {
    fn note(&mut self, key: &F, dirty: bool) {
        #[cfg(debug_assertions)]
        if dirty {
            self.keys.insert(key.clone());
        } else {
            self.keys.remove(key);
        }
        #[cfg(not(debug_assertions))]
        let _ = (key, dirty);
    }
}

impl<P: Clone + Eq + Hash> FactSlot<P> {
    /// Whether `publisher` is deriving this fact again. The one writer of
    /// `dirty_publishers`, so `dirty_keys` hears of every change; true when
    /// the publisher's state moved.
    fn set_dirty<F: Clone + Eq + Hash>(
        &mut self,
        key: &F,
        publisher: &P,
        dirty: bool,
        dirty_keys: &mut DirtyKeys<F>,
    ) -> bool {
        let moved = if dirty {
            self.dirty_publishers.insert(publisher.clone())
        } else {
            self.dirty_publishers.remove(publisher)
        };
        dirty_keys.note(key, !self.dirty_publishers.is_empty());
        moved
    }
}

/// The table's one source of revisions. Each content any fact takes gets a
/// revision no fact has held before, so a reader that recorded a revision
/// never mistakes later content for what it read, even when the fact was
/// retracted in between and its slot forgotten. Revision 0 is never minted:
/// it is reserved for a cumulative fact present at bottom.
#[derive(Debug, Default)]
struct Revisions {
    last: u64,
}

impl Revisions {
    fn mint(&mut self) -> u64 {
        self.last += 1;
        self.last
    }
}

impl<P, F> FactTable<P, F>
where
    P: Clone + Eq + Hash,
    F: Clone + Eq + Hash + ClaimShape,
{
    pub fn new() -> Self {
        Self::default()
    }

    pub fn revision(&self, key: &F) -> Option<u64> {
        self.slots.get(key).and_then(FactSlot::revision)
    }

    pub fn publishers(&self, key: &F) -> impl Iterator<Item = &P> {
        self.slots.get(key).into_iter().flat_map(|slot| &slot.publishers)
    }

    /// Transitive finality: present, no publisher queued to re-run, and no
    /// publisher reading a fact that can still move. This is the ONE meaning
    /// of settled — `FactUse::Settled` projects it, telemetry renders it, and
    /// every product/job read of a settled fact asks this question.
    pub fn is_settled(&self, key: &F) -> bool {
        self.slots.get(key).is_some_and(FactSlot::is_settled)
    }

    /// Present with no publisher queued to re-run — the one-hop question,
    /// asked of the jobs that claim this fact and of nothing else.
    /// Separate from `is_settled` on purpose: local cleanliness is what the
    /// drain arbiter tests before certifying a requested fact's publishers.
    pub fn is_locally_settled(&self, key: &F) -> bool {
        self.slots.get(key).is_some_and(FactSlot::is_locally_settled)
    }

    /// Whether `publisher` is queued to re-run or paused on `key`.
    pub(crate) fn publisher_is_dirty(&self, key: &F, publisher: &P) -> bool {
        self.slots
            .get(key)
            .is_some_and(|slot| slot.dirty_publishers.contains(publisher))
    }

    /// Whether `publisher` reads a fact that can still move, as `key`'s slot
    /// records it.
    pub(crate) fn publisher_is_unfinal(&self, key: &F, publisher: &P) -> bool {
        self.slots
            .get(key)
            .is_some_and(|slot| slot.unfinal_publishers.contains(publisher))
    }

    /// Whether nothing can move this fact. Absent facts are quiet: no
    /// publisher is deriving them.
    pub fn is_quiet(&self, key: &F) -> bool {
        self.slots.get(key).is_none_or(FactSlot::is_quiet)
    }

    pub fn state(&self, key: &F) -> FactState {
        let Some(slot) = self.slots.get(key) else {
            return FactState {
                revision: None,
                settled: false,
            };
        };
        FactState {
            revision: slot.revision(),
            settled: slot.is_settled(),
        }
    }

    #[cfg(debug_assertions)]
    pub(crate) fn dirty_claims(&self) -> impl Iterator<Item = (&F, &P)> {
        self.dirty_keys.keys.iter().flat_map(|key| {
            self.slots[key]
                .dirty_publishers
                .iter()
                .map(move |publisher| (key, publisher))
        })
    }

    pub fn keys(&self) -> impl Iterator<Item = &F> {
        self.slots.keys()
    }

    pub fn satisfies(&self, fact_use: &FactUse<F>) -> bool {
        match fact_use {
            FactUse::Current(key) => self.revision(key).is_some(),
            FactUse::Concluded(key) => self.is_locally_settled(key),
            FactUse::Settled(key) => self.is_settled(key),
        }
    }

    /// Replaces one publisher's published facts. Keys the publisher
    /// previously published but no longer does lose its entry; a fact with no
    /// publishers left is retracted. The `changed` flag on each output means
    /// the publisher's content moved; the table increments the fact's revision
    /// only when that flag is set. A newly appearing fact is minted by
    /// `appearance_revision`, which reads the flag too: an unflagged cumulative
    /// claim appears at bottom and moves nothing. A
    /// publisher may also mark one of its previous outputs as changed while
    /// retracting it if removing that contribution changes a still-present
    /// multi-publisher fact.
    pub fn replace_outputs(
        &mut self,
        publisher: &P,
        previous_output_keys: &OrderedSet<F>,
        outputs: Vec<F>,
        changed_keys: Vec<F>,
        publisher_unfinal: bool,
    ) -> FactReplace<F> {
        self.replace_outputs_after_run(
            publisher,
            previous_output_keys,
            outputs,
            changed_keys,
            publisher_unfinal,
            false,
        )
    }

    pub(crate) fn replace_outputs_after_run(
        &mut self,
        publisher: &P,
        previous_output_keys: &OrderedSet<F>,
        outputs: Vec<F>,
        changed_keys: Vec<F>,
        publisher_unfinal: bool,
        publisher_rebased: bool,
    ) -> FactReplace<F> {
        let mut output_keys = OrderedSet::default();
        for key in outputs {
            assert!(output_keys.insert(key), "job emitted duplicate fact output for one key");
        }
        let mut changed_keys_set = HashSet::with_capacity_and_hasher(changed_keys.len(), Default::default());
        for key in &changed_keys {
            assert!(
                changed_keys_set.insert(key),
                "job emitted duplicate changed fact for one key"
            );
        }
        for key in changed_keys_set.iter().copied() {
            assert!(
                output_keys.contains(key) || previous_output_keys.contains(key),
                "job marked a fact changed that it neither publishes nor previously owned"
            );
        }
        // Emission order first, then whatever this job used to own and no longer
        // does: the order `changed` is reported in. The scheduler dispatches
        // the changes by typed key, so this is not the wake order.
        let withdrawn = previous_output_keys.iter().filter(|key| !output_keys.contains(*key));
        let touched = output_keys
            .iter()
            .map(|key| (key, true))
            .chain(withdrawn.map(|key| (key, false)));

        let mut changed = Vec::new();
        for (key, publishes) in touched {
            if !self.slots.contains_key(key) {
                self.slots.insert(key.clone(), FactSlot::default());
            }
            let slot = self.slots.get_mut(key).expect("slot was just ensured");
            let old_revision = slot.revision();
            let old_settled = slot.is_settled();
            let old_concluded = slot.is_locally_settled();
            let withdrew_publisher = !publishes && slot.publishers.contains(publisher);

            if publishes {
                let was_absent = slot.publishers.is_empty();
                let changed_listed = changed_keys_set.remove(key);
                slot.publishers.insert(publisher.clone());
                slot.set_dirty(key, publisher, false, &mut self.dirty_keys);
                set_membership(&mut slot.unfinal_publishers, publisher, publisher_unfinal);
                if was_absent {
                    slot.revision = appearance_revision(key, changed_listed, &mut self.revisions);
                } else if changed_listed {
                    slot.revision = self.revisions.mint();
                }
            } else {
                slot.publishers.remove(publisher);
                slot.set_dirty(key, publisher, false, &mut self.dirty_keys);
                slot.unfinal_publishers.remove(publisher);
                if changed_keys_set.remove(key) && !slot.publishers.is_empty() {
                    slot.revision = self.revisions.mint();
                }
            }

            let new_revision = slot.revision();
            let new_settled = slot.is_settled();
            let new_concluded = slot.is_locally_settled();
            let movement = content_movement(key, old_revision, new_revision, publisher_rebased, withdrew_publisher);
            let concluded_movement = slot.movement_for_concluded_readers(movement);
            if slot.publishers.is_empty() {
                self.slots.remove(key);
            }

            if old_revision != new_revision
                || old_settled != new_settled
                || old_concluded != new_concluded
                || concluded_movement.is_some()
            {
                changed.push(FactChange {
                    content_movement: movement,
                    concluded_movement,
                    key: key.clone(),
                    old_revision,
                    new_revision,
                    old_settled,
                    new_settled,
                    old_concluded,
                    new_concluded,
                });
            }
        }

        FactReplace { changed, output_keys }
    }

    /// Extend one publisher's published facts without retracting anything.
    /// The arm for a job that did not reach its own conclusion: listed
    /// keys gain the publisher (revision rules identical to `replace_outputs`),
    /// unlisted keys it previously claimed are left standing untouched.
    /// The publisher joins the listed keys dirty — an unreached job is not
    /// vouching yet, so no change it emits reports a conclusion; the caller
    /// marks the rest of that job's claim set dirty after extending.
    pub fn extend_outputs(
        &mut self,
        publisher: &P,
        outputs: Vec<F>,
        changed_keys: Vec<F>,
        publisher_unfinal: bool,
    ) -> FactReplace<F> {
        self.extend_outputs_after_run(publisher, outputs, changed_keys, publisher_unfinal, false)
    }

    pub(crate) fn extend_outputs_after_run(
        &mut self,
        publisher: &P,
        outputs: Vec<F>,
        changed_keys: Vec<F>,
        publisher_unfinal: bool,
        publisher_rebased: bool,
    ) -> FactReplace<F> {
        let mut output_keys = OrderedSet::default();
        for key in outputs {
            assert!(output_keys.insert(key), "job emitted duplicate fact output for one key");
        }
        let mut changed_keys_set = HashSet::with_capacity_and_hasher(changed_keys.len(), Default::default());
        for key in &changed_keys {
            assert!(
                changed_keys_set.insert(key),
                "job emitted duplicate changed fact for one key"
            );
        }

        let mut changed = Vec::new();
        for key in &output_keys {
            if !self.slots.contains_key(key) {
                self.slots.insert(key.clone(), FactSlot::default());
            }
            let slot = self.slots.get_mut(key).expect("slot was just ensured");
            let old_revision = slot.revision();
            let old_settled = slot.is_settled();
            let old_concluded = slot.is_locally_settled();

            let was_absent = slot.publishers.is_empty();
            let changed_listed = changed_keys_set.remove(key);
            slot.publishers.insert(publisher.clone());
            slot.set_dirty(key, publisher, true, &mut self.dirty_keys);
            set_membership(&mut slot.unfinal_publishers, publisher, publisher_unfinal);
            if was_absent {
                slot.revision = appearance_revision(key, changed_listed, &mut self.revisions);
            } else if changed_listed {
                slot.revision = self.revisions.mint();
            }

            let new_revision = slot.revision();
            let new_settled = slot.is_settled();
            let new_concluded = slot.is_locally_settled();
            let movement = content_movement(key, old_revision, new_revision, publisher_rebased, false);
            let concluded_movement = slot.movement_for_concluded_readers(movement);

            if old_revision != new_revision
                || old_settled != new_settled
                || old_concluded != new_concluded
                || concluded_movement.is_some()
            {
                changed.push(FactChange {
                    content_movement: movement,
                    concluded_movement,
                    key: key.clone(),
                    old_revision,
                    new_revision,
                    old_settled,
                    new_settled,
                    old_concluded,
                    new_concluded,
                });
            }
        }

        FactReplace { changed, output_keys }
    }

    /// Records a value retraction while its publishers' claims still stand.
    /// A replacing fact's other publishers are rebased by the scheduler and
    /// admitted to derive it again when ready.
    pub(crate) fn shift_value(&mut self, key: &F) -> FactChange<F>
    where
        F: std::fmt::Debug,
    {
        let slot = self
            .slots
            .get_mut(key)
            .unwrap_or_else(|| panic!("reset evidence must have a standing claim: {key:?}"));
        let old = slot.revision();
        slot.revision = self.revisions.mint();
        let movement = Some(ContentMovement::Shift);
        FactChange {
            old_revision: old,
            new_revision: slot.revision(),
            old_settled: slot.is_settled(),
            new_settled: slot.is_settled(),
            old_concluded: slot.is_locally_settled(),
            new_concluded: slot.is_locally_settled(),
            content_movement: movement,
            concluded_movement: slot.movement_for_concluded_readers(movement),
            key: key.clone(),
        }
    }

    /// Keep this movement for the next conclusion because the wave restarts
    /// at least one of the fact's publishers.
    pub(crate) fn withhold_conclusion(&mut self, change: &mut FactChange<F>) {
        let slot = self
            .slots
            .get_mut(&change.key)
            .expect("a restarted publisher claims the fact");
        slot.unheard_by_concluded = join_movements(slot.unheard_by_concluded, change.concluded_movement.take());
        change.new_concluded = false;
    }

    /// Records whether `publisher` — a claimant of `key` — is itself reading a
    /// fact that can still move. Returns the settled-bit change if the
    /// projection moved. Edge-triggered: the scheduler calls this exactly when
    /// that job's own finality flips, never on every movement.
    pub fn set_publisher_unfinal(&mut self, key: &F, publisher: &P, unfinal: bool) -> Option<FactChange<F>> {
        let slot = self.slots.get_mut(key)?;
        if !slot.publishers.contains(publisher) {
            return None;
        }
        let old_settled = slot.is_settled();
        set_membership(&mut slot.unfinal_publishers, publisher, unfinal);
        let new_settled = slot.is_settled();
        let revision = slot.revision();
        let concluded = slot.is_locally_settled();
        (old_settled != new_settled).then(|| FactChange {
            key: key.clone(),
            old_revision: revision,
            new_revision: revision,
            old_settled,
            new_settled,
            old_concluded: concluded,
            new_concluded: concluded,
            content_movement: None,
            concluded_movement: None,
        })
    }

    /// The change that tells readers `key` has concluded though nothing about
    /// the fact moved: a group closing leaves every table cell as it was, and
    /// the conclusion is the news.
    pub fn report_conclusion(&mut self, key: &F) -> FactChange<F> {
        let revision = self.revision(key);
        let settled = self.is_settled(key);
        FactChange {
            key: key.clone(),
            old_revision: revision,
            new_revision: revision,
            old_settled: settled,
            new_settled: settled,
            old_concluded: false,
            new_concluded: true,
            content_movement: None,
            concluded_movement: None,
        }
    }

    pub fn mark_dirty(&mut self, publisher: &P, output_keys: &OrderedSet<F>) -> Vec<FactChange<F>> {
        let mut changed = Vec::new();
        for key in output_keys {
            let Some(slot) = self.slots.get_mut(key) else {
                continue;
            };
            if !slot.publishers.contains(publisher) {
                continue;
            }
            let old_revision = slot.revision();
            let old_settled = slot.is_settled();
            let old_concluded = slot.is_locally_settled();
            if !slot.set_dirty(key, publisher, true, &mut self.dirty_keys) {
                continue;
            }
            let new_revision = slot.revision();
            let new_settled = slot.is_settled();
            let new_concluded = slot.is_locally_settled();
            if old_revision != new_revision || old_settled != new_settled || old_concluded != new_concluded {
                changed.push(FactChange {
                    key: key.clone(),
                    old_revision,
                    new_revision,
                    old_settled,
                    new_settled,
                    old_concluded,
                    new_concluded,
                    content_movement: None,
                    concluded_movement: None,
                });
            }
        }
        changed
    }
}

fn join_movements(left: Option<ContentMovement>, right: Option<ContentMovement>) -> Option<ContentMovement> {
    match (left, right) {
        (Some(ContentMovement::Shift), _) | (_, Some(ContentMovement::Shift)) => Some(ContentMovement::Shift),
        (Some(ContentMovement::Ascent), _) | (_, Some(ContentMovement::Ascent)) => Some(ContentMovement::Ascent),
        (None, None) => None,
    }
}

fn content_movement<F: ClaimShape>(
    key: &F,
    old_revision: Option<u64>,
    new_revision: Option<u64>,
    publisher_rebased: bool,
    withdrew_publisher: bool,
) -> Option<ContentMovement> {
    if old_revision.unwrap_or(0) == new_revision.unwrap_or(0) {
        return None;
    }
    if old_revision.is_none() {
        return Some(ContentMovement::Ascent);
    }
    if new_revision.is_none() || withdrew_publisher || publisher_rebased || !key.is_cumulative() {
        return Some(ContentMovement::Shift);
    }
    Some(ContentMovement::Ascent)
}

/// The revision a fact is minted at when it first gains a publisher.
///
/// For a CUMULATIVE fact, absence and bottom are the same reading: its store
/// maintains a join, a join has a bottom, and a `Current` reader of the empty
/// join gets exactly what a reader of the absent key gets. So a first claim
/// that lists no content is PRESENCE, not content, and it is minted at
/// revision 0 -- present, at bottom, no movement to wake anyone with.
///
/// For a REPLACING fact there is no bottom to be at: whatever it says on
/// arrival is content its readers can see, so first appearance takes a fresh
/// revision and moves.
/// PRECONDITION (asserted at the publisher): a cumulative fact's store must
/// be empty whenever its fact is absent -- revision 0 means "present at
/// bottom", and a store remnant surviving a retraction would make that a lie.
fn appearance_revision<F: ClaimShape>(key: &F, changed_listed: bool, revisions: &mut Revisions) -> u64 {
    if changed_listed || !key.is_cumulative() {
        revisions.mint()
    } else {
        0
    }
}

fn set_membership<P: Clone + Eq + Hash>(set: &mut HashSet<P>, publisher: &P, member: bool) {
    if member {
        set.insert(publisher.clone());
    } else {
        set.remove(publisher);
    }
}

/// A total, owner-aware semantic order for identities that cannot derive
/// `Ord`: activation arrows contain World-local intern handles, so only the
/// owning `Types` can compare what they mean.
pub trait SemanticOrd<Ctx> {
    fn semantic_cmp(&self, other: &Self, ctx: &Ctx) -> Ordering;
}

impl<Ctx, F> SemanticOrd<Ctx> for FactUse<F>
where
    F: SemanticOrd<Ctx>,
{
    fn semantic_cmp(&self, other: &Self, ctx: &Ctx) -> Ordering {
        let readiness_rank = |fact: &FactUse<F>| match fact {
            FactUse::Current(_) => 0,
            FactUse::Concluded(_) => 1,
            FactUse::Settled(_) => 2,
        };
        self.fact()
            .semantic_cmp(other.fact(), ctx)
            .then_with(|| readiness_rank(self).cmp(&readiness_rank(other)))
    }
}

#[cfg(test)]
#[path = "facts_test.rs"]
mod facts_test;
