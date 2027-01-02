use crate::fast_hash::HashSet;

use super::{Agenda, AppliedStep, ClientReason, DependencyIndex, FactUse, Scheduler, Wake};
use crate::facts::{ClaimShape, SemanticOrd};
use crate::scheduler::FactChangeQueue;
use crate::scheduler::{Admission, ParkCause, PartnerJoins, StartCause, WorkStart};
use crate::scheduler::{CompletionEffects, DerivationEffects};
use crate::waits::{Answerer, StandingWaits};

struct TestOrder;

impl SemanticOrd<TestOrder> for u32 {
    fn semantic_cmp(&self, other: &Self, _ctx: &TestOrder) -> std::cmp::Ordering {
        self.cmp(other)
    }
}

impl SemanticOrd<TestOrder> for &'static str {
    fn semantic_cmp(&self, other: &Self, _ctx: &TestOrder) -> std::cmp::Ordering {
        self.cmp(other)
    }
}

/// The one reason the generic tests start work under, besides the wake the
/// engine originates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TestReason {
    Seeded,
}

impl ClientReason for TestReason {
    type Counts = [u64; 1];

    fn slot(self) -> usize {
        0
    }

    fn name(self) -> &'static str {
        "seeded"
    }
}

/// The generic tests use a job that answers one question per run, so a job is
/// its own publisher.
impl crate::facts::Publisher for u32 {
    type Run = u32;
    type Reason = TestReason;

    fn run(&self) -> &u32 {
        self
    }

    fn of_run(run: &u32) -> u32 {
        *run
    }
}

type TestScheduler = Scheduler<u32, &'static str>;
type TestStep = AppliedStep<u32, &'static str>;

/// The next queued job, without the cause that queued it.
fn popped_job(scheduler: &mut TestScheduler) -> Option<u32> {
    scheduler.pop().map(|(job, _)| job)
}

struct ExternalProduct(crate::facts::FactState);

#[test]
#[should_panic(expected = "external dependencies cannot be published as scheduler facts")]
fn external_product_cannot_gain_a_second_publisher_in_the_fact_table() {
    let mut scheduler = TestScheduler::new();
    let product = ExternalProduct(crate::facts::FactState {
        revision: None,
        settled: false,
    });
    scheduler.complete_ordered_with_external(
        &1,
        CompletionEffects::single(
            1,
            HashSet::default(),
            StandingWaits::default(),
            vec!["product"],
            vec!["product"],
        ),
        &product,
        &TestOrder,
    );
}

impl crate::scheduler::ExternalDependencyStates<&'static str> for ExternalProduct {
    fn external_state(&self, key: &&'static str) -> Option<crate::facts::FactState> {
        (*key == "product").then_some(self.0)
    }
}

#[test]
fn external_product_wait_uses_authoritative_readiness_alongside_fact_waits() {
    use crate::facts::{FactChange, FactState};
    let mut scheduler = TestScheduler::new();
    let mut product = ExternalProduct(FactState {
        revision: Some(1),
        settled: false,
    });
    scheduler.complete_ordered_with_external(
        &1,
        CompletionEffects::single(
            1,
            HashSet::default(),
            external_waits([FactUse::settled("product"), FactUse::current("input")]),
            Vec::new(),
            Vec::new(),
        ),
        &product,
        &TestOrder,
    );
    scheduler.complete_ordered_with_external(
        &2,
        CompletionEffects::single(
            2,
            HashSet::default(),
            StandingWaits::default(),
            vec!["input"],
            vec!["input"],
        ),
        &product,
        &TestOrder,
    );
    assert_eq!(
        popped_job(&mut scheduler),
        None,
        "the remaining product wait is still unsettled"
    );
    product.0.settled = true;
    let step = scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(1), false, true)],
        &product,
        &TestOrder,
    );
    assert_eq!(started_jobs(&step), vec![1], "all named waits are now satisfied");
    assert_eq!(scheduler.facts().revision(&"product"), None);
}

#[test]
fn replacing_external_reads_detaches_the_old_dependency() {
    use crate::facts::{FactChange, FactState};
    let mut scheduler = TestScheduler::new();
    let mut product = ExternalProduct(FactState {
        revision: Some(1),
        settled: true,
    });
    for reads in [HashSet::from_iter([FactUse::current("product")]), HashSet::default()] {
        scheduler.complete_ordered_with_external(
            &1,
            CompletionEffects::single(1, reads, StandingWaits::default(), vec!["answer"], Vec::new()),
            &product,
            &TestOrder,
        );
    }
    product.0.revision = Some(2);
    product.0.settled = false;
    let step = scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(2), true, false)],
        &product,
        &TestOrder,
    );
    assert!(step.wakes.is_empty());
    assert!(scheduler.facts().is_settled(&"answer"));
    assert_eq!(scheduler.unfinal_reads(&1), 0);
}

#[test]
fn quiescence_cannot_certify_a_fact_while_its_external_ground_is_dirty() {
    use crate::facts::{FactChange, FactState};
    let mut scheduler = TestScheduler::new();
    let mut product = ExternalProduct(FactState {
        revision: Some(1),
        settled: true,
    });
    for (job, input, output) in [(1, "product", "answer"), (2, "answer", "downstream")] {
        scheduler.complete_ordered_with_external(
            &job,
            CompletionEffects::single(
                job,
                HashSet::from_iter([FactUse::current(input)]),
                StandingWaits::default(),
                vec![output],
                vec![output],
            ),
            &product,
            &TestOrder,
        );
    }
    product.0.settled = false;
    scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(1), true, false)],
        &product,
        &TestOrder,
    );
    scheduler.complete_ordered_with_external(
        &3,
        CompletionEffects::single(
            3,
            HashSet::default(),
            external_waits([FactUse::settled("downstream")]),
            Vec::new(),
            Vec::new(),
        ),
        &product,
        &TestOrder,
    );
    let step = scheduler.settle_quiescent_ordered_with_external(&["downstream"], &product, &TestOrder);
    assert!(
        !scheduler.facts().is_settled(&"downstream") && step.wakes.is_empty(),
        "an empty job queue cannot certify the unsettled product's transitive consumers"
    );
    assert_eq!(popped_job(&mut scheduler), None);
}

/// Two clean publishers reading each other: unfinal by counting, dirty
/// nowhere, so only the drain can make them final.
fn clean_cycle() -> TestScheduler {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("cum_b")]),
        HashSet::default(),
        vec!["cum_a"],
        vec!["cum_a"],
    );
    complete(
        &mut scheduler,
        JOB_B,
        HashSet::from_iter([current("cum_a")]),
        HashSet::default(),
        vec!["cum_b"],
        vec!["cum_b"],
    );
    let _ = popped_job(&mut scheduler);
    complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("cum_b")]),
        HashSet::default(),
        vec!["cum_a"],
        Vec::new(),
    );
    while popped_job(&mut scheduler).is_some() {}
    scheduler
}

#[test]
fn an_unrelated_dirty_product_does_not_block_fact_quiescence() {
    let mut scheduler = clean_cycle();
    let product = ExternalProduct(crate::facts::FactState {
        revision: Some(1),
        settled: false,
    });
    assert!(!scheduler.facts().is_settled(&"cum_a"));
    scheduler.settle_quiescent_ordered_with_external(&["cum_a"], &product, &TestOrder);
    assert!(
        scheduler.facts().is_settled(&"cum_a"),
        "only a product the cone actually reads can prevent fact quiescence"
    );
}

#[test]
fn external_product_equal_validation_restores_finality_without_running_its_reader() {
    use crate::facts::{FactChange, FactState};
    let mut scheduler = TestScheduler::new();
    let mut product = ExternalProduct(FactState {
        revision: Some(1),
        settled: true,
    });
    scheduler.complete_ordered_with_external(
        &1,
        CompletionEffects::single(
            1,
            HashSet::from_iter([FactUse::current("product")]),
            StandingWaits::default(),
            vec!["answer"],
            vec!["answer"],
        ),
        &product,
        &TestOrder,
    );
    assert!(scheduler.facts().is_settled(&"answer"));
    assert_eq!(
        scheduler.facts().revision(&"product"),
        None,
        "the product has no scheduler-owned slot"
    );
    for (before, after) in [(true, false), (false, true)] {
        product.0.settled = after;
        let step = scheduler.apply_external_changes_ordered(
            vec![FactChange::replacing("product", Some(1), Some(1), before, after)],
            &product,
            &TestOrder,
        );
        assert!(
            step.wakes.is_empty(),
            "readiness alone must not evaluate a content reader"
        );
        assert_eq!(scheduler.facts().is_settled(&"answer"), after);
        assert_eq!(popped_job(&mut scheduler), None);
    }
    product.0.revision = Some(2);
    let step = scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(2), true, true)],
        &product,
        &TestOrder,
    );
    assert_eq!(started_jobs(&step), vec![1]);
    assert!(
        scheduler.rebased(&1),
        "changed replacing content rebases its exact reader"
    );
    assert!(!scheduler.facts().is_settled(&"answer"));
    assert_eq!(scheduler.facts().revision(&"product"), None);
}

/// The jobs `step` newly started (`Admission::Started`), in wake
/// order, standing in for the retired `AppliedStep::enqueued` field: same
/// intent (a job's own new work start), read off `wakes` instead.
fn started_jobs(step: &TestStep) -> Vec<u32> {
    wakes_with(step, Admission::Started)
}

/// The jobs `step` found already pending (`Admission::AlreadyPending`), in
/// wake order — standing in for the retired `AppliedStep::coalesced` field.
/// Unlike the retired field, this is not deduped: a job coalesced by two
/// distinct causes in the same `complete` call appears twice, once per
/// cause, which is the whole point of carrying causes at all.
fn already_pending_jobs(step: &TestStep) -> Vec<u32> {
    wakes_with(step, Admission::AlreadyPending)
}

fn wakes_with(step: &TestStep, admission: Admission) -> Vec<u32> {
    step.wakes
        .iter()
        .filter(|wake| wake.admission == admission)
        .map(|wake| wake.job)
        .collect()
}

/// The `Wake` records in `step` attributing `job`, whatever the
/// admission — for tests that need to inspect cause attribution directly
/// rather than just the woken-job list.
fn wakes_for(step: &TestStep, job: u32) -> Vec<&Wake<u32, &'static str>> {
    step.wakes.iter().filter(|wake| wake.job == job).collect()
}

// Test claim-shape convention: keys starting with "cum" are cumulative.
impl ClaimShape for &'static str {
    fn is_cumulative(&self) -> bool {
        self.starts_with("cum")
    }
}

#[test]
fn compiler2_scheduler_fact_frontier_preserves_newest_first_equal_key_chronology() {
    let change = |key: &'static str, revision: u64| {
        crate::FactChange::replacing(key, revision.checked_sub(1), Some(revision), false, false)
    };
    let mut pending = FactChangeQueue::new(&TestOrder);
    pending.extend([change("a", 1), change("c", 2), change("b", 3), change("c", 4)]);
    let mut revisions = Vec::new();
    while let Some(change) = pending.pop() {
        revisions.push(change.new_revision.expect("fixture movements have revisions"));
    }
    assert_eq!(
        revisions,
        vec![1, 3, 4, 2],
        "typed minimum keys drain first, while interleaved equal keys retain newest-first chronology",
    );
}

/// Counts every key comparison the queue asks the calculator for.
struct CountingOrder(std::cell::Cell<u64>);

impl SemanticOrd<CountingOrder> for u32 {
    fn semantic_cmp(&self, other: &Self, ctx: &CountingOrder) -> std::cmp::Ordering {
        ctx.0.set(ctx.0.get() + 1);
        self.cmp(other)
    }
}

#[test]
fn compiler2_scheduler_fact_frontier_comparisons_per_pop_grow_with_the_log_of_the_queue() {
    for size in [256u32, 1024, 4096] {
        let order = CountingOrder(std::cell::Cell::new(0));
        let mut pending = FactChangeQueue::new(&order);
        // 7919 is prime, so the keys arrive scrambled and each key is distinct.
        pending.extend((0..size).map(|i| crate::FactChange::replacing((i * 7919) % size, None, Some(1), false, false)));
        let mut popped = Vec::new();
        while let Some(change) = pending.pop() {
            popped.push(change.key);
        }
        assert_eq!(
            popped,
            (0..size).collect::<Vec<_>>(),
            "every key drains in ascending order"
        );
        let per_pop = order.0.get() / u64::from(size);
        let log_size = u64::from(size.ilog2());
        assert!(
            per_pop <= 3 * log_size,
            "{size} queued keys took {per_pop} comparisons per pop, more than 3 * log2({size}) = {}",
            3 * log_size,
        );
    }
}

#[test]
fn compiler2_scheduler_keeps_claims_in_the_ledger_not_the_completion_report() {
    let mut scheduler = TestScheduler::new();
    let step = complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["answer"],
        vec!["answer"],
    );

    let AppliedStep {
        changed,
        movements,
        wakes,
        blocked,
        publishers_checked,
    } = step;
    assert_eq!(publishers_checked, 0, "a completion arbitrates nothing");
    assert_eq!(changed.len(), 1);
    assert_eq!(movements.len(), 1);
    assert!(wakes.is_empty());
    assert!(blocked.is_empty());
    assert_eq!(scheduler.output_keys(&1).copied().collect::<Vec<_>>(), vec!["answer"]);
}

/// Waits on facts an owner outside the jobs answers: they block and carry no
/// edge, and the owner may still answer them.
fn external_waits(uses: impl IntoIterator<Item = FactUse<&'static str>>) -> StandingWaits<&'static str, u32> {
    uses.into_iter().map(|usage| (usage, Answerer::External)).collect()
}

/// Waits on facts nothing will ever publish: no job and no owner answers them.
fn dead_waits(uses: impl IntoIterator<Item = FactUse<&'static str>>) -> StandingWaits<&'static str, u32> {
    uses.into_iter().map(|usage| (usage, Answerer::Nobody)).collect()
}

fn current(fact: &'static str) -> FactUse<&'static str> {
    FactUse::current(fact)
}

fn settled(fact: &'static str) -> FactUse<&'static str> {
    FactUse::settled(fact)
}

fn complete(
    scheduler: &mut TestScheduler,
    job: u32,
    reads: HashSet<FactUse<&'static str>>,
    waits: HashSet<FactUse<&'static str>>,
    outputs: Vec<&'static str>,
    changed: Vec<&'static str>,
) -> AppliedStep<u32, &'static str> {
    scheduler.complete_ordered(
        &job,
        CompletionEffects::single(job, reads, external_waits(waits), outputs, changed),
        &TestOrder,
    )
}

#[test]
fn retiring_producers_releases_their_claims_and_first_run_waits() {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        1,
        HashSet::from_iter([current("source")]),
        HashSet::default(),
        vec!["body"],
        vec!["body"],
    );
    scheduler.wait_without_running(2, dead_waits([settled("missing")]));
    scheduler.enqueue(3, TestReason::Seeded);
    scheduler.enqueue(4, TestReason::Seeded);
    let movements = scheduler.retire_jobs(
        |job| *job < 4,
        &crate::scheduler::NoExternalDependencyStates,
        &TestOrder,
    );
    assert!(movements.iter().any(|m| m.key == "body" && m.state.revision.is_none()));
    for job in [1, 2, 3] {
        assert!(!scheduler.has_run(&job));
        assert!(!scheduler.is_queued(&job));
    }
    assert!(!scheduler.has_dependency_consumers(&"source"));
    assert!(!scheduler.has_dependency_consumers(&"missing"));
    assert_eq!(popped_job(&mut scheduler), Some(4));
}

#[test]
fn compiler2_agenda_coalesces_and_requeues_after_pop() {
    let mut agenda = Agenda::new();

    assert!(agenda.enqueue(7, || ()));
    assert!(!agenda.enqueue(7, || ()), "duplicate pending work should coalesce");
    assert_eq!(agenda.len(), 1);
    assert_eq!(agenda.pop(), Some((7, ())));
    assert!(agenda.is_empty());

    assert!(
        agenda.enqueue(7, || ()),
        "once popped, the same job should be enqueueable again"
    );
    assert_eq!(agenda.pop(), Some((7, ())));
}

#[test]
fn compiler2_dependency_index_wakes_exact_waiters() {
    let mut deps: DependencyIndex<u32, &'static str> = DependencyIndex::new();
    deps.replace_waits(3_u32, external_waits([current("foo")]));

    let waiters = deps.waiters(&current("foo"), &TestOrder);
    assert_eq!(waiters, vec![3], "exact fact waiters should wake on matching fact");
}

#[test]
fn compiler2_scheduler_wakes_on_content_change_suppresses_stable_republication() {
    let mut scheduler = TestScheduler::new();

    let subscriber = 2_u32;
    let writer = 1_u32;
    let fact = "foo";

    let subscribe = complete(
        &mut scheduler,
        subscriber,
        HashSet::from_iter([current(fact)]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    assert!(
        subscribe.changed.is_empty(),
        "reads-only registration should not change facts"
    );
    assert!(
        started_jobs(&subscribe).is_empty(),
        "reads-only registration should not enqueue work"
    );
    assert!(
        already_pending_jobs(&subscribe).is_empty(),
        "reads-only registration should not coalesce work"
    );

    let first = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec![fact],
        vec![fact],
    );
    assert_eq!(started_jobs(&first), vec![subscriber]);
    assert_eq!(
        scheduler.facts().revision(&fact),
        Some(1),
        "the table-owned counter starts at 1 on first publication"
    );
    assert_eq!(popped_job(&mut scheduler), Some(subscriber));

    let second = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec![fact],
        Vec::new(),
    );
    assert!(
        started_jobs(&second).is_empty(),
        "republishing with changed=false should not wake subscribers"
    );
    assert!(
        second.changed.is_empty(),
        "stable republication should suppress changes"
    );

    let third = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec![fact],
        vec![fact],
    );
    assert_eq!(started_jobs(&third), vec![subscriber]);
    assert_eq!(
        scheduler.facts().revision(&fact),
        Some(2),
        "republishing with changed=true increments the table counter"
    );
}

#[test]
fn compiler2_scheduler_reports_the_full_fact_movement_wave() {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["source"],
        vec!["source"],
    );
    complete(
        &mut scheduler,
        2,
        HashSet::from_iter([settled("source")]),
        HashSet::default(),
        vec!["derived"],
        vec!["derived"],
    );
    complete(
        &mut scheduler,
        3,
        HashSet::from_iter([settled("derived")]),
        HashSet::default(),
        vec!["leaf"],
        vec!["leaf"],
    );

    let movement = complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["source"],
        vec!["source"],
    );

    assert_eq!(movement.changed.len(), 1);
    assert!(movement.changed.iter().any(|change| change.key == "source"));
    assert!(
        movement
            .movements
            .iter()
            .any(|movement| movement.key == "derived" && !movement.state.settled)
    );
    assert!(
        movement
            .movements
            .iter()
            .any(|movement| movement.key == "leaf" && !movement.state.settled)
    );
}

#[test]
fn compiler2_scheduler_reports_final_state_after_same_key_publication_then_dirtying() {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["claim"],
        vec!["claim"],
    );

    let blocked = complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::from_iter([current("missing")]),
        vec!["claim"],
        vec!["claim"],
    );
    let reported = blocked
        .movements
        .iter()
        .find(|movement| movement.key == "claim")
        .expect("the moved claim should be reported");
    assert_eq!(
        blocked
            .movements
            .iter()
            .filter(|movement| movement.key == "claim")
            .count(),
        1
    );

    assert_eq!(reported.state, scheduler.facts().state(&"claim"));
    assert_eq!(reported.state.revision, Some(2));
    assert!(!reported.state.settled);
}

#[test]
fn compiler2_scheduler_retracts_outputs_a_job_stops_publishing() {
    let mut scheduler = TestScheduler::new();
    let fact = "foo";
    let subscriber = 9_u32;
    let writer = 1_u32;

    complete(
        &mut scheduler,
        subscriber,
        HashSet::from_iter([current(fact)]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec![fact],
        vec![fact],
    );
    assert_eq!(scheduler.facts().revision(&fact), Some(1));
    let _ = popped_job(&mut scheduler);

    let retracted = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(scheduler.facts().revision(&fact), None);
    assert_eq!(retracted.changed.len(), 1, "retraction should be a fact change");
    assert_eq!(
        retracted.changed[0].old_revision,
        Some(1),
        "old revision should reflect the table counter at retraction"
    );
    assert_eq!(
        retracted.changed[0].new_revision, None,
        "a retracted fact should read as absent"
    );
    assert_eq!(started_jobs(&retracted), vec![subscriber]);
}

#[test]
fn compiler2_scheduler_wakes_waiters_when_a_matching_fact_appears() {
    let mut scheduler = TestScheduler::new();
    let waiter = 4_u32;

    complete(
        &mut scheduler,
        waiter,
        HashSet::default(),
        HashSet::from_iter([current("foo")]),
        Vec::new(),
        Vec::new(),
    );
    let result = complete(
        &mut scheduler,
        1_u32,
        HashSet::default(),
        HashSet::default(),
        vec!["foo"],
        vec!["foo"],
    );
    assert_eq!(started_jobs(&result), vec![waiter]);
}

#[test]
fn compiler2_scheduler_parks_waiters_until_their_full_wait_set_is_satisfied() {
    let mut scheduler = TestScheduler::new();
    let waiter = 4_u32;

    complete(
        &mut scheduler,
        waiter,
        HashSet::default(),
        HashSet::from_iter([current("foo"), current("bar")]),
        Vec::new(),
        Vec::new(),
    );

    let foo = complete(
        &mut scheduler,
        1_u32,
        HashSet::default(),
        HashSet::default(),
        vec!["foo"],
        vec!["foo"],
    );
    assert!(
        started_jobs(&foo).is_empty(),
        "a waiter blocked on foo + bar should stay parked when only foo appears",
    );
    assert_eq!(
        popped_job(&mut scheduler),
        None,
        "the partially satisfied waiter should not hit the agenda",
    );

    let bar = complete(
        &mut scheduler,
        2_u32,
        HashSet::default(),
        HashSet::default(),
        vec!["bar"],
        vec!["bar"],
    );
    assert_eq!(
        started_jobs(&bar),
        vec![waiter],
        "the waiter should wake once every fact in its wait set is satisfied",
    );
    assert_eq!(popped_job(&mut scheduler), Some(waiter));
}

#[test]
fn compiler2_scheduler_has_unresolved_tracks_waiter_presence_without_materializing_frontier() {
    let mut scheduler = TestScheduler::new();
    assert!(
        !scheduler.has_unresolved(),
        "a fresh scheduler should not report unresolved waiters"
    );

    complete(
        &mut scheduler,
        4_u32,
        HashSet::default(),
        HashSet::from_iter([current("foo")]),
        Vec::new(),
        Vec::new(),
    );
    assert!(
        scheduler.has_unresolved(),
        "registering a waiter should make unresolved work observable"
    );

    complete(
        &mut scheduler,
        1_u32,
        HashSet::default(),
        HashSet::default(),
        vec!["foo"],
        vec!["foo"],
    );
    assert_eq!(
        popped_job(&mut scheduler),
        Some(4_u32),
        "publishing the waited-for fact should enqueue the blocked job to rerun"
    );
    complete(
        &mut scheduler,
        4_u32,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    assert!(
        !scheduler.has_unresolved(),
        "once the waited-for fact appears and the waiter reruns, unresolved should clear"
    );
}

#[test]
fn compiler2_scheduler_reports_blocked_exact_facts() {
    let mut scheduler = TestScheduler::new();

    let step = complete(
        &mut scheduler,
        1_u32,
        HashSet::default(),
        HashSet::from_iter([current("module_surface"), current("function_defined")]),
        Vec::new(),
        Vec::new(),
    );

    assert_eq!(
        step.blocked.into_iter().collect::<HashSet<_>>(),
        HashSet::from_iter([current("module_surface"), current("function_defined")]),
        "blocked facts should be the exact keys the completed job is waiting on"
    );
    let unresolved = scheduler.unresolved(&TestOrder);
    assert_eq!(
        unresolved.into_iter().map(|wait| wait.fact).collect::<HashSet<_>>(),
        HashSet::from_iter([current("module_surface"), current("function_defined")]),
        "unresolved waits should expose exact fact keys, not patterns"
    );
}

#[test]
fn compiler2_scheduler_stable_recompute_wakes_settled_waiters_without_revision_bump() {
    let mut scheduler = TestScheduler::new();
    let upstream = 1_u32;
    let producer = 2_u32;
    let current_reader = 3_u32;
    let settled_waiter = 4_u32;

    complete(
        &mut scheduler,
        current_reader,
        HashSet::from_iter([current("bar")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        producer,
        HashSet::from_iter([current("foo")]),
        HashSet::default(),
        vec!["bar"],
        vec!["bar"],
    );
    assert!(scheduler.facts().is_settled(&"bar"));
    let _ = popped_job(&mut scheduler);

    let upstream_change = complete(
        &mut scheduler,
        upstream,
        HashSet::default(),
        HashSet::default(),
        vec!["foo"],
        vec!["foo"],
    );
    assert_eq!(
        started_jobs(&upstream_change),
        vec![producer],
        "a current dependency change should dirty the producer but not wake current readers of its dirty outputs",
    );
    assert!(!scheduler.facts().is_settled(&"bar"));
    assert_eq!(
        scheduler.facts().revision(&"bar"),
        Some(1),
        "dirtying an output should not invent a new content revision",
    );

    complete(
        &mut scheduler,
        settled_waiter,
        HashSet::default(),
        HashSet::from_iter([settled("bar")]),
        Vec::new(),
        Vec::new(),
    );
    assert!(scheduler.has_unresolved(), "a dirty fact should block settled waiters");

    let settled = complete(
        &mut scheduler,
        producer,
        HashSet::from_iter([current("foo")]),
        HashSet::default(),
        vec!["bar"],
        Vec::new(),
    );
    assert_eq!(
        started_jobs(&settled),
        vec![settled_waiter],
        "a stable recompute should wake settled waiters when readiness flips dirty -> settled",
    );
    assert!(scheduler.facts().is_settled(&"bar"));
    assert_eq!(scheduler.facts().revision(&"bar"), Some(1));
}

#[test]
fn compiler2_scheduler_multi_publisher_fact_settles_only_when_every_publisher_is_clean() {
    let mut scheduler = TestScheduler::new();
    let upstream_a = 1_u32;
    let upstream_b = 2_u32;
    let producer_a = 10_u32;
    let producer_b = 11_u32;

    complete(
        &mut scheduler,
        producer_a,
        HashSet::from_iter([current("a")]),
        HashSet::default(),
        vec!["shared"],
        vec!["shared"],
    );
    complete(
        &mut scheduler,
        producer_b,
        HashSet::from_iter([current("b")]),
        HashSet::default(),
        vec!["shared"],
        Vec::new(),
    );
    assert!(scheduler.facts().is_settled(&"shared"));

    complete(
        &mut scheduler,
        upstream_a,
        HashSet::default(),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    assert!(
        !scheduler.facts().is_settled(&"shared"),
        "one dirty publisher should make a shared fact unsettled",
    );

    complete(
        &mut scheduler,
        upstream_b,
        HashSet::default(),
        HashSet::default(),
        vec!["b"],
        vec!["b"],
    );
    assert!(!scheduler.facts().is_settled(&"shared"));

    complete(
        &mut scheduler,
        producer_a,
        HashSet::from_iter([current("a")]),
        HashSet::default(),
        vec!["shared"],
        Vec::new(),
    );
    assert!(
        !scheduler.facts().is_settled(&"shared"),
        "the fact stays unsettled until every active publisher has rerun clean",
    );

    complete(
        &mut scheduler,
        producer_b,
        HashSet::from_iter([current("b")]),
        HashSet::default(),
        vec!["shared"],
        Vec::new(),
    );
    assert!(scheduler.facts().is_settled(&"shared"));
}

#[test]
fn compiler2_scheduler_waiting_completion_preserves_standing_claims() {
    let mut scheduler = TestScheduler::new();
    let job = 1_u32;

    complete(
        &mut scheduler,
        job,
        HashSet::default(),
        HashSet::default(),
        vec!["fact"],
        vec!["fact"],
    );
    assert_eq!(scheduler.facts().revision(&"fact"), Some(1));
    assert!(scheduler.facts().is_settled(&"fact"));

    // A blocked re-run lists no outputs. Pausing must not read as recanting:
    // the standing claim survives, but it must not read as settled while the
    // publisher is blocked.
    complete(
        &mut scheduler,
        job,
        HashSet::default(),
        HashSet::from_iter([current("gate")]),
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        scheduler.facts().revision(&"fact"),
        Some(1),
        "a waiting completion must not retract the publisher's standing claims",
    );
    assert!(
        !scheduler.facts().is_settled(&"fact"),
        "a blocked publisher's facts are never settled",
    );

    // A wait-free conclusion re-publishes and settles.
    complete(
        &mut scheduler,
        job,
        HashSet::default(),
        HashSet::default(),
        vec!["fact"],
        Vec::new(),
    );
    assert_eq!(scheduler.facts().revision(&"fact"), Some(1));
    assert!(scheduler.facts().is_settled(&"fact"));
}

#[test]
fn compiler2_scheduler_waiting_completion_keeps_subscriptions() {
    let mut scheduler = TestScheduler::new();
    let reader = 2_u32;
    let writer = 1_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("foo")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    // A partial run reads less than the conclusion did. Its standing claims
    // still depend on the earlier reads, so the subscription must survive.
    complete_with(&mut scheduler, reader, &[], dead_waits([current("gate")]), &[]);

    let step = publish_changed(&mut scheduler, writer, "foo");
    assert!(
        started_jobs(&step).is_empty(),
        "a wait nothing answers does not wake the job: the drain decides: {:?}",
        step.wakes
    );
    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(
        started_jobs(&drained),
        vec![reader],
        "a waiting completion must not unsubscribe the job from its prior reads",
    );
}

#[test]
fn compiler2_scheduler_waiting_completion_publishes_alongside_the_wait() {
    // The seed_root shape: a job publishes its root fact in the same
    // completion that waits on the entry function's definition.
    let mut scheduler = TestScheduler::new();
    let job = 3_u32;

    complete(
        &mut scheduler,
        job,
        HashSet::default(),
        HashSet::from_iter([current("gate")]),
        vec!["root"],
        Vec::new(),
    );
    assert_eq!(
        scheduler.facts().revision(&"root"),
        Some(1),
        "outputs published alongside a wait must land as claims",
    );
    assert!(
        !scheduler.facts().is_settled(&"root"),
        "claims published by a blocked job stay unsettled until it concludes",
    );
}

// Claim-shape conventions for these tests: keys starting with "cum" are
// cumulative (monotone join content), everything else is replacing.

#[test]
fn compiler2_scheduler_replacing_change_rebases_readers_without_retracting() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("def")]),
        HashSet::default(),
        vec!["claim"],
        vec!["claim"],
    );
    // First appearance is an ascent: news, not a shift.
    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    assert!(started_jobs(&step).contains(&reader));
    assert!(
        !scheduler.rebased(&reader),
        "first appearance of a fact wakes readers without rebasing them",
    );
    let _ = popped_job(&mut scheduler);

    // A content change to a replacing fact is a ground shift.
    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    assert!(started_jobs(&step).contains(&reader));
    assert!(
        scheduler.rebased(&reader),
        "a replacing fact's content change rebases its readers",
    );
    assert_eq!(
        scheduler.facts().revision(&"claim"),
        Some(1),
        "a ground shift leaves the reader's claims standing",
    );
    assert!(
        !scheduler.facts().is_settled(&"claim"),
        "a shifted reader's claims are unsettled until it re-concludes",
    );
}

#[test]
fn compiler2_scheduler_cumulative_ascent_wakes_without_rebasing() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("cum_ret")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        vec!["cum_ret"],
    );
    let _ = popped_job(&mut scheduler);
    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        vec!["cum_ret"],
    );
    assert!(started_jobs(&step).contains(&reader));
    assert!(
        !scheduler.rebased(&reader),
        "growth of a cumulative fact is an ascent: readers re-run and join, no rebase",
    );
}

#[test]
fn a_replacing_ground_shift_rebases_and_starts_the_other_publisher() {
    let mut scheduler = TestScheduler::new();
    publish_changed(&mut scheduler, 1, "shared");
    publish_changed(&mut scheduler, 2, "shared");

    let before = scheduler.facts().revision(&"shared").unwrap();
    let step = shift_shared(&mut scheduler);
    assert_eq!(scheduler.facts().revision(&"shared"), Some(before + 1));
    assert!(scheduler.rebased(&1), "the other publisher must derive its claim again");
    let wakes = wakes_for(&step, 1);
    assert_eq!(wakes.len(), 1);
    assert_eq!(wakes[0].cause, current("shared"));
    assert_eq!(wakes[0].admission, Admission::Started);
    assert!(wakes[0].shift);
    assert_eq!(popped_job(&mut scheduler), Some(1));
    publish_changed(&mut scheduler, 1, "shared");
    assert_eq!(popped_job(&mut scheduler), None);
    assert!(scheduler.facts().is_settled(&"shared"));
}

#[test]
fn a_replacing_ground_shift_reaches_concluded_and_settled_readers_after_other_publishers_run() {
    for completing_publisher_starts_dirty in [false, true] {
        let mut scheduler = TestScheduler::new();
        publish_changed(&mut scheduler, 1, "shared");
        complete(
            &mut scheduler,
            2,
            HashSet::from_iter([current("ground")]),
            HashSet::default(),
            vec!["shared"],
            vec!["shared"],
        );
        complete(
            &mut scheduler,
            3,
            HashSet::from_iter([FactUse::concluded("shared")]),
            HashSet::default(),
            Vec::new(),
            Vec::new(),
        );

        if completing_publisher_starts_dirty {
            publish_changed(&mut scheduler, 4, "ground");
            assert_eq!(popped_job(&mut scheduler), Some(2));
            complete_waiting(&mut scheduler, 5, "old ground", external_waits([settled("shared")]));
        }

        let step = shift_shared(&mut scheduler);
        assert!(
            wakes_for(&step, 3).is_empty(),
            "another publisher is still deriving the shared answer"
        );
        assert!(wakes_for(&step, 5).is_empty(), "there is no transient settled answer");
        assert_eq!(popped_job(&mut scheduler), Some(1));

        let step = complete(
            &mut scheduler,
            1,
            HashSet::default(),
            HashSet::default(),
            vec!["shared"],
            Vec::new(),
        );
        let wakes = wakes_for(&step, 3);
        assert_eq!(wakes.len(), 1);
        assert_eq!(wakes[0].cause, FactUse::concluded("shared"));
        assert!(wakes[0].shift);
        assert_eq!(popped_job(&mut scheduler), Some(3));
        if completing_publisher_starts_dirty {
            assert_eq!(wakes_for(&step, 5)[0].cause, settled("shared"));
            assert_eq!(popped_job(&mut scheduler), Some(5));
        }
    }
}

#[test]
fn a_replacing_ground_shift_rebases_a_blocked_publisher_until_its_wait_is_met() {
    let mut scheduler = TestScheduler::new();
    publish_changed(&mut scheduler, 1, "shared");
    publish_changed(&mut scheduler, 2, "shared");
    complete_waiting(&mut scheduler, 1, "old ground", external_waits([current("ready")]));

    let step = shift_shared(&mut scheduler);
    assert!(scheduler.rebased(&1), "a blocked publisher still loses its ground");
    assert!(wakes_for(&step, 1).is_empty(), "the unrelated wait still holds");
    assert_eq!(popped_job(&mut scheduler), None);
    scheduler.assert_no_ready_job_is_asleep(&crate::scheduler::NoExternalDependencyStates);

    let step = publish_changed(&mut scheduler, 3, "ready");
    assert_eq!(wakes_for(&step, 1)[0].cause, current("ready"));
    assert_eq!(popped_job(&mut scheduler), Some(1));
    publish_changed(&mut scheduler, 1, "shared");
    assert!(scheduler.facts().is_settled(&"shared"));
}

fn shift_shared(scheduler: &mut TestScheduler) -> TestStep {
    scheduler.complete_with_ground_shifts(
        vec!["shared"],
        &2,
        CompletionEffects::single(
            2,
            HashSet::default(),
            StandingWaits::default(),
            vec!["shared"],
            vec!["shared"],
        ),
        &crate::scheduler::NoExternalDependencyStates,
        &TestOrder,
    )
}

fn scheduler_with_cumulative_reader_and_two_publishers(
    surviving_publication_changed: bool,
) -> (TestScheduler, u32, u32) {
    let mut scheduler = TestScheduler::new();
    let withdrawing_writer = 1_u32;
    let surviving_writer = 2_u32;
    let reader = 3_u32;
    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("cum_inputs")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        withdrawing_writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_inputs"],
        vec!["cum_inputs"],
    );
    complete(
        &mut scheduler,
        surviving_writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_inputs"],
        surviving_publication_changed
            .then_some("cum_inputs")
            .into_iter()
            .collect(),
    );
    while popped_job(&mut scheduler).is_some() {}
    (scheduler, withdrawing_writer, reader)
}

#[test]
fn resetting_shared_evidence_moves_it_once_and_rebases_its_reader() {
    let (mut scheduler, writer, reader) = scheduler_with_cumulative_reader_and_two_publishers(true);
    let before = scheduler.facts().revision(&"cum_inputs").unwrap();
    let step = scheduler.complete_with_ground_shifts(
        vec!["cum_inputs", "cum_inputs"],
        &writer,
        CompletionEffects::single(
            writer,
            HashSet::default(),
            StandingWaits::default(),
            vec!["cum_inputs"],
            vec!["cum_inputs"],
        ),
        &crate::scheduler::NoExternalDependencyStates,
        &TestOrder,
    );
    assert_eq!(scheduler.facts().revision(&"cum_inputs"), Some(before + 1));
    assert_eq!(wakes_for(&step, reader).len(), 1);
    assert!(scheduler.rebased(&reader));
    assert_eq!(scheduler.facts().publishers(&"cum_inputs").count(), 2);
}

#[test]
fn compiler2_scheduler_changed_cumulative_withdrawal_rebases_readers_while_the_fact_survives() {
    let (mut scheduler, withdrawing_writer, reader) = scheduler_with_cumulative_reader_and_two_publishers(true);

    let before = scheduler
        .facts()
        .revision(&"cum_inputs")
        .expect("the cumulative fact should be present before withdrawal");
    let step = complete(
        &mut scheduler,
        withdrawing_writer,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        vec!["cum_inputs"],
    );

    assert_eq!(
        scheduler.facts().revision(&"cum_inputs"),
        Some(before + 1),
        "the surviving publisher keeps the narrowed aggregate present at a new revision",
    );
    let wakes = wakes_for(&step, reader);
    assert_eq!(
        wakes.len(),
        1,
        "the changed withdrawal should wake its exact reader once"
    );
    assert!(
        wakes[0].shift,
        "removing content from a still-present cumulative aggregate is a ground shift",
    );
    assert!(
        scheduler.rebased(&reader),
        "the reader must replace evidence derived from the withdrawn contribution",
    );
}

#[test]
fn compiler2_scheduler_equal_cumulative_withdrawal_wakes_nobody() {
    let (mut scheduler, withdrawing_writer, reader) = scheduler_with_cumulative_reader_and_two_publishers(false);

    let before = scheduler.facts().revision(&"cum_inputs");
    let step = complete(
        &mut scheduler,
        withdrawing_writer,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );

    assert_eq!(
        scheduler.facts().revision(&"cum_inputs"),
        before,
        "removing an equal contribution preserves the aggregate revision",
    );
    assert!(
        wakes_for(&step, reader).is_empty(),
        "an equal withdrawal is no content movement",
    );
    assert!(!scheduler.rebased(&reader), "an equal withdrawal shifts no ground");
}

/// fz-kdt.84: a cumulative fact's first claim carrying NO content is presence,
/// not a movement.
///
/// A cumulative fact's store maintains a join, and a join has a bottom. A
/// `Current` reader of the empty join gets exactly what a reader of the absent
/// key gets, so nothing a reader could act on happened -- the claim announces
/// only that someone is now deriving the key. Waking every `Current` reader of
/// nothing is work with no evidence behind it.
///
/// The other question the slot answers still moves, and must: the fact is
/// SETTLED, so the settled waiter wakes on the readiness edge alone.
#[test]
fn compiler2_scheduler_cumulative_appearance_at_bottom_wakes_no_current_reader() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;
    let settled_waiter = 3_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("cum_ret")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        settled_waiter,
        HashSet::default(),
        HashSet::from_iter([settled("cum_ret")]),
        Vec::new(),
        Vec::new(),
    );
    // The claim lists the key as an output but marks nothing changed: the
    // publisher is deriving it and has reached bottom.
    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        Vec::new(),
    );

    assert!(
        wakes_for(&step, reader).is_empty(),
        "a Current reader of the empty join must not wake: it would re-derive from the same \
         nothing it already read. Wakes: {:?}",
        step.wakes.iter().map(|wake| wake.job).collect::<Vec<_>>(),
    );
    assert_eq!(
        scheduler.facts().revision(&"cum_ret"),
        Some(0),
        "a cumulative claim with no content is PRESENT at bottom -- revision 0, the reading a \
         Current reader cannot tell from absence",
    );
    assert!(
        scheduler.facts().is_settled(&"cum_ret"),
        "the claim is clean and its publisher read nothing, so the fact settles",
    );
    assert_eq!(
        started_jobs(&step),
        vec![settled_waiter],
        "settledness DID move, so the settled waiter wakes",
    );
}

/// fz-kdt.84's other half: suppressing the bottom appearance loses no
/// evidence. The first claim that actually carries content wakes the `Current`
/// reader, and wakes it exactly once -- the bottom claim before it contributed
/// no second wake.
#[test]
fn compiler2_scheduler_first_cumulative_content_after_bottom_wakes_the_reader_once() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("cum_ret")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    let at_bottom = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        Vec::new(),
    );
    let ascent = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        vec!["cum_ret"],
    );

    assert_eq!(
        at_bottom.wakes.len() + wakes_for(&ascent, reader).len(),
        1,
        "the reader must be woken once across the pair: never by the bottom claim, always by \
         the content. Bottom wakes: {:?}",
        at_bottom.wakes.iter().map(|wake| wake.job).collect::<Vec<_>>(),
    );
    assert_eq!(
        scheduler.facts().revision(&"cum_ret"),
        Some(1),
        "the first real evidence moves the fact off bottom",
    );
    assert!(
        !scheduler.rebased(&reader),
        "climbing off bottom is an ascent, not a ground shift",
    );
}

/// fz-kdt.84's sibling guard. The rule is about the fact's CONTENT ALGEBRA,
/// not about whether the publisher marked the key changed.
///
/// A replacing fact has no bottom to be at: whatever it says on arrival is
/// content a reader can see and act on -- `CallSiteSummary`'s `Unresolved`
/// is a reader-visible answer, not the absence of one. So its first
/// appearance stays a movement even when the publisher lists nothing changed,
/// and the demand facts (`Activation`, `Executable`) that gate readers on
/// presence keep waking those readers.
#[test]
fn compiler2_scheduler_replacing_appearance_wakes_current_readers_unmarked() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("def")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        Vec::new(),
    );

    assert_eq!(
        scheduler.facts().revision(&"def"),
        Some(1),
        "a replacing fact appears with content, so it appears at revision 1",
    );
    assert_eq!(
        started_jobs(&step),
        vec![reader],
        "a replacing fact's first appearance is news for its Current readers whether or not the \
         publisher marked it changed",
    );
}

#[test]
fn compiler2_scheduler_contentful_retraction_shifts() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("cum_ret")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        vec!["cum_ret"],
    );
    let _ = popped_job(&mut scheduler);
    // The writer concludes without the fact: retraction, even of a cumulative
    // claim, is never an ascent.
    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    assert!(started_jobs(&step).contains(&reader));
    assert!(scheduler.rebased(&reader), "retraction is a ground shift");
}

#[test]
fn compiler2_scheduler_rebased_conclusion_propagates_changes_as_shifts() {
    let mut scheduler = TestScheduler::new();
    let upstream = 1_u32;
    let middle = 2_u32;
    let downstream = 3_u32;

    // downstream reads middle's cumulative fact; middle reads upstream's def.
    complete(
        &mut scheduler,
        downstream,
        HashSet::from_iter([current("cum_mid")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        middle,
        HashSet::from_iter([current("def")]),
        HashSet::default(),
        vec!["cum_mid"],
        vec!["cum_mid"],
    );
    complete(
        &mut scheduler,
        upstream,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    while popped_job(&mut scheduler).is_some() {}
    // Shift middle via a def content change.
    complete(
        &mut scheduler,
        upstream,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    assert!(scheduler.rebased(&middle));

    // A rebased conclusion's changes propagate as shifts even on a
    // cumulative fact — this is the lazy transitivity of narrowing.
    let step = complete(
        &mut scheduler,
        middle,
        HashSet::from_iter([current("def")]),
        HashSet::default(),
        vec!["cum_mid"],
        vec!["cum_mid"],
    );
    assert!(started_jobs(&step).contains(&downstream));
    assert!(
        scheduler.rebased(&downstream),
        "a rebased publisher's content changes shift its readers in turn",
    );
    assert!(!scheduler.rebased(&middle), "concluding clears the publisher's rebase",);
}

#[test]
fn compiler2_scheduler_rebased_equal_conclusion_stops_the_cone() {
    let mut scheduler = TestScheduler::new();
    let upstream = 1_u32;
    let middle = 2_u32;
    let downstream = 3_u32;

    complete(
        &mut scheduler,
        downstream,
        HashSet::from_iter([current("cum_mid")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        middle,
        HashSet::from_iter([current("def")]),
        HashSet::default(),
        vec!["cum_mid"],
        vec!["cum_mid"],
    );
    complete(
        &mut scheduler,
        upstream,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    while popped_job(&mut scheduler).is_some() {}
    complete(
        &mut scheduler,
        upstream,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    assert!(scheduler.rebased(&middle));

    // The rebased job re-derives the same content (changed empty): the cone
    // stops here — downstream is woken by nothing and keeps its standing.
    let step = complete(
        &mut scheduler,
        middle,
        HashSet::from_iter([current("def")]),
        HashSet::default(),
        vec!["cum_mid"],
        Vec::new(),
    );
    assert!(
        !started_jobs(&step).contains(&downstream),
        "equal recomputation propagates nothing",
    );
    assert!(!scheduler.rebased(&downstream));
    assert!(!scheduler.rebased(&middle), "concluding clears rebase");
}

#[test]
fn compiler2_scheduler_waiting_keeps_rebase_pending() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("def")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    let _ = popped_job(&mut scheduler);
    complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["def"],
        vec!["def"],
    );
    assert!(scheduler.rebased(&reader));

    // A blocked re-run does not discharge the rebase: the job has not yet
    // re-derived its claims from the shifted ground.
    complete(
        &mut scheduler,
        reader,
        HashSet::default(),
        HashSet::from_iter([current("gate")]),
        Vec::new(),
        Vec::new(),
    );
    assert!(scheduler.rebased(&reader), "waiting keeps rebase pending");
}

#[test]
fn compiler2_scheduler_wake_attributes_each_already_pending_cause_to_a_single_evaluation() {
    // fz-kdt.34.3: two facts change in one `complete` call, both read by the
    // same subscriber. The subscriber must still land in the agenda exactly
    // once (coalescing is real), but each of the two causes that moved it
    // must be its own attributable `Wake` record — the whole point of
    // carrying causes is that coalescing a job's *evaluation* must not
    // coalesce away *why* it woke.
    let mut scheduler = TestScheduler::new();
    let subscriber = 5_u32;
    let producer = 1_u32;

    complete(
        &mut scheduler,
        subscriber,
        HashSet::from_iter([current("f1"), current("f2")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );

    let step = complete(
        &mut scheduler,
        producer,
        HashSet::default(),
        HashSet::default(),
        vec!["f1", "f2"],
        vec!["f1", "f2"],
    );

    // One evaluation: the subscriber is queued exactly once even though two
    // of its reads moved in the same completion.
    assert_eq!(
        scheduler.pending_jobs(),
        1,
        "coalescing must not double-queue the subscriber's evaluation"
    );
    assert_eq!(popped_job(&mut scheduler), Some(subscriber));
    assert_eq!(
        popped_job(&mut scheduler),
        None,
        "the subscriber should appear in the agenda only once"
    );

    // This is inexpressible pre-change: `AppliedStep` had no `wakes` field
    // and no per-cause attribution at all, only a deduped job list.
    let subscriber_wakes = wakes_for(&step, subscriber);
    assert_eq!(
        subscriber_wakes.len(),
        2,
        "one wake record per distinct cause, even though the job itself was \
         enqueued only once: {subscriber_wakes:?}"
    );

    let started_count = subscriber_wakes
        .iter()
        .filter(|wake| wake.admission == Admission::Started)
        .count();
    let already_pending_count = subscriber_wakes
        .iter()
        .filter(|wake| wake.admission == Admission::AlreadyPending)
        .count();
    assert_eq!(
        started_count, 1,
        "exactly one cause is the subscriber's real work start"
    );
    assert_eq!(
        already_pending_count, 1,
        "exactly one cause found the subscriber already pending"
    );

    assert!(
        subscriber_wakes.iter().any(|wake| wake.cause == current("f1")),
        "f1 should be attributed as a cause: {subscriber_wakes:?}"
    );
    assert!(
        subscriber_wakes.iter().any(|wake| wake.cause == current("f2")),
        "f2 should be attributed as a cause: {subscriber_wakes:?}"
    );
}

// ---------------------------------------------------------------------------
// fz-kdt.44: transitive finality.
//
// `Settled(F)` must mean F's whole upstream cone is quiescent, not merely that
// F's own publishers are clean. These tests are the spec's own TDD sequence.
// The chain built by `chain_a_b_c` is the shape every one of them starts from:
//
//     upstream --publishes--> "a" --read by--> job_b --publishes--> "b"
//                                   --read by--> job_c --publishes--> "c"
// ---------------------------------------------------------------------------

/// A job that answers more than one question per run: `(job, 0)` is its own
/// answer, the one its standing waits leave deriving, and `(job, n)` is the
/// nth question it reached along the way.
type TestDerivation = (u32, u32);

impl crate::facts::Publisher for TestDerivation {
    type Run = u32;
    type Reason = TestReason;

    fn run(&self) -> &u32 {
        &self.0
    }

    fn of_run(run: &u32) -> Self {
        (*run, 0)
    }
}

impl SemanticOrd<TestOrder> for TestDerivation {
    fn semantic_cmp(&self, other: &Self, _ctx: &TestOrder) -> std::cmp::Ordering {
        self.cmp(other)
    }
}

/// A job run may give one answer and still be deriving another. The answer it
/// reached stands on its own reads, so the drain certifies it while the job
/// waits: a standing wait belongs to the answer that is not finished, never to
/// one that is.
#[test]
fn compiler2_scheduler_a_concluded_derivation_is_final_while_its_job_waits() {
    let mut scheduler: Scheduler<TestDerivation, &'static str> = Scheduler::new();
    // JOB_A reaches one answer on the way through -- "early", over "b" -- and
    // then blocks: its own answer, "partial", still needs "late".
    let run_a = |scheduler: &mut Scheduler<TestDerivation, &'static str>, changed: Vec<&'static str>| {
        scheduler.complete_ordered(
            &JOB_A,
            CompletionEffects {
                derivations: vec![DerivationEffects {
                    publisher: (JOB_A, 1),
                    reads: HashSet::from_iter([current("b")]),
                    outputs: vec!["early"],
                    changed,
                }],
                waits: dead_waits([current("late")]),
                retired: false,
            },
            &TestOrder,
        );
    };
    run_a(&mut scheduler, vec!["early"]);
    // JOB_B answers "b" from "early": the two answers stand in a clean cycle,
    // unfinal by counting and dirty nowhere, so only a drain can finalize them.
    scheduler.complete_ordered(
        &JOB_B,
        CompletionEffects::single(
            (JOB_B, 0),
            HashSet::from_iter([current("early")]),
            StandingWaits::default(),
            vec!["b"],
            vec!["b"],
        ),
        &TestOrder,
    );
    // "b" moved JOB_A's read. JOB_A waits on a fact nothing answers, so the
    // drain starts it; it re-runs and concludes unchanged, so both publishers
    // are clean -- a re-run that redeclared "early" changed would dirty "b" in
    // turn and leave the cycle genuinely unfinished.
    assert_eq!(scheduler.pop(), None, "a wait nothing answers does not wake the job");
    scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(scheduler.pop().map(|(job, _)| job), Some(JOB_A));
    run_a(&mut scheduler, Vec::new());
    while scheduler.pop().is_some() {}

    assert!(
        !scheduler.facts().is_settled(&"early"),
        "counting cannot finalize the cycle on its own"
    );
    scheduler.settle_quiescent_ordered(&["early"], &TestOrder);
    assert!(
        scheduler.facts().is_settled(&"early"),
        "the answer JOB_A reached stands on its own reads, so JOB_A's standing wait cannot hold it dirty"
    );
}

#[test]
fn an_omitted_answer_loses_readiness_when_waiting_and_ownership_on_conclusion() {
    let mut scheduler: Scheduler<TestDerivation, &'static str> = Scheduler::new();
    let run = |scheduler: &mut Scheduler<TestDerivation, &'static str>, derivations, waits| {
        scheduler.complete_ordered(
            &1,
            CompletionEffects {
                derivations,
                waits,
                retired: false,
            },
            &TestOrder,
        )
    };
    let answer = |slot, key, reads| DerivationEffects {
        publisher: (1, slot),
        reads,
        outputs: vec![key],
        changed: vec![key],
    };
    run(
        &mut scheduler,
        vec![
            answer(1, "first", HashSet::default()),
            answer(2, "second", HashSet::from_iter([current("input")])),
        ],
        StandingWaits::default(),
    );
    let revision = scheduler.facts().revision(&"second").unwrap();
    assert!(scheduler.facts().is_settled(&"second"));
    run(
        &mut scheduler,
        vec![answer(1, "first", HashSet::default())],
        dead_waits([current("gate")]),
    );
    assert_eq!(scheduler.facts().revision(&"second"), Some(revision));
    assert!(
        !scheduler.facts().is_settled(&"second"),
        "unreached answer must lose readiness"
    );
    assert!(scheduler.facts().is_settled(&"first"));
    assert!(scheduler.has_dependency_consumers(&"input"));
    run(
        &mut scheduler,
        vec![answer(1, "first", HashSet::default())],
        StandingWaits::default(),
    );
    assert_eq!(scheduler.facts().revision(&"second"), None);
    assert!(
        !scheduler.has_dependency_consumers(&"input"),
        "withdrawal must unsubscribe the absent answer"
    );
    assert!(scheduler.facts().is_settled(&"first"));
}

const UPSTREAM: u32 = 1;
const JOB_A: u32 = 2;
const JOB_B: u32 = 3;
const JOB_C: u32 = 4;

/// Builds `u -> a -> b -> c`, every link a `Current` read, and leaves every
/// fact settled with an empty agenda.
fn chain_a_b_c() -> TestScheduler {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        UPSTREAM,
        HashSet::default(),
        HashSet::default(),
        vec!["u"],
        vec!["u"],
    );
    complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("u")]),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    complete(
        &mut scheduler,
        JOB_B,
        HashSet::from_iter([current("a")]),
        HashSet::default(),
        vec!["b"],
        vec!["b"],
    );
    complete(
        &mut scheduler,
        JOB_C,
        HashSet::from_iter([current("b")]),
        HashSet::default(),
        vec!["c"],
        vec!["c"],
    );
    while popped_job(&mut scheduler).is_some() {}
    scheduler
}

/// Spec test 1. Dirtying the head of a chain without moving any content must
/// make `Settled` unavailable all the way down — and must cost nothing: no
/// downstream formula re-evaluates, because no content moved.
#[test]
fn compiler2_scheduler_dirtying_a_chain_head_unsettles_the_whole_chain_without_evaluating_it() {
    let mut scheduler = chain_a_b_c();
    assert!(scheduler.facts().is_settled(&"c"));
    let c_revision = scheduler.facts().revision(&"c");

    let step = complete(
        &mut scheduler,
        UPSTREAM,
        HashSet::default(),
        HashSet::default(),
        vec!["u"],
        vec!["u"],
    );

    assert_eq!(
        started_jobs(&step),
        vec![JOB_A],
        "only the direct content reader may evaluate; readiness travels without re-running anyone",
    );
    assert!(!scheduler.facts().is_settled(&"a"), "a's publisher is dirty");
    assert!(
        !scheduler.facts().is_settled(&"b"),
        "b's publisher reads a fact that can still move, so b is not final",
    );
    assert!(
        !scheduler.facts().is_settled(&"c"),
        "finality is transitive: c is downstream of a dirty fact",
    );
    assert!(
        scheduler.facts().is_locally_settled(&"c"),
        "c's own publisher is clean — local cleanliness and finality are different questions",
    );
    assert_eq!(
        scheduler.facts().revision(&"c"),
        c_revision,
        "unfinality must not invent a content revision",
    );

    let _ = popped_job(&mut scheduler);
    let concluded = complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("u")]),
        HashSet::default(),
        vec!["a"],
        Vec::new(),
    );

    assert_eq!(
        started_jobs(&concluded),
        Vec::<u32>::new(),
        "an unchanged conclusion re-finalizes the chain without evaluating anyone",
    );
    assert!(scheduler.facts().is_settled(&"a"));
    assert!(scheduler.facts().is_settled(&"b"));
    assert!(
        scheduler.facts().is_settled(&"c"),
        "the chain becomes final again when its head concludes unchanged",
    );
}

/// The tempting one-liner, rejected. Sending readiness-only movement through
/// `enqueue_dependents(Current(..))` would also satisfy "Settled(C) becomes
/// unavailable" — by re-running B and C on input that did not move. The model
/// promises minimal work, so correctness alone is not enough: a readiness-only
/// movement must produce ZERO evaluations.
#[test]
fn compiler2_scheduler_readiness_only_movement_evaluates_nobody() {
    let mut scheduler = chain_a_b_c();

    let step = complete(
        &mut scheduler,
        UPSTREAM,
        HashSet::default(),
        HashSet::default(),
        vec!["u"],
        vec!["u"],
    );
    let _ = popped_job(&mut scheduler);
    let concluded = complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("u")]),
        HashSet::default(),
        vec!["a"],
        Vec::new(),
    );

    let readiness_only_wakes: Vec<u32> = step
        .wakes
        .iter()
        .chain(concluded.wakes.iter())
        .filter(|wake| matches!(wake.cause, FactUse::Current(fact) if fact == "a" || fact == "b"))
        .map(|wake| wake.job)
        .collect();
    assert_eq!(
        readiness_only_wakes,
        Vec::<u32>::new(),
        "a fact that lost or regained finality without moving its content must wake no Current reader",
    );
    assert_eq!(scheduler.pending_jobs(), 0, "nothing may be left to evaluate");
}

/// A readiness flip at an unchanged revision reaches the jobs parked on a
/// `Settled` wait and nobody else: the parked job is the only one that has not
/// yet seen the fact, while a completed `Settled` subscriber already holds the
/// same content. This covers first-run gating, including a fact that appears
/// for the first time.
#[test]
fn compiler2_scheduler_readiness_flip_wakes_parked_settled_waiters_and_no_completed_subscriber() {
    let mut scheduler = TestScheduler::new();
    let upstream = 1_u32;
    let producer = 2_u32;
    let subscriber = 3_u32;
    let parked = 4_u32;
    let first_parked = 5_u32;
    let first_producer = 6_u32;

    complete(
        &mut scheduler,
        subscriber,
        HashSet::from_iter([settled("bar")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        producer,
        HashSet::from_iter([current("foo")]),
        HashSet::default(),
        vec!["bar"],
        vec!["bar"],
    );
    let _ = popped_job(&mut scheduler);
    let _ = popped_job(&mut scheduler);
    let dirtied = complete(
        &mut scheduler,
        upstream,
        HashSet::default(),
        HashSet::default(),
        vec!["foo"],
        vec!["foo"],
    );
    assert_eq!(started_jobs(&dirtied), vec![producer]);
    assert!(!scheduler.facts().is_settled(&"bar"));
    assert!(
        wakes_for(&dirtied, subscriber).is_empty(),
        "dirtying a fact at an unchanged revision must not wake a completed Settled subscriber",
    );

    complete(
        &mut scheduler,
        parked,
        HashSet::default(),
        HashSet::from_iter([settled("bar")]),
        Vec::new(),
        Vec::new(),
    );
    let settled_again = complete(
        &mut scheduler,
        producer,
        HashSet::from_iter([current("foo")]),
        HashSet::default(),
        vec!["bar"],
        Vec::new(),
    );
    assert_eq!(
        started_jobs(&settled_again),
        vec![parked],
        "the readiness flip wakes the parked waiter and not the completed subscriber",
    );
    assert_eq!(scheduler.facts().revision(&"bar"), Some(1));

    complete(
        &mut scheduler,
        first_parked,
        HashSet::default(),
        HashSet::from_iter([settled("fresh")]),
        Vec::new(),
        Vec::new(),
    );
    let appeared = complete(
        &mut scheduler,
        first_producer,
        HashSet::default(),
        HashSet::default(),
        vec!["fresh"],
        vec!["fresh"],
    );
    assert_eq!(
        started_jobs(&appeared),
        vec![first_parked],
        "a fact's first appearance wakes the job parked on its settledness",
    );
}

/// Spec test 2. When the head's content really does move, only the transitive
/// CONTENT readers evaluate — one hop per completion, exactly as before this
/// ticket. Transitive finality adds no evaluations.
#[test]
fn compiler2_scheduler_content_movement_still_evaluates_only_content_readers() {
    let mut scheduler = chain_a_b_c();

    complete(
        &mut scheduler,
        UPSTREAM,
        HashSet::default(),
        HashSet::default(),
        vec!["u"],
        vec!["u"],
    );
    let _ = popped_job(&mut scheduler);
    let moved = complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("u")]),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    assert_eq!(
        started_jobs(&moved),
        vec![JOB_B],
        "a's content moved, so exactly its reader evaluates",
    );

    let _ = popped_job(&mut scheduler);
    let moved = complete(
        &mut scheduler,
        JOB_B,
        HashSet::from_iter([current("a")]),
        HashSet::default(),
        vec!["b"],
        vec!["b"],
    );
    assert_eq!(started_jobs(&moved), vec![JOB_C]);

    let _ = popped_job(&mut scheduler);
    complete(
        &mut scheduler,
        JOB_C,
        HashSet::from_iter([current("b")]),
        HashSet::default(),
        vec!["c"],
        vec!["c"],
    );
    assert!(scheduler.facts().is_settled(&"c"));
}

/// Spec test 3, and the proof that counting alone is insufficient.
///
/// `job_a` reads `cum_b` and publishes `cum_a`; `job_b` reads `cum_a` and
/// publishes `cum_b`. Once both have concluded, each fact's only publisher
/// reads the other fact, so each counts the other as unfinal — forever. No
/// local rule can break that: the counts are correct and the fixed point they
/// describe is "both unfinal", which is wrong the moment the agenda drains.
///
/// The drain arbiter is what decides it: with nothing left to run, a locally
/// clean cone containing no dirty fact cannot move, so it is final.
#[test]
fn compiler2_scheduler_a_quiesced_cycle_needs_the_drain_arbiter_to_become_final() {
    let mut scheduler = TestScheduler::new();
    let waiter = 9_u32;

    complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("cum_b")]),
        HashSet::default(),
        vec!["cum_a"],
        vec!["cum_a"],
    );
    complete(
        &mut scheduler,
        JOB_B,
        HashSet::from_iter([current("cum_a")]),
        HashSet::default(),
        vec!["cum_b"],
        vec!["cum_b"],
    );
    // The peers converge by re-reading each other's current content.
    let _ = popped_job(&mut scheduler);
    complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("cum_b")]),
        HashSet::default(),
        vec!["cum_a"],
        Vec::new(),
    );
    complete(
        &mut scheduler,
        waiter,
        HashSet::default(),
        HashSet::from_iter([settled("cum_a")]),
        Vec::new(),
        Vec::new(),
    );
    while popped_job(&mut scheduler).is_some() {}

    assert!(
        scheduler.facts().is_locally_settled(&"cum_a") && scheduler.facts().is_locally_settled(&"cum_b"),
        "the cycle has quiesced: every publisher is clean",
    );
    assert!(
        !scheduler.facts().is_settled(&"cum_a"),
        "counting alone can never finalize a cycle — each clean member counts the other as unfinal",
    );

    let drained = scheduler.settle_quiescent_ordered(&["cum_a"], &TestOrder);

    assert!(
        scheduler.facts().is_settled(&"cum_a") && scheduler.facts().is_settled(&"cum_b"),
        "at a drain a locally clean cone with no dirty member is quiescent, so it is final",
    );
    assert_eq!(
        started_jobs(&drained),
        vec![waiter],
        "the settled waiter wakes from the arbiter's readiness movement",
    );
    assert!(
        drained
            .movements
            .iter()
            .any(|movement| movement.key == "cum_a" && movement.state.settled),
        "the flip must appear as a real movement so the wake is attributable",
    );
    assert!(
        drained
            .changed
            .iter()
            .all(|change| !change.content_changed() && change.readiness_changed()),
        "the arbiter moves readiness only; no cell value changes",
    );
}

#[test]
fn a_publisher_of_many_cone_facts_is_checked_once_by_the_drain() {
    let facts = ["cone_a", "cone_b", "cone_c", "cone_d", "cone_e"];
    let mut scheduler = TestScheduler::new();
    for changed in [facts.to_vec(), Vec::new()] {
        complete(
            &mut scheduler,
            1,
            facts.iter().map(|fact| current(fact)).collect(),
            HashSet::default(),
            facts.to_vec(),
            changed,
        );
        while popped_job(&mut scheduler).is_some() {}
    }
    assert!(
        facts.iter().all(|fact| !scheduler.facts().is_settled(fact)),
        "the publisher reads its own outputs, so counting alone leaves every fact unfinal",
    );

    let step = scheduler.settle_quiescent_ordered(&["cone_a"], &TestOrder);

    assert!(
        facts.iter().all(|fact| scheduler.facts().is_settled(fact)),
        "the one clean publisher certifies the whole cone",
    );
    assert_eq!(
        step.publishers_checked, 1,
        "five cone facts share one publisher; the walk asks it once, not once per fact",
    );
}

#[test]
fn quiescing_one_answer_certifies_its_owning_jobs_cooutputs() {
    let mut scheduler = TestScheduler::new();
    for changed in [vec!["cum_cycle", "answer"], Vec::new()] {
        complete(
            &mut scheduler,
            1,
            HashSet::from_iter([current("cum_cycle")]),
            HashSet::default(),
            vec!["cum_cycle", "answer"],
            changed,
        );
        while popped_job(&mut scheduler).is_some() {}
    }
    assert!(!scheduler.facts().is_settled(&"cum_cycle"));
    assert!(!scheduler.facts().is_settled(&"answer"));
    let revisions = ["answer", "cum_cycle"].map(|key| scheduler.facts().revision(&key));

    let step = scheduler.settle_quiescent_ordered(&["answer"], &TestOrder);

    assert!(scheduler.facts().is_settled(&"answer"));
    assert!(
        scheduler.facts().is_settled(&"cum_cycle"),
        "one job's outputs share the finality of its exact reads"
    );
    assert_eq!(
        step.changed.iter().map(|change| change.key).collect::<HashSet<_>>(),
        HashSet::from_iter(["answer", "cum_cycle"])
    );
    assert!(
        step.changed
            .iter()
            .all(|change| change.readiness_changed() && !change.content_changed())
    );
    assert_eq!(
        ["answer", "cum_cycle"].map(|key| scheduler.facts().revision(&key)),
        revisions
    );
    assert!(
        scheduler
            .settle_quiescent_ordered(&["cum_cycle"], &TestOrder)
            .changed
            .is_empty()
    );
}

#[test]
fn cooutput_arbitration_preserves_other_publishers() {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        20,
        HashSet::default(),
        HashSet::from_iter([current("missing_ground")]),
        vec!["ground"],
        vec!["ground"],
    );
    complete(
        &mut scheduler,
        21,
        HashSet::from_iter([current("ground")]),
        HashSet::default(),
        vec!["shared"],
        vec!["shared"],
    );
    for changed in [true, false] {
        complete(
            &mut scheduler,
            22,
            HashSet::from_iter([current("cum_cycle")]),
            HashSet::default(),
            vec!["cum_cycle", "answer", "shared"],
            if changed {
                vec!["cum_cycle", "answer", "shared"]
            } else {
                vec![]
            },
        );
        complete(
            &mut scheduler,
            23,
            HashSet::from_iter([current("cum_other")]),
            HashSet::default(),
            vec!["cum_other", "other"],
            if changed { vec!["cum_other", "other"] } else { vec![] },
        );
        complete(
            &mut scheduler,
            24,
            HashSet::default(),
            HashSet::from_iter([current("missing")]),
            vec!["dirty"],
            if changed { vec!["dirty"] } else { vec![] },
        );
        while popped_job(&mut scheduler).is_some() {}
    }
    let step = scheduler.settle_quiescent_ordered(&["answer"], &TestOrder);
    assert!(scheduler.facts().is_settled(&"answer") && scheduler.facts().is_settled(&"cum_cycle"));
    for key in ["shared", "other", "cum_other", "dirty", "ground"] {
        assert!(
            !scheduler.facts().is_settled(&key),
            "unselected ownership of {key} must stand"
        );
    }
    assert_eq!(
        step.changed.iter().map(|change| change.key).collect::<HashSet<_>>(),
        HashSet::from_iter(["answer", "cum_cycle"])
    );
}

#[test]
fn cooutput_finality_obeys_external_ground_and_later_readiness_movements() {
    use crate::facts::{FactChange, FactState};
    let mut scheduler = TestScheduler::new();
    let mut product = ExternalProduct(FactState {
        revision: Some(1),
        settled: false,
    });
    for changed in [vec!["cum_cycle", "answer"], vec![]] {
        scheduler.complete_ordered_with_external(
            &1,
            CompletionEffects::single(
                1,
                HashSet::from_iter([current("cum_cycle"), current("product")]),
                StandingWaits::default(),
                vec!["cum_cycle", "answer"],
                changed,
            ),
            &product,
            &TestOrder,
        );
        while popped_job(&mut scheduler).is_some() {}
    }
    assert!(
        scheduler
            .settle_quiescent_ordered_with_external(&["answer"], &product, &TestOrder)
            .changed
            .is_empty()
    );
    assert!(!scheduler.facts().is_settled(&"answer") && !scheduler.facts().is_settled(&"cum_cycle"));
    product.0.settled = true;
    scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(1), false, true)],
        &product,
        &TestOrder,
    );
    scheduler.settle_quiescent_ordered_with_external(&["answer"], &product, &TestOrder);
    assert!(scheduler.facts().is_settled(&"answer") && scheduler.facts().is_settled(&"cum_cycle"));
    scheduler.complete_ordered_with_external(
        &2,
        CompletionEffects::single(
            2,
            HashSet::from_iter([current("answer")]),
            StandingWaits::default(),
            vec![],
            vec![],
        ),
        &product,
        &TestOrder,
    );
    let revisions = ["answer", "cum_cycle"].map(|key| scheduler.facts().revision(&key));

    product.0.settled = false;
    let dirty = scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(1), true, false)],
        &product,
        &TestOrder,
    );
    assert!(
        dirty.wakes.is_empty(),
        "Current readers do not run on readiness-only movement"
    );
    assert!(
        !scheduler.facts().is_settled(&"answer") && !scheduler.facts().is_settled(&"cum_cycle"),
        "the next dependency edge must unfinalize every certified claim"
    );
    assert_eq!(
        dirty
            .movements
            .iter()
            .filter(|movement| ["answer", "cum_cycle"].contains(&movement.key))
            .count(),
        2
    );
    product.0.settled = true;
    let restored = scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(1), false, true)],
        &product,
        &TestOrder,
    );
    assert!(restored.wakes.is_empty());
    assert_eq!(
        ["answer", "cum_cycle"].map(|key| scheduler.facts().revision(&key)),
        revisions
    );
    scheduler.settle_quiescent_ordered_with_external(&["answer"], &product, &TestOrder);
    assert!(scheduler.facts().is_settled(&"answer") && scheduler.facts().is_settled(&"cum_cycle"));
    product.0.revision = Some(2);
    let moved = scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(2), true, true)],
        &product,
        &TestOrder,
    );
    assert_eq!(started_jobs(&moved), vec![1]);
    assert_eq!(popped_job(&mut scheduler), Some(1));
    scheduler.complete_ordered_with_external(
        &1,
        CompletionEffects::single(
            1,
            HashSet::from_iter([current("cum_cycle"), current("product")]),
            StandingWaits::default(),
            vec!["cum_cycle", "answer"],
            vec![],
        ),
        &product,
        &TestOrder,
    );
    scheduler.settle_quiescent_ordered_with_external(&["answer"], &product, &TestOrder);
    assert_eq!(
        popped_job(&mut scheduler),
        None,
        "equal reproduction does not wake the Current answer reader"
    );
    assert_eq!(
        ["answer", "cum_cycle"].map(|key| scheduler.facts().revision(&key)),
        revisions
    );
}

#[test]
fn quiescent_read_accounting_distinguishes_old_ground_from_new_unquiet_edges() {
    use crate::facts::{FactChange, FactState};
    let mut scheduler = TestScheduler::new();
    let mut product = ExternalProduct(FactState {
        revision: Some(1),
        settled: true,
    });
    // `ground` stands in a clean cycle with `ground_peer`: unfinal by
    // counting, dirty nowhere, so the drain may arbitrate over it.
    for (job, input, output) in [(10, "ground_peer", "ground"), (11, "ground", "ground_peer")] {
        scheduler.complete_ordered_with_external(
            &job,
            CompletionEffects::single(
                job,
                HashSet::from_iter([current(input)]),
                StandingWaits::default(),
                vec![output],
                vec![output],
            ),
            &product,
            &TestOrder,
        );
    }
    // The peer's publication woke job 10; it re-reads and concludes unchanged,
    // so both publishers are clean.
    let _ = popped_job(&mut scheduler);
    scheduler.complete_ordered_with_external(
        &10,
        CompletionEffects::single(
            10,
            HashSet::from_iter([current("ground_peer")]),
            StandingWaits::default(),
            vec!["ground"],
            Vec::new(),
        ),
        &product,
        &TestOrder,
    );
    while popped_job(&mut scheduler).is_some() {}
    scheduler.complete_ordered_with_external(
        &1,
        CompletionEffects::single(
            1,
            HashSet::from_iter([current("ground"), current("product")]),
            StandingWaits::default(),
            vec!["answer", "coanswer"],
            vec!["answer", "coanswer"],
        ),
        &product,
        &TestOrder,
    );
    scheduler.settle_quiescent_ordered_with_external(&["answer"], &product, &TestOrder);
    assert!(scheduler.facts().is_settled(&"answer") && scheduler.facts().is_settled(&"coanswer"));
    product.0.settled = false;
    scheduler.apply_external_changes_ordered(
        vec![FactChange::replacing("product", Some(1), Some(1), true, false)],
        &product,
        &TestOrder,
    );
    assert!(!scheduler.facts().is_settled(&"answer"));

    scheduler.complete_ordered_with_external(
        &10,
        CompletionEffects::single(10, HashSet::default(), StandingWaits::default(), vec!["ground"], vec![]),
        &product,
        &TestOrder,
    );

    assert!(scheduler.facts().is_settled(&"ground"));
    assert!(
        !scheduler.facts().is_settled(&"answer") && !scheduler.facts().is_settled(&"coanswer"),
        "settling old arbitrated ground cannot erase the still-unquiet new product edge"
    );
    assert!(
        scheduler
            .settle_quiescent_ordered_with_external(&["answer"], &product, &TestOrder)
            .changed
            .is_empty()
    );
}

/// The arbiter is not a licence to call anything final. A fact whose own
/// publisher is dirty has not been re-derived from the ground it stands on,
/// and no amount of drain quiet changes that.
#[test]
fn compiler2_scheduler_the_drain_arbiter_refuses_a_fact_over_a_dirty_publisher() {
    let mut scheduler = chain_a_b_c();
    complete(
        &mut scheduler,
        UPSTREAM,
        HashSet::default(),
        HashSet::default(),
        vec!["u"],
        vec!["u"],
    );
    complete(
        &mut scheduler,
        9,
        HashSet::default(),
        HashSet::from_iter([settled("c")]),
        Vec::new(),
        Vec::new(),
    );
    // `job_a` is pending, so "a" is dirty. Drain the agenda WITHOUT running
    // it, which is the shape a blocked publisher leaves behind.
    while popped_job(&mut scheduler).is_some() {}

    let step = scheduler.settle_quiescent_ordered(&["a", "c"], &TestOrder);

    assert!(!scheduler.facts().is_settled(&"a"), "a's own publisher never re-ran");
    assert!(
        step.changed.iter().all(|change| change.key != "a"),
        "the arbiter may not vouch for a fact whose publisher is dirty",
    );
    assert!(
        !scheduler.facts().is_settled(&"c") && step.wakes.is_empty(),
        "c is clean only because a's publisher has not run: the cone can still move, so no settled waiter discharges",
    );
}

/// The arbiter is a DRAIN rule and nothing else. While work is queued, the
/// transitive answer stands: a fact whose cone is still moving is not final,
/// however loudly someone asks.
#[test]
fn compiler2_scheduler_the_drain_arbiter_does_nothing_while_work_is_queued() {
    let mut scheduler = chain_a_b_c();
    complete(
        &mut scheduler,
        UPSTREAM,
        HashSet::default(),
        HashSet::default(),
        vec!["u"],
        vec!["u"],
    );
    assert_eq!(scheduler.pending_jobs(), 1, "job_a is queued to re-run");

    let step = scheduler.settle_quiescent_ordered(&["c"], &TestOrder);

    assert!(
        step.changed.is_empty(),
        "the arbiter is inert while the agenda holds work"
    );
    assert!(!scheduler.facts().is_settled(&"c"));
}

/// Spec test 4. A read added mid-ascent joins the finality graph immediately:
/// the standing values stay, and the new reader's own claims stop being final
/// because of the fact it just started reading.
#[test]
fn compiler2_scheduler_adding_a_read_updates_finality_incrementally() {
    let mut scheduler = chain_a_b_c();
    let late = 7_u32;

    complete(
        &mut scheduler,
        late,
        HashSet::default(),
        HashSet::default(),
        vec!["late"],
        vec!["late"],
    );
    while popped_job(&mut scheduler).is_some() {}
    assert!(scheduler.facts().is_settled(&"late"));
    let late_revision = scheduler.facts().revision(&"late");

    // Dirty the chain head; "late" reads nothing, so it stays final.
    complete(
        &mut scheduler,
        UPSTREAM,
        HashSet::default(),
        HashSet::default(),
        vec!["u"],
        vec!["u"],
    );
    assert!(scheduler.facts().is_settled(&"late"));

    // Now `late` re-concludes having read "b" — an edge added while the chain
    // above it is still moving.
    let step = complete(
        &mut scheduler,
        late,
        HashSet::from_iter([current("b")]),
        HashSet::default(),
        vec!["late"],
        Vec::new(),
    );
    assert_eq!(
        scheduler.facts().revision(&"late"),
        late_revision,
        "adding a read must not disturb the standing value",
    );
    assert!(
        !scheduler.facts().is_settled(&"late"),
        "the new read reaches a fact that can still move, so the claim is no longer final",
    );
    assert_eq!(started_jobs(&step), Vec::<u32>::new(), "adding a read evaluates nobody",);

    // Replacing the read with one that reaches nothing unfinal restores it.
    let _ = popped_job(&mut scheduler);
    complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("u")]),
        HashSet::default(),
        vec!["a"],
        Vec::new(),
    );
    assert!(scheduler.facts().is_settled(&"late"));
}

/// Spec test 5. Retraction and rebase reach the fixed point without leaving a
/// stale settled read behind: a retracted fact is nobody's ground, so its
/// former readers stop counting it, while the reader that rebased on the
/// retraction is dirty until it re-concludes.
#[test]
fn compiler2_scheduler_retraction_reaches_the_fixed_point_without_stale_settled_reads() {
    let mut scheduler = chain_a_b_c();

    // `job_a` retracts "a" by omission.
    let retracted = complete(
        &mut scheduler,
        JOB_A,
        HashSet::from_iter([current("u")]),
        HashSet::default(),
        Vec::new(),
        vec!["a"],
    );
    assert_eq!(scheduler.facts().revision(&"a"), None);
    assert!(
        started_jobs(&retracted).contains(&JOB_B),
        "a retraction is a ground shift for its readers",
    );
    assert!(scheduler.rebased(&JOB_B), "the reader of a retracted fact rebases",);
    assert!(
        !scheduler.facts().is_settled(&"b") && !scheduler.facts().is_settled(&"c"),
        "b is dirty and c is downstream of it",
    );

    let _ = popped_job(&mut scheduler);
    complete(
        &mut scheduler,
        JOB_B,
        HashSet::from_iter([current("a")]),
        HashSet::default(),
        vec!["b"],
        Vec::new(),
    );
    while popped_job(&mut scheduler).is_some() {}

    assert!(
        scheduler.facts().is_settled(&"b"),
        "reading an absent fact is not reading an unfinal one — nobody is deriving it",
    );
    assert!(
        scheduler.facts().is_settled(&"c"),
        "the fixed point is reached with no publisher left dirty and no cone left moving",
    );
}

#[test]
fn compiler2_scheduler_changed_read_unsettles_every_cooutput() {
    let mut scheduler = TestScheduler::new();
    let publisher = 20;
    let ground_a = 21;
    let ground_b = 22;
    complete(
        &mut scheduler,
        ground_a,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_a"],
        vec!["cum_a"],
    );
    complete(
        &mut scheduler,
        ground_b,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_b"],
        vec!["cum_b"],
    );
    complete(
        &mut scheduler,
        publisher,
        HashSet::from_iter([current("cum_a"), current("cum_b")]),
        HashSet::default(),
        vec!["x", "y"],
        vec!["x", "y"],
    );
    while popped_job(&mut scheduler).is_some() {}
    assert!(scheduler.facts().is_settled(&"y"));

    complete(
        &mut scheduler,
        ground_a,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_a"],
        vec!["cum_a"],
    );

    assert!(
        !scheduler.facts().is_settled(&"y"),
        "one publisher for the whole body means one woken read unsettles every claim it holds",
    );
}

/// The waiter half of fz-kdt.84's law: `satisfies` and the wake path must
/// never disagree. A `Current` wait is satisfied by PRESENCE, so a cumulative
/// fact appearing at bottom -- no content movement -- must still wake a
/// waiter whose last unsatisfied wait it was, or that waiter is
/// satisfied-and-asleep forever.
#[test]
fn compiler2_scheduler_current_waiter_on_a_cumulative_bottom_claim_is_woken() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let waiter = 2_u32;

    complete(
        &mut scheduler,
        waiter,
        HashSet::default(),
        HashSet::from_iter([current("cum_ret")]),
        Vec::new(),
        Vec::new(),
    );

    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        Vec::new(),
    );

    assert!(
        scheduler.facts().satisfies(&current("cum_ret")),
        "a bottom claim is present, so the Current wait is satisfied",
    );
    assert_eq!(
        started_jobs(&step),
        vec![waiter],
        "the satisfied waiter must be woken -- satisfies and the wake path may never disagree",
    );
    assert!(
        step.wakes.iter().all(|wake| !wake.shift),
        "presence is not a ground shift: nothing the waiter could have read moved",
    );
}

/// The retraction half: taking away a BOTTOM claim removes nothing anyone
/// could have read, so it is not a ground shift and wakes no `Current`
/// reader; the readiness flip still reaches settled waiters. (The sibling
/// `contentful_retraction_shifts` pins the shift for claims that carried
/// content.)
#[test]
fn compiler2_scheduler_bottom_claim_retraction_is_not_a_shift() {
    let mut scheduler = TestScheduler::new();
    let writer = 1_u32;
    let reader = 2_u32;

    complete(
        &mut scheduler,
        reader,
        HashSet::from_iter([current("cum_ret")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec!["cum_ret"],
        Vec::new(),
    );

    // The writer concludes again WITHOUT the claim: a bottom claim retracts.
    let step = complete(
        &mut scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );

    assert!(
        wakes_for(&step, reader).is_empty(),
        "retracting a bottom claim takes away nothing the reader could have read; wakes: {:?}",
        step.wakes.iter().map(|wake| wake.job).collect::<Vec<_>>(),
    );
    assert!(
        !scheduler.rebased(&reader),
        "no ground shifted: the reader read nothing then, and reads nothing now",
    );
    assert_eq!(scheduler.facts().revision(&"cum_ret"), None, "the claim is gone",);
}

/// Two schedulers that arrive at the same set of standing waits by opposite
/// histories must describe that set identically (fz-kdt.109).
///
/// `unresolved()` is what a stalled compile's error message renders, so its
/// order is user-facing text. It used to be `HashMap` order, which is a
/// per-process `RandomState` artifact: one binary printed a different message
/// run to run for any program that could not settle. Two schedulers in one
/// process stand in for two runs — their waiter maps carry different seeds and
/// different insertion orders, and the wait SET they hold is the same, so any
/// difference in the rendering is order leaking out.
#[test]
fn compiler2_unresolved_renders_the_same_whatever_order_the_waits_arrived_in() {
    const FACTS: [&str; 12] = [
        "alpha", "bravo", "charlie", "delta", "echo", "foxtrot", "golf", "hotel", "india", "juliet", "kilo", "lima",
    ];

    let mut ascending = TestScheduler::new();
    for (job, fact) in FACTS.iter().enumerate() {
        complete(
            &mut ascending,
            job as u32,
            HashSet::default(),
            HashSet::from_iter([current(fact), settled(fact)]),
            Vec::new(),
            Vec::new(),
        );
    }

    let mut descending = TestScheduler::new();
    for (job, fact) in FACTS.iter().enumerate().rev() {
        complete(
            &mut descending,
            job as u32,
            HashSet::default(),
            HashSet::from_iter([current(fact), settled(fact)]),
            Vec::new(),
            Vec::new(),
        );
    }

    assert_eq!(
        format!("{:?}", ascending.unresolved(&TestOrder)),
        format!("{:?}", descending.unresolved(&TestOrder)),
        "the same standing waits should render the same however they were recorded"
    );
}

/// Completes `job` as blocked on each `(fact, producer)`: the standing waits
/// name the job that answers each fact.
fn block_on(scheduler: &mut TestScheduler, job: u32, waits: &[(&'static str, Option<u32>)]) {
    let waits = waits
        .iter()
        .map(|(fact, producer)| (current(fact), producer.map_or(Answerer::External, Answerer::Job)))
        .collect();
    scheduler.complete_ordered(
        &job,
        CompletionEffects::single(job, HashSet::default(), waits, Vec::new(), Vec::new()),
        &TestOrder,
    );
}

/// The jobs `job` waits on, in order.
fn producers_of(scheduler: &TestScheduler, job: u32) -> Vec<u32> {
    let mut producers = scheduler.waits_for(&job).producers().copied().collect::<Vec<_>>();
    producers.sort_unstable();
    producers
}

#[test]
fn compiler2_a_wait_with_no_producer_blocks_but_adds_no_edge() {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 1, &[("b", None), ("c", Some(3))]);

    assert!(scheduler.blocked(&1));
    assert_eq!(scheduler.waits_for(&1).uses().count(), 2, "both waits stand");
    assert_eq!(
        producers_of(&scheduler, 1),
        vec![3],
        "only the produced wait is an edge"
    );
}

#[test]
fn compiler2_a_new_completion_replaces_the_jobs_wait_edges() {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 1, &[("b", Some(2))]);
    assert_eq!(producers_of(&scheduler, 1), vec![2]);

    block_on(&mut scheduler, 1, &[("c", Some(3))]);
    assert_eq!(
        producers_of(&scheduler, 1),
        vec![3],
        "the earlier wait no longer stands"
    );

    complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    assert!(producers_of(&scheduler, 1).is_empty(), "a conclusion leaves no waits");
    assert!(!scheduler.blocked(&1));
}

#[test]
fn compiler2_waiting_without_running_records_the_same_edges() {
    let mut scheduler = TestScheduler::new();
    scheduler.wait_without_running(1, [(current("b"), Answerer::Job(2))].into_iter().collect());

    assert_eq!(producers_of(&scheduler, 1), vec![2]);
    assert!(scheduler.blocked(&1));
}

// Groups. Jobs 1..=4 stand for the jobs of one recursive climb and 9 for a
// reader outside it. A job `n` publishes the fact named after it.

/// Whether `left` and `right` are in one group.
fn grouped(scheduler: &TestScheduler, left: u32, right: u32) -> bool {
    let groups = scheduler.groups.borrow();
    groups.group_of(&left).is_some() && groups.group_of(&left) == groups.group_of(&right)
}

/// Jobs 1 and 2 wait on each other's answers: the first wait of a climb.
fn climbing_pair() -> TestScheduler {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 1, &[("b", Some(2))]);
    scheduler
}

#[test]
fn a_reader_the_producer_waits_on_is_its_partner_and_forms_a_group_with_the_wait_path() {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 1, &[("b", Some(2))]);
    block_on(&mut scheduler, 2, &[("c", Some(3))]);

    assert!(
        {
            let mut joins = PartnerJoins::default();
            let partner = scheduler.partnership(&1, &3, &mut joins);
            scheduler.join_partners(joins);
            partner
        },
        "1 waits, through 2, on the job that now reads its answer"
    );
    for job in [1, 2, 3] {
        assert!(grouped(&scheduler, 1, job), "job {job} is on the wait path");
    }
    assert!(
        !{
            let mut joins = PartnerJoins::default();
            let partner = scheduler.partnership(&3, &1, &mut joins);
            scheduler.join_partners(joins);
            partner
        },
        "a wait runs from waiter to producer, never back; no path means no partnership"
    );
    assert!(!grouped(&scheduler, 1, 4));
}

#[test]
fn a_job_is_its_own_partner_and_forms_no_group() {
    let scheduler = TestScheduler::new();
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&1, &1, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
    assert!(!grouped(&scheduler, 1, 1), "a lone job has no group to belong to");
}

#[test]
fn an_existing_group_is_one_node_anywhere_along_the_wait_path() {
    let mut scheduler = TestScheduler::new();
    // 2 and 3 are already a group; 1 waits on 2 and 3 waits on 4. Only the
    // group as a whole connects the two waits: from 2 the wait path continues
    // through the wait of 3.
    scheduler.groups.get_mut().join([2, 3]);
    block_on(&mut scheduler, 1, &[("b", Some(2))]);
    block_on(&mut scheduler, 3, &[("d", Some(4))]);

    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&1, &4, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
    for job in [1, 2, 3, 4] {
        assert!(grouped(&scheduler, 1, job), "job {job} joined the one group");
    }
}

#[test]
fn joining_merges_every_group_a_joiner_already_belongs_to() {
    let mut scheduler = TestScheduler::new();
    scheduler.groups.get_mut().join([1, 2]);
    scheduler.groups.get_mut().join([3, 4]);
    scheduler.groups.get_mut().join([2, 3, 5]);
    for job in [1, 2, 3, 4, 5] {
        assert!(grouped(&scheduler, 1, job));
    }
}

#[test]
fn between_two_members_of_a_group_partnership_is_still_the_wait_path() {
    let mut scheduler = climbing_pair();
    assert!(
        {
            let mut joins = PartnerJoins::default();
            let partner = scheduler.partnership(&1, &2, &mut joins);
            scheduler.join_partners(joins);
            partner
        },
        "2 reads the answer of 1, which waits on 2"
    );
    assert!(grouped(&scheduler, 1, 2));

    assert!(
        !{
            let mut joins = PartnerJoins::default();
            let partner = scheduler.partnership(&2, &1, &mut joins);
            scheduler.join_partners(joins);
            partner
        },
        "inside a group a read is a partner's only when the producer waits on the reader"
    );
    block_on(&mut scheduler, 2, &[("a", Some(1))]);
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&2, &1, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
}

/// Jobs 1 and 2 climb together and job 2 has published "x"; job 1 still
/// waits, so the group is open.
fn open_group_with_a_settled_fact() -> TestScheduler {
    let mut scheduler = climbing_pair();
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&1, &2, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
    complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["x"],
        vec!["x"],
    );
    scheduler
}

/// Job 9 parks on a `Concluded` wait for "x", a fact of the open group {1, 2},
/// and nothing has told it the group could close. Job 9 also stands on the wait
/// path from that group to job 7, so when 7 reads 9's answer `partners` joins 9
/// to the group: inside it, "x" is concluded for 9. No fact changed, so the
/// completion of 7 must be what wakes 9, or 9 holds the group open for good.
#[test]
fn a_read_that_joins_a_parked_job_to_the_group_of_its_concluded_wait_wakes_it() {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 1, &[("b", Some(2)), ("n", Some(7))]);
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&1, &2, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
    complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["x"],
        vec!["x"],
    );
    scheduler.complete_ordered(
        &9,
        CompletionEffects::single(
            9,
            HashSet::default(),
            [(FactUse::concluded("x"), Answerer::Job(2))].into_iter().collect(),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    assert!(
        !scheduler.is_concluded_for(&9, &"x"),
        "outside the open group, 9 must wait"
    );

    assert!(
        {
            let mut joins = PartnerJoins::default();
            let partner = scheduler.partnership(&9, &7, &mut joins);
            scheduler.join_partners(joins);
            partner
        },
        "7 reads 9's answer, and 9 waits on the group that waits on 7"
    );
    assert!(grouped(&scheduler, 1, 9));
    assert!(
        scheduler.is_concluded_for(&9, &"x"),
        "as a member, 9's wait is satisfied"
    );

    let step = complete(
        &mut scheduler,
        7,
        HashSet::default(),
        HashSet::default(),
        vec!["n"],
        vec!["n"],
    );

    assert_eq!(
        step.wakes
            .iter()
            .filter(|wake| wake.job == 9)
            .map(|wake| (wake.cause.clone(), wake.admission))
            .collect::<Vec<_>>(),
        vec![(FactUse::concluded("x"), Admission::Started)],
        "the join satisfied 9's wait on x, so the completion names that wait and starts 9"
    );
    assert_eq!(popped_job(&mut scheduler), Some(9));
}

/// The mirror of the test above: here the publisher moves, not the reader.
/// Job 9 is parked on a `Concluded` wait for "x", whose publisher 2 sits in
/// open group A, while 9 sits in group B. A merge of A into B moves 2 and
/// leaves 9 where it was, and "x" is concluded for 9 with no fact changed.
/// The merge is the only event that can say so, so it wakes 9, naming "x".
#[test]
fn a_merge_that_brings_the_publisher_into_a_parked_readers_group_wakes_the_reader() {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 1, &[("b", Some(2)), ("n", Some(7))]);
    scheduler.groups.get_mut().join([1, 2]);
    complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["x"],
        vec!["x"],
    );
    scheduler.complete_ordered(
        &9,
        CompletionEffects::single(
            9,
            HashSet::default(),
            [(FactUse::concluded("x"), Answerer::Job(2))].into_iter().collect(),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    scheduler.groups.get_mut().join([9, 10]);
    let parked = complete(
        &mut scheduler,
        20,
        HashSet::default(),
        HashSet::default(),
        vec!["z"],
        vec!["z"],
    );
    assert!(
        parked.wakes.iter().all(|wake| wake.job != 9),
        "9 joining its own group changes nothing for it"
    );
    assert!(
        !scheduler.is_concluded_for(&9, &"x"),
        "2's open group withholds x from 9"
    );

    scheduler.groups.get_mut().join([10, 2]);
    assert!(scheduler.is_concluded_for(&9, &"x"), "2 is now in 9's group");
    let merged = complete(
        &mut scheduler,
        21,
        HashSet::default(),
        HashSet::default(),
        vec!["w"],
        vec!["w"],
    );

    let woken = merged.wakes.iter().filter(|wake| wake.job == 9).collect::<Vec<_>>();
    assert_eq!(woken.len(), 1, "the merge met 9's wait on x, so it starts 9 once");
    assert_eq!(
        woken[0].cause,
        FactUse::concluded("x"),
        "the wake names the wait the merge met"
    );
}

#[test]
fn a_join_wakes_no_moved_job_whose_other_wait_is_still_unanswered() {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 1, &[("b", Some(2)), ("n", Some(7))]);
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&1, &2, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
    complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["x"],
        vec!["x"],
    );
    scheduler.complete_ordered(
        &9,
        CompletionEffects::single(
            9,
            HashSet::default(),
            [
                (FactUse::concluded("x"), Answerer::Job(2)),
                (current("never"), Answerer::External),
            ]
            .into_iter()
            .collect(),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&9, &7, &mut joins);
        scheduler.join_partners(joins);
        partner
    });

    let step = complete(
        &mut scheduler,
        7,
        HashSet::default(),
        HashSet::default(),
        vec!["n"],
        vec!["n"],
    );

    assert!(
        step.wakes.iter().all(|wake| wake.job != 9),
        "9 still lacks another answer, so it stays parked"
    );
}

#[test]
fn a_fact_of_an_open_group_is_concluded_for_its_members_and_not_for_a_reader_outside() {
    let scheduler = open_group_with_a_settled_fact();

    assert!(
        scheduler.facts().is_locally_settled(&"x"),
        "no publisher is queued to re-run it"
    );
    assert!(
        scheduler.is_concluded_for(&1, &"x"),
        "inside the group a read asks only that the fact be locally settled"
    );
    assert!(
        !scheduler.is_concluded_for(&9, &"x"),
        "an outside reader waits for the group to close"
    );
    assert!(!scheduler.is_concluded(&"x"));
}

/// A standing wait holds for its reader when the fact has concluded for that
/// reader, or when the reader and the answering job are partners: one
/// fixpoint, read however unfinished. A wait on an external owner is the
/// wake's question alone.
#[test]
fn a_standing_wait_holds_for_a_member_of_the_open_group_and_not_for_a_reader_outside() {
    let mut scheduler = open_group_with_a_settled_fact();
    let waits_on_x = |job: u32, answerer| {
        CompletionEffects::single(
            job,
            HashSet::default(),
            [(FactUse::concluded("x"), answerer)].into_iter().collect(),
            Vec::new(),
            Vec::new(),
        )
    };
    scheduler.complete_ordered(&9, waits_on_x(9, Answerer::Job(2)), &TestOrder);
    let mut joins = PartnerJoins::default();
    assert_eq!(
        scheduler.unheld_waits(&9, &mut joins),
        vec![&FactUse::concluded("x")],
        "outside the open group, 9 must wait for the group to close"
    );

    scheduler.complete_ordered(&1, waits_on_x(1, Answerer::Job(2)), &TestOrder);
    assert_eq!(
        scheduler.unheld_waits(&1, &mut PartnerJoins::default()).len(),
        0,
        "inside the group the wait asks only that the fact be locally settled"
    );

    scheduler.complete_ordered(&8, waits_on_x(8, Answerer::External), &TestOrder);
    assert_eq!(
        scheduler.unheld_waits(&8, &mut PartnerJoins::default()).len(),
        0,
        "an external owner answers by moving the fact; the wake asked already"
    );
}

/// What keeps a `Concluded` wait from holding is the answer `wait_holds_for`
/// refuses on: here no publisher is queued to re-run, so the only holder is the
/// publisher whose open group withholds "x" from the reader. For every reader,
/// the wait is held back exactly when it does not hold.
#[test]
fn a_concluded_wait_unmet_only_by_an_open_group_is_held_back_by_that_groups_publisher() {
    let mut scheduler = open_group_with_a_settled_fact();
    let waits_on_x = |job: u32, answerer| {
        CompletionEffects::single(
            job,
            HashSet::default(),
            [(FactUse::concluded("x"), answerer)].into_iter().collect(),
            Vec::new(),
            Vec::new(),
        )
    };
    scheduler.complete_ordered(&9, waits_on_x(9, Answerer::Job(2)), &TestOrder);
    scheduler.complete_ordered(&1, waits_on_x(1, Answerer::Job(2)), &TestOrder);
    scheduler.complete_ordered(&8, waits_on_x(8, Answerer::External), &TestOrder);
    assert!(
        scheduler.facts().is_locally_settled(&"x"),
        "no publisher of x is queued to re-run"
    );

    let wait = FactUse::concluded("x");
    assert_eq!(scheduler.holding_back(&9, &wait), vec![&2]);
    assert_eq!(
        scheduler.holding_back(&1, &wait),
        Vec::<&u32>::new(),
        "inside the group the wait asks only that x be locally settled"
    );
    assert_eq!(
        scheduler.holding_back(&8, &wait),
        Vec::<&u32>::new(),
        "an external owner answers by moving the fact"
    );
    for reader in [9, 1, 8] {
        let unheld = !scheduler.unheld_waits(&reader, &mut PartnerJoins::default()).is_empty();
        let held_back = !scheduler.holding_back(&reader, &wait).is_empty();
        assert_eq!(
            held_back, unheld,
            "reader {reader}: held back exactly when it does not hold"
        );
    }
}

#[test]
fn asking_what_holds_a_wait_back_leaves_the_open_group_and_the_standing_waits_as_they_were() {
    let mut scheduler = open_group_with_a_settled_fact();
    let wait = FactUse::concluded("x");
    scheduler.complete_ordered(
        &9,
        CompletionEffects::single(
            9,
            HashSet::default(),
            [(wait.clone(), Answerer::Job(2))].into_iter().collect(),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    let members = |scheduler: &TestScheduler, job| scheduler.open_group_members(&job).map(|members| members.to_vec());
    let before = [members(&scheduler, 1), members(&scheduler, 9)];

    for reader in [9, 1, 2] {
        scheduler.holding_back(&reader, &wait);
    }

    assert_eq!(
        [members(&scheduler, 1), members(&scheduler, 9)],
        before,
        "no job joined or left a group"
    );
    assert_eq!(
        scheduler.unheld_waits(&9, &mut PartnerJoins::default()),
        vec![&wait],
        "9 still stands on its wait"
    );
}

/// The work graph answers in storage order, which no caller may rely on: what
/// it promises is the set. Two publishers of one fact that both read a fact
/// that can still move are both held back, and the read that makes each
/// unfinal is named.
#[test]
fn every_publisher_reading_a_fact_that_can_still_move_is_held_back_and_names_that_read() {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        4,
        HashSet::default(),
        [current("gone")].into_iter().collect(),
        vec!["moving"],
        vec!["moving"],
    );
    for publisher in [1, 5] {
        complete(
            &mut scheduler,
            publisher,
            [current("moving")].into_iter().collect(),
            HashSet::default(),
            vec!["x"],
            vec!["x"],
        );
    }

    let holders: HashSet<&u32> = scheduler.holding_back(&3, &settled("x")).into_iter().collect();
    assert_eq!(holders, HashSet::from_iter([&1, &5]));
    for publisher in [1, 5] {
        let reads: Vec<&FactUse<&str>> = scheduler
            .unquiet_reads(&publisher, &crate::scheduler::NoExternalDependencyStates)
            .collect();
        assert_eq!(reads, vec![&current("moving")], "publisher {publisher}");
    }
    assert_eq!(
        scheduler
            .unquiet_reads(&4, &crate::scheduler::NoExternalDependencyStates)
            .count(),
        0,
        "4 read nothing that can move"
    );
}

#[test]
fn a_settled_wait_is_held_back_by_publishers_queued_or_reading_a_fact_that_can_still_move() {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        4,
        HashSet::default(),
        [current("gone")].into_iter().collect(),
        vec!["moving"],
        vec!["moving"],
    );
    complete(
        &mut scheduler,
        1,
        [current("moving")].into_iter().collect(),
        HashSet::default(),
        vec!["x"],
        vec!["x"],
    );
    assert!(
        !scheduler.facts().is_quiet(&"moving"),
        "4 still waits, so what it published can move"
    );
    complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["y"],
        vec!["y"],
    );

    assert_eq!(
        scheduler.holding_back(&3, &settled("x")),
        vec![&1],
        "1 published x on a read of a fact that can still move"
    );
    assert_eq!(scheduler.holding_back(&3, &settled("y")), Vec::<&u32>::new());
    assert_eq!(
        scheduler.holding_back(&3, &current("x")),
        Vec::<&u32>::new(),
        "a Current use is met by presence alone"
    );
}

#[test]
fn a_group_closes_when_a_completion_leaves_no_member_queued_or_waiting() {
    let mut scheduler = open_group_with_a_settled_fact();
    {
        let members = scheduler.open_group_members(&1).expect("the group is still open");
        assert_eq!(
            members.iter().copied().collect::<HashSet<_>>(),
            HashSet::from_iter([1, 2])
        );
        assert!(scheduler.open_group_members(&9).is_none());
    }

    // Job 1 is still waiting on "b": publishing something else does not close.
    assert!(!scheduler.is_concluded(&"x"));

    // 2 answers 1's wait: 1 is queued, the group stays open.
    let step = complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["b", "x"],
        vec!["b"],
    );
    assert_eq!(started_jobs(&step), vec![1]);
    assert!(!scheduler.is_concluded(&"x"), "a queued member keeps the group open");

    assert_eq!(popped_job(&mut scheduler), Some(1));
    complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    assert!(
        scheduler.is_concluded(&"x"),
        "the last member to conclude closes the group"
    );
    assert!(scheduler.is_concluded_for(&9, &"x"));
    assert!(scheduler.open_group_members(&1).is_none(), "the member's group closed");
    #[cfg(debug_assertions)]
    scheduler
        .assert_group_members(|members| members.iter().copied().collect::<HashSet<_>>() == HashSet::from_iter([1, 2]));
}

#[test]
fn closing_a_group_wakes_a_waiting_outside_reader_once_with_the_conclusion() {
    let mut scheduler = open_group_with_a_settled_fact();
    // The outside reader parks on "x" being concluded after "x" is already
    // locally settled, so the only thing that can wake it is the group's report.
    scheduler.complete_ordered(
        &9,
        CompletionEffects::single(
            9,
            HashSet::default(),
            [(FactUse::concluded("x"), Answerer::Job(2))].into_iter().collect(),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    let step = complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["b", "x"],
        vec!["b"],
    );
    assert!(
        !started_jobs(&step).contains(&9),
        "the group is open, so nothing has told the outside reader yet"
    );
    assert_eq!(popped_job(&mut scheduler), Some(1));

    let step = complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );

    assert_eq!(
        wakes_for(&step, 9).len(),
        1,
        "one report from the close, one wake of the reader"
    );
    assert_eq!(started_jobs(&step), vec![9]);
    assert_eq!(wakes_for(&step, 9)[0].cause, FactUse::concluded("x"));
}

#[test]
fn enqueuing_a_member_reopens_a_closed_group() {
    let mut scheduler = open_group_with_a_settled_fact();
    complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["b", "x"],
        vec!["b"],
    );
    assert_eq!(popped_job(&mut scheduler), Some(1));
    complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    assert!(scheduler.is_concluded(&"x"));

    assert!(scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded)));
    assert!(
        !scheduler.is_concluded(&"x"),
        "a queued member is a climb that has not finished"
    );

    assert_eq!(popped_job(&mut scheduler), Some(1));
    complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    assert!(scheduler.is_concluded(&"x"));
}

#[test]
fn a_wake_that_enqueues_a_member_reopens_its_group() {
    let mut scheduler = open_group_with_a_settled_fact();
    complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["b", "x"],
        vec!["b"],
    );
    assert_eq!(popped_job(&mut scheduler), Some(1));
    complete(
        &mut scheduler,
        1,
        HashSet::from_iter([current("x")]),
        HashSet::default(),
        vec!["a"],
        vec!["a"],
    );
    assert!(scheduler.is_concluded(&"x"));

    // Job 2 publishes "x" again, moving a fact member 1 read.
    let step = complete(
        &mut scheduler,
        2,
        HashSet::default(),
        HashSet::default(),
        vec!["b", "x"],
        vec!["x"],
    );
    assert_eq!(started_jobs(&step), vec![1]);
    assert!(
        scheduler.groups.borrow().is_in_open_group(&1),
        "the wake queued a member, inside the dispatch"
    );
}

#[test]
fn quiescence_does_not_certify_a_fact_whose_publisher_is_in_an_open_group() {
    let mut scheduler = clean_cycle();
    scheduler.groups.get_mut().join([JOB_A, JOB_B]);

    scheduler.settle_quiescent_ordered(&["cum_a"], &TestOrder);
    assert!(
        !scheduler.facts().is_settled(&"cum_a"),
        "an open group is still climbing: no drain can call its facts final"
    );

    scheduler.groups.get_mut().close_if_idle(&JOB_A, |_| false);
    scheduler.settle_quiescent_ordered(&["cum_a"], &TestOrder);
    assert!(
        scheduler.facts().is_settled(&"cum_a"),
        "once the group has closed the drain certifies it"
    );
}

/// A demand that finds its job already queued is counted as already pending
/// under the demand's own reason, so `requested = started + already_pending`
/// holds for demands as it does for wakes.
#[test]
fn a_demand_that_finds_its_job_queued_is_counted_already_pending() {
    let mut scheduler = TestScheduler::new();
    assert!(scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded)));
    assert!(!scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded)));
    assert!(!scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded)));

    let ledger = scheduler.work_ledger();
    assert_eq!(ledger.started[WorkStart::Client(TestReason::Seeded)], 1);
    assert_eq!(ledger.already_pending[WorkStart::Client(TestReason::Seeded)], 2);
    assert_eq!(ledger.requested(WorkStart::Client(TestReason::Seeded)), 3);
    assert_eq!(
        ledger.started[WorkStart::ChangedRevisionWake],
        0,
        "a demand charges its own reason, never the wake reason"
    );
}

/// A wake that lands on a pending job is counted already pending under
/// `ChangedRevisionWake`, in step with the `Wake` record it logs.
#[test]
fn a_wake_that_finds_its_job_queued_is_counted_already_pending() {
    let mut scheduler = TestScheduler::new();
    let subscriber = 5;
    complete(
        &mut scheduler,
        subscriber,
        HashSet::from_iter([current("f1"), current("f2")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    let step = complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["f1", "f2"],
        vec!["f1", "f2"],
    );

    let ledger = scheduler.work_ledger();
    assert_eq!(wakes_for(&step, subscriber).len(), 2);
    assert_eq!(ledger.started[WorkStart::ChangedRevisionWake], 1);
    assert_eq!(ledger.already_pending[WorkStart::ChangedRevisionWake], 1);
    assert_eq!(ledger.requested(WorkStart::ChangedRevisionWake), 2);
}

/// Every started job leaves the agenda exactly one of two ways: it runs
/// (`record_run_start`) or the pop gate parks it again (`record_reparked`);
/// each charges the reason of the entry that started it, and a park also
/// charges why the gate parked it.
#[test]
fn a_started_job_either_runs_or_is_reparked_under_its_starting_reason() {
    let mut scheduler = TestScheduler::new();
    assert!(scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded)));
    assert!(scheduler.enqueue(2, WorkStart::ChangedRevisionWake));
    assert!(scheduler.enqueue(3, WorkStart::ChangedRevisionWake));

    let (_, cause) = scheduler.pop().unwrap();
    scheduler.record_run_start(&cause);
    let (_, cause) = scheduler.pop().unwrap();
    scheduler.record_reparked(&cause, ParkCause::Gate);
    let (_, cause) = scheduler.pop().unwrap();
    scheduler.record_run_start(&cause);

    let ledger = scheduler.work_ledger();
    assert_eq!(ledger.ran[WorkStart::Client(TestReason::Seeded)], 1);
    assert_eq!(ledger.reparked[WorkStart::ChangedRevisionWake], 1);
    assert_eq!(ledger.ran[WorkStart::ChangedRevisionWake], 1);
    for reason in [WorkStart::Client(TestReason::Seeded), WorkStart::ChangedRevisionWake] {
        assert_eq!(
            ledger.started[reason],
            ledger.ran[reason] + ledger.reparked[reason],
            "started = ran + reparked once the agenda is drained: {reason:?}"
        );
    }
    assert_eq!(scheduler.work_start_tally(), ledger.ran);
}

/// A failed run changed nothing and says nothing: the job waits for a question
/// that stands on its answer, then runs again under the cause that queued it,
/// counted as started again so `started = ran` holds.
#[test]
fn a_failed_job_runs_again_only_for_a_question_that_stands_on_it() {
    let mut scheduler = TestScheduler::new();
    assert!(scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded)));
    let popped = scheduler.pop().unwrap();
    scheduler.record_run_start(&popped.1);
    scheduler.set_aside_failed(popped);
    complete_waiting(&mut scheduler, 2, "ground", waits_answered_by(1, [current("one")]));

    assert_eq!(scheduler.pending_jobs(), 0, "nothing asks for its answer yet");
    assert_eq!(scheduler.retry_failed_beneath([("other", Some(3))]), 0);
    assert_eq!(
        scheduler.retry_failed_beneath([("two", Some(2))]),
        1,
        "job 2 answers `two` and waits on job 1"
    );
    let (job, cause) = scheduler.pop().unwrap();
    assert_eq!((job, cause.reason()), (1, WorkStart::Client(TestReason::Seeded)));
    scheduler.record_run_start(&cause);

    let ledger = scheduler.work_ledger();
    let seeded = WorkStart::Client(TestReason::Seeded);
    assert_eq!((ledger.started[seeded], ledger.ran[seeded]), (2, 2));
}

/// What a failed job read has moved, so its next run may go another way: it is
/// queued by that movement, and no question has to ask for it.
#[test]
fn a_failed_job_runs_again_when_what_it_read_moves() {
    let mut scheduler = TestScheduler::new();
    complete(
        &mut scheduler,
        1,
        HashSet::from_iter([current("text")]),
        HashSet::default(),
        vec![],
        vec![],
    );
    scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded));
    let popped = scheduler.pop().unwrap();
    scheduler.record_run_start(&popped.1);
    scheduler.set_aside_failed(popped);

    publish_changed(&mut scheduler, 2, "text");

    assert!(!scheduler.has_failed(&1));
    assert_eq!(popped_job(&mut scheduler), Some(1));
}

/// A drive that asks nothing in particular runs every failed job again.
#[test]
fn a_drive_with_no_question_retries_every_failed_job() {
    let mut scheduler = TestScheduler::new();
    for job in [1, 2] {
        scheduler.enqueue(job, WorkStart::Client(TestReason::Seeded));
        let popped = scheduler.pop().unwrap();
        scheduler.record_run_start(&popped.1);
        scheduler.set_aside_failed(popped);
    }
    assert_eq!(scheduler.retry_every_failed(), 2);
    let mut retried = [popped_job(&mut scheduler), popped_job(&mut scheduler)];
    retried.sort();
    assert_eq!(retried, [Some(1), Some(2)]);
    assert_eq!(scheduler.retry_every_failed(), 0);
}

/// A park is tallied under why the pop gate parked the job, apart from the
/// reason that queued it, and the two tallies count the same parks.
#[test]
fn each_park_cause_is_tallied_apart_from_the_reason_that_queued_the_job() {
    let mut scheduler = TestScheduler::new();
    for (job, reason) in [
        (1, WorkStart::Client(TestReason::Seeded)),
        (2, WorkStart::ChangedRevisionWake),
        (3, WorkStart::ChangedRevisionWake),
        (4, WorkStart::ChangedRevisionWake),
    ] {
        assert!(scheduler.enqueue(job, reason));
    }
    for park in [
        ParkCause::Gate,
        ParkCause::Read,
        ParkCause::StandingWait,
        ParkCause::Gate,
    ] {
        let (_, cause) = scheduler.pop().unwrap();
        scheduler.record_reparked(&cause, park);
    }

    let ledger = scheduler.work_ledger();
    assert_eq!(ledger.parked[ParkCause::Gate], 2);
    assert_eq!(ledger.parked[ParkCause::Read], 1);
    assert_eq!(ledger.parked[ParkCause::StandingWait], 1);
    assert_eq!(ledger.reparked[WorkStart::Client(TestReason::Seeded)], 1);
    assert_eq!(ledger.reparked[WorkStart::ChangedRevisionWake], 3);
    assert_eq!(
        ledger.parked.total(),
        ledger.reparked.total(),
        "both tallies count the same parked entries"
    );
}

/// A job requested twice pops once, under the cause of the request that
/// placed its entry; the later request is only counted already pending.
#[test]
fn a_job_queued_twice_pops_with_the_cause_of_its_first_request() {
    let mut scheduler = TestScheduler::new();
    assert!(scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded)));
    assert!(!scheduler.enqueue(1, WorkStart::ChangedRevisionWake));

    assert_eq!(
        scheduler.pop(),
        Some((1, StartCause::Requested(WorkStart::Client(TestReason::Seeded))))
    );
    assert_eq!(scheduler.pop(), None);
    assert_eq!(
        scheduler.work_ledger().already_pending[WorkStart::ChangedRevisionWake],
        1
    );
}

/// A woken job pops with the fact use that woke it: the first, when several
/// uses woke it before it ran.
#[test]
fn a_woken_job_pops_with_the_first_fact_use_that_woke_it() {
    let mut scheduler = TestScheduler::new();
    let subscriber = 5;
    complete(
        &mut scheduler,
        subscriber,
        HashSet::from_iter([current("f1"), current("f2")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    let step = complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["f1", "f2"],
        vec!["f1", "f2"],
    );
    let wakes = wakes_for(&step, subscriber);
    assert_eq!(wakes.len(), 2, "two uses woke the one subscriber");

    let (job, cause) = scheduler.pop().unwrap();
    assert_eq!(job, subscriber);
    assert_eq!(cause, StartCause::Woken(wakes[0].cause.clone()));
    assert_eq!(cause.reason(), WorkStart::ChangedRevisionWake);
    assert_eq!(cause.woken_by(), Some(&wakes[0].cause));
}

/// A wake that finds its job already requested leaves the request's cause on
/// the entry; the wake is still logged with its own fact use.
#[test]
fn a_wake_on_a_requested_job_leaves_the_request_as_its_cause() {
    let mut scheduler = TestScheduler::new();
    let subscriber = 5;
    complete(
        &mut scheduler,
        subscriber,
        HashSet::from_iter([current("f1")]),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    assert!(scheduler.enqueue(subscriber, WorkStart::Client(TestReason::Seeded)));
    let step = complete(
        &mut scheduler,
        1,
        HashSet::default(),
        HashSet::default(),
        vec!["f1"],
        vec!["f1"],
    );
    assert_eq!(wakes_for(&step, subscriber)[0].admission, Admission::AlreadyPending);

    assert_eq!(
        scheduler.pop().map(|(_, cause)| cause),
        Some(StartCause::Requested(WorkStart::Client(TestReason::Seeded)))
    );
}

/// The ledger is cumulative and deltas subtract per ledger, so a session's
/// share of requests is the difference of two snapshots.
#[test]
fn a_ledger_delta_is_the_requests_made_between_two_snapshots() {
    let mut scheduler = TestScheduler::new();
    scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded));
    let before = scheduler.work_ledger();
    scheduler.enqueue(1, WorkStart::Client(TestReason::Seeded));
    scheduler.enqueue(2, WorkStart::Client(TestReason::Seeded));

    let delta = scheduler.work_ledger().delta_since(before);
    assert_eq!(delta.started[WorkStart::Client(TestReason::Seeded)], 1);
    assert_eq!(delta.already_pending[WorkStart::Client(TestReason::Seeded)], 1);

    let mut sum = before;
    sum.add(delta);
    assert_eq!(sum, scheduler.work_ledger());
}

/// Waits on `facts`, each answered by `producer`.
fn waits_answered_by(
    producer: u32,
    facts: impl IntoIterator<Item = FactUse<&'static str>>,
) -> StandingWaits<&'static str, u32> {
    facts
        .into_iter()
        .map(|usage| (usage, Answerer::Job(producer)))
        .collect()
}

/// Completes `job` as a run that read `read` and stopped on `waits`.
fn complete_waiting(
    scheduler: &mut TestScheduler,
    job: u32,
    read: &'static str,
    waits: StandingWaits<&'static str, u32>,
) {
    scheduler.complete_ordered(
        &job,
        CompletionEffects::single(job, HashSet::from_iter([current(read)]), waits, Vec::new(), Vec::new()),
        &TestOrder,
    );
}

/// `writer` publishes a changed `fact`; the step reports who woke.
fn publish_changed(scheduler: &mut TestScheduler, writer: u32, fact: &'static str) -> TestStep {
    complete(
        scheduler,
        writer,
        HashSet::default(),
        HashSet::default(),
        vec![fact],
        vec![fact],
    )
}

/// How many times `job` was started across `steps`.
fn starts_of(steps: &[&TestStep], job: u32) -> usize {
    steps
        .iter()
        .map(|step| {
            wakes_with(step, Admission::Started)
                .iter()
                .filter(|j| **j == job)
                .count()
        })
        .sum()
}

/// A job that reads a fact and waits on a producer that is queued: when the
/// fact moves, the job is not started; it starts once, after the producer
/// concludes.
#[test]
fn a_moved_read_defers_a_job_to_its_queued_producer() {
    let (job, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        job,
        "read",
        waits_answered_by(producer, [current("answer")]),
    );
    scheduler.enqueue(producer, crate::scheduler::WorkStart::ChangedRevisionWake);

    let moved = publish_changed(&mut scheduler, writer, "read");
    assert!(
        wakes_for(&moved, job).is_empty(),
        "the producer is queued, so the read wake leaves the job to the waiter path: {:?}",
        moved.wakes
    );

    assert_eq!(popped_job(&mut scheduler), Some(producer));
    let concluded = publish_changed(&mut scheduler, producer, "answer");
    assert_eq!(starts_of(&[&moved, &concluded], job), 1);
    assert_eq!(started_jobs(&concluded), vec![job]);
    assert_eq!(popped_job(&mut scheduler), Some(job));
    assert_eq!(popped_job(&mut scheduler), None);
}

/// The same job and producer with the producer queued only after the fact
/// moved: the order of the two does not change the job's single start.
#[test]
fn a_moved_read_before_the_producer_is_queued_still_starts_the_job_once_after_it() {
    let (job, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        job,
        "read",
        waits_answered_by(producer, [current("answer")]),
    );

    let moved = publish_changed(&mut scheduler, writer, "read");
    assert!(
        wakes_for(&moved, job).is_empty(),
        "a producer that has never run keeps its edge live: {:?}",
        moved.wakes
    );
    scheduler.enqueue(producer, crate::scheduler::WorkStart::ChangedRevisionWake);
    assert_eq!(popped_job(&mut scheduler), Some(producer));

    let concluded = publish_changed(&mut scheduler, producer, "answer");
    assert_eq!(starts_of(&[&moved, &concluded], job), 1);
    assert_eq!(popped_job(&mut scheduler), Some(job));
    assert_eq!(popped_job(&mut scheduler), None);
}

/// A job waiting on a fact nothing produces is stuck on a dead edge. Its
/// waits may be stale, so once the work is done the drain starts it, naming
/// the dead wait as the cause. The moved read itself starts nothing.
#[test]
fn a_moved_read_starts_a_job_whose_wait_has_no_producer() {
    let (job, writer) = (2_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, job, "read", dead_waits([current("orphan")]));

    let moved = publish_changed(&mut scheduler, writer, "read");
    assert!(
        started_jobs(&moved).is_empty(),
        "readiness is only met waits; deadness is the drain's: {:?}",
        moved.wakes
    );
    assert_eq!(popped_job(&mut scheduler), None);

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(started_jobs(&drained), vec![job]);
    assert_eq!(wakes_for(&drained, job)[0].cause, current("orphan"));
    assert_eq!(scheduler.pop(), Some((job, StartCause::DeadWait(current("orphan")))));
}

/// A job waiting on a producer that is itself blocked on a fact nothing
/// produces is stuck on a dead chain, so the drain starts it.
#[test]
fn a_moved_read_starts_a_job_whose_producer_is_blocked_on_a_dead_edge() {
    let (job, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, producer, "unrelated", dead_waits([current("orphan")]));
    complete_waiting(
        &mut scheduler,
        job,
        "read",
        waits_answered_by(producer, [current("answer")]),
    );

    let moved = publish_changed(&mut scheduler, writer, "read");
    assert!(started_jobs(&moved).is_empty(), "{:?}", moved.wakes);
    assert_eq!(popped_job(&mut scheduler), None);

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(started_jobs(&drained), vec![job]);
    assert_eq!(wakes_for(&drained, job)[0].cause, current("answer"));
    assert_eq!(popped_job(&mut scheduler), Some(job));
}

/// Jobs that wait on each other in a ring can never be answered, so the drain
/// starts the job rather than leaving it in the cycle.
#[test]
fn a_moved_read_starts_a_job_whose_producer_waits_in_a_cycle_back_to_it() {
    let (job, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        producer,
        "unrelated",
        waits_answered_by(job, [current("answer_of_job")]),
    );
    complete_waiting(
        &mut scheduler,
        job,
        "read",
        waits_answered_by(producer, [current("answer")]),
    );

    let moved = publish_changed(&mut scheduler, writer, "read");
    assert!(started_jobs(&moved).is_empty(), "{:?}", moved.wakes);

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(started_jobs(&drained), vec![job]);
}

/// A job whose ground has not moved since it last ran is not started: nothing
/// says its waits are stale.
#[test]
fn the_drain_leaves_a_dead_job_whose_ground_has_not_moved() {
    let (job, writer) = (2_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, job, "read", dead_waits([current("orphan")]));
    publish_changed(&mut scheduler, writer, "unrelated");

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert!(started_jobs(&drained).is_empty(), "{:?}", drained.wakes);
    assert_eq!(popped_job(&mut scheduler), None);
}

/// A wait that becomes met moves the job's ground as a read does: it asked
/// for that fact, and re-running it may take a path that no longer needs the
/// dead wait. The met wait alone does not wake the job; the drain starts it.
#[test]
fn the_drain_starts_a_dead_job_one_of_whose_waits_became_met() {
    let (job, writer) = (2_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    scheduler.complete_ordered(
        &job,
        CompletionEffects::single(
            job,
            HashSet::default(),
            [
                (current("module"), Answerer::External),
                (current("orphan"), Answerer::Nobody),
            ]
            .into_iter()
            .collect(),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    let met = publish_changed(&mut scheduler, writer, "module");
    assert!(
        started_jobs(&met).is_empty(),
        "the dead wait is still unmet: {:?}",
        met.wakes
    );

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(started_jobs(&drained), vec![job]);
    assert_eq!(wakes_for(&drained, job)[0].cause, current("orphan"));
}

/// The drain starts a job whose dead edge lies deep in its chain, and one
/// whose producer was popped and parked on a dead wait without running.
#[test]
fn the_drain_starts_a_job_whose_chain_ends_on_a_dead_edge() {
    let (job, middle, deep, writer) = (2_u32, 10_u32, 11_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        job,
        "def",
        waits_answered_by(middle, [current("answer")]),
    );
    complete_waiting(
        &mut scheduler,
        middle,
        "other",
        waits_answered_by(deep, [current("deep_answer")]),
    );
    publish_changed(&mut scheduler, writer, "def");
    assert!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)).is_empty(),
        "the chain ends at a job that has never run, so the edge is live"
    );

    scheduler.enqueue(deep, crate::scheduler::WorkStart::ChangedRevisionWake);
    assert_eq!(popped_job(&mut scheduler), Some(deep));
    scheduler.wait_without_running(deep, dead_waits([current("orphan")]));

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(started_jobs(&drained), vec![job]);
    assert_eq!(popped_job(&mut scheduler), Some(job));
    assert_eq!(popped_job(&mut scheduler), None);
}

/// Every candidate is judged before any is started, and they start in
/// semantic order: a candidate standing on another candidate that is also dead
/// is not made live by the other's start.
#[test]
fn the_drain_judges_every_candidate_before_it_starts_any_in_semantic_order() {
    let (upper, lower, writer) = (3_u32, 2_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, lower, "read", dead_waits([current("orphan")]));
    complete_waiting(
        &mut scheduler,
        upper,
        "read",
        waits_answered_by(lower, [current("lower_answer")]),
    );
    publish_changed(&mut scheduler, writer, "read");

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(started_jobs(&drained), vec![lower, upper]);
    assert_eq!(wakes_for(&drained, upper)[0].cause, current("lower_answer"));
    assert_eq!(popped_job(&mut scheduler), Some(lower));
    assert_eq!(popped_job(&mut scheduler), Some(upper));
}

/// A job that already runs is not started twice, and one that runs and
/// concludes is no longer a candidate.
#[test]
fn the_drain_starts_nothing_once_the_dead_job_has_run() {
    let (job, writer) = (2_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, job, "read", dead_waits([current("orphan")]));
    publish_changed(&mut scheduler, writer, "read");
    assert_eq!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)),
        vec![job]
    );
    assert!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)).is_empty(),
        "a queued job is not started again"
    );
    assert_eq!(popped_job(&mut scheduler), Some(job));
    complete(
        &mut scheduler,
        job,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    assert!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)).is_empty(),
        "a concluded job stands on no wait"
    );
}

/// A producer that blocks on another producer that can still answer leaves
/// the deferred job where it is.
#[test]
fn a_deferred_job_stays_deferred_when_its_producer_blocks_on_a_live_producer() {
    let (job, producer, other, writer) = (2_u32, 10_u32, 11_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        job,
        "def",
        waits_answered_by(producer, [current("answer")]),
    );
    publish_changed(&mut scheduler, writer, "def");
    publish_changed(&mut scheduler, writer, "def");

    scheduler.enqueue(producer, crate::scheduler::WorkStart::ChangedRevisionWake);
    assert_eq!(popped_job(&mut scheduler), Some(producer));
    scheduler.enqueue(other, crate::scheduler::WorkStart::ChangedRevisionWake);
    let blocked = complete(
        &mut scheduler,
        producer,
        HashSet::default(),
        HashSet::default(),
        Vec::new(),
        Vec::new(),
    );
    assert!(started_jobs(&blocked).is_empty());
    scheduler.complete_ordered(
        &producer,
        CompletionEffects::single(
            producer,
            HashSet::default(),
            waits_answered_by(other, [current("other_answer")]),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    assert_eq!(popped_job(&mut scheduler), Some(other));
    assert_eq!(
        popped_job(&mut scheduler),
        None,
        "the job still waits for its live producer"
    );
}

/// A started job that the pop gate parks again without running has not seen
/// new ground: the drain must not start it for the same movement again, or
/// the drive would never end.
#[test]
fn one_movement_starts_a_dead_job_at_most_once() {
    let (job, writer) = (2_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, job, "read", dead_waits([current("orphan")]));
    publish_changed(&mut scheduler, writer, "read");
    assert_eq!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)),
        vec![job]
    );
    assert_eq!(popped_job(&mut scheduler), Some(job));
    scheduler.wait_without_running(job, dead_waits([current("orphan")]));
    assert!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)).is_empty(),
        "the park found no new ground"
    );
}

/// A producer that is queued, or that waits on an owner outside the jobs, can
/// still answer: the drain starts nothing that stands on it.
#[test]
fn the_drain_leaves_a_job_whose_producer_can_still_answer() {
    let (job, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        job,
        "def",
        waits_answered_by(producer, [current("answer")]),
    );
    publish_changed(&mut scheduler, writer, "def");

    scheduler.enqueue(producer, crate::scheduler::WorkStart::ChangedRevisionWake);
    assert!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)).is_empty(),
        "a queued producer will answer"
    );
    assert_eq!(popped_job(&mut scheduler), Some(producer));
    scheduler.wait_without_running(producer, external_waits([current("product")]));
    assert!(
        started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)).is_empty(),
        "an external owner may still answer the producer's wait"
    );
    assert_eq!(popped_job(&mut scheduler), None);
}

/// `job` read `text` and waits for an answer of `producer`; `text` has moved
/// since. The drain runs the job again only if the answer cannot come.
fn job_whose_text_moved_waits_on(producer: u32) -> TestScheduler {
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        2,
        "text",
        waits_answered_by(producer, [current("answer")]),
    );
    publish_changed(&mut scheduler, 1, "text");
    scheduler
}

/// A producer whose run failed answers nothing until something else moves.
#[test]
fn the_drain_runs_a_job_whose_producer_failed() {
    let mut scheduler = job_whose_text_moved_waits_on(10);
    scheduler.enqueue(10, WorkStart::Client(TestReason::Seeded));
    let popped = scheduler.pop().unwrap();
    scheduler.record_run_start(&popped.1);
    scheduler.set_aside_failed(popped);
    assert_eq!(started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)), [2]);
}

/// A producer that finished without the answer will not give it later.
#[test]
fn the_drain_runs_a_job_whose_producer_finished_without_the_answer() {
    let mut scheduler = job_whose_text_moved_waits_on(10);
    complete(
        &mut scheduler,
        10,
        HashSet::default(),
        HashSet::default(),
        vec!["something else"],
        vec!["something else"],
    );
    assert_eq!(started_jobs(&scheduler.start_dead_waiters_ordered(&TestOrder)), [2]);
}

/// An external owner that stops when the agenda drains cannot answer either.
#[test]
fn the_drain_runs_a_job_whose_external_owner_has_stopped() {
    struct Stopped;
    impl crate::ExternalDependencyStates<&'static str> for Stopped {
        fn external_state(&self, key: &&'static str) -> Option<crate::facts::FactState> {
            (*key == "product").then_some(crate::facts::FactState {
                revision: None,
                settled: false,
            })
        }

        fn answers_after_drain(&self, _key: &&'static str) -> bool {
            false
        }
    }
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, 2, "text", external_waits([settled("product")]));
    publish_changed(&mut scheduler, 1, "text");
    assert_eq!(
        started_jobs(&scheduler.start_dead_waiters_ordered_with_external(&Stopped, &TestOrder)),
        [2]
    );
}

/// A job that is blocked, not queued, and has every wait met was never woken:
/// the engine reports it loudly at a silent drain.
#[test]
#[should_panic(expected = "satisfied-and-asleep")]
fn a_blocked_job_with_every_wait_met_and_no_place_on_the_agenda_fails_the_drain_check() {
    let mut scheduler = TestScheduler::new();
    publish_changed(&mut scheduler, 1, "ready");
    scheduler.complete_ordered(
        &2,
        CompletionEffects::single(
            2,
            HashSet::default(),
            external_waits([settled("ready")]),
            Vec::new(),
            Vec::new(),
        ),
        &TestOrder,
    );
    assert!(!scheduler.is_queued(&2));
    scheduler.assert_no_ready_job_is_asleep(&crate::scheduler::NoExternalDependencyStates);
}

#[test]
fn the_drain_check_accepts_a_locally_settled_answer_withheld_by_an_open_group() {
    let mut scheduler = open_group_with_a_settled_fact();
    let reader = 9;
    let wait = FactUse::concluded("x");
    scheduler.wait_without_running(reader, waits_answered_by(2, [wait.clone()]));
    assert!(scheduler.facts().is_locally_settled(&"x"));
    assert!(!scheduler.is_concluded_for(&reader, &"x"));
    assert_eq!(
        scheduler.unheld_waits(&reader, &mut PartnerJoins::default()),
        vec![&wait]
    );
    assert!(!scheduler.is_queued(&reader));
    scheduler.assert_no_ready_job_is_asleep(&crate::scheduler::NoExternalDependencyStates);
}

#[test]
fn drain_wakes_a_reader_when_a_new_wait_path_makes_its_answerer_a_partner() {
    let mut scheduler = open_group_with_a_settled_fact();
    let reader = 9;
    let wait = FactUse::concluded("x");
    scheduler.wait_without_running(reader, waits_answered_by(2, [wait.clone()]));
    assert_eq!(
        scheduler.unheld_waits(&reader, &mut PartnerJoins::default()),
        vec![&wait]
    );

    // Nothing changes about x. By waiting on the reader, a member of x's
    // group makes its locally settled answer usable before the group closes.
    complete_waiting(
        &mut scheduler,
        1,
        "input",
        waits_answered_by(reader, [current("reader_result")]),
    );
    assert!(scheduler.facts().is_locally_settled(&"x"));
    assert!(!scheduler.is_concluded_for(&reader, &"x"));
    assert!(scheduler.unheld_waits(&reader, &mut PartnerJoins::default()).is_empty());
    assert!(!scheduler.is_queued(&reader));

    let drained = scheduler.start_dead_waiters_ordered(&TestOrder);
    assert_eq!(started_jobs(&drained), vec![reader]);
    assert_eq!(popped_job(&mut scheduler), Some(reader));
}

/// A blocked job waiting on an unmet fact, and one queued with its waits met,
/// leave nothing for the drain check to report.
#[test]
fn the_drain_check_accepts_a_job_waiting_on_an_unmet_wait_and_a_queued_one() {
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, 2, "read", external_waits([current("absent")]));
    complete_waiting(&mut scheduler, 3, "read", external_waits([current("later")]));
    publish_changed(&mut scheduler, 1, "later");
    assert!(scheduler.is_queued(&3));
    scheduler.assert_no_ready_job_is_asleep(&crate::scheduler::NoExternalDependencyStates);
    scheduler.assert_every_blocked_job_is_waited();
}

/// A blocked job standing on a producer that never ran and is not queued has
/// nothing that will ever start that producer: the engine reports it loudly at
/// a silent drain.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "producer nothing has demanded")]
fn a_blocked_job_standing_on_an_unqueued_never_run_producer_fails_the_drain_check() {
    let mut scheduler = TestScheduler::new();
    complete_waiting(&mut scheduler, 2, "read", waits_answered_by(10, [current("answer")]));
    assert!(!scheduler.has_run(&10) && !scheduler.is_queued(&10));
    scheduler.assert_no_blocked_job_stands_on_an_unstarted_producer();
}

/// A producer that is queued, or has run, or answers from outside the jobs,
/// leaves nothing for the drain check to report.
#[test]
fn the_drain_check_accepts_blocked_jobs_whose_producers_are_queued_or_have_run() {
    let mut scheduler = TestScheduler::new();
    scheduler.enqueue(10, crate::scheduler::WorkStart::ChangedRevisionWake);
    complete_waiting(&mut scheduler, 2, "read", waits_answered_by(10, [current("queued")]));
    complete_waiting(&mut scheduler, 3, "read", waits_answered_by(2, [current("ran")]));
    complete_waiting(&mut scheduler, 4, "read", external_waits([current("outside")]));
    scheduler.assert_no_blocked_job_stands_on_an_unstarted_producer();
}

/// Completes `job` as a run that read `reads`, stopped on `waits` and
/// published `outputs` as changed.
fn complete_with(
    scheduler: &mut TestScheduler,
    job: u32,
    reads: &[&'static str],
    waits: StandingWaits<&'static str, u32>,
    outputs: &[&'static str],
) -> TestStep {
    scheduler.complete_ordered(
        &job,
        CompletionEffects::single(
            job,
            reads.iter().map(|fact| current(fact)).collect(),
            waits,
            outputs.to_vec(),
            outputs.to_vec(),
        ),
        &TestOrder,
    )
}

/// A reader queued on a `Concluded` wait that held leaves the agenda the
/// moment the fact is derived again: the wait no longer holds, so the job
/// would pop only to be parked. It stays parked on the wait, and the
/// producer's next conclusion wakes it.
#[test]
fn a_queued_reader_is_taken_off_the_agenda_when_its_concluded_wait_stops_holding() {
    let (reader, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_with(
        &mut scheduler,
        reader,
        &[],
        waits_answered_by(producer, [FactUse::concluded("answer"), FactUse::current("other")]),
        &[],
    );
    let concluded = complete_with(
        &mut scheduler,
        producer,
        &["input"],
        StandingWaits::default(),
        &["answer", "other"],
    );
    assert_eq!(
        started_jobs(&concluded),
        vec![reader],
        "the conclusion wakes the reader"
    );
    assert!(scheduler.is_queued(&reader));

    publish_changed(&mut scheduler, writer, "input");
    assert!(
        scheduler.is_queued(&producer),
        "the changed input re-derives the answer"
    );
    assert!(
        !scheduler.is_queued(&reader),
        "the answer is being derived again, so the reader's wait no longer holds"
    );
    assert!(
        scheduler
            .waits_for(&reader)
            .uses()
            .any(|wait| *wait == FactUse::concluded("answer")),
        "the reader stays parked on its wait"
    );
    let retracted = scheduler.work_ledger();
    assert_eq!(retracted.retracted[WorkStart::ChangedRevisionWake], 1);

    assert_eq!(popped_job(&mut scheduler), Some(producer));
    let again = complete_with(
        &mut scheduler,
        producer,
        &["input"],
        StandingWaits::default(),
        &["answer", "other"],
    );
    assert_eq!(
        started_jobs(&again),
        vec![reader],
        "the next conclusion wakes the parked reader"
    );
    assert_eq!(popped_job(&mut scheduler), Some(reader));
    assert_eq!(popped_job(&mut scheduler), None);
}

/// A partner reader is a member of its producer's group, which asks only that
/// the fact be locally settled. Taken off the agenda while the producer
/// re-derives the fact, it is woken again when the producer concludes.
#[test]
fn a_partner_reader_taken_off_the_agenda_is_woken_when_its_producer_concludes_again() {
    let (reader, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_with(
        &mut scheduler,
        reader,
        &[],
        waits_answered_by(producer, [FactUse::concluded("answer")]),
        &[],
    );
    // The producer waits on the reader's answer, so the two form one group.
    complete_with(
        &mut scheduler,
        producer,
        &["input"],
        waits_answered_by(reader, [current("reader_answer")]),
        &["answer"],
    );
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&producer, &reader, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
    complete_with(
        &mut scheduler,
        producer,
        &["input"],
        StandingWaits::default(),
        &["answer"],
    );
    assert!(scheduler.is_queued(&reader), "the partner is woken by the conclusion");

    publish_changed(&mut scheduler, writer, "input");
    assert!(
        !scheduler.is_queued(&reader),
        "the producer derives the answer again, so the reader leaves the agenda"
    );
    assert_eq!(popped_job(&mut scheduler), Some(producer));
    let again = complete_with(
        &mut scheduler,
        producer,
        &["input"],
        StandingWaits::default(),
        &["answer"],
    );
    assert_eq!(
        started_jobs(&again),
        vec![reader],
        "the partner reader is woken when the producer concludes again"
    );
}

/// The pending state of an external dependency: owned outside the jobs,
/// not yet published.
/// A queued reader whose only retraction wait is held by its producer's open
/// group remains queued: removing it and replacing its waits with an empty set
/// would strand a ready job with no future edge that can wake it.
#[test]
fn a_queued_partner_reader_with_no_retraction_wait_stays_queued() {
    let (reader, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_with(
        &mut scheduler,
        reader,
        &[],
        waits_answered_by(producer, [FactUse::concluded("answer")]),
        &[],
    );
    complete_with(
        &mut scheduler,
        producer,
        &["input"],
        waits_answered_by(reader, [current("reader_answer")]),
        &["answer"],
    );
    assert!({
        let mut joins = PartnerJoins::default();
        let partner = scheduler.partnership(&producer, &reader, &mut joins);
        scheduler.join_partners(joins);
        partner
    });
    complete_with(
        &mut scheduler,
        producer,
        &["input"],
        StandingWaits::default(),
        &["answer"],
    );
    assert!(scheduler.is_queued(&reader));

    scheduler.wait_without_running(producer, waits_answered_by(reader, [current("reader_answer")]));
    assert!(scheduler.is_concluded_for(&reader, &"answer"));
    publish_changed(&mut scheduler, writer, "input");
    assert!(!scheduler.is_concluded_for(&reader, &"answer"));
    assert_eq!(
        scheduler.work_ledger().retracted[WorkStart::ChangedRevisionWake],
        0,
        "a queued job with no unmet retraction wait has no future wake",
    );
    assert!(scheduler.is_queued(&reader));
    assert!(
        scheduler
            .waits_for(&reader)
            .uses()
            .any(|wait| *wait == FactUse::concluded("answer"))
    );
}

struct PendingExternal;

impl crate::scheduler::ExternalDependencyStates<&'static str> for PendingExternal {
    fn external_state(&self, key: &&'static str) -> Option<crate::facts::FactState> {
        (*key == "product").then_some(crate::facts::FactState {
            revision: None,
            settled: false,
        })
    }
}

/// A producer blocked on an external dependency that has not yet been
/// published is not dead: its owner can still answer. The deferred job stays
/// deferred, and the waiter path starts it once the producer concludes.
#[test]
fn a_deferred_job_stays_deferred_while_its_producer_waits_on_a_pending_external() {
    let (job, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        job,
        "def",
        waits_answered_by(producer, [current("answer")]),
    );
    publish_changed(&mut scheduler, writer, "def");
    publish_changed(&mut scheduler, writer, "def");
    assert!(scheduler.rebased(&job));

    scheduler.enqueue(producer, crate::scheduler::WorkStart::ChangedRevisionWake);
    assert_eq!(popped_job(&mut scheduler), Some(producer));
    let blocked = scheduler.complete_ordered_with_external(
        &producer,
        CompletionEffects::single(
            producer,
            HashSet::default(),
            external_waits([current("product")]),
            Vec::new(),
            Vec::new(),
        ),
        &PendingExternal,
        &TestOrder,
    );
    assert!(
        started_jobs(&blocked).is_empty(),
        "an external wait may still be answered: {:?}",
        blocked.wakes
    );
    assert_eq!(popped_job(&mut scheduler), None);

    let concluded = publish_changed(&mut scheduler, producer, "answer");
    assert_eq!(started_jobs(&concluded), vec![job]);
}

/// A producer that parks without running on a wait an external source
/// answers is not dead: its rebased dependent stays deferred.
#[test]
fn a_deferred_job_stays_deferred_when_its_producer_parks_on_an_external_wait() {
    let (job, producer, writer) = (2_u32, 10_u32, 1_u32);
    let mut scheduler = TestScheduler::new();
    complete_waiting(
        &mut scheduler,
        job,
        "def",
        waits_answered_by(producer, [current("answer")]),
    );
    publish_changed(&mut scheduler, writer, "def");
    publish_changed(&mut scheduler, writer, "def");
    assert!(scheduler.rebased(&job));

    scheduler.enqueue(producer, crate::scheduler::WorkStart::ChangedRevisionWake);
    assert_eq!(popped_job(&mut scheduler), Some(producer));
    scheduler.wait_without_running(producer, external_waits([current("product")]));
    assert_eq!(
        popped_job(&mut scheduler),
        None,
        "the external source may still answer the park"
    );
}

/// A run that reports a `Current` wait on a fact that is already present has
/// asked a question the world has already answered: nothing will ever move
/// that fact into view again, so no wake can come, and waking it would only
/// re-run the same question. The completion is refused loudly instead of
/// leaving the job satisfied-and-asleep.
///
/// The refusal is a per-completion scan, so it runs in debug builds only. A
/// release build reports the same fault at the drain instead, where
/// `assert_no_ready_job_is_asleep` names the job asleep with its wait met.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "already met")]
fn compiler2_scheduler_a_completion_may_not_wait_on_a_current_fact_already_present_in_debug_builds() {
    let mut scheduler = TestScheduler::new();
    let publisher = 1_u32;
    let waiter = 2_u32;

    complete(
        &mut scheduler,
        publisher,
        HashSet::default(),
        HashSet::default(),
        vec!["module_defined"],
        vec!["module_defined"],
    );
    complete(
        &mut scheduler,
        waiter,
        HashSet::default(),
        HashSet::from_iter([current("module_defined")]),
        Vec::new(),
        Vec::new(),
    );
}

#[test]
fn a_drain_checks_shared_waits_once_across_moved_readers() {
    struct Owner(std::cell::Cell<usize>);
    impl crate::ExternalDependencyStates<&'static str> for Owner {
        fn external_state(&self, key: &&'static str) -> Option<crate::FactState> {
            self.0.set(self.0.get() + 1);
            (*key == "outside").then_some(crate::FactState {
                revision: None,
                settled: false,
            })
        }
    }

    let mut scheduler = TestScheduler::new();
    let layers = [["a", "b"], ["c", "d"], ["e", "f"], ["g", "h"]];
    let producer = |layer: usize, side: usize| 10 + (2 * layer + side) as u32;
    let waits_on = |layer: usize| {
        layers[layer]
            .iter()
            .enumerate()
            .map(|(side, fact)| (current(fact), Answerer::Job(producer(layer, side))))
            .collect()
    };
    for reader in [2, 3] {
        complete_waiting(&mut scheduler, reader, "edited", waits_on(0));
    }
    for layer in 0..layers.len() {
        for side in 0..2 {
            let waits = if layer + 1 == layers.len() {
                external_waits([current("outside")])
            } else {
                waits_on(layer + 1)
            };
            scheduler.wait_without_running(producer(layer, side), waits);
        }
    }
    publish_changed(&mut scheduler, 1, "edited");
    let owner = Owner(std::cell::Cell::new(0));
    let step = scheduler.start_dead_waiters_ordered_with_external(&owner, &TestOrder);
    assert!(step.wakes.is_empty(), "the external owner can still answer");
    let edges = 4 + 4 * (layers.len() - 1) + 2;
    assert!(
        owner.0.get() <= edges,
        "{} state queries for {edges} standing waits",
        owner.0.get()
    );

    scheduler.wait_without_running(producer(3, 1), dead_waits([current("orphan")]));
    let step = scheduler.start_dead_waiters_ordered_with_external(&owner, &TestOrder);
    assert_eq!(started_jobs(&step), [2, 3], "both readers can now reach a dead wait");
    assert!(
        step.wakes.iter().all(|wake| wake.cause == current("a")),
        "both dead branches lead back to the same least cause"
    );
}

impl ClaimShape for u32 {
    fn is_cumulative(&self) -> bool {
        false
    }
}

#[test]
fn one_wait_set_becoming_ready_requests_one_run_in_linear_work() {
    use std::cell::Cell;
    struct Owner {
        present: Vec<bool>,
        queries: Cell<u64>,
    }
    impl crate::ExternalDependencyStates<u32> for Owner {
        fn external_state(&self, key: &u32) -> Option<crate::FactState> {
            self.queries.set(self.queries.get() + 1);
            Some(crate::FactState {
                revision: self.present[*key as usize].then_some(1),
                settled: false,
            })
        }
    }
    for n in [2, 32, 128] {
        for (order, batch) in [("forward", false), ("reverse", false), ("together", true)] {
            let mut scheduler = Scheduler::<u32, u32>::new();
            let mut owner = Owner {
                present: vec![false; n],
                queries: Cell::new(0),
            };
            let waits = (0..n as u32)
                .map(|i| (FactUse::current(i), Answerer::External))
                .collect();
            scheduler.complete_ordered_with_external(
                &7,
                CompletionEffects::single(7, HashSet::default(), waits, vec![], vec![]),
                &owner,
                &TestOrder,
            );
            owner.queries.set(0);
            let mut changes = Vec::new();
            let mut redundant = 0;
            for i in 0..n {
                let key = if order == "reverse" { n - 1 - i } else { i };
                owner.present[key] = true;
                changes.push(crate::FactChange::replacing(key as u32, None, Some(1), false, false));
                if !batch || i + 1 == n {
                    let step =
                        scheduler.apply_external_changes_ordered(std::mem::take(&mut changes), &owner, &TestOrder);
                    let admissions = step
                        .wakes
                        .iter()
                        .filter(|wake| wake.admission == Admission::Started)
                        .count();
                    redundant += step.wakes.len() - admissions;
                    assert_eq!(admissions, usize::from(i + 1 == n));
                }
            }
            assert_eq!(redundant, 0, "{order} arrivals should request one wake");
            assert!(
                owner.queries.get() <= 10 * n as u64,
                "{order}: {} owner queries for {n} movements",
                owner.queries.get()
            );
        }
    }
}

/// Completes `job` as a run that read `reads`, stood on `waits` and published
/// `outputs` as changed.
fn complete_reading(
    scheduler: &mut TestScheduler,
    job: u32,
    reads: impl IntoIterator<Item = FactUse<&'static str>>,
    waits: StandingWaits<&'static str, u32>,
    outputs: &[&'static str],
) -> TestStep {
    scheduler.complete_ordered(
        &job,
        CompletionEffects::single(
            job,
            reads.into_iter().collect(),
            waits,
            outputs.to_vec(),
            outputs.to_vec(),
        ),
        &TestOrder,
    )
}

/// What the driver does when it pops `job`: a `Concluded` read of an answer
/// one job publishes, that is neither its partner's nor concluded for it,
/// parks the job on that answer instead of running it, and so does a standing
/// wait that no longer holds. Answers whether `job` ran.
fn pop_gate(scheduler: &mut TestScheduler, job: u32) -> bool {
    let mut joins = PartnerJoins::default();
    let mut waits = Vec::new();
    for (wait, answerer) in scheduler.waits_for(&job).iter() {
        if !scheduler.wait_holds_for(&job, wait, answerer, &mut joins) {
            let owned = match answerer {
                Answerer::Job(producer) => Answerer::Job(*producer),
                Answerer::External => Answerer::External,
                Answerer::Nobody => Answerer::Nobody,
            };
            waits.push((wait.clone(), owned));
        }
    }
    for read in scheduler.reads(&job) {
        let FactUse::Concluded(key) = read else {
            continue;
        };
        let Some(producer) = scheduler.facts.publishers(key).next().copied() else {
            continue;
        };
        if !scheduler.wait_holds_for(&job, read, Answerer::Job(&producer), &mut joins) {
            waits.push((read.clone(), Answerer::Job(producer)));
        }
    }
    scheduler.join_partners(joins);
    if waits.is_empty() {
        return true;
    }
    scheduler.wait_without_running(job, waits.into_iter().collect());
    false
}

/// Runs `body` once under every pop order the engine can enumerate: fifo,
/// lifo and eight seeded draws when the `pop_order` feature is on, fifo alone
/// otherwise. `body` gets the order's name for its failure message.
fn under_each_pop_order(body: impl Fn(&str)) {
    #[cfg(feature = "pop_order")]
    {
        use crate::pop_order::{PopOrder, with};
        with(PopOrder::Fifo, || body("fifo"));
        with(PopOrder::Lifo, || body("lifo"));
        for seed in 1..=8 {
            with(PopOrder::Seeded(seed), || body(&format!("seeded {seed}")));
        }
    }
    #[cfg(not(feature = "pop_order"))]
    body("fifo");
}

/// A reader reads the answer of a producer whose wait chain reaches back to
/// the reader only through another job's read: that job (`closer`) is queued
/// on a wait whose fact reopens, so it leaves the agenda before it can pop.
/// Whether the reader's read is its partner's must not depend on which of
/// the queued jobs pops first.
///
/// `reader` (1) read `producer` (2)'s answer; `producer` waits on `closer` (3)'s
/// answer; `closer` read `reader`'s answer and waits on `slow` (4)'s, which
/// reopens while `closer` is queued. The cycle `producer -> closer -> reader`
/// closes only on the edge `closer -> reader`, which a retracted closer has
/// recorded only if the engine parked it when it left the agenda.
#[test]
fn a_reader_finds_its_partner_whichever_job_pops_first_after_a_retraction() {
    let (reader, producer, closer, slow, writer) = (1_u32, 2_u32, 3_u32, 4_u32, 9_u32);
    under_each_pop_order(|order| {
        let mut scheduler = TestScheduler::new();
        complete_reading(
            &mut scheduler,
            producer,
            [],
            waits_answered_by(closer, [FactUse::concluded("closer_answer")]),
            &["producer_answer"],
        );
        complete_reading(
            &mut scheduler,
            closer,
            [FactUse::concluded("reader_answer")],
            waits_answered_by(slow, [FactUse::concluded("slow_answer")]),
            &["closer_answer"],
        );
        complete_reading(
            &mut scheduler,
            reader,
            [FactUse::concluded("producer_answer"), current("reader_input")],
            StandingWaits::default(),
            &["reader_answer"],
        );
        complete_reading(
            &mut scheduler,
            slow,
            [current("input")],
            StandingWaits::default(),
            &["slow_answer"],
        );
        assert!(
            scheduler.is_queued(&closer),
            "{order}: the slow answer wakes the closer"
        );

        publish_changed(&mut scheduler, writer, "reader_input");
        assert!(
            scheduler.is_queued(&reader),
            "{order}: the reader derives its answer again"
        );
        publish_changed(&mut scheduler, writer, "input");
        assert!(
            !scheduler.is_queued(&closer),
            "{order}: the reopened answer retracts the closer"
        );

        let mut found = None;
        while let Some(job) = popped_job(&mut scheduler) {
            if job == reader {
                found = Some({
                    let mut joins = PartnerJoins::default();
                    let partner = scheduler.partnership(&producer, &reader, &mut joins);
                    scheduler.join_partners(joins);
                    partner
                });
            }
            if job == slow {
                complete_reading(
                    &mut scheduler,
                    slow,
                    [current("input")],
                    StandingWaits::default(),
                    &["slow_answer"],
                );
            } else {
                pop_gate(&mut scheduler, job);
            }
        }
        assert_eq!(
            found,
            Some(true),
            "{order}: the reader's read of the producer must be its partner's"
        );
    });
}

/// Reader 9 is asked about producer 1 (which waits on 2, a member of the open
/// group {2, 3}, which waits on 9) and about producer 3 (a member of that
/// group). What 9 is told, and the group it ends in, are a function of the
/// waits, whichever question comes first.
fn partnership_in_order(first: u32, second: u32) -> ((bool, bool), [bool; 3]) {
    let mut scheduler = TestScheduler::new();
    block_on(&mut scheduler, 2, &[("q", Some(3)), ("r", Some(9))]);
    assert!(
        {
            let mut joins = PartnerJoins::default();
            let partner = scheduler.partnership(&2, &3, &mut joins);
            scheduler.join_partners(joins);
            partner
        },
        "3 reads the answer of 2, which waits on 3"
    );
    block_on(&mut scheduler, 1, &[("n", Some(2))]);
    let mut joins = PartnerJoins::default();
    let first_answer = scheduler.partnership(&first, &9, &mut joins);
    let second_answer = scheduler.partnership(&second, &9, &mut joins);
    scheduler.join_partners(joins);
    let answers = if first == 1 {
        (first_answer, second_answer)
    } else {
        (second_answer, first_answer)
    };
    (answers, [1, 2, 3].map(|job| grouped(&scheduler, job, 9)))
}

#[test]
fn what_a_reader_is_told_about_two_producers_does_not_depend_on_which_it_asks_first() {
    assert_eq!(
        partnership_in_order(1, 3),
        partnership_in_order(3, 1),
        "(partner of 1, partner of 3) and who is grouped with 9, whichever is asked first"
    );
}

/// Job 2 answers "x". Job 1 parks on a `Settled` wait for it. Job 2's ground
/// then goes and it retires without "x": the answer is known, the fact does
/// not exist. No fact moved, yet job 1 must wake on that answer, or it waits
/// on a fact nobody will ever publish.
#[test]
fn a_job_that_retires_wakes_the_jobs_waiting_on_a_fact_it_answers() {
    let mut scheduler = TestScheduler::new();
    let wait = FactUse::settled("x");
    scheduler.wait_without_running(1, waits_answered_by(2, [wait.clone()]));
    assert!(!scheduler.is_queued(&1));

    let step = scheduler.complete_ordered(
        &2,
        CompletionEffects {
            retired: true,
            ..CompletionEffects::single(2, HashSet::default(), StandingWaits::default(), Vec::new(), Vec::new())
        },
        &TestOrder,
    );

    assert!(scheduler.facts().publishers(&"x").next().is_none());
    assert_eq!(
        step.wakes
            .iter()
            .map(|wake| (wake.job, wake.cause.clone()))
            .collect::<Vec<_>>(),
        vec![(1, wait)]
    );
    assert!(scheduler.is_queued(&1));
}

/// A conclusion that merely did not publish a fact has not answered it: a
/// partner still climbing may publish it next. Only a retirement is a known
/// absence, so job 1 stays parked.
#[test]
fn a_conclusion_without_a_fact_is_not_an_answer_that_it_is_absent() {
    let mut scheduler = TestScheduler::new();
    scheduler.wait_without_running(1, waits_answered_by(2, [FactUse::settled("x")]));
    let step = scheduler.complete_ordered(
        &2,
        CompletionEffects::single(2, HashSet::default(), StandingWaits::default(), Vec::new(), Vec::new()),
        &TestOrder,
    );
    assert!(step.wakes.is_empty());
    assert!(!scheduler.is_queued(&1));
}

/// A retired job concludes without running, so it cannot leave a wait
/// standing: an answer still being derived is unknown, not absent.
#[test]
#[should_panic(expected = "leaves no wait standing")]
fn a_retirement_leaves_no_wait_standing() {
    let mut scheduler = TestScheduler::new();
    scheduler.wait_without_running(1, waits_answered_by(2, [FactUse::settled("x")]));
    scheduler.complete_ordered(
        &2,
        CompletionEffects {
            retired: true,
            ..CompletionEffects::single(
                2,
                HashSet::default(),
                dead_waits([current("y")]),
                Vec::new(),
                Vec::new(),
            )
        },
        &TestOrder,
    );
}
