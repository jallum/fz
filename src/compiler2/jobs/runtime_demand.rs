use crate::compiler2::{ValueMap, ValueSet};
use crate::fast_hash::{HashMap, HashSet};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::super::body::{
    CallArg, CallInputMode, CallSiteId, ControlDestination, ControlDispatch, ControlEntryId, DeliveredValueSource,
    DirectCallee, LoweredBody, LoweredEntry, LoweredStep, LoweredTail, SubjectOwner, ValueId,
};
use super::super::drive::{AnswerUse, FactKey, Job, JobEffects, UseCollector, settled_uses};
use super::super::entry_walk::{EnterResult, Entered, EntriesWalked, EntryWalk, ResumeResult, Resumed, walk_entries};
use super::super::executable_facts::{
    ExecutableFacts, LocalCallableProducer, RuntimeDemandFacts, project_missing_runtime_demand_types,
};
#[cfg(test)]
use super::super::executable_facts::{TransportOrigin, collect_value_origins};
use super::super::identity::{ActivationKey, ExecutableKey, ExecutableNeed, FunctionId};
use super::super::incoming_inputs::{
    IncomingInputRole, IncomingInputSource, IncomingInputSources, InputSlot, ReturnReceiver, ReturnReceivers,
};
use super::super::pruned_body::as_run;
use super::super::semantic::{
    CallableConstructionKey, CallableConstructionTargetsKey, CallableDemand, CallableFlowEdge, CallableFlowFact,
    CallableSurface, CallableTarget, ExecutableRuntimeDemand, RuntimeDemand, SettledCallSite, ShapeDemand,
    TargetDemandContribution, UnseenCaller, callee_check, ground_dispatch_surfaces,
};
use super::super::types::{Ty, Types};
use super::super::world::World;
use crate::dispatch_matrix::demand::DispatchDemand;
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{ProjectedProperty, ProjectionKind, SubjectId, SubjectSource};
use crate::fz_ir::{CalleeCheck, ExternTy};
use crate::telemetry::Telemetry;
use fz_engine::FactUse;
use fz_engine::FatalError;
use fz_engine::SemanticOrd;

#[cfg(test)]
thread_local! {
    static FORMULA_CAPTURE: std::cell::RefCell<Option<Vec<RuntimeDemandFormulaEvaluation>>> = const {
        std::cell::RefCell::new(None)
    };
}

#[cfg(test)]
pub(crate) struct RuntimeDemandFormulaCapture;

#[cfg(test)]
#[derive(Clone)]
pub(crate) struct RuntimeDemandFormulaEvaluation {
    pub(crate) member: ExecutableKey,
    pub(crate) demand: ExecutableRuntimeDemand,
    pub(crate) observed_return_contributions: Vec<(ExecutableKey, RuntimeDemand)>,
    pub(crate) contributions: HashMap<ExecutableKey, TargetDemandContribution>,
}

#[cfg(test)]
impl RuntimeDemandFormulaCapture {
    pub(crate) fn install() -> Self {
        FORMULA_CAPTURE.with(|capture| {
            assert!(
                capture.borrow().is_none(),
                "runtime-demand formula capture already installed"
            );
            *capture.borrow_mut() = Some(Vec::new());
        });
        Self
    }

    pub(crate) fn evaluations(&self) -> Vec<RuntimeDemandFormulaEvaluation> {
        FORMULA_CAPTURE.with(|capture| capture.borrow().as_ref().expect("formula capture installed").clone())
    }
}

#[cfg(test)]
impl Drop for RuntimeDemandFormulaCapture {
    fn drop(&mut self) {
        FORMULA_CAPTURE.with(|capture| *capture.borrow_mut() = None);
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct RuntimeDemandFormulaSnapshot {
    member: ExecutableKey,
    pub(crate) own_return_demand: RuntimeDemand,
    pub(crate) target_inputs: HashMap<ExecutableKey, Vec<RuntimeDemand>>,
    construction_targets: HashMap<ValueId, Vec<(CallableSurface, ExecutableKey)>>,
}

struct RuntimeDemandFormulaInput<'a> {
    member: &'a ExecutableKey,
    facts: RuntimeDemandFacts<'a>,
    current: RuntimeDemandFormulaSnapshot,
    joined_inputs: &'a [Ty],
}

struct DerivedExecutableDemand {
    demand: ExecutableRuntimeDemand,
    call_return_demands: HashMap<CallSiteId, RuntimeDemand>,
    callable_flows: CallableFlowBuilder,
    entries_walked: EntriesWalked,
    /// How many demands the recorded answers hold: those of the entries with more than one way in.
    demands_held: u64,
    demands_merged: u64,
}

/// One walk's memo: an entry reached again with the same outgoing demand
/// answers with the same external demands it already recorded, because that
/// answer is derived from nothing else. The first arrival walks and records
/// the answer; a later arrival with an equal outgoing demand reuses it and
/// walks nothing below it. The table lives for one
/// [`derive_executable_runtime_demand`] call and is never published.
/// What an entry asks of values outside itself, by value: its input, its
/// captures and what it reads from enclosing entries. A handful of values,
/// whatever the size of the body, so it is held sparse.
pub(super) type LiveDemands = BTreeMap<ValueId, RuntimeDemand>;

struct EntryDemandWalkTable {
    answers: HashMap<(ControlEntryId, RuntimeDemand), LiveDemands>,
    /// What each walked entry reads of its parameters. A decision that hands
    /// an arm its parameters reads the subjects behind them this much.
    parameters: ValueMap<RuntimeDemand>,
    /// How many demands on values outside their entry the recorded answers
    /// hold, summed. Only an entry with more than one way in records one: an
    /// entry with a single way in is entered once, so no one would read it.
    /// [`emit_runtime_demand_walk`] reports it.
    demands_held: u64,
    demands_merged: u64,
}

impl EntryDemandWalkTable {
    fn new(value_count: usize) -> Self {
        Self {
            answers: HashMap::default(),
            parameters: ValueMap::for_values(value_count),
            demands_held: 0,
            demands_merged: 0,
        }
    }

    fn get(&self, key: &(ControlEntryId, RuntimeDemand)) -> Option<&LiveDemands> {
        self.answers.get(key)
    }

    fn record(&mut self, key: (ControlEntryId, RuntimeDemand), answer: LiveDemands) {
        self.demands_held += answer.len() as u64;
        self.answers.insert(key, answer);
    }

    fn note_parameter(&mut self, parameter: ValueId, demand: RuntimeDemand) {
        join_map_demand(&mut self.parameters, parameter, demand);
    }

    fn parameter(&self, parameter: ValueId) -> RuntimeDemand {
        self.parameters
            .get(&parameter)
            .cloned()
            .unwrap_or_else(RuntimeDemand::ignore)
    }
}

struct CallableFlowPlan {
    value: ValueId,
    producer: LocalCallableProducer,
    direct_surfaces: BTreeSet<CallableSurface>,
    direct_edges: Vec<CallableFlowEdge>,
    first_class_surfaces: BTreeSet<CallableSurface>,
    first_class_edges: Vec<CallableFlowEdge>,
    /// Whether a parameter no visible call types depends on who else may call
    /// the callable.
    asks_unseen_caller: bool,
    opaque: bool,
    escape: bool,
}

impl CallableFlowPlan {
    fn edges(&self) -> impl Iterator<Item = &CallableFlowEdge> {
        self.direct_edges.iter().chain(&self.first_class_edges)
    }

    /// Whether what the callable's targets ask for reaches this body. It does
    /// through the callable's captures and no other way, so a callable that
    /// captures nothing leaves nothing to walk again for.
    fn hears_its_targets(&self) -> bool {
        !self.producer.captures.is_empty()
    }
}

/// The one fact `derive_runtime_demand_fact` cannot conclude without: the
/// executable's own facts, SETTLED rather than merely present -- this
/// derivation reads the executable's frozen shape, not a still-moving draft
/// of it.
pub(super) fn derive_runtime_demand_gates(world: &World, executable: &ExecutableKey) -> Vec<FactKey> {
    let executable_fact = FactKey::ExecutableFacts(executable.clone());
    if world.fact_is_settled(&executable_fact) {
        Vec::new()
    } else {
        vec![executable_fact]
    }
}

pub(super) fn derive_runtime_demand_fact<T: Telemetry>(
    world: &mut World,
    tel: &T,
    executable: &ExecutableKey,
) -> Result<JobEffects, FatalError> {
    let gates = derive_runtime_demand_gates(world, executable);
    if !gates.is_empty() {
        return Ok(JobEffects {
            waits: settled_uses(gates),
            ..JobEffects::default()
        });
    }
    // Reached only for a claimed activation whose rows have not arrived: its
    // claimer publishes them.
    let Some(joined_inputs) = world.activation_input_types(&executable.activation) else {
        return Ok(JobEffects {
            waits: settled_uses(vec![FactKey::ActivationInputs(executable.activation.clone())]),
            ..JobEffects::default()
        });
    };
    let missing = world.types_missing_runtime_demand_projection(joined_inputs);
    project_missing_runtime_demand_types(world, missing);
    let group = world.restart_stale_demand_group(executable);
    if let Some(restart) = group.as_ref().filter(|run| run.answers_cleared > 0) {
        tel.dispatch(
            &["fz", "compiler2", "runtime_demand", "restart"],
            &crate::measurements! {
                members: restart.members,
                answers_cleared: restart.answers_cleared,
                asks_reset: restart.asks_reset,
            },
            &crate::metadata! { function_id: u64::from(executable.activation.function.as_u32()) },
        );
    }
    let executable_fact = FactKey::ExecutableFacts(executable.clone());
    let facts = Rc::clone(
        world
            .executable_facts(executable)
            .expect("settled executable facts should have a value"),
    );
    let mut uses = UseCollector::new(Job::DeriveRuntimeDemand(executable.clone()));
    uses.read(executable_fact);
    #[cfg(test)]
    let identity_inventory = world.types().identity_inventory();

    let self_fact = FactKey::RuntimeDemand(executable.clone());
    let self_inputs_fact = FactKey::RuntimeDemandInputs(executable.clone());
    let has_owner = world.runtime_demand_owned(executable, &mut uses);
    let mut answers = CalleeAnswers::default();
    let peer_keys = direct_local_targets(&facts);
    let mut ordered_peers = peer_keys.into_iter().collect::<Vec<_>>();
    ordered_peers.sort_by(|left, right| left.semantic_cmp(right, world.types()));
    let mut peers = HashMap::default();
    for peer in ordered_peers.iter() {
        if let Some(demands) = answers.read(world, &mut uses, executable, peer) {
            peers.insert(peer.clone(), demands);
        }
    }
    let own_return_demand = own_return_demand(world, executable);
    uses.read(FactKey::ActivationInputs(executable.activation.clone()));
    let joined_inputs = world
        .activation_input_types(&executable.activation)
        .expect("the activation's input rows were found above");
    let mut calls_itself = ordered_peers.contains(executable);
    let mut input = RuntimeDemandFormulaInput::new(
        executable,
        &facts,
        world.runtime_demand_type_projections(),
        own_return_demand,
        peers,
        joined_inputs,
    );
    let mut loaded_target_demands = ordered_peers.into_iter().collect::<HashSet<_>>();
    let mut callable_target_reads = HashSet::default();
    let mut runtime_demand_evaluations = 0;
    let (mut derived, plans, unresolved_construction_targets) = loop {
        let derived = derive_up_before_down(world.types(), &mut input, calls_itself, &mut runtime_demand_evaluations);
        let (plans, requested, unresolved) =
            plan_callable_flows(world, &input, &derived.callable_flows, &derived.demand);
        callable_target_reads.extend(requested);
        let mut input_grew = false;
        // A callable's surfaces turn on the targets of the callables that
        // capture it, each built after it, and on what this executable asks of
        // itself, which only widens. So the targets settle from the last
        // callable built to the first.
        for plan in plans.iter().filter(|plan| plan.hears_its_targets()) {
            let targets = plan
                .first_class_edges
                .iter()
                .map(|edge| (edge.surface.clone(), edge.resolution.clone()))
                .collect::<Vec<_>>();
            let standing = input.current.construction_targets.entry(plan.value).or_default();
            if *standing != targets {
                *standing = targets;
                input_grew = true;
            }
        }
        let mut exact_targets = plans
            .iter()
            .flat_map(CallableFlowPlan::edges)
            .map(|edge| edge.resolution.clone())
            .collect::<Vec<_>>();
        exact_targets.sort_by(|left, right| left.semantic_cmp(right, world.types()));
        exact_targets.dedup();
        let heard = plans
            .iter()
            .filter(|plan| plan.hears_its_targets())
            .flat_map(CallableFlowPlan::edges)
            .map(|edge| edge.resolution.clone())
            .collect::<HashSet<_>>();
        if !calls_itself && heard.contains(executable) {
            calls_itself = true;
            input_grew = true;
        }
        for target in exact_targets {
            if target == *executable || !loaded_target_demands.insert(target.clone()) {
                continue;
            }
            let hears = heard.contains(&target);
            if let Some(demands) = answers.read(world, &mut uses, executable, &target) {
                input.current.target_inputs.insert(target, demands);
                input_grew |= hears;
            }
        }
        if input_grew {
            continue;
        }
        break (derived, plans, unresolved);
    };
    let derived_entries_walked = derived.entries_walked;
    let derived_demands_held = derived.demands_held;
    for key in &callable_target_reads {
        let fact = FactKey::CallableConstructionTargets(key.clone());
        uses.read(fact.clone());
        if unresolved_construction_targets.contains(key) {
            uses.wait(fact);
        }
    }
    for plan in plans.iter().filter(|plan| plan.asks_unseen_caller) {
        let asked = CallableConstructionKey {
            owner: executable.clone(),
            value: plan.value,
        };
        let fact = FactKey::UnseenCaller(asked.clone());
        uses.read(fact.clone());
        if world.unseen_caller(&asked).is_none() {
            uses.wait(fact);
        }
    }
    let (reads, waits) = uses.into_reads_waits(world);
    let waits = waits.into_iter().collect::<Vec<_>>();
    finish_callable_flows(plans, &mut derived.demand);
    let mut return_requests = 0;
    #[cfg(test)]
    let mut observed_return_contributions = Vec::new();
    let withheld = callsite_returns_reaching(&input.facts, &answers.unanswered);
    let (waits, contributions) = callees_in_answer_order(waits, &answers.unanswered, &withheld, |withheld| {
        let observed = call_return_demand_contributions(&input.facts, &derived.call_return_demands, withheld);
        #[cfg(test)]
        observed_return_contributions.clone_from(&observed);
        let retained = derived
            .demand
            .callable_flows
            .values()
            .flat_map(|flow| &flow.first_class_edges)
            .map(|edge| edge.resolution.clone());
        target_return_demand_contributions(&mut return_requests, observed, retained)
    });
    derived.demand.ground_callable_surfaces(world.types());
    #[cfg(test)]
    assert_eq!(
        world.types().identity_inventory(),
        identity_inventory,
        "one RuntimeDemand formula evaluation must not mint types or structural addresses"
    );
    #[cfg(test)]
    FORMULA_CAPTURE.with(|capture| {
        let mut capture = capture.borrow_mut();
        let Some(evaluations) = capture.as_mut() else {
            return;
        };
        let evaluation = RuntimeDemandFormulaEvaluation {
            member: executable.clone(),
            demand: derived.demand.clone(),
            observed_return_contributions,
            contributions: contributions.clone(),
        };
        if let Some(previous) = evaluations
            .iter_mut()
            .find(|previous| previous.member == evaluation.member)
        {
            *previous = evaluation;
        } else {
            evaluations.push(evaluation);
        }
    });
    let mut demand = derived.demand;
    let blocked = !waits.is_empty();
    assert!(
        blocked || answers.unanswered.is_empty(),
        "{executable:?} would conclude without an answer from {:?}",
        answers.unanswered
    );
    let mut incoming = HashMap::default();
    let mut receivers = HashMap::default();
    if has_owner {
        collect_callsite_input_sources(world, executable, &facts, &mut incoming);
        collect_call_result_receivers(executable, &facts, &mut receivers);
        if !blocked {
            collect_callable_capture_input_sources(executable, &demand, &mut incoming);
            collect_callable_return_receivers(executable, &demand, &mut receivers);
        }
    }
    if !blocked {
        receivers.entry(executable.clone()).or_default();
        for semantic_index in 0..executable.input_len(world.types()) {
            incoming
                .entry(InputSlot {
                    executable: executable.clone(),
                    semantic_index,
                })
                .or_default();
        }
    }
    let incoming_input_contributions = incoming
        .into_iter()
        .map(|(slot, sources)| (slot, IncomingInputSources::new(sources, world.types())))
        .collect();
    let return_receiver_contributions = receivers
        .into_iter()
        .map(|(callee, receivers)| (callee, ReturnReceivers::new(receivers, world.types())))
        .collect();
    let runtime_demand_input_contributions = if has_owner {
        contributions.into_iter().collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    let send_reads = if blocked || runtime_demand_input_contributions.is_empty() {
        HashMap::default()
    } else {
        send_reads_by_callee(
            &input.facts,
            &reads,
            runtime_demand_input_contributions.iter().map(|(callee, _)| callee),
        )
    };
    let standing_demands_kept = group.is_some()
        && !blocked
        && world
            .runtime_demand_inputs(executable)
            .is_some_and(|standing| ask_more(&mut demand.input_demands, standing));
    emit_runtime_demand_walk(
        tel,
        executable.activation.function,
        derived_entries_walked,
        derived_demands_held,
        derived.demands_merged,
        input.facts.sources_inspected.get(),
        return_requests,
        standing_demands_kept,
    );
    let inputs_changed = if blocked {
        world.extend_runtime_demand_inputs(executable.clone(), demand.input_demands.clone())
    } else {
        world.conclude_runtime_demand_inputs(executable.clone(), demand.input_demands.clone())
    };
    let (outputs, changed) = if blocked {
        (
            vec![self_inputs_fact.clone()],
            inputs_changed.then_some(self_inputs_fact).into_iter().collect(),
        )
    } else {
        let changed = world.define_runtime_demand(executable.clone(), Rc::new(demand));
        (
            vec![self_fact.clone(), self_inputs_fact.clone()],
            changed
                .then_some(self_fact)
                .into_iter()
                .chain(inputs_changed.then_some(self_inputs_fact))
                .collect(),
        )
    };
    Ok(JobEffects {
        ground_shifts: group.map(|run| run.shifts).unwrap_or_default(),
        runtime_demand_evaluations,
        send_reads,
        reads,
        outputs,
        changed,
        waits,
        runtime_demand_input_contributions,
        incoming_input_contributions,
        return_receiver_contributions,
        ..JobEffects::default()
    })
}

/// What the executable's callers have asked of its return so far; `ignore`
/// where nothing has been asked.
fn own_return_demand(world: &World, executable: &ExecutableKey) -> RuntimeDemand {
    world
        .runtime_demand_input(executable)
        .and_then(|asked| asked.return_demand.clone())
        .unwrap_or_else(RuntimeDemand::ignore)
}

/// The callees this run has no answer from yet.
#[derive(Default)]
struct CalleeAnswers {
    unanswered: HashSet<ExecutableKey>,
}

impl CalleeAnswers {
    /// A callee's answer as this run may use it. A partner, one already
    /// waiting on this executable, is one fixpoint with it: its present answer
    /// is read, however unfinished. Anyone else's answer is used only once it
    /// has concluded, and until then this run waits for it. The executable's
    /// own answer is never read here; it is derived in this run.
    fn read(
        &mut self,
        world: &World,
        uses: &mut UseCollector,
        executable: &ExecutableKey,
        callee: &ExecutableKey,
    ) -> Option<Vec<RuntimeDemand>> {
        if callee == executable {
            return None;
        }
        match uses.answer(world, FactKey::RuntimeDemandInputs(callee.clone())) {
            AnswerUse::Partner(_) | AnswerUse::Concluded(_) => {}
            AnswerUse::Wait(_) => {
                self.unanswered.insert(callee.clone());
                return None;
            }
        }
        world.runtime_demand_inputs(callee).map(<[RuntimeDemand]>::to_vec)
    }
}

/// Derives the executable's answers, its own input demands first. A call to
/// itself reads what this run has asked of such calls so far: nothing before
/// the first answer, and after it the join of every answer. The run stops at
/// the first answer that asks nothing more, and what it sends down and
/// publishes is what that last evaluation computed.
///
/// What was asked only climbs, so the run ends. An answer need not contain
/// the one before it: a reading of more lanes than
/// [`crate::compiler2::semantic::TUPLE_LANE_BUDGET`] is asked for `Whole`, and
/// a body asked for its argument whole may read only the argument's fields.
///
/// What was asked lives in `input` and so spans the whole run. When the
/// run's inputs grow -- a callee's answer is loaded, a construction target is
/// resolved -- and the derivation is entered again, it starts from what was
/// asked under the earlier inputs.
fn derive_up_before_down(
    types: &Types,
    input: &mut RuntimeDemandFormulaInput<'_>,
    calls_itself: bool,
    evaluations: &mut u64,
) -> DerivedExecutableDemand {
    loop {
        *evaluations += 1;
        let derived = derive_executable_runtime_demand(types, input);
        if !calls_itself {
            return derived;
        }
        let first_answer = !input.current.target_inputs.contains_key(input.member);
        let asked = input.current.target_inputs.entry(input.member.clone()).or_default();
        if !ask_more(asked, &derived.demand.input_demands) && !first_answer {
            return derived;
        }
    }
}

/// Joins one answer into what has been asked, and says whether that asks
/// more than before.
fn ask_more(asked: &mut Vec<RuntimeDemand>, answered: &[RuntimeDemand]) -> bool {
    asked.resize_with(asked.len().max(answered.len()), RuntimeDemand::ignore);
    let mut asks_more = false;
    for (asked, answered) in asked.iter_mut().zip(answered) {
        asks_more |= asked.widen_by(answered);
    }
    asks_more
}

/// What the demand sent to each callee stands on. How much of a callee's
/// result is needed depends on the answers of the callees that consume that
/// result, directly or through further calls, and on nothing any other callee
/// says; so every other callee's answer is left out. A result that reaches a
/// closure call has consumers this executable cannot name, and its send
/// stands on everything the run read.
fn send_reads_by_callee<'k>(
    facts: &RuntimeDemandFacts<'_>,
    reads: &[FactUse<FactKey>],
    callees: impl IntoIterator<Item = &'k ExecutableKey>,
) -> HashMap<ExecutableKey, Vec<FactUse<FactKey>>> {
    let consumers = result_consumers(facts);
    callees
        .into_iter()
        .map(|callee| {
            let reads = match consumers_behind(&consumers, callee) {
                Some(behind) => reads
                    .iter()
                    .filter(|read| match read.fact() {
                        FactKey::RuntimeDemandInputs(other) => !consumers.contains_key(other) || behind.contains(other),
                        _ => true,
                    })
                    .cloned()
                    .collect(),
                None => reads.to_vec(),
            };
            (callee.clone(), reads)
        })
        .collect()
}

/// Who consumes the result of a call to one local callee.
enum ResultConsumers {
    /// The local callees whose arguments that result reaches directly.
    Named(HashSet<ExecutableKey>),
    /// The result reaches a call whose callee is not statically known.
    Unnamed,
}

fn result_consumers(facts: &RuntimeDemandFacts<'_>) -> HashMap<ExecutableKey, ResultConsumers> {
    let targets_of = |callsite: &CallSiteId| {
        let need = facts
            .callsite_needs
            .get(callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        facts
            .callsites
            .get(callsite)
            .into_iter()
            .flat_map(move |summary| local_call_targets(summary, need))
    };
    let mut consumers = HashMap::<ExecutableKey, ResultConsumers>::default();
    for callsite in facts.callsites.keys() {
        for callee in targets_of(callsite) {
            consumers
                .entry(callee)
                .or_insert_with(|| ResultConsumers::Named(HashSet::default()));
        }
    }
    for (callsite, args) in facts.body.calls() {
        let names_consumers = targets_of(&callsite).next().is_some();
        for arg in args {
            for producer_site in callsite_returns_feeding(facts, arg.value) {
                for producer in targets_of(&producer_site) {
                    let entry = consumers
                        .entry(producer)
                        .or_insert_with(|| ResultConsumers::Named(HashSet::default()));
                    match entry {
                        ResultConsumers::Named(named) if names_consumers => named.extend(targets_of(&callsite)),
                        _ => *entry = ResultConsumers::Unnamed,
                    }
                }
            }
        }
    }
    consumers
}

/// The callees whose answers a call's result waits on: its consumers, the
/// consumers of their results, and so on. `None` when the chain reaches a
/// consumer this executable cannot name.
fn consumers_behind(
    consumers: &HashMap<ExecutableKey, ResultConsumers>,
    callee: &ExecutableKey,
) -> Option<HashSet<ExecutableKey>> {
    let mut behind = HashSet::default();
    let mut pending = vec![callee];
    while let Some(producer) = pending.pop() {
        match consumers.get(producer)? {
            ResultConsumers::Unnamed => return None,
            ResultConsumers::Named(named) => {
                for consumer in named {
                    if behind.insert(consumer.clone()) {
                        pending.push(consumer);
                    }
                }
            }
        }
    }
    Some(behind)
}

/// A callee answers only once it knows how much of its result is needed.
/// Callees whose demand is already known go first: this run sends them
/// demand and waits on them, while a callee it sent no demand to is waiting
/// on this run and takes its turn after them. When every unanswered callee's
/// result feeds another unanswered callee, no turn comes first: they are one
/// fixpoint, so each is sent the lower bound and the run waits on all of them
/// while they climb.
fn callees_in_answer_order(
    mut waits: Vec<FactUse<FactKey>>,
    unanswered: &HashSet<ExecutableKey>,
    withheld: &HashSet<CallSiteId>,
    mut requests: impl FnMut(&HashSet<CallSiteId>) -> HashMap<ExecutableKey, TargetDemandContribution>,
) -> (Vec<FactUse<FactKey>>, HashMap<ExecutableKey, TargetDemandContribution>) {
    let first = requests(withheld);
    if unanswered.is_empty() {
        return (waits, first);
    }
    let can_answer = |wait: &FactUse<FactKey>| match wait.fact() {
        FactKey::RuntimeDemandInputs(callee) if unanswered.contains(callee) => first.contains_key(callee),
        _ => true,
    };
    if waits.iter().any(can_answer) {
        waits.retain(can_answer);
        (waits, first)
    } else if withheld.is_empty() {
        (waits, first)
    } else {
        (waits, requests(&HashSet::default()))
    }
}

/// The callsites whose returned value reaches an argument of a call to a
/// callee that has not answered yet. How much of that result is needed
/// depends on the callee's answer, so the demand sent down to it waits too.
fn callsite_returns_reaching(
    facts: &RuntimeDemandFacts<'_>,
    unanswered: &HashSet<ExecutableKey>,
) -> HashSet<CallSiteId> {
    let mut awaiting = HashSet::default();
    if unanswered.is_empty() {
        return awaiting;
    }
    for (callsite, summary) in facts.callsites {
        let need = facts
            .callsite_needs
            .get(callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        if !local_call_targets(summary, need).any(|target| unanswered.contains(&target)) {
            continue;
        }
        for arg in facts.body.call_args(*callsite).into_iter().flatten() {
            awaiting.extend(callsite_returns_feeding(facts, arg.value));
        }
    }
    awaiting
}

/// A target receives the join of its calls' requests and the needs of
/// every first-class reference retained by the caller.
fn target_return_demand_contributions(
    return_requests: &mut u64,
    observed: impl IntoIterator<Item = (ExecutableKey, RuntimeDemand)>,
    retained: impl IntoIterator<Item = ExecutableKey>,
) -> HashMap<ExecutableKey, TargetDemandContribution> {
    let mut contributions = HashMap::<ExecutableKey, TargetDemandContribution>::default();
    let mut join = |target: ExecutableKey, demand: RuntimeDemand| {
        *return_requests += 1;
        let contribution = contributions.entry(target).or_default();
        match &mut contribution.return_demand {
            Some(current) => current.join_assign(&demand),
            None => contribution.return_demand = Some(demand),
        }
    };
    for (target, demand) in observed {
        join(target, demand);
    }
    for target in retained {
        let demand = RuntimeDemand::for_executable_need(target.need);
        join(target, demand);
    }
    contributions
}

#[derive(Debug, Clone)]
pub(super) struct CallableFlowBuilder {
    direct_surfaces: ValueMap<BTreeSet<CallableSurface>>,
    direct_targets: ValueMap<BTreeSet<CallableTarget>>,
    first_class_surfaces: ValueMap<BTreeSet<CallableSurface>>,
    first_class_targets: ValueMap<BTreeSet<CallableTarget>>,
}

static NO_SURFACES: BTreeSet<CallableSurface> = BTreeSet::new();
static NO_TARGETS: BTreeSet<CallableTarget> = BTreeSet::new();

impl CallableFlowBuilder {
    /// No flows yet, over a body that mints `value_count` values.
    pub(super) fn for_values(value_count: usize) -> Self {
        Self {
            direct_surfaces: ValueMap::for_values(value_count),
            direct_targets: ValueMap::for_values(value_count),
            first_class_surfaces: ValueMap::for_values(value_count),
            first_class_targets: ValueMap::for_values(value_count),
        }
    }

    fn direct_surfaces(&self, value: ValueId) -> &BTreeSet<CallableSurface> {
        self.direct_surfaces.get(&value).unwrap_or(&NO_SURFACES)
    }

    fn first_class_surfaces(&self, value: ValueId) -> &BTreeSet<CallableSurface> {
        self.first_class_surfaces.get(&value).unwrap_or(&NO_SURFACES)
    }

    fn direct_targets(&self, value: ValueId) -> &BTreeSet<CallableTarget> {
        self.direct_targets.get(&value).unwrap_or(&NO_TARGETS)
    }

    fn first_class_targets(&self, value: ValueId) -> &BTreeSet<CallableTarget> {
        self.first_class_targets.get(&value).unwrap_or(&NO_TARGETS)
    }

    fn record_direct_demand(&mut self, facts: &RuntimeDemandFacts<'_>, value: ValueId, demand: &RuntimeDemand) {
        self.record_direct_surfaces(facts, value, &demand.callable.unnamed);
        record_for_delivered_callables(facts, value, &mut self.direct_targets, &demand.callable.targets);
    }

    fn record_direct_surfaces(
        &mut self,
        facts: &RuntimeDemandFacts<'_>,
        value: ValueId,
        surfaces: &BTreeSet<CallableSurface>,
    ) {
        record_for_delivered_callables(facts, value, &mut self.direct_surfaces, surfaces);
    }

    fn record_first_class_demand(&mut self, facts: &RuntimeDemandFacts<'_>, value: ValueId, demand: &RuntimeDemand) {
        if demand.callable.is_first_class() {
            record_for_delivered_callables(facts, value, &mut self.first_class_surfaces, &demand.callable.unnamed);
            record_for_delivered_callables(facts, value, &mut self.first_class_targets, &demand.callable.targets);
        }
    }
}

/// Adds `items` to the entry of every callable-producing value that `value`
/// is, or is joined from through delivered local values.
fn record_for_delivered_callables<T: Clone + Ord>(
    facts: &RuntimeDemandFacts<'_>,
    value: ValueId,
    recorded: &mut ValueMap<BTreeSet<T>>,
    items: &BTreeSet<T>,
) {
    if items.is_empty() {
        return;
    }
    let mut seen = ValueSet::for_values(facts.body.value_count());
    let mut pending = PendingValues::from_elem(value, 1);
    while let Some(value) = pending.pop() {
        if !seen.mark(value) {
            continue;
        }
        if facts.callable_origin(value).is_some() {
            recorded.entry(value).or_default().extend(items.iter().cloned());
        }
        let joined_sources = facts
            .delivered_value_joins
            .get(&value)
            .into_iter()
            .flat_map(|join| &join.sources);
        pending.extend(joined_sources.filter_map(|source| match source {
            DeliveredValueSource::LocalValue(source) => Some(*source),
            _ => None,
        }));
    }
}

impl<'a> RuntimeDemandFormulaInput<'a> {
    fn new(
        member: &'a ExecutableKey,
        facts: &'a ExecutableFacts,
        type_projections: &'a HashMap<Ty, Rc<super::super::semantic::RuntimeDemandTypeProjection>>,
        own_return_demand: RuntimeDemand,
        target_inputs: HashMap<ExecutableKey, Vec<RuntimeDemand>>,
        joined_inputs: &'a [Ty],
    ) -> Self {
        Self {
            joined_inputs,
            current: RuntimeDemandFormulaSnapshot::new(member.clone(), own_return_demand, target_inputs),
            member,
            facts: facts.runtime_demand_facts(type_projections),
        }
    }
}

impl RuntimeDemandFormulaSnapshot {
    pub(super) fn new(
        member: ExecutableKey,
        own_return_demand: RuntimeDemand,
        target_inputs: HashMap<ExecutableKey, Vec<RuntimeDemand>>,
    ) -> Self {
        Self {
            member,
            own_return_demand,
            target_inputs,
            construction_targets: HashMap::default(),
        }
    }
}

/// The edge of a callable entered at `surface` to the body `activation` keys.
fn construction_flow_edge(
    capture_len: usize,
    surface: &CallableSurface,
    activation: &ActivationKey,
) -> CallableFlowEdge {
    CallableFlowEdge {
        surface: surface.clone(),
        resolution: ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::Value,
        },
        capture_semantic_inputs: (0..capture_len).collect(),
        surface_semantic_inputs: (capture_len..capture_len + surface.inputs.len()).collect(),
    }
}

/// The body a call already names for a callable it enters at `surface`.
fn body_named_at<'a>(
    types: &Types,
    named: &'a [CallableFlowEdge],
    surface: &CallableSurface,
) -> Option<&'a ActivationKey> {
    named
        .iter()
        .filter(|edge| edge.surface == *surface)
        .map(|edge| &edge.resolution.activation)
        .min_by(|left, right| left.semantic_cmp(right, types))
}

fn collect_callsite_input_sources(
    world: &World,
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
    contribution: &mut HashMap<InputSlot, HashSet<IncomingInputSource>>,
) {
    for (callsite, summary) in &facts.callsites {
        let Some(args) = facts.body.call_args(*callsite) else {
            continue;
        };
        let Some(mode) = facts.body.call_input_mode(*callsite) else {
            continue;
        };
        let need = facts
            .callsite_needs
            .get(callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        for target in &summary.targets {
            let Some(callee) = target.runtime_executable(need) else {
                continue;
            };
            for (index, arg) in args.iter().enumerate() {
                let Some(semantic_index) = mode.semantic_index(callee.input_len(world.types()), args.len(), index)
                else {
                    continue;
                };
                contribution
                    .entry(InputSlot {
                        executable: callee.clone(),
                        semantic_index,
                    })
                    .or_default()
                    .insert(IncomingInputSource {
                        producer: executable.clone(),
                        value: arg.value,
                        role: IncomingInputRole::CallArgument,
                    });
            }
        }
    }
}

fn collect_callable_capture_input_sources(
    executable: &ExecutableKey,
    demand: &ExecutableRuntimeDemand,
    contribution: &mut HashMap<InputSlot, HashSet<IncomingInputSource>>,
) {
    for (flow_value, flow) in &demand.callable_flows {
        for edge in flow.direct_edges.iter().chain(&flow.first_class_edges) {
            for (capture_index, (&semantic_index, value)) in edge
                .capture_semantic_inputs
                .iter()
                .zip(flow.captures.iter().copied())
                .enumerate()
            {
                contribution
                    .entry(InputSlot {
                        executable: edge.resolution.clone(),
                        semantic_index,
                    })
                    .or_default()
                    .insert(IncomingInputSource {
                        producer: executable.clone(),
                        value,
                        role: IncomingInputRole::CallableCapture {
                            construction: flow_value,
                            capture_index,
                        },
                    });
            }
        }
    }
}

/// Each call this executable makes gets what its targets return.
fn collect_call_result_receivers(
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
    receivers: &mut HashMap<ExecutableKey, HashSet<ReturnReceiver>>,
) {
    for (callsite, summary) in &facts.callsites {
        let Some(result) = facts.body.call_result(*callsite) else {
            continue;
        };
        let need = facts
            .callsite_needs
            .get(callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        for callee in local_call_targets(summary, need) {
            receivers.entry(callee).or_default().insert(ReturnReceiver {
                executable: executable.clone(),
                value: result,
            });
        }
    }
}

/// Whoever calls a callable this executable builds gets what its entries
/// return. A call that names its target records itself; these are the entries
/// a call reaches only through the callable.
fn collect_callable_return_receivers(
    executable: &ExecutableKey,
    demand: &ExecutableRuntimeDemand,
    receivers: &mut HashMap<ExecutableKey, HashSet<ReturnReceiver>>,
) {
    for (value, flow) in &demand.callable_flows {
        for edge in &flow.first_class_edges {
            receivers
                .entry(edge.resolution.clone())
                .or_default()
                .insert(ReturnReceiver {
                    executable: executable.clone(),
                    value,
                });
        }
    }
}

fn direct_local_targets(facts: &ExecutableFacts) -> HashSet<ExecutableKey> {
    let mut targets = HashSet::default();
    for (callsite, summary) in &facts.callsites {
        let need = facts
            .callsite_needs
            .get(callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        targets.extend(local_call_targets(summary, need));
    }
    targets
}

fn call_return_demand_contributions(
    facts: &RuntimeDemandFacts<'_>,
    observed_returns: &HashMap<CallSiteId, RuntimeDemand>,
    returns_awaiting_answers: &HashSet<CallSiteId>,
) -> Vec<(ExecutableKey, RuntimeDemand)> {
    // A caller's contribution names EVERY local callee it calls, including the
    // ones whose return it discards -- so the iteration is over the static call
    // graph (`facts.callsites`), not the lossy `observed_returns` (which omits a
    // callsite entirely once its demand collapses to `ignore`). A discarded
    // callee contributes the bottom `ignore` demand: a distinct cell from "no
    // caller has named this callee at all". Both absence and an explicit
    // discarded-callee contribution are bottom demand; publisher identity is
    // retained only where exact replacement and retraction need it.
    let mut out = Vec::new();
    for (callsite, summary) in facts.callsites {
        if returns_awaiting_answers.contains(callsite) {
            continue;
        }
        let need = facts
            .callsite_needs
            .get(callsite)
            .copied()
            .unwrap_or(ExecutableNeed::Value);
        let discarded;
        let observed = match observed_returns.get(callsite) {
            Some(observed) => observed,
            None => {
                discarded = RuntimeDemand::ignore();
                &discarded
            }
        };
        let delivered = match need {
            // Destination-passing delivery writes fields into the caller frame,
            // so its slots are retained even when a field is ignored.
            ExecutableNeed::TupleFields(_) => tuple_return_demand_for_observed_need(need, observed),
            ExecutableNeed::Value => observed.clone(),
            // Nothing comes back: the callee writes its result into the field.
            ExecutableNeed::Into(_) => RuntimeDemand::ignore(),
        };
        for target in local_call_targets(summary, need) {
            out.push((target, delivered.clone()));
        }
    }
    out
}

/// Destination-passing keeps every slot the need declares, so the shape half
/// is settled before the observation arrives. What the observation still
/// carries is each field's callable obligation, and reading it against the
/// need's arity is what `field_prefix` is for: fields the observation never
/// named pad with `ignore`, fields past the arity describe a tuple this need
/// is not and drop.
fn tuple_return_demand_for_observed_need(need: ExecutableNeed, observed: &RuntimeDemand) -> RuntimeDemand {
    let mut delivered = RuntimeDemand::for_executable_need(need);
    if let ShapeDemand::TupleFields(delivered_fields) = &mut delivered.shape
        && let Some(observed_fields) = observed.shape.field_prefix(delivered_fields.len())
    {
        for (delivered_field, observed_field) in delivered_fields.iter_mut().zip(observed_fields) {
            delivered_field.join_assign(&observed_field);
        }
    }
    delivered.callable.join_assign(&observed.callable);
    delivered
}

fn plan_callable_flows(
    world: &World,
    input: &RuntimeDemandFormulaInput,
    callable_flows: &CallableFlowBuilder,
    demand: &ExecutableRuntimeDemand,
) -> (
    Vec<CallableFlowPlan>,
    HashSet<CallableConstructionTargetsKey>,
    HashSet<CallableConstructionTargetsKey>,
) {
    let executable = input.member;
    let facts = &input.facts;
    let mut plans = Vec::new();
    let mut requested = HashSet::default();
    let mut unresolved = HashSet::default();
    for (value, producer) in facts.callable_origins() {
        let Some(value_demand) = demand.value_demands.get(&value) else {
            continue;
        };
        if !value_demand.is_callable() {
            continue;
        }
        let types = world.types();
        let edges_of =
            |targets| callable_flow_edges_for_targets(types, executable, facts, producer.function, value, targets);
        let direct_edges = edges_of(callable_flows.direct_targets(value));
        let mut direct_surfaces = callable_flows.direct_surfaces(value).clone();
        direct_surfaces.extend(direct_edges.iter().map(|edge| edge.surface.clone()));
        let mut named_surfaces = callable_flows.first_class_surfaces(value).clone();
        let named_edges = edges_of(callable_flows.first_class_targets(value));
        named_surfaces.extend(named_edges.iter().map(|edge| edge.surface.clone()));
        let producer_arity = world.function_arity(producer.function);
        // A call of n arguments raises at the call when the callable takes another
        // number, so such a surface never reaches this producer, nor stands
        // in for the surfaces that do.
        let takes_producer_arity = |surface: &&CallableSurface| surface.inputs.len() == producer_arity;
        named_surfaces.retain(|surface| takes_producer_arity(&surface));
        let asks_unseen_caller = named_surfaces
            .iter()
            .any(|surface| types.key_has_open_vars(&surface.inputs));
        if asks_unseen_caller {
            let asked = CallableConstructionKey {
                owner: executable.clone(),
                value,
            };
            let any = facts.demand_types.any;
            named_surfaces = match world.unseen_caller(&asked) {
                Some(UnseenCaller::OnlyInView(calls)) if calls.is_empty() => named_surfaces,
                Some(UnseenCaller::OnlyInView(calls)) => named_surfaces
                    .iter()
                    .filter(|surface| !types.key_has_open_vars(&surface.inputs))
                    .chain(calls.iter().filter(takes_producer_arity))
                    .map(|surface| entered_at(types, any, surface))
                    .collect(),
                Some(UnseenCaller::MayEnter) => named_surfaces
                    .iter()
                    .map(|surface| entered_at(types, any, surface))
                    .collect(),
                // The surfaces left out come back with the answer.
                None => named_surfaces
                    .into_iter()
                    .filter(|surface| !types.key_has_open_vars(&surface.inputs))
                    .collect(),
            };
        }
        let mut first_class_surfaces = ground_dispatch_surfaces(types, named_surfaces);
        let capture_len = producer.captures.len();
        // A callable entered at one surface enters the body its caller names.
        // Which bodies several surfaces amount to is asked of them together.
        let sole_body = match first_class_surfaces.len() {
            1 => first_class_surfaces
                .first()
                .and_then(|surface| Some((surface, body_named_at(types, &named_edges, surface)?))),
            _ => None,
        };
        let first_class_edges = if first_class_surfaces.is_empty() {
            Vec::new()
        } else if let Some((surface, activation)) = sole_body {
            vec![construction_flow_edge(capture_len, surface, activation)]
        } else {
            let key = CallableConstructionTargetsKey::new(
                types,
                executable.clone(),
                value,
                first_class_surfaces.iter().cloned(),
            );
            let targets = world.callable_construction_targets(&key);
            if targets.is_none() {
                unresolved.insert(key.clone());
            }
            requested.insert(key);
            targets
                .unwrap_or_default()
                .iter()
                .map(|target| {
                    let activation =
                        body_named_at(types, &named_edges, &target.surface).unwrap_or(&target.resolution.activation);
                    construction_flow_edge(capture_len, &target.surface, activation)
                })
                .collect()
        };
        if !first_class_edges.is_empty() {
            first_class_surfaces = first_class_edges.iter().map(|edge| edge.surface.clone()).collect();
        }
        plans.push(CallableFlowPlan {
            value,
            producer: producer.clone(),
            direct_surfaces,
            direct_edges,
            first_class_surfaces,
            first_class_edges,
            asks_unseen_caller,
            opaque: value_demand.callable.opaque,
            escape: value_demand.callable.escape,
        });
    }
    (plans, requested, unresolved)
}

/// Whether a version of a function built at `inputs`, its captures and then
/// `arity` arguments, takes a closure holding `captures`.
pub(super) fn takes_captures(types: &Types, captures: &[Ty], inputs: &[Ty], arity: usize) -> bool {
    inputs.len() == captures.len() + arity
        && inputs
            .iter()
            .zip(captures)
            .all(|(input, capture)| types.is_subtype(capture, input))
}

/// `surface` with a type for every parameter. One still open is one whose
/// caller may pass anything, so it is `any`.
fn entered_at(types: &Types, any: Ty, surface: &CallableSurface) -> CallableSurface {
    CallableSurface {
        inputs: surface
            .inputs
            .iter()
            .map(|&input| if types.has_open_vars(&input) { any } else { input })
            .collect(),
    }
}

/// The edges from the callable `value` builds to the targets it can reach.
///
/// A target names the capture types its caller holds, and a caller that two
/// closures of one function reach holds the join of theirs. So a closure reaches
/// every target whose capture types contain its own, not only the targets that
/// name exactly its own.
fn callable_flow_edges_for_targets(
    types: &Types,
    executable: &ExecutableKey,
    facts: &RuntimeDemandFacts<'_>,
    function: FunctionId,
    value: ValueId,
    targets: &BTreeSet<CallableTarget>,
) -> Vec<CallableFlowEdge> {
    if targets.is_empty() {
        return Vec::new();
    }
    let Some(capture_tys) = facts.folded_capture_types.get(&value) else {
        return Vec::new();
    };
    let captures_len = capture_tys.len();
    let mut edges = targets
        .iter()
        .filter(|target| target.activation.root == executable.activation.root && target.activation.function == function)
        .filter(|target| {
            takes_captures(
                types,
                capture_tys,
                &target.activation_inputs,
                target.surface.inputs.len(),
            )
        })
        .map(|target| CallableFlowEdge {
            surface: target.surface.clone(),
            resolution: ExecutableKey {
                activation: target.activation.clone(),
                need: target.need,
            },
            capture_semantic_inputs: (0..captures_len).collect(),
            surface_semantic_inputs: (captures_len..captures_len + target.surface.inputs.len()).collect(),
        })
        .collect::<Vec<_>>();
    // `targets` is a `BTreeSet<CallableTarget>` ordered by interned-`Ty` id, so
    // walking it leaks the interner's mint order (the agenda's) into this
    // executable's stored `direct_edges` and every artifact rendered from them.
    // Order by what each surface says, the same typed activation key the first-class
    // edges use, so the direct half is canonical for the same reason and by the
    // same authority (fz-kdt.108).
    edges.sort_by(|a, b| types.cmp_activation_tys(&a.surface.inputs, &b.surface.inputs));
    edges
}

fn local_call_targets(summary: &SettledCallSite, need: ExecutableNeed) -> impl Iterator<Item = ExecutableKey> + '_ {
    summary
        .targets
        .iter()
        .filter_map(move |target| target.runtime_executable(need))
}

/// Joins a clause's use of an input into the demand on it, by the input's
/// settled type where the activation has one.
fn join_input_demand(
    facts: &RuntimeDemandFacts<'_>,
    slot: &mut RuntimeDemand,
    demand: &RuntimeDemand,
    ty: Option<&Ty>,
) {
    match ty {
        Some(&ty) => facts.join_input_demand(slot, demand, ty),
        None => slot.join_assign(demand),
    }
}

/// Reads every input's demand against the type that input position carries: a
/// clause narrows its parameter, so the input position is the one place an
/// input's whole type is seen. A body reads the activation's joined input
/// types; an extern reads its key columns, which its wire signature fixes.
fn read_input_demands_against(facts: &RuntimeDemandFacts<'_>, input_demands: &mut [RuntimeDemand], input_tys: &[Ty]) {
    for (slot, &ty) in input_demands.iter_mut().zip(input_tys) {
        facts.read_against_type(slot, ty);
    }
}

/// How many distinct (entry, outgoing demand) pairs this walk actually
/// visited. A join reached again with a demand the walk table already
/// answered costs nothing further, so this count grows with the entries the
/// body contains rather than with the number of paths that reach them.
/// `demands_held` counts the demands those entries' answers hold: what each
/// asks of values outside itself.
/// `demands_merged` counts individual demands combined from incoming maps.
/// `sources_inspected` counts the steps and tails examined to find where a
/// value comes from or whether it is called: one per value asked.
/// `return_requests` counts requests folded into per-callee return demands,
/// including repeated requests for the same target.
fn emit_runtime_demand_walk(
    tel: &impl Telemetry,
    function: FunctionId,
    entries_walked: EntriesWalked,
    demands_held: u64,
    demands_merged: u64,
    sources_inspected: u64,
    return_requests: u64,
    standing_demands_kept: bool,
) {
    let mut measurements = crate::measurements! {
        entries_walked: entries_walked.count(),
        demands_held: demands_held,
        demands_merged: demands_merged,
        sources_inspected: sources_inspected,
        return_requests: return_requests,
    };
    if standing_demands_kept {
        measurements.0.push(("standing_demands_kept", 1_u64.into()));
    }
    tel.dispatch(
        &["fz", "compiler2", "runtime_demand", "walk"],
        &measurements,
        &crate::metadata! { function_id: u64::from(function.as_u32()) },
    );
}

fn derive_executable_runtime_demand(types: &Types, input: &RuntimeDemandFormulaInput) -> DerivedExecutableDemand {
    let executable = &input.member;
    let facts = &input.facts;
    let demands = &input.current;
    let value_count = facts.body.value_count();
    let mut callable_flows = CallableFlowBuilder::for_values(value_count);
    let mut out = ExecutableRuntimeDemand {
        callable_activation_inputs: facts.callable_activation_inputs.to_vec(),
        return_demand: demands.own_return_demand.clone(),
        input_demands: vec![RuntimeDemand::ignore(); executable.input_len(types)],
        ..ExecutableRuntimeDemand::for_values(value_count)
    };
    let mut call_return_demands = HashMap::default();

    if let Some(signature) = facts.extern_wire {
        let key_inputs = executable
            .activation
            .type_inputs(types)
            .expect("an extern is never a call cycle's member, so its key states every type");
        out.input_demands = key_inputs
            .iter()
            .enumerate()
            .map(|(index, ty)| {
                signature
                    .params
                    .get(index)
                    .map(|wire| extern_param_demand(*wire, signature.projects))
                    .unwrap_or_else(|| facts.boundary_demand(*ty))
            })
            .collect();
        read_input_demands_against(facts, &mut out.input_demands, key_inputs);
        return DerivedExecutableDemand {
            demand: out,
            call_return_demands,
            callable_flows: CallableFlowBuilder::for_values(value_count),
            entries_walked: EntriesWalked::default(),
            demands_held: 0,
            demands_merged: 0,
        };
    }
    let LoweredBody::Clauses { clauses, entries, .. } = &facts.body;

    let walked_clauses = facts.reachable_clauses.iter().copied();
    let mut walks = EntryDemandWalkTable::new(facts.body.value_count());
    let mut entries_walked = EntriesWalked::default();
    for clause_id in walked_clauses {
        let clause = &clauses[clause_id as usize];
        let mut live = walk_entries(
            &mut DemandWalk {
                types,
                entries: entries.as_slice(),
                outgoing_demand: &demands.own_return_demand,
                facts,
                demands,
                out: &mut out,
                call_return_demands: &mut call_return_demands,
                callable_flows: &mut callable_flows,
                walks: &mut walks,
            },
            DemandArg::Clause(clause.entry),
            &mut entries_walked,
        )
        .unwrap_or_else(|never| match never {});
        for param in &clause.params {
            note_clause_param_read(facts, &mut out, *param, &live);
        }
        let entry_plan = facts.body.decision_plan(SubjectOwner::Clause(clause_id));
        for argument in &clause.arguments {
            let read = live.remove(&argument.parameter).unwrap_or_else(RuntimeDemand::ignore);
            let (ordinal, demand) = input_demand_through_subject(entry_plan, argument.subject, read);
            note_live_demand(facts, &mut out, &mut live, clause.params[ordinal as usize], demand);
        }
        for (index, param) in clause.params.iter().enumerate() {
            if let Some(demand) = live.remove(param) {
                join_input_demand(
                    facts,
                    &mut out.input_demands[index],
                    &demand.handed_on(),
                    input.joined_inputs.get(index),
                );
            }
        }
    }

    for (semantic_index, dispatch_demand) in facts.entry_dispatch_demand.iter().enumerate() {
        if !dispatch_demand.asks_anything() {
            continue;
        }
        let Some(&ty) = input.joined_inputs.get(semantic_index) else {
            continue;
        };
        let demand = facts.dispatch_demand(ty);
        out.input_demands[semantic_index].join_assign(&demand);
    }

    read_input_demands_against(facts, &mut out.input_demands, input.joined_inputs);

    DerivedExecutableDemand {
        demand: out,
        call_return_demands,
        callable_flows,
        entries_walked,
        demands_held: walks.demands_held,
        demands_merged: walks.demands_merged,
    }
}

/// What an extern asks of an argument: a `binary_cursor` is read from a position, so a
/// cursor will do, an extern that declares `projects:` reads that one property of
/// it, and every other wire type takes the value whole.
fn extern_param_demand(wire: ExternTy, projects: Option<ProjectedProperty>) -> RuntimeDemand {
    match (wire, projects) {
        (ExternTy::BinaryCursor, _) => RuntimeDemand::matched(),
        (_, Some(property)) => RuntimeDemand::projected(property),
        _ => RuntimeDemand::whole(),
    }
}

/// What each entry of one executable demands of values outside it, given
/// `outgoing_demand`, the demand on the executable's own return.
struct DemandWalk<'a, 'f> {
    types: &'a Types,
    entries: &'a [LoweredEntry],
    outgoing_demand: &'a RuntimeDemand,
    facts: &'a RuntimeDemandFacts<'f>,
    demands: &'a RuntimeDemandFormulaSnapshot,
    out: &'a mut ExecutableRuntimeDemand,
    call_return_demands: &'a mut HashMap<CallSiteId, RuntimeDemand>,
    callable_flows: &'a mut CallableFlowBuilder,
    walks: &'a mut EntryDemandWalkTable,
}

/// How the demand walk enters an entry.
enum DemandArg {
    /// A clause's own entry: what it demands of every value it reads.
    Clause(ControlEntryId),
    /// An entry another entry enters: what it demands of values outside
    /// itself, its input and captures among them.
    Entered(ControlEntryId),
}

/// An entry part-way through the demand walk.
struct DemandVisit {
    entry: ControlEntryId,
    /// Whether its answer is what it demands outside itself, which the walk
    /// table records.
    entered: bool,
    live: LiveDemands,
    /// How many entries it has entered.
    walked: usize,
    tail_call_return: Option<(CallSiteId, ValueId)>,
}

impl DemandVisit {
    fn enter(mut self, target: ControlEntryId) -> Resumed<Self, DemandArg, LiveDemands> {
        self.walked += 1;
        Resumed::Enter(self, DemandArg::Entered(target))
    }
}

impl EntryWalk for DemandWalk<'_, '_> {
    type Arg = DemandArg;
    type Answer = LiveDemands;
    type Visit = DemandVisit;
    type Stop = std::convert::Infallible;

    fn enter(&mut self, arg: DemandArg) -> EnterResult<Self> {
        let (entry, entered) = match arg {
            DemandArg::Clause(entry) => (entry, false),
            DemandArg::Entered(entry) => {
                // What this join answers depends only on the entry and the
                // demand flowing out of it. A join reached again with the same
                // outgoing demand answers with the external demands it already
                // recorded -- walking it again would record nothing new (every
                // recorder below joins by union), so the second arrival just
                // takes the stored answer.
                if let Some(cached) = self.walks.get(&(entry, self.outgoing_demand.clone())) {
                    return Ok(Entered::Answered(cached.clone()));
                }
                (entry, true)
            }
        };
        Ok(Entered::Walking(DemandVisit {
            entry,
            entered,
            live: LiveDemands::new(),
            walked: 0,
            tail_call_return: None,
        }))
    }

    fn resume(&mut self, mut visit: DemandVisit, answered: Option<LiveDemands>) -> ResumeResult<Self> {
        let entries = self.entries;
        let (steps, tail) = as_run(&entries[visit.entry.as_u32() as usize], self.facts.reaches(visit.entry));
        match tail {
            LoweredTail::Value { value, dest } => {
                visit.live = match self.delivery(dest, answered, *value, None) {
                    Ok(live) => live,
                    Err(target) => return Ok(visit.enter(target)),
                };
            }
            LoweredTail::DirectCall {
                value,
                callsite,
                callee,
                args,
                dest,
            } => {
                visit.live = match self.delivery(dest, answered, *value, Some(*callsite)) {
                    Ok(live) => live,
                    Err(target) => return Ok(visit.enter(target)),
                };
                self.direct_call(&mut visit.live, *callsite, callee, args);
                visit.tail_call_return = Some((*callsite, *value));
            }
            LoweredTail::ClosureCall {
                value,
                callsite,
                callee,
                args,
                dest,
                ..
            } => {
                visit.live = match self.delivery(dest, answered, *value, Some(*callsite)) {
                    Ok(live) => live,
                    Err(target) => return Ok(visit.enter(target)),
                };
                self.closure_call(&mut visit.live, *callsite, *callee, args);
                visit.tail_call_return = Some((*callsite, *value));
            }
            tail => {
                if let Some(external_demands) = answered {
                    self.walks.demands_merged += merge_live_demands(&mut visit.live, external_demands);
                }
                if visit.walked == 0 {
                    self.before_branches(tail, &mut visit.live);
                }
                if let LoweredTail::Receive(receive) = tail
                    && visit.walked == receive.outcomes.len()
                    && let Some(after) = &receive.after
                {
                    note_live_demand(
                        self.facts,
                        self.out,
                        &mut visit.live,
                        after.timeout,
                        RuntimeDemand::whole(),
                    );
                }
                if let Some(target) = tail.branch(visit.walked) {
                    return Ok(visit.enter(target));
                }
                self.after_branches(tail, &mut visit.live);
            }
        }
        let live = self.finish_live(steps, visit.live, visit.tail_call_return);
        Ok(Resumed::Answered(match visit.entered {
            true => self.finish_entered(visit.entry, live),
            false => live,
        }))
    }
}

impl<'a> DemandWalk<'a, '_> {
    /// A value or call has one successor. Its answer is the live map for
    /// this path. The result can already be read independently below the
    /// delivery, so its boundary demand joins the one carried back.
    fn delivery(
        &mut self,
        dest: &ControlDestination,
        answered: Option<LiveDemands>,
        value: ValueId,
        callsite: Option<CallSiteId>,
    ) -> Result<LiveDemands, ControlEntryId> {
        let (boundary, mut live) = match dest {
            ControlDestination::Return => (self.outgoing_demand.clone(), LiveDemands::new()),
            ControlDestination::Deliver(target) => {
                let mut live = answered.ok_or(*target)?;
                let delivered = self.entries[target.as_u32() as usize]
                    .origin
                    .input_value()
                    .expect("delivered control edges should target a resume entry");
                (live.remove(&delivered).unwrap_or_else(RuntimeDemand::ignore), live)
            }
        };
        let demand = boundary_value_flow_demand(self.facts, self.callable_flows, value, boundary);
        if let Some(site) = callsite {
            record_call_return_demand(self.call_return_demands, site, demand.clone());
        }
        note_live_demand(self.facts, self.out, &mut live, value, demand);
        Ok(live)
    }

    /// What a direct call demands of its arguments and of the module value
    /// it names.
    fn direct_call(&mut self, live: &mut LiveDemands, callsite: CallSiteId, callee: &DirectCallee, args: &[CallArg]) {
        let facts = self.facts;
        let arg_demands = direct_call_arg_demands(self.types, callsite, args, facts, self.demands, self.callable_flows);
        record_call_arg_demands(self.out, callsite, arg_demands.as_slice());
        for (arg, demand) in args.iter().zip(arg_demands) {
            note_live_demand(facts, self.out, live, arg.value, demand);
        }
        if let Some(module) = callee.module_value()
            && facts.callsite_reads_its_module(callsite)
        {
            let ty = facts.value_type(module);
            let asked = boundary_value_flow_demand_at(
                facts,
                self.callable_flows,
                module,
                Cow::Owned(facts.dispatch_demand(ty)),
                ty,
            );
            note_live_demand(facts, self.out, live, module, asked.into_owned());
        }
        if let Some(module) = callee.module_value()
            && facts
                .callsites
                .get(&callsite)
                .is_some_and(SettledCallSite::may_be_undefined)
        {
            let shown = facts.boundary_demand(facts.value_type(module));
            note_live_demand(
                facts,
                self.out,
                live,
                module,
                boundary_value_demand(facts, module, shown),
            );
        }
    }

    /// What a closure call demands of its callee and its arguments.
    fn closure_call(&mut self, live: &mut LiveDemands, callsite: CallSiteId, callee: ValueId, args: &[CallArg]) {
        let facts = self.facts;
        let check = facts.value_types.get(&callee).map_or(CalleeCheck::KindAndArity, |ty| {
            callee_check(self.types, *ty, args.len())
        });
        let callee_callable = closure_callee_demand(
            self.types,
            facts,
            args,
            facts.callsites.get(&callsite),
            check,
            facts
                .callsite_needs
                .get(&callsite)
                .copied()
                .unwrap_or(ExecutableNeed::Value),
        );
        let callee_demand = RuntimeDemand::callable(callee_callable);
        self.callable_flows.record_direct_demand(facts, callee, &callee_demand);
        record_first_class_boundary_demand(facts, self.callable_flows, callee, &callee_demand, None);
        note_live_demand(facts, self.out, live, callee, callee_demand);
        let arg_demands =
            closure_call_arg_demands(self.types, callsite, args, facts, self.demands, self.callable_flows);
        record_call_arg_demands(self.out, callsite, arg_demands.as_slice());
        for (arg, demand) in args.iter().zip(arg_demands) {
            note_live_demand(facts, self.out, live, arg.value, demand);
        }
    }

    /// What a branching tail demands before it enters its first entry: an
    /// `if` its condition, a decision and a receive their bindings.
    fn before_branches(&mut self, tail: &LoweredTail, live: &mut LiveDemands) {
        let bindings = match tail {
            LoweredTail::If { cond, .. } => {
                note_live_demand(self.facts, self.out, live, *cond, RuntimeDemand::whole());
                return;
            }
            LoweredTail::Dispatch { bindings, .. } => bindings,
            LoweredTail::Receive(receive) => &receive.bindings,
            _ => return,
        };
        for value in bindings.pinned.iter().chain(bindings.prepared.iter()) {
            note_live_demand(self.facts, self.out, live, *value, RuntimeDemand::whole());
        }
    }

    /// What a branching tail demands once every entry it enters has answered:
    /// a decision of its inputs, through what its arms read of the
    /// parameters it hands them; a receive records what its outcomes read of
    /// the captures they share.
    fn after_branches(&mut self, tail: &LoweredTail, live: &mut LiveDemands) {
        let facts = self.facts;
        match tail {
            LoweredTail::Dispatch { inputs, dispatch, .. } => {
                let walks = &*self.walks;
                let callable_flows = &mut *self.callable_flows;
                let input_demands = inline_dispatch_input_demands(
                    dispatch,
                    |parameter| handed_to_arm_demand(facts, callable_flows, parameter, walks.parameter(parameter)),
                    |ordinal, slot, demand| facts.join_input_demand(slot, demand, facts.value_type(inputs[ordinal])),
                );
                for (input, demand) in inputs.iter().zip(input_demands) {
                    note_live_demand(facts, self.out, live, *input, demand.handed_on());
                }
            }
            LoweredTail::Receive(receive) => {
                for target in receive
                    .outcomes
                    .iter()
                    .map(|edge| edge.target)
                    .chain(receive.after.iter().map(|after| after.entry))
                {
                    let captures = &self.entries[target.as_u32() as usize].captures;
                    let slots = entry_capture_slots(self.out, target, captures.len());
                    for (capture, slot) in captures.iter().zip(slots) {
                        if let Some(demand) = live.get(&capture.value()) {
                            slot.join_assign(demand);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// What an entry demands of every value it reads, once its tail has: its
    /// steps, read backwards, turn demands on the values they define into
    /// demands on the values they read.
    fn finish_live(
        &mut self,
        steps: &[LoweredStep],
        mut live: LiveDemands,
        tail_call_return: Option<(CallSiteId, ValueId)>,
    ) -> LiveDemands {
        propagate_steps_reverse(
            self.types,
            steps,
            &mut live,
            self.facts,
            self.demands,
            self.out,
            self.callable_flows,
        );
        if let Some((callsite, value)) = tail_call_return {
            live.remove(&value);
            if let Some(demand) = self.out.value_demands.get(&value).cloned() {
                record_call_return_demand(self.call_return_demands, callsite, demand);
            }
        }
        live
    }

    /// What an entered entry demands of values outside it: its input and its
    /// captures join what it reads of enclosing entries, and its parameters
    /// do not. The walk table records the answer.
    fn finish_entered(&mut self, entry_id: ControlEntryId, mut live: LiveDemands) -> LiveDemands {
        let facts = self.facts;
        let entry = &self.entries[entry_id.as_u32() as usize];
        let delivered = entry
            .origin
            .input_value()
            .and_then(|value| live.remove(&value).map(|demand| (value, demand)))
            .map(|(value, demand)| {
                let demand = upgrade_joined_delivered_callable_value_demand(facts, self.callable_flows, value, demand);
                record_delivered_call_return_demands(facts, self.call_return_demands, value, &demand);
                join_map_demand(&mut self.out.value_demands, value, demand.clone());
                (value, demand)
            });
        let slots = entry_capture_slots(self.out, entry_id, entry.captures.len());
        record_continuation_captures(
            facts,
            self.callable_flows,
            &mut live,
            entry.captures.iter().map(|c| c.value()),
            slots,
        );
        for param in &entry.params {
            if let Some(demand) = live.remove(param) {
                self.walks.note_parameter(*param, demand);
            }
        }
        if let Some((value, demand)) = delivered {
            live.insert(value, demand);
        }
        if facts.body.ways_in(entry_id).total() > 1 {
            self.walks
                .record((entry_id, self.outgoing_demand.clone()), live.clone());
        }
        live
    }
}

fn upgrade_joined_delivered_callable_value_demand(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    value: ValueId,
    mut demand: RuntimeDemand,
) -> RuntimeDemand {
    if demand.is_callable() && delivered_join_has_distinct_callable_producers(facts, value) {
        callable_flows.record_direct_demand(facts, value, &demand);
        demand.callable.escape = true;
    }
    demand
}

fn record_continuation_captures(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    live: &mut LiveDemands,
    captures: impl IntoIterator<Item = ValueId>,
    slots: &mut [RuntimeDemand],
) {
    for (capture, slot) in captures.into_iter().zip(slots) {
        let Some(demand) = live.get_mut(&capture) else { continue };
        if demand.is_ignore() {
            live.remove(&capture);
            continue;
        }
        upgrade_continuation_capture(facts, callable_flows, capture, demand);
        slot.join_assign(demand);
    }
}

fn upgrade_continuation_capture(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    capture: ValueId,
    demand: &mut RuntimeDemand,
) {
    if demand.is_callable()
        && facts.callable_origin(capture).is_none()
        && value_is_callable(facts, capture)
        && value_depends_on_callsite_return(facts, capture)
        && {
            facts.sources_inspected.set(facts.sources_inspected.get() + 1);
            facts.value_sources.is_closure_callee(capture)
        }
    {
        demand.callable.escape = true;
    }
    record_first_class_boundary_demand(facts, callable_flows, capture, demand, None);
}

fn value_depends_on_callsite_return(facts: &RuntimeDemandFacts<'_>, value: ValueId) -> bool {
    !callsite_returns_feeding(facts, value).is_empty()
}

/// The values a walk back through a body still has to visit. A walk rarely
/// holds more than a handful at once, so the list lives on the stack.
type PendingValues = smallvec::SmallVec<[ValueId; 16]>;

/// Every callsite whose returned value flows into `value`, through delivered
/// joins and the steps that build one value from others.
fn callsite_returns_feeding(facts: &RuntimeDemandFacts<'_>, value: ValueId) -> HashSet<CallSiteId> {
    let mut seen = ValueSet::for_values(facts.body.value_count());
    let mut feeding = HashSet::default();
    let mut pending = PendingValues::from_elem(value, 1);
    while let Some(value) = pending.pop() {
        if !seen.mark(value) {
            continue;
        }
        if let Some(join) = facts.delivered_value_joins.get(&value) {
            for source in &join.sources {
                match source {
                    DeliveredValueSource::CallsiteReturn(callsite) => {
                        feeding.insert(*callsite);
                    }
                    DeliveredValueSource::LocalValue(source) => pending.push(*source),
                }
            }
        }
        facts.sources_inspected.set(facts.sources_inspected.get() + 1);
        if let Some(step) = facts.body.value_definition(value) {
            push_step_sources(step, value, &mut pending);
        }
        pending.extend(facts.value_sources.carved_from(value));
    }
    feeding
}

/// Appends to `out` the values `step` reads to define `value`; appends nothing
/// when `step` does not define it.
fn push_step_sources(step: &LoweredStep, value: ValueId, out: &mut PendingValues) {
    let size_value = |size: &Option<super::super::body::LoweredBitSize>| {
        size.as_ref().and_then(super::super::body::LoweredBitSize::read_value)
    };
    match step {
        LoweredStep::Tuple { value: defined, items } if *defined == value => {
            out.extend(items.iter().map(|item| item.value))
        }
        LoweredStep::List {
            value: defined,
            items,
            tail,
            ..
        } if *defined == value => out.extend(items.iter().copied().chain(*tail)),
        LoweredStep::Map {
            value: defined,
            entries,
            ..
        } if *defined == value => out.extend(entries.iter().flat_map(|(key, field)| [key.value, *field])),
        LoweredStep::MapUpdate {
            value: defined,
            ok,
            base,
            entries,
            ..
        } if *defined == value || *ok == value => {
            out.extend(std::iter::once(*base).chain(entries.iter().flat_map(|(key, field)| [key.value, *field])))
        }
        LoweredStep::Struct {
            value: defined, fields, ..
        } if *defined == value => out.extend(fields.iter().map(|(_, field)| *field)),
        LoweredStep::Bitstring { value: defined, fields } if *defined == value => out.extend(
            fields
                .iter()
                .flat_map(|field| std::iter::once(field.value).chain(size_value(&field.spec.size))),
        ),
        LoweredStep::BinaryOp {
            value: defined,
            left,
            right,
            ..
        } if *defined == value => out.extend([*left, *right]),
        LoweredStep::UnaryOp {
            value: defined, input, ..
        } if *defined == value => out.push(*input),
        LoweredStep::MapIndex {
            value: defined,
            base,
            key,
        } if *defined == value => out.extend([*base, key.value]),
        LoweredStep::FieldAccess {
            value: defined, base, ..
        } if *defined == value => out.push(*base),
        LoweredStep::Open {
            value: defined,
            constructor,
            ..
        } if *defined == value => out.extend(constructor.operands()),
        LoweredStep::Open { .. }
        | LoweredStep::Fill { .. }
        | LoweredStep::Const { .. }
        | LoweredStep::FunctionRef { .. }
        | LoweredStep::Lambda { .. }
        | LoweredStep::PopHandler
        | LoweredStep::Tuple { .. }
        | LoweredStep::List { .. }
        | LoweredStep::Map { .. }
        | LoweredStep::MapUpdate { .. }
        | LoweredStep::Struct { .. }
        | LoweredStep::Bitstring { .. }
        | LoweredStep::BinaryOp { .. }
        | LoweredStep::UnaryOp { .. }
        | LoweredStep::MapIndex { .. }
        | LoweredStep::FieldAccess { .. } => {}
    }
}

fn record_delivered_call_return_demands(
    facts: &RuntimeDemandFacts<'_>,
    call_return_demands: &mut HashMap<CallSiteId, RuntimeDemand>,
    value: ValueId,
    demand: &RuntimeDemand,
) {
    let Some(join) = facts.delivered_value_joins.get(&value) else {
        return;
    };
    for source in &join.sources {
        let DeliveredValueSource::CallsiteReturn(callsite) = source else {
            continue;
        };
        record_call_return_demand(call_return_demands, *callsite, demand.clone());
    }
}

fn delivered_join_has_distinct_callable_producers(facts: &RuntimeDemandFacts<'_>, delivered: ValueId) -> bool {
    let Some(join) = facts.delivered_value_joins.get(&delivered) else {
        return false;
    };
    let mut producers = join.sources.iter().filter_map(|join_source| match join_source {
        DeliveredValueSource::LocalValue(value) => facts.callable_origin(*value),
        DeliveredValueSource::CallsiteReturn(_) => None,
    });
    let Some(first) = producers.next() else {
        return false;
    };
    producers.any(|producer| producer != first)
}

pub(super) fn propagate_steps_reverse(
    types: &Types,
    steps: &[LoweredStep],
    live: &mut LiveDemands,
    facts: &RuntimeDemandFacts<'_>,
    demands: &RuntimeDemandFormulaSnapshot,
    out: &mut ExecutableRuntimeDemand,
    callable_flows: &mut CallableFlowBuilder,
) {
    for step in steps.iter().rev() {
        match step {
            LoweredStep::Const { value, .. } => {
                live.remove(value);
            }
            LoweredStep::FunctionRef { value, .. } => {
                if let Some(demand) = live.remove(value) {
                    callable_flows.record_direct_demand(facts, *value, &demand);
                }
            }
            LoweredStep::Tuple { value, items } => {
                let fields = take_live_demand(live, *value).of_tuple_items(items.len());
                for (item, demand) in items.iter().zip(fields.into_iter().flatten()) {
                    let demand = boundary_value_flow_demand(facts, callable_flows, item.value, demand);
                    note_live_demand(facts, out, live, item.value, demand);
                }
            }
            LoweredStep::List { value, items, tail, .. } => {
                if !take_live_demand(live, *value).is_ignore() {
                    for item in items {
                        let demand = boundary_value_flow_demand(facts, callable_flows, *item, RuntimeDemand::whole());
                        note_live_demand(facts, out, live, *item, demand);
                    }
                    if let Some(tail) = tail {
                        let demand = boundary_value_flow_demand(facts, callable_flows, *tail, RuntimeDemand::whole());
                        note_live_demand(facts, out, live, *tail, demand);
                    }
                }
            }
            LoweredStep::Map { value, entries, .. } => {
                if !take_live_demand(live, *value).is_ignore() {
                    for (key, field) in entries {
                        let key_demand =
                            boundary_value_flow_demand(facts, callable_flows, key.value, RuntimeDemand::whole());
                        let field_demand =
                            boundary_value_flow_demand(facts, callable_flows, *field, RuntimeDemand::whole());
                        note_live_demand(facts, out, live, key.value, key_demand);
                        note_live_demand(facts, out, live, *field, field_demand);
                    }
                }
            }
            LoweredStep::MapUpdate {
                value,
                ok,
                base,
                entries,
                ..
            } => {
                let value_demand = take_live_demand(live, *value);
                let ok_demand = take_live_demand(live, *ok);
                if !value_demand.is_ignore() || !ok_demand.is_ignore() {
                    let base_demand = boundary_value_flow_demand(facts, callable_flows, *base, RuntimeDemand::whole());
                    note_live_demand(facts, out, live, *base, base_demand);
                    for (key, field) in entries {
                        let key_demand =
                            boundary_value_flow_demand(facts, callable_flows, key.value, RuntimeDemand::whole());
                        let field_demand =
                            boundary_value_flow_demand(facts, callable_flows, *field, RuntimeDemand::whole());
                        note_live_demand(facts, out, live, key.value, key_demand);
                        note_live_demand(facts, out, live, *field, field_demand);
                    }
                }
            }
            LoweredStep::Struct { value, fields, .. } => {
                if !take_live_demand(live, *value).is_ignore() {
                    for (_, field) in fields {
                        let demand = boundary_value_flow_demand(facts, callable_flows, *field, RuntimeDemand::whole());
                        note_live_demand(facts, out, live, *field, demand);
                    }
                }
            }
            LoweredStep::Bitstring { value, fields } => {
                if !take_live_demand(live, *value).is_ignore() {
                    for field in fields {
                        note_live_demand(facts, out, live, field.value, RuntimeDemand::whole());
                        if let Some(size) = field
                            .spec
                            .size
                            .as_ref()
                            .and_then(super::super::body::LoweredBitSize::read_value)
                        {
                            note_live_demand(facts, out, live, size, RuntimeDemand::whole());
                        }
                    }
                }
            }
            LoweredStep::Lambda {
                value,
                function,
                captures,
            } => {
                let demand = take_live_demand(live, *value);
                callable_flows.record_direct_demand(facts, *value, &demand);
                if !demand.is_ignore() {
                    propagate_lambda_capture_demands(
                        types,
                        *value,
                        *function,
                        captures.as_slice(),
                        demand,
                        facts,
                        demands,
                        live,
                        out,
                        callable_flows,
                    );
                }
            }
            LoweredStep::BinaryOp { value, left, right, .. } => {
                if !take_live_demand(live, *value).is_ignore() {
                    note_live_demand(facts, out, live, *left, RuntimeDemand::whole());
                    note_live_demand(facts, out, live, *right, RuntimeDemand::whole());
                }
            }
            LoweredStep::UnaryOp { value, input, .. } => {
                if !take_live_demand(live, *value).is_ignore() {
                    note_live_demand(facts, out, live, *input, RuntimeDemand::whole());
                }
            }
            LoweredStep::MapIndex { value, base, key } => {
                if !take_live_demand(live, *value).is_ignore() {
                    note_live_demand(facts, out, live, *base, RuntimeDemand::whole());
                    note_live_demand(facts, out, live, key.value, RuntimeDemand::whole());
                }
            }
            LoweredStep::FieldAccess { value, base, .. } => {
                if !take_live_demand(live, *value).is_ignore() {
                    note_live_demand(facts, out, live, *base, RuntimeDemand::whole());
                }
            }
            LoweredStep::Open {
                value,
                dest,
                constructor,
            } => {
                // The callee writes into the open field whether or not anything
                // reads the constructor afterwards, so the constructor is built.
                take_live_demand(live, *dest);
                note_live_demand(facts, out, live, *value, RuntimeDemand::whole());
                take_live_demand(live, *value);
                for operand in constructor.operands() {
                    let demand = boundary_value_flow_demand(facts, callable_flows, operand, RuntimeDemand::whole());
                    note_live_demand(facts, out, live, operand, demand);
                }
            }
            LoweredStep::Fill { dest, value, .. } => {
                let demand = boundary_value_flow_demand(facts, callable_flows, *value, RuntimeDemand::whole());
                note_live_demand(facts, out, live, *value, demand);
                note_live_demand(facts, out, live, *dest, RuntimeDemand::whole());
            }
            LoweredStep::PopHandler => {}
        }
    }
}

/// What an inline decision reads of each input: what its questions ask, each
/// subject it hands an arm (as that arm reads it, so a callable keeps the
/// calls made on it), and the whole input when its last resort shows the value
/// that matched nothing. A tuple it takes apart is read field by field, so it
/// can travel as lanes.
fn inline_dispatch_input_demands(
    dispatch: &ControlDispatch,
    mut parameter_demand: impl FnMut(ValueId) -> RuntimeDemand,
    join_input_demand: impl Fn(usize, &mut RuntimeDemand, &RuntimeDemand),
) -> Vec<RuntimeDemand> {
    let plan = &dispatch.plan;
    let consumed = match &plan.last_resort {
        Some(last_resort) if plan.can_fail() && dispatch.miss_entry.is_none() => last_resort.consumed_inputs(),
        _ => 0,
    };
    let mut input_demands = plan
        .input_demand()
        .iter()
        .enumerate()
        .map(|(ordinal, demand)| {
            let demand = if ordinal < consumed {
                &DispatchDemand::Whole
            } else {
                demand
            };
            let proven_arity = (!plan.can_fail()).then(|| plan.proven_tuple_arity(ordinal)).flatten();
            runtime_demand_of_dispatch(demand, proven_arity)
        })
        .collect::<Vec<_>>();
    for argument in dispatch.edges().flat_map(|edge| edge.arguments.iter()) {
        let (ordinal, demand) =
            input_demand_through_subject(plan, argument.subject, parameter_demand(argument.parameter));
        let ordinal = ordinal as usize;
        join_input_demand(ordinal, &mut input_demands[ordinal], &demand);
    }
    input_demands
}

/// A callable a decision hands to an arm is a first-class value from there
/// on, whatever the arm then does with it.
fn handed_to_arm_demand(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    parameter: ValueId,
    mut demand: RuntimeDemand,
) -> RuntimeDemand {
    if demand.is_callable() {
        demand.callable.escape = true;
    }
    record_first_class_boundary_demand(facts, callable_flows, parameter, &demand, None);
    demand
}

/// What reading `subject` with `demand` asks of the input it is carved out
/// of. A tuple field is read as the fields up to it, a bitstring field is read
/// as a match reads it, and every other projection reads its source whole.
fn input_demand_through_subject(
    plan: &PatternDispatchPlan<Ty>,
    mut subject: SubjectId,
    mut demand: RuntimeDemand,
) -> (u32, RuntimeDemand) {
    loop {
        match plan.subject(subject) {
            SubjectSource::Input { ordinal } => return (*ordinal, demand),
            SubjectSource::Projection(projection) => {
                if !demand.is_ignore() {
                    demand = match projection.kind {
                        ProjectionKind::TupleField(index) => {
                            let mut fields = vec![RuntimeDemand::ignore(); index as usize + 1];
                            fields[index as usize] = demand;
                            RuntimeDemand::tuple_fields(fields)
                        }
                        ProjectionKind::BitstringField(_) => RuntimeDemand::matched(),
                        _ => RuntimeDemand::whole(),
                    };
                }
                subject = projection.source;
            }
        }
    }
}

/// A dispatch demand as a runtime demand. A tuple whose fields are read is
/// read field by field up to the last field asked for, or across the whole
/// proven arity; any other question needs the value itself.
fn runtime_demand_of_dispatch(demand: &DispatchDemand, proven_arity: Option<usize>) -> RuntimeDemand {
    match demand {
        DispatchDemand::Ignore => RuntimeDemand::ignore(),
        DispatchDemand::TupleFields(fields) if !fields.is_empty() || proven_arity.is_some() => {
            let read = fields.keys().map(|field| *field as usize + 1).max().unwrap_or(0);
            let mut lanes = vec![RuntimeDemand::ignore(); read.max(proven_arity.unwrap_or(0))];
            for (field, demand) in fields {
                lanes[*field as usize] = runtime_demand_of_dispatch(demand, None);
            }
            RuntimeDemand::tuple_fields(lanes)
        }
        DispatchDemand::TupleFields(_)
        | DispatchDemand::Class
        | DispatchDemand::Whole
        | DispatchDemand::ListShape(_)
        | DispatchDemand::ListCells(_)
        | DispatchDemand::MapValues(_) => RuntimeDemand::whole(),
    }
}

fn propagate_lambda_capture_demands(
    types: &Types,
    value: ValueId,
    function: FunctionId,
    captures: &[ValueId],
    demand: RuntimeDemand,
    facts: &RuntimeDemandFacts<'_>,
    all_demands: &RuntimeDemandFormulaSnapshot,
    live: &mut LiveDemands,
    out: &mut ExecutableRuntimeDemand,
    callable_flows: &mut CallableFlowBuilder,
) {
    if !demand.is_callable() {
        for capture in captures {
            note_live_demand(facts, out, live, *capture, RuntimeDemand::whole());
        }
        return;
    }
    let callable = demand.callable;
    let direct_edges =
        callable_flow_edges_for_targets(types, &all_demands.member, facts, function, value, &callable.targets);
    let mut exact_edges = direct_edges
        .iter()
        .map(|edge| (&edge.surface, &edge.resolution))
        .collect::<Vec<_>>();
    exact_edges.extend(
        all_demands
            .construction_targets
            .get(&value)
            .into_iter()
            .flatten()
            .map(|(surface, target)| (surface, target)),
    );
    exact_edges.sort_by(|left, right| left.1.semantic_cmp(right.1, types));
    exact_edges.dedup_by(|left, right| left.1 == right.1 && left.0 == right.0);
    for (_, resolution) in exact_edges {
        let Some(callee_inputs) = all_demands.target_inputs.get(resolution) else {
            continue;
        };
        for (capture, demand) in captures.iter().zip(callee_inputs) {
            callable_flows.record_direct_demand(facts, *capture, demand);
            let demand = closure_capture_boundary_demand(
                facts,
                callable_flows,
                *capture,
                &retained_capture_demand(demand, &callable),
                &callable,
            );
            note_live_demand(facts, out, live, *capture, demand);
        }
    }
}

/// What a closure asks of one capture, given what a target reads of it. A
/// first-class closure keeps every capture whole, read or not: a closure's
/// identity is its code and all of its captured values.
fn retained_capture_demand(demand: &RuntimeDemand, closure: &CallableDemand) -> RuntimeDemand {
    let mut demand = demand.clone();
    if closure.is_first_class() {
        demand.shape = ShapeDemand::Whole;
    }
    demand
}

fn closure_capture_boundary_demand(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    capture: ValueId,
    demand: &RuntimeDemand,
    closure: &CallableDemand,
) -> RuntimeDemand {
    let mut upgraded = boundary_value_demand(facts, capture, demand.clone());
    if upgraded.is_callable() {
        upgraded.callable.opaque |= closure.opaque;
        upgraded.callable.escape |= closure.escape;
        record_first_class_boundary_demand(facts, callable_flows, capture, &upgraded, None);
    }
    upgraded
}

fn direct_call_arg_demands(
    types: &Types,
    callsite: CallSiteId,
    args: &[CallArg],
    facts: &RuntimeDemandFacts<'_>,
    demands: &RuntimeDemandFormulaSnapshot,
    callable_flows: &mut CallableFlowBuilder,
) -> Vec<RuntimeDemand> {
    arg_demands_for_summary(
        types,
        callsite,
        args,
        CallInputMode::Direct,
        facts,
        demands,
        callable_flows,
    )
}

fn closure_call_arg_demands(
    types: &Types,
    callsite: CallSiteId,
    args: &[CallArg],
    facts: &RuntimeDemandFacts<'_>,
    demands: &RuntimeDemandFormulaSnapshot,
    callable_flows: &mut CallableFlowBuilder,
) -> Vec<RuntimeDemand> {
    arg_demands_for_summary(
        types,
        callsite,
        args,
        CallInputMode::Closure,
        facts,
        demands,
        callable_flows,
    )
}

fn arg_demands_for_summary(
    types: &Types,
    callsite: CallSiteId,
    args: &[CallArg],
    input_mode: CallInputMode,
    facts: &RuntimeDemandFacts<'_>,
    demands: &RuntimeDemandFormulaSnapshot,
    callable_flows: &mut CallableFlowBuilder,
) -> Vec<RuntimeDemand> {
    let arity = args.len();
    let mut out = vec![RuntimeDemand::ignore(); arity];
    let Some(summary) = facts.callsites.get(&callsite) else {
        return args
            .iter()
            .map(|arg| boundary_value_flow_demand(facts, callable_flows, arg.value, RuntimeDemand::whole()))
            .collect();
    };
    let need = facts
        .callsite_needs
        .get(&callsite)
        .copied()
        .unwrap_or(ExecutableNeed::Value);
    for (arg, (slot, read)) in args
        .iter()
        .zip(out.iter_mut().zip(facts.callsite_dispatch_demand_of(callsite)))
    {
        if read.asks_anything() {
            let ty = facts.value_type(arg.value);
            let asked = boundary_value_flow_demand_at(
                facts,
                callable_flows,
                arg.value,
                Cow::Owned(facts.dispatch_demand(ty)),
                ty,
            );
            slot.join_assign(&asked);
        }
    }
    for target in &summary.targets {
        let records_direct_arg_surfaces = matches!(target.callee, super::super::semantic::SelectedCallee::Function(_))
            && target.activation.is_some()
            && target.extern_params.is_none();
        let target_demands = local_target_input_demands(types, facts, target, need, demands);
        // Two index spaces: the call's own inputs, which the arguments line up
        // with, and the callee's semantic inputs, which put a closure's
        // captures before them (`CallInputMode::semantic_index`).
        let call_inputs = target
            .call_inputs(need, facts.demand_types.destination)
            .collect::<Vec<_>>();
        for (index, (arg, slot)) in args.iter().zip(out.iter_mut()).enumerate().take(arity) {
            let input_ty = call_inputs[index];
            // A malformed callsite (more closure args than the callee has
            // inputs, or a direct arg past the callee's arity) falls back to
            // the raw `index`; `target_demands.get(offset)` below treats an
            // out-of-range offset as a miss.
            let offset = target
                .activation
                .as_ref()
                .and_then(|activation| {
                    input_mode.semantic_index(activation.input_len(types) + need.extra_inputs(), args.len(), index)
                })
                .unwrap_or(index);
            let observed = target_demands
                .get(offset)
                .map_or_else(|| Cow::Owned(facts.boundary_demand(input_ty)), Cow::Borrowed);
            if records_direct_arg_surfaces {
                match facts.callable_surfaces(input_ty) {
                    Some(surfaces) => callable_flows.record_direct_surfaces(facts, arg.value, surfaces),
                    None => callable_flows.record_direct_demand(facts, arg.value, &observed),
                }
            }
            let mut observed = boundary_value_flow_demand_at(facts, callable_flows, arg.value, observed, input_ty);
            if !records_direct_arg_surfaces {
                ground_first_class_callable_surface(facts, observed.to_mut(), input_ty);
            }
            slot.join_assign(&observed);
        }
    }
    // The boxed-apply ABI for a *closure* callsite (`CallEdge::Indirect` /
    // `generic_callable_shape`) transmits a real value in every argument
    // lane regardless of what any one resolved callee does with it, and
    // regardless of how many targets `summary.targets` resolved to. Whether
    // native codegen ends up on the direct-call fast path (which *can* skip
    // a truly-unused arg lane, because there the caller and the one callee
    // share a co-designed, per-instantiation ABI —
    // `direct_closure_capture_lanes`/`closure_fast_path_arg_is_structural`
    // in `native.rs`) or falls back to the generic indirect closure-call
    // path (which always lowers every positional arg via `env_runtime_vars`,
    // with no callee-demand check at all) is a native-codegen-time
    // structural decision this pass cannot predict — so it must assume the
    // worst case even for an unambiguous single-target callsite. Joining
    // demands *per target* (as the loop above does) lets an argument some
    // targets ignore -- e.g. a shared HOF body's `_acc` parameter that one
    // target discards, or a closure whose sole target never reads its own
    // parameter (an Enumerable slice continuation's unused `_map`) -- join
    // down to `Ignore`, starving that argument's materialization even
    // though the ABI still carries it once codegen picks the generic path.
    // Floor every argument to `Whole` for every closure callsite.
    if matches!(input_mode, CallInputMode::Closure) {
        for slot in out.iter_mut() {
            slot.join_assign(&RuntimeDemand::whole());
        }
    }
    out
}

/// Seed an escaping callable argument's surface from the boundary it crosses.
///
/// `boundary_value_demand` raises first-class `escape` on the callable axis but
/// records no `unnamed` surface — the axis is type-blind by construction. The
/// surface the callee actually invokes the argument at is the boundary's settled
/// parameter type (`boundary_ty`), which pins free callable type variables to
/// their grounded instantiation. Unioning that surface onto an escaping callable
/// keys the escaping body at the grounded lane instead of its own polymorphic
/// template.
///
/// This is a *type seed*, not a re-grounding: it only ever adds a surface
/// derived from the static boundary type, gated solely on the monotone `escape`
/// bit. It never inspects (and so never depends on) the evolving callable axis,
/// so the union is unconditional — a callable that is both directly called and
/// escapes keeps both its call surface and its escape surface, and the demand
/// can only ascend across content-changing reactive evaluations.
fn ground_first_class_callable_surface(facts: &RuntimeDemandFacts<'_>, demand: &mut RuntimeDemand, boundary_ty: Ty) {
    if !demand.callable.is_first_class() {
        return;
    }
    let Some(surfaces) = facts.callable_surfaces(boundary_ty) else {
        return;
    };
    demand.callable.unnamed.extend(surfaces.iter().cloned());
}

fn local_target_input_demands<'a>(
    types: &Types,
    facts: &RuntimeDemandFacts<'_>,
    target: &super::super::semantic::SettledTarget,
    need: ExecutableNeed,
    demands: &'a RuntimeDemandFormulaSnapshot,
) -> Cow<'a, [RuntimeDemand]> {
    match target.callee {
        super::super::semantic::SelectedCallee::ProviderBoundary(_function) => {
            // A provider boundary is interface-only by construction: it has no
            // defined function and no module body (`function_is_provider_boundary`),
            // so there is no lowered body to consult. Every argument crosses the
            // seam at its boundary demand; marshalling is the boundary fact's job.
            target
                .surface_inputs
                .iter()
                .copied()
                .map(|ty| facts.boundary_demand(ty))
                .collect::<Vec<_>>()
                .into()
        }
        super::super::semantic::SelectedCallee::Undefined(_) => {
            vec![RuntimeDemand::ignore(); target.surface_inputs.len()].into()
        }
        super::super::semantic::SelectedCallee::Function(_) => {
            if let Some(extern_params) = &target.extern_params {
                return target
                    .surface_inputs
                    .iter()
                    .enumerate()
                    .map(|(index, ty)| {
                        if let Some(wire) = extern_params.get(index) {
                            extern_param_demand(*wire, target.extern_projects)
                        } else {
                            facts.boundary_demand(*ty)
                        }
                    })
                    .collect::<Vec<_>>()
                    .into();
            }
            let Some(activation) = target.activation.clone() else {
                return target
                    .surface_inputs
                    .iter()
                    .copied()
                    .map(|ty| facts.boundary_demand(ty))
                    .collect::<Vec<_>>()
                    .into();
            };
            demands
                .target_inputs
                .get(&ExecutableKey { activation, need })
                .map_or_else(
                    || {
                        vec![
                            RuntimeDemand::ignore();
                            target
                                .activation
                                .as_ref()
                                .map_or(0, |a| a.input_len(types) + need.extra_inputs())
                        ]
                        .into()
                    },
                    |stored| Cow::Borrowed(stored.as_slice()),
                )
        }
    }
}

fn value_is_callable(facts: &RuntimeDemandFacts<'_>, value: ValueId) -> bool {
    facts
        .value_types
        .get(&value)
        .copied()
        .is_some_and(|ty| facts.callable_surfaces(ty).is_some())
}

/// The runtime demand on `value` given the representation demand a consumer
/// places on it — the single chokepoint for first-class callable escape.
///
/// A callable consumed for its whole representation, with no resolved call
/// contract, escapes first-class. That is recorded by joining `escape` onto the
/// value's callable axis: a monotone raise that preserves the shape axis,
/// preserves any accumulated `unnamed` surfaces, and never clears `opaque`.
/// Non-callable values, and callables that already carry a call contract, pass
/// through unchanged. There is no re-grounding from the value's type: the
/// callable axis is never erased by a shape join, so nothing needs recovering.
fn boundary_demand_escapes(facts: &RuntimeDemandFacts<'_>, value: ValueId, demand: &RuntimeDemand) -> bool {
    demand.shape.reads_the_value() && !demand.is_callable() && value_is_callable(facts, value)
}

fn boundary_value_demand(facts: &RuntimeDemandFacts<'_>, value: ValueId, mut demand: RuntimeDemand) -> RuntimeDemand {
    if boundary_demand_escapes(facts, value, &demand) {
        demand.callable.join_assign(&CallableDemand::escaped());
    }
    demand
}

fn boundary_value_flow_demand(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    value: ValueId,
    demand: RuntimeDemand,
) -> RuntimeDemand {
    let demand = boundary_value_demand(facts, value, demand);
    record_first_class_boundary_demand(facts, callable_flows, value, &demand, None);
    demand
}

/// The demand a value carries across a boundary of type `boundary_ty`. The
/// demand is copied only when the boundary changes it.
fn boundary_value_flow_demand_at<'d>(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    value: ValueId,
    demand: Cow<'d, RuntimeDemand>,
    boundary_ty: Ty,
) -> Cow<'d, RuntimeDemand> {
    let demand = if boundary_demand_escapes(facts, value, &demand) {
        let mut escaped = demand.into_owned();
        escaped.callable.join_assign(&CallableDemand::escaped());
        Cow::Owned(escaped)
    } else {
        demand
    };
    record_first_class_boundary_demand(facts, callable_flows, value, &demand, Some(boundary_ty));
    demand
}

fn record_first_class_boundary_demand(
    facts: &RuntimeDemandFacts<'_>,
    callable_flows: &mut CallableFlowBuilder,
    value: ValueId,
    demand: &RuntimeDemand,
    boundary_ty: Option<Ty>,
) {
    if demand.callable.is_first_class() {
        let mut recorded = RuntimeDemand::callable(CallableDemand {
            unnamed: BTreeSet::new(),
            targets: demand.callable.targets.clone(),
            opaque: demand.callable.opaque,
            escape: demand.callable.escape,
        });
        let may_seed_from_value_type = (demand.callable.unnamed.is_empty() && demand.callable.targets.is_empty())
            || facts.callable_origin(value).is_some();
        let type_seed = boundary_ty.or_else(|| {
            may_seed_from_value_type
                .then(|| facts.value_types.get(&value).copied())
                .flatten()
        });
        if let Some(ty) = type_seed {
            ground_first_class_callable_surface(facts, &mut recorded, ty);
        }
        if boundary_ty.is_none() {
            // No boundary type to ground against: seed the escaping surfaces from
            // the value's concrete call shapes. The publication surfaces are
            // grounded once, downstream, in `ground_dispatch_surfaces`.
            recorded
                .callable
                .unnamed
                .extend(demand.callable.unnamed.iter().cloned());
            recorded
                .callable
                .unnamed
                .extend(callable_flows.direct_surfaces(value).iter().cloned());
        }
        callable_flows.record_first_class_demand(facts, value, &recorded);
    }
}

fn closure_callee_demand(
    types: &Types,
    facts: &RuntimeDemandFacts<'_>,
    args: &[CallArg],
    summary: Option<&SettledCallSite>,
    check: CalleeCheck,
    need: ExecutableNeed,
) -> CallableDemand {
    let actual_inputs: Vec<Ty> = args.iter().map(|arg| facts.value_types[&arg.value]).collect();
    if types.has_empty_argument(&actual_inputs) {
        return CallableDemand::default();
    }
    let Some(summary) = summary else {
        let mut demand = CallableDemand {
            unnamed: Default::default(),
            targets: BTreeSet::new(),
            opaque: true,
            escape: false,
        };
        demand.unnamed.insert(facts.demand_types.surface(&actual_inputs));
        return demand;
    };
    let mut demand = CallableDemand::default();
    for target in &summary.targets {
        let surface = facts.demand_types.surface(&target.surface_inputs);
        match (&target.activation, &target.activation_inputs) {
            (Some(activation), Some(activation_inputs)) => {
                demand.targets.insert(CallableTarget {
                    surface,
                    activation: activation.clone(),
                    activation_inputs: activation_inputs.clone(),
                    need,
                });
            }
            _ => {
                demand.unnamed.insert(surface);
            }
        }
    }
    let every_target_named = !summary.targets.is_empty() && demand.unnamed.is_empty();
    if !every_target_named {
        demand.unnamed.insert(facts.demand_types.surface(&actual_inputs));
    }
    // A callee that may be a function other than the one target is called
    // through its own word, which the call tests.
    if summary.single_owned_target().is_none() || check.can_fail() {
        demand.opaque = true;
    }
    demand
}

fn finish_callable_flows(plans: Vec<CallableFlowPlan>, demand: &mut ExecutableRuntimeDemand) {
    demand.callable_flows.clear();
    for plan in plans {
        let resolutions = unique_in_order(
            plan.direct_edges
                .iter()
                .chain(&plan.first_class_edges)
                .map(|edge| edge.resolution.clone()),
        );
        demand.callable_flows.insert(
            plan.value,
            CallableFlowFact {
                function: plan.producer.function,
                captures: plan.producer.captures,
                direct_surfaces: plan.direct_surfaces,
                first_class_surfaces: plan.first_class_surfaces,
                direct_edges: plan.direct_edges,
                first_class_edges: plan.first_class_edges,
                opaque: plan.opaque,
                escape: plan.escape,
                resolutions,
            },
        );
    }
}

fn unique_in_order<T: PartialEq>(values: impl IntoIterator<Item = T>) -> Vec<T> {
    let mut unique = Vec::new();
    for value in values {
        if !unique.contains(&value) {
            unique.push(value);
        }
    }
    unique
}

/// Records what a consumer asks of `value`, read against the value's own type.
fn note_live_demand(
    facts: &RuntimeDemandFacts<'_>,
    out: &mut ExecutableRuntimeDemand,
    live: &mut LiveDemands,
    value: ValueId,
    mut demand: RuntimeDemand,
) {
    if demand.is_ignore() {
        return;
    }
    if let Some(&ty) = facts.value_types.get(&value) {
        facts.read_against_type(&mut demand, ty);
    }
    join_live_demand(live, value, demand.clone());
    join_map_demand(&mut out.value_demands, value, demand);
}

/// What a clause body reads of its own parameter, as the walk of its entries
/// found it, before the arguments its dispatch hands it are charged to the
/// input. The dispatch reads the input to make those arguments, which is the
/// executable's demand of the input and not a read by the body: a clause whose
/// body never reads a parameter has no entry here for it.
fn note_clause_param_read(
    facts: &RuntimeDemandFacts<'_>,
    out: &mut ExecutableRuntimeDemand,
    param: ValueId,
    live: &LiveDemands,
) {
    let Some(read) = live.get(&param) else {
        return;
    };
    let mut demand = read.clone();
    if let Some(&ty) = facts.value_types.get(&param) {
        facts.read_against_type(&mut demand, ty);
    }
    out.clause_param_reads
        .entry(param)
        .and_modify(|held| held.join_assign(&demand))
        .or_insert(demand);
}

/// Joins a branch answer into the live map and counts the demands visited.
fn merge_live_demands(target: &mut LiveDemands, observed: LiveDemands) -> u64 {
    let count = observed.len() as u64;
    for (value, demand) in observed {
        join_live_demand(target, value, demand);
    }
    count
}

fn join_live_demand(target: &mut LiveDemands, value: ValueId, demand: RuntimeDemand) {
    target
        .entry(value)
        .and_modify(|existing| existing.join_assign(&demand))
        .or_insert(demand);
}

fn join_map_demand(target: &mut ValueMap<RuntimeDemand>, value: ValueId, demand: RuntimeDemand) {
    target
        .entry(value)
        .and_modify(|existing| existing.join_assign(&demand))
        .or_insert(demand);
}

fn record_call_arg_demands(out: &mut ExecutableRuntimeDemand, callsite: CallSiteId, observed: &[RuntimeDemand]) {
    let slot = out
        .call_arg_demands
        .entry(callsite)
        .or_insert_with(|| vec![RuntimeDemand::ignore(); observed.len()]);
    if slot.len() < observed.len() {
        slot.resize(observed.len(), RuntimeDemand::ignore());
    }
    for (existing, observed) in slot.iter_mut().zip(observed) {
        existing.join_assign(observed);
    }
}

fn entry_capture_slots(
    out: &mut ExecutableRuntimeDemand,
    entry_id: ControlEntryId,
    count: usize,
) -> &mut [RuntimeDemand] {
    out.entry_capture_demands
        .entry(entry_id)
        .or_insert_with(|| vec![RuntimeDemand::ignore(); count])
}

fn record_call_return_demand(
    call_return_demands: &mut HashMap<CallSiteId, RuntimeDemand>,
    callsite: CallSiteId,
    observed: RuntimeDemand,
) {
    if observed.is_ignore() {
        return;
    }
    call_return_demands
        .entry(callsite)
        .and_modify(|existing| existing.join_assign(&observed))
        .or_insert(observed);
}

fn take_live_demand(live: &mut LiveDemands, value: ValueId) -> RuntimeDemand {
    live.remove(&value).unwrap_or(RuntimeDemand::ignore())
}

#[cfg(test)]
#[path = "runtime_demand_test.rs"]
mod runtime_demand_test;
