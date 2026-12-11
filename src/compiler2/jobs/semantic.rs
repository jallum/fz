//! Compiler2 semantic-analysis jobs.
//!
//! This module walks lowered function bodies through already-planned entry
//! dispatch, derives direct-call summaries, and settles per-activation return
//! types without calling the legacy whole-program pipeline.

use crate::compiler2::ValueMap;
use crate::fast_hash::{HashMap, HashSet};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, hash_map::Entry};
use std::rc::Rc;

use crate::ast::{BinOp, CallableName, Expr, Pattern, Spanned, UnOp};
use crate::diag::{Diagnostic, codes};
use crate::dispatch_matrix::pattern::{InspectedListPrefix, LastResort};
use crate::dispatch_matrix::{OutcomeId, ProjectedProperty};
use crate::function_surface::ExternReads;
use crate::ground_value::GroundValue;
use crate::literal_term::LiteralTerm;
use crate::modules::identity::ModuleName;
use crate::source::Span;

use super::super::body::{
    CallArg, CallSiteId, ControlDestination, DirectCallee, LoweredBody, LoweredEntry, LoweredMapKey, LoweredStep,
    LoweredTail, ValueId,
};
use super::super::contract::AppliedFunctionContract;
use super::super::dispatch_reachability::ReachedEdges;
use super::super::drive::{AnswerUse, FactKey, Job, JobEffects, UseCollector, current_uses, emit_job_diagnostic};
use super::super::identity::{ActivationKey, CycleSeat, FunctionId, ModuleId, Raised, SuppliedSlots};
use super::super::map_base::{BaseObservation, BaseVerdict, MapReach, maybe_not_a_map_warning, not_a_map_error};
use super::super::module_interface::{InterfaceRequester, ReferencingCall};
use super::super::namespace::NamespaceSymbol;
use super::super::protocol::ProtocolCallbackImpl;
use super::super::semantic::{
    ActivationAnalysis, ActivationInput, Alternative, CallSiteKey, CallSiteResolution, CallSiteSummary,
    CallSiteTargets, CallTargetSummary, CallVerdicts, Refusal, Rejection, SelectedCallee, TrimmedPlans,
    UndefinedFunction, Verdict,
};
use super::super::semantic::{callee_check, callee_takes_no_call_of_arity};
use super::super::source_equations::{FamilyInputs, PublishingSite, family_inputs, follows_call_site, stack_carrier};
use super::super::types::{ClosureTarget, KeyAt, MapKey, MapTypeEntry, MapTypeKey, Ty, Types};
use super::super::world::{BodyShape, World};
use super::super::{Namespace, SourceOwner};
use super::keying;
use fz_engine::FatalError;
use fz_runtime::failure::RaiseKind;

/// A failure that ends the current semantic walk.
#[derive(Debug)]
pub(super) enum WalkStop {
    /// Any other error, in the order it was found; it ends the walk at once.
    Failed(Box<Diagnostic>),
    /// The job was already stopped and reported where it failed.
    Stopped(FatalError),
}

impl WalkStop {
    fn failed(diagnostic: Diagnostic) -> Self {
        Self::Failed(Box::new(diagnostic))
    }

    /// Emits the diagnostic a stopped walk carries; the job fails with it.
    fn into_fatal(self, tel: &impl crate::telemetry::Telemetry) -> FatalError {
        match self {
            Self::Failed(diagnostic) => emit_job_diagnostic(tel, *diagnostic),
            Self::Stopped(fatal) => fatal,
        }
    }
}

impl From<FatalError> for WalkStop {
    fn from(fatal: FatalError) -> Self {
        Self::Stopped(fatal)
    }
}

/// A walk's incoming scope, keyed in canonical (sorted) form so two walks
/// that saw the same values compare equal regardless of insertion order.
/// This is what makes `SemanticValues` usable as half of a walk-table key:
/// [`analyze_entry`] reuses a stored answer only when the whole scope --
/// delivered value and captures -- matches exactly.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct SemanticValues {
    source: Option<(usize, Rc<[Ty]>)>,
    types: BTreeMap<ValueId, Ty>,
    /// Values whose content is not known on this walk: an awaited call's
    /// result, or anything built from one. A value in this set still carries
    /// a placeholder type in `types` so ordinary steps have something to
    /// compute with, but no reader may treat that placeholder as evidence.
    unknown: BTreeSet<ValueId>,
    /// Integer constants the source wrote, by value.
    int_constants: BTreeMap<ValueId, i64>,
    /// What a narrowed value admitted before the narrowing, where that differs
    /// from what its type now admits. A value absent here entered as typed.
    entered: BTreeMap<ValueId, MapReach>,
    /// What each input of the row this walk follows admitted where its callers
    /// passed it. It tells the walks of one function's different callers apart.
    row: Rc<[MapReach]>,
}

impl SemanticValues {
    fn get(&self, value: &ValueId) -> Option<&Ty> {
        self.types.get(value)
    }

    fn insert(&mut self, value: ValueId, ty: Ty) {
        self.types.insert(value, ty);
        self.entered.remove(&value);
    }

    /// Binds an input of the row: typed as `ty`, which a clause head may have
    /// narrowed from what the caller `entered` it as.
    fn bind_input(&mut self, types: &Types, value: ValueId, ty: Ty, entered: MapReach) {
        self.types.insert(value, ty);
        self.keep_entry(types, value, entered);
    }

    /// Narrows a value to `ty` where a decision proved it: the type it was
    /// bound with stays what it entered as.
    fn narrow(&mut self, types: &Types, value: ValueId, ty: Ty) {
        let entered = self.entered(types, value);
        self.types.insert(value, ty);
        self.keep_entry(types, value, entered);
    }

    fn keep_entry(&mut self, types: &Types, value: ValueId, entered: MapReach) {
        let now = self.types.get(&value).map(|ty| types.map_reach(ty));
        if now == Some(entered) {
            self.entered.remove(&value);
        } else {
            self.entered.insert(value, entered);
        }
    }

    /// What `value` admitted where it entered: its binding for a narrowed
    /// value, its own type for any other.
    fn entered(&self, types: &Types, value: ValueId) -> MapReach {
        match self.entered.get(&value) {
            Some(entered) => *entered,
            None => self.types.get(&value).map_or(MapReach::NONE, |ty| types.map_reach(ty)),
        }
    }

    /// Carries `value` from `scope` into this one with what it entered as and
    /// whether its content is known.
    fn inherit(&mut self, from: &Self, value: ValueId) {
        if let Some(ty) = from.types.get(&value) {
            self.types.insert(value, *ty);
        }
        if let Some(entered) = from.entered.get(&value) {
            self.entered.insert(value, *entered);
        }
        if from.is_unknown(value) {
            self.mark_unknown(value);
        }
    }

    fn contains_key(&self, value: &ValueId) -> bool {
        self.types.contains_key(value)
    }

    fn mark_unknown(&mut self, value: ValueId) {
        self.unknown.insert(value);
    }

    fn is_unknown(&self, value: ValueId) -> bool {
        self.unknown.contains(&value)
    }

    fn any_unknown(&self, values: impl IntoIterator<Item = ValueId>) -> bool {
        values.into_iter().any(|value| self.is_unknown(value))
    }

    /// A scope holding nothing yet but the row this walk follows. What it
    /// holds of each value arrives with that value, so two walks that reach an
    /// entry with the same values are the same walk, whatever else differed
    /// on the paths that brought them.
    fn empty_scope(&self) -> Self {
        Self {
            source: self.source.clone(),
            types: BTreeMap::new(),
            unknown: BTreeSet::new(),
            int_constants: BTreeMap::new(),
            entered: BTreeMap::new(),
            row: self.row.clone(),
        }
    }
}

/// One walk's memo: an entry reached with a given incoming scope answers with
/// the same return evidence every time, because that evidence is derived from
/// nothing else. The first arrival walks and records the answer; a later
/// arrival with an equal scope reuses it and walks nothing below it. The
/// table lives for one [`analyze_activation`] call and is never published --
/// its entries become `ActivationAnalysis.reachable_entries`.
#[derive(Default)]
struct EntryWalkTable {
    empty_call_tails: BTreeMap<super::super::body::ControlEntryId, bool>,
    answers: HashMap<super::super::body::ControlEntryId, HashMap<SemanticValues, EntryAnswer>>,
    /// How many entries this walk actually visited, as opposed to answered
    /// from the memo. [`emit_semantic_walk`] reports it.
    entries_walked: u64,
    /// The edges of each `case` this walk reached that some scope could take.
    cases: BTreeMap<super::super::body::ControlEntryId, ReachedEdges>,
    /// What each raise that writes its value where it is raised can hand a
    /// handler: that value's type.
    raised: Vec<Ty>,
    /// Whether some call through a value reached here names no target, so the
    /// value it calls may be no function of the call's arity.
    calls_a_value_that_can_fail: bool,
    /// What each map update the walk reached saw of its base, joined over
    /// every scope that reached it, per input row. The verdict is the walk's
    /// last word, because a base that is a map on one scope and an integer on
    /// another is neither.
    map_bases: Vec<BaseObservation>,
}

impl EntryWalkTable {
    fn new() -> Self {
        Self::default()
    }

    fn observe_call_tail(&mut self, entry: super::super::body::ControlEntryId, empty: bool) {
        self.empty_call_tails
            .entry(entry)
            .and_modify(|all| *all &= empty)
            .or_insert(empty);
    }
    fn observe_map_base(&mut self, world: &mut World, observed: BaseObservation) {
        let Some(standing) = self
            .map_bases
            .iter_mut()
            .find(|standing| standing.site.span == observed.site.span && standing.row == observed.row)
        else {
            self.map_bases.push(observed);
            return;
        };
        standing.at_site = standing.at_site.join(observed.at_site);
        standing.entered = standing.entered.join(observed.entered);
        standing.shown = match (standing.shown, observed.shown) {
            (Some(left), Some(right)) => Some(world.types_mut().union(left, right)),
            (left, right) => left.or(right),
        };
    }

    fn get(&self, entry: super::super::body::ControlEntryId, values: &SemanticValues) -> Option<&EntryAnswer> {
        self.answers.get(&entry)?.get(values)
    }

    fn record(&mut self, entry: super::super::body::ControlEntryId, values: SemanticValues, answer: EntryAnswer) {
        self.answers.entry(entry).or_default().insert(values, answer);
        self.entries_walked += 1;
    }
}

struct EntryAnswer {
    ty: PathResult,
    claims: Box<[usize]>,
}

/// A cached entry can be reached on several paths into a clause. Each path
/// inherits the entry's verdict, while the diagnostic itself has one owner.
#[derive(Default)]
struct WalkClaims {
    claims: Vec<Claim>,
    /// The claims the surviving paths stand behind.
    selected: Vec<usize>,
}

enum Claim {
    /// A fault of the activation's own body.
    Fault(Diagnostic),
    /// A contract's rejection of a call, held through the call's verdicts.
    Rejection,
}

impl WalkClaims {
    fn fault(&mut self, diagnostic: Diagnostic) {
        self.claim(Claim::Fault(diagnostic));
    }

    /// Claims the rejection of one call and answers the claim its verdict
    /// carries.
    fn reject(&mut self) -> usize {
        self.claim(Claim::Rejection)
    }

    fn claim(&mut self, claim: Claim) -> usize {
        let id = self.claims.len();
        self.selected.push(id);
        self.claims.push(claim);
        id
    }

    /// What the walk stands behind: its own faults, and each reached call
    /// that has an alternative whose rejection some surviving path claimed.
    fn into_held(mut self, calls: &[CallEmission]) -> Vec<Refusal> {
        self.selected.sort_unstable();
        self.selected.dedup();
        let selected = self.selected;
        let mut held: Vec<_> = self
            .claims
            .into_iter()
            .enumerate()
            .filter_map(|(id, claim)| match claim {
                Claim::Fault(diagnostic) if selected.binary_search(&id).is_ok() => Some(Refusal::Body(diagnostic)),
                _ => None,
            })
            .collect();
        held.extend(calls.iter().filter_map(|call| {
            let verdicts = call.verdicts(&selected)?;
            Some(Refusal::Call {
                site: call.key.callsite,
                verdicts,
            })
        }));
        held
    }
}

type ValueTypes = ValueMap<Ty>;
/// A callee's refined argument surface, its contract verdict and the
/// diagnostic of a rejection. `None` means the callee declares no contract at
/// all, so there is nothing to verify. `Some` carries the verdict
/// `FunctionContract::apply` reached — answered, underconstrained, or rejected
/// — so a caller reads the verdict it needs instead of a type that already
/// lost which one happened. The diagnostic is present when the call is
/// proven to fault in this callee, and becomes a claim only when the call
/// reaches the callee ([`CallResolution::reach`]).
type RefinedCallSurface = (Vec<Ty>, Option<AppliedFunctionContract>, Option<Diagnostic>);
/// One reached call: what it resolved to, the activation demand it
/// contributes, and its return.
type ResolvedCall = (
    CallSiteResolution<CallSiteSummary>,
    Vec<ActivationContribution>,
    CallReturn,
);

/// A call the walk REACHED. It exists for every live call on a reached path;
/// a call proven dead never happens and so has no emission at all.
#[derive(Debug, Clone)]
struct CallEmission {
    key: CallSiteKey,
    resolution: CallSiteResolution<CallSiteSummary>,
    activations: Vec<ActivationContribution>,
    /// What a row that names no target answers (a callee nothing can narrow, a
    /// declared arrow). The row has no summary of its own, so its answer joins
    /// the callsite's one return when the rows merge.
    unnamed_return: Option<Ty>,
    /// Each target this call reached, with the verdict its callee's contract
    /// gave it. Present only for a resolved call.
    reached: Vec<Alternative>,
}

impl CallEmission {
    /// The verdicts worth holding: those of a call with an alternative that a
    /// surviving claim rejects, and those of a call that may answer without
    /// naming a target, whose unnamed alternative keeps the call from being
    /// proven to fault. `None` when the call can neither be rejected nor
    /// answer unnamed.
    fn verdicts(&self, selected: &[usize]) -> Option<CallVerdicts> {
        let alternatives: Vec<_> = self
            .reached
            .iter()
            .map(|alternative| Alternative {
                function: alternative.function,
                activation: alternative.activation.clone(),
                verdict: alternative.verdict.standing(selected),
            })
            .collect();
        let answers_unnamed = self.unnamed_return.is_some();
        let rejects = alternatives
            .iter()
            .any(|alternative| matches!(alternative.verdict, Verdict::Rejected(_)));
        (rejects || answers_unnamed).then_some(CallVerdicts {
            alternatives,
            answers_unnamed,
        })
    }
}

#[derive(Debug, Clone)]
struct ActivationContribution {
    key: ActivationKey,
    inputs: Vec<Ty>,
    /// What each input admitted where the caller passed it, before any
    /// narrowing of the caller's own. Empty until the call that sent it says.
    passed: Vec<MapReach>,
}

impl ActivationContribution {
    fn new(key: ActivationKey, inputs: Vec<Ty>) -> Self {
        Self {
            key,
            inputs,
            passed: Vec::new(),
        }
    }

    /// Records what the call's arguments were before the caller narrowed
    /// them. They are the last inputs: a closure's captures come first.
    fn passed_as(&mut self, args: &[MapReach]) {
        let Some(captures) = self.inputs.len().checked_sub(args.len()) else {
            return;
        };
        self.passed = std::iter::repeat_n(MapReach::NONE, captures)
            .chain(args.iter().copied())
            .collect();
    }
}

impl CallEmission {
    fn passed_as(&mut self, args: &[MapReach]) {
        for activation in &mut self.activations {
            activation.passed_as(args);
        }
    }
}

/// Joins what a call's arguments entered as into what the contributions of the
/// same call already say.
fn join_passed(into: &mut Vec<MapReach>, other: &[MapReach]) {
    if into.is_empty() {
        into.extend_from_slice(other);
    } else {
        super::super::map_base::join_reach_rows(into, other);
    }
}

/// A callsite reached down several scopes sends each callee one thing as far
/// as its callers are concerned: what the call site passes as a whole. Each
/// scope's contribution keeps its own narrowed inputs; what they entered as
/// is the join over the scopes.
fn join_passed_across_scopes(call: &mut CallEmission) {
    let mut joined = HashMap::<(FunctionId, usize), Vec<MapReach>>::default();
    for activation in &call.activations {
        join_passed(
            joined
                .entry((activation.key.function, activation.inputs.len()))
                .or_default(),
            &activation.passed,
        );
    }
    for activation in &mut call.activations {
        activation.passed = joined[&(activation.key.function, activation.inputs.len())].clone();
    }
}

/// The facts `Job::AnalyzeActivation` cannot conclude without: the activation's
/// function must be defined, its entry dispatch planned, and -- for a
/// non-extern, which alone gets a lowered body -- its body lowered. An
/// extern's wire ABI lives on its contract, not a `LowerFunction` job, so it
/// never gates on `LoweredBody`.
///
/// The activation itself, and its inputs, are not gated here: an activation
/// nothing claims yet has no producer to demand (`analyze_activation`'s own
/// early return answers that case), so naming it as a gate would demand a
/// producer that does not exist.
pub(super) fn analyze_activation_gates(world: &World, activation: &ActivationKey) -> Vec<FactKey> {
    let function = activation.function;
    let shape = world.function_body_shape(function);
    if let Some(gate) = shape.undefined_gate(function) {
        return vec![gate];
    }
    let mut gates = Vec::new();
    if matches!(shape, BodyShape::Clauses) && !world.has_fact(&FactKey::LoweredBody(function)) {
        gates.push(FactKey::LoweredBody(function));
    }
    if !world.has_fact(&FactKey::EntryDispatch(function)) {
        gates.push(FactKey::EntryDispatch(function));
    }
    // A callee in a module not yet defined costs its caller nothing to
    // discover: this reads the direct callees straight from the lowered
    // body this analysis is already about to walk, rather than deriving
    // `StaticCallees` just to learn which modules to wait on.
    for (_, module) in callees_awaiting_their_module(world, function) {
        if !gates.contains(&FactKey::ModuleDefined(module)) {
            gates.push(FactKey::ModuleDefined(module));
        }
    }
    gates
}

/// The functions `function`'s body calls directly that are not defined yet,
/// each with the module whose definition will define it. An analysis of
/// `function` waits on those modules.
pub(in crate::compiler2) fn callees_awaiting_their_module(
    world: &World,
    function: FunctionId,
) -> Vec<(FunctionId, ModuleId)> {
    if !matches!(world.function_body_shape(function), BodyShape::Clauses)
        || !world.has_fact(&FactKey::LoweredBody(function))
    {
        return Vec::new();
    }
    keying::direct_callees(world, function)
        .into_iter()
        .filter(|callee| world.function_defined_revision(*callee).is_none())
        .map(|callee| (callee, world.function_module(callee)))
        .filter(|(_, module)| {
            !module.is_global()
                && world.module_defined_revision(*module).is_none()
                && (world.module_has_source_state(*module) || world.is_runtime_module(*module))
        })
        .collect()
}

/// The conclusion of `job`, a job on an activation nothing claims, or `None`
/// when the activation is claimed. The job is the activation's analysis or the
/// runtime-demand derivation of one of its executables.
///
/// Nothing claims it when no caller has reached it yet or every caller has
/// withdrawn it. That is an answer, not a block: a wait here would have no
/// producer (`World::seed_activation_producer` refuses a key whose inputs
/// anything else supplies), and a wedged waiter stalls retraction-heavy
/// drives. The conclusion re-lists the job's standing claims AND the reads
/// standing behind them: claims keep the subscriptions that derived them, so
/// the parked cone stays exactly as final as its ground -- never settled from
/// amnesia. The `Activation` read wakes the job on a first or later claim.
/// What the activation contributed to its callees leaves with it.
pub(super) fn retire_unclaimed(world: &World, job: &Job, activation: &ActivationKey) -> Option<JobEffects> {
    let activation_fact = FactKey::Activation(activation.clone());
    if world.has_fact(&activation_fact) {
        return None;
    }
    if matches!(job, Job::DeriveRuntimeDemand(_)) {
        // A retired demand has no answer for transport. Its activation read
        // wakes it if a caller supplies this key again.
        return Some(JobEffects {
            reads: current_uses([activation_fact]),
            retired: true,
            ..JobEffects::default()
        });
    }
    let (outputs, standing_reads) = world.standing_claims_and_reads(job);
    // Order is immaterial: JobEffects.reads lands in the ledger's read SET.
    let mut reads: Vec<_> = standing_reads.into_iter().collect();
    reads.extend(current_uses([activation_fact]));
    let withdrawn_activations = outputs
        .iter()
        .filter_map(|fact| match fact {
            FactKey::ActivationInputs(key) => Some(key.clone()),
            _ => None,
        })
        .collect();
    Some(JobEffects {
        reads,
        outputs,
        withdrawn_activations,
        retired: true,
        ..JobEffects::default()
    })
}

/// Analyzes one rooted function activation against its lowered body.
///
/// The activation must already exist, and its function's definition, entry
/// dispatch, and (for a non-extern) lowered body must all be settled --
/// `analyze_activation_gates` is this job's start gate, so the scheduler
/// never starts it otherwise. It then walks only the dispatch-reachable
/// clauses, publishes direct callsite summaries, and settles the
/// activation's current return type.
pub(super) fn analyze_activation(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    activation: &ActivationKey,
) -> Result<JobEffects, FatalError> {
    walk_activation(world, tel, activation).map_err(|stop| stop.into_fatal(tel))
}

/// An analysis with nothing it can stand on yet says nothing: it withdraws its
/// map warnings and refusals and waits for what it lacks.
fn stand_down(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    activation: &ActivationKey,
    effects: JobEffects,
) -> JobEffects {
    world.replace_map_warnings(activation, Vec::new());
    world.release_refusals(tel, &Job::AnalyzeActivation(activation.clone()));
    effects
}

fn walk_activation(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    activation: &ActivationKey,
) -> Result<JobEffects, WalkStop> {
    let activation_inputs_fact = FactKey::ActivationInputs(activation.clone());
    let Some(alternatives) = world.activation_input_alternatives(activation) else {
        return Ok(stand_down(
            world,
            tel,
            activation,
            JobEffects::wait_on_current(activation_inputs_fact),
        ));
    };
    let mut input_rows: Vec<Vec<Ty>> = alternatives.rows().iter().map(|row| row.columns().to_vec()).collect();
    let mut row_entries: Vec<Rc<[MapReach]>> = alternatives.rows().iter().map(|row| row.entry().into()).collect();

    // `FunctionDefined`, `EntryDispatch(function)`, and `LoweredBody`
    // (non-extern only) are this job's start gate (`analyze_activation_gates`,
    // demanded by `Job::missing_gates`): the scheduler never starts this job
    // until all three exist, so none of them is waited for here.
    let function = activation.function;
    let function_fact = FactKey::FunctionDefined(function);
    let is_extern = world.function_body_shape(function).is_extern();
    let lowered_fact = FactKey::LoweredBody(function);
    let dispatch_fact = FactKey::EntryDispatch(function);

    let mut uses = UseCollector::new(Job::AnalyzeActivation(activation.clone()));
    let (possible_family, family) = match family_inputs(world, tel, activation, &mut uses) {
        Ok(family) => family,
        Err(pending) => {
            for wait in pending {
                uses.record_wait(wait);
            }
            let (reads, waits) = uses.into_reads_waits();
            let effects = JobEffects {
                reads,
                waits: waits.into_iter().collect(),
                ..JobEffects::default()
            };
            return Ok(stand_down(world, tel, activation, effects));
        }
    };
    if let Some(family) = &family {
        (input_rows, row_entries) =
            family.split_receiver_rows(world, tel, activation, &mut uses, input_rows, row_entries);
    }
    uses.read(FactKey::Activation(activation.clone()));
    uses.read(FactKey::ActivationInputs(activation.clone()));
    uses.read(function_fact);
    uses.read(dispatch_fact);
    if !is_extern {
        uses.read(lowered_fact);
    }
    let mut walk = SemanticWalk::new(&mut uses);
    walk.family = family;
    walk.possible_family = possible_family;
    let mut warnings = Vec::new();
    let mut outputs = Vec::new();
    let mut changed = Vec::new();

    let entry_dispatch = world.entry_dispatch(function);
    // Analyze each reachable path before combining its return, calls, and
    // diagnostics with other paths.
    let mut reachable_clauses = Vec::new();
    let mut entry_edges = ReachedEdges::of(entry_dispatch.clone());
    let mut row_clause_inputs = Vec::new();
    for columns in &input_rows {
        let dispatch_reachability = world.ask_reachability(function, &entry_dispatch, columns, &[]);
        entry_edges.absorb(&dispatch_reachability);
        let clause_inputs = outcome_paths(&dispatch_reachability.outcome_inputs)
            .into_iter()
            .filter_map(|(outcome, paths)| entry_dispatch.outcome(outcome).map(|outcome| (outcome.body_id, paths)))
            .collect::<Vec<_>>();
        reachable_clauses.extend(clause_inputs.iter().map(|(clause, _)| *clause));
        row_clause_inputs.push(clause_inputs);
    }
    let entry_reachability = super::super::semantic::EntryReachability::new(reachable_clauses);

    let mut analysis_calls = Vec::new();
    let mut answering_clauses = Vec::new();
    let mut walks = EntryWalkTable::new();
    let mut value_types = ValueMap::new();
    // The activation's return evidence. A path with no value yet is
    // `Unknown`, `Awaited` or `NeverReturns`, never the type `none`, which
    // remains a provable fact (a body all of whose paths halt). The stored
    // fact keeps a value or nothing (`PathResult::evidence`); at the fixpoint
    // the two coincide, mid-climb only readers of settled facts may conflate
    // them, and the settled gate keeps everyone else out.
    let mut return_evidence = if is_extern {
        PathResult::Unknown(UnknownWhy::ExternWithoutContract)
    } else {
        PathResult::NO_PATH
    };
    // An extern has no body to walk: this block never runs for it, and its
    // return evidence comes entirely from the contract loop that follows --
    // the declaration is its only witness, so that evidence is set directly
    // rather than refined against a walked observation that does not exist.
    let lowered_body = (!is_extern).then(|| world.lowered_body(function));
    if let Some(LoweredBody::Clauses { clauses, entries, .. }) = lowered_body.as_deref() {
        for (row_entry, row_clauses) in row_entries.iter().zip(&row_clause_inputs) {
            for (clause_id, paths) in row_clauses {
                let clause = &clauses[*clause_id as usize];
                let clause_return = analyze_paths(world, &mut walk, paths.clone(), |world, walk, clause_inputs| {
                    // Input evidence that has not caught up to the clause's
                    // arity cannot bind its params. Like an absent capture,
                    // incomplete evidence yields no evidence — the analysis
                    // re-runs when the joined inputs grow. Never `any`.
                    if clause.params.len() > clause_inputs.len() {
                        return Ok(PathResult::Unknown(UnknownWhy::ClauseInputShort));
                    }
                    let mut values = SemanticValues {
                        row: row_entry.clone(),
                        ..SemanticValues::default()
                    };
                    for ((value, ty), entered) in clause
                        .params
                        .iter()
                        .copied()
                        .zip(clause_inputs.iter().cloned())
                        .zip(row_entry.iter().copied())
                    {
                        values.bind_input(world.types(), value, ty, entered);
                    }
                    for argument in &clause.arguments {
                        let ty = super::super::dispatch_reachability::project_subject(
                            world.types_mut(),
                            &entry_dispatch,
                            &clause_inputs,
                            &[],
                            argument.subject,
                        );
                        values.insert(argument.parameter, ty);
                    }
                    if walk.family.is_some() {
                        values.source = Some((*clause_id as usize, clause_inputs.into()));
                    }
                    merge_value_types(world, &mut value_types, &values);
                    analyze_entry(
                        world,
                        tel,
                        entries.as_slice(),
                        clause.entry,
                        values,
                        &mut walks,
                        &mut value_types,
                        &mut analysis_calls,
                        activation,
                        walk,
                    )
                })?;
                if clause_return.evidence().is_some_and(|ty| !world.types().is_empty(&ty)) {
                    answering_clauses.push(*clause_id);
                }
                return_evidence = join_path_results(world, return_evidence, clause_return);
            }
        }
        judge_map_bases(
            world,
            std::mem::take(&mut walks.map_bases),
            &mut walk.claims,
            &mut warnings,
        );
    }
    answering_clauses.sort_unstable();
    answering_clauses.dedup();
    for columns in &input_rows {
        if let Some(contract_return_ty) = activation_contract_return(world, function, columns, walk.uses) {
            return_evidence = if is_extern {
                // An extern's declaration is its only witness: the contract
                // applied to this row IS the return, not a refinement of a
                // walked body that does not exist. Distinct rows join by
                // union, the same rule the clause arm above uses.
                join_path_results(world, return_evidence, PathResult::Value(contract_return_ty))
            } else {
                match return_evidence {
                    PathResult::Value(ty) => {
                        PathResult::Value(refine_observed_return(world, ty, Some(contract_return_ty)))
                    }
                    PathResult::Unknown(_) | PathResult::Awaited | PathResult::NeverReturns(_) => return_evidence,
                }
            };
        }
    }

    analysis_calls = coalesce_call_emissions(world, analysis_calls)?;

    // Read before the loop below overwrites each callsite's stored targets.
    let withdrawn_activations = superseded_activations(world, activation, &analysis_calls);
    let mut callsite_summary_changed = false;
    let mut emitted_activations = HashSet::default();
    let mut emitted_activation_inputs = HashMap::<(&ActivationKey, &[Ty]), usize>::default();
    let mut activation_input_contributions: Vec<(ActivationKey, ActivationInput)> = Vec::new();
    for call in &analysis_calls {
        // EVERY reached callsite defines its summary, resolved or not: the
        // unresolved answer is a value. The summary is world data, not a
        // fact; a change to it moves `ActivationAnalyzed`, the one fact its
        // readers wait on.
        callsite_summary_changed |= super::super::drive::ExecutionContext::new(world, tel)
            .define_callsite_summary(call.key.clone(), call.resolution.clone());
        let targets_changed = world.define_callsite_targets(call.key.clone(), CallSiteTargets::of(&call.resolution));
        let followed = lowered_body
            .as_deref()
            .and_then(|body| body.callsite_tail(call.key.callsite))
            .is_some_and(|tail| follows_call_site(world, function, tail));
        if followed {
            let targets_fact = FactKey::CallSiteTargets(call.key.clone());
            outputs.push(targets_fact.clone());
            if targets_changed {
                changed.push(targets_fact);
            }
        }
        for callee_activation in &call.activations {
            if emitted_activations.insert(callee_activation.key.clone()) {
                outputs.push(FactKey::Activation(callee_activation.key.clone()));
                outputs.push(FactKey::ActivationInputs(callee_activation.key.clone()));
            }
            // One analysis is one publisher. The same exact evidence reached
            // through several rows or arms is therefore one contribution,
            // while another row for this key remains a distinct alternative.
            let closed = lowered_body
                .as_deref()
                .map(|body| {
                    body.literal_call_inputs(
                        call.key.callsite,
                        callee_activation.key.function,
                        callee_activation.inputs.len(),
                    )
                })
                .unwrap_or_default();
            let callee = callee_activation.key.function;
            let direct = matches!(
                lowered_body.as_deref().and_then(|body| body.callsite_tail(call.key.callsite)),
                Some(LoweredTail::DirectCall { callee: target, .. }) if target.function() == Some(callee)
            );
            let bounded = direct
                && world
                    .body_keying(callee)
                    .is_some_and(|keying| keying.cycle_inputs_bounded);
            if bounded {
                walk.uses.read(FactKey::Recursive(callee));
                walk.uses.read(FactKey::StaticReach(callee));
            }
            let bounded = bounded && world.reach_returns_to(callee, function);
            match emitted_activation_inputs.entry((&callee_activation.key, callee_activation.inputs.as_slice())) {
                Entry::Vacant(slot) => {
                    slot.insert(activation_input_contributions.len());
                    activation_input_contributions.push((
                        callee_activation.key.clone(),
                        ActivationInput {
                            columns: callee_activation.inputs.clone(),
                            passed: callee_activation.passed.clone(),
                            bounded,
                            closed,
                        },
                    ));
                }
                Entry::Occupied(slot) => {
                    let (_, standing) = &mut activation_input_contributions[*slot.get()];
                    standing.bounded &= bounded;
                    standing.closed.retain(|i| closed.contains(i));
                    join_passed(&mut standing.passed, &callee_activation.passed);
                }
            }
            // Publishing `Activation(callee_activation.key)` is unconditional
            // here, regardless of what `prepare_function_call` read or
            // waited for on the callee's `ReturnType`: discovering a callee
            // and reading its return are separate questions. This is the
            // record site this completion's own `World::complete_job` reads
            // back: `demand_recorded_needs` demands the callee's first
            // analysis the instant this completion is recorded, rather than
            // waiting for the agenda to drain.
        }
    }

    // A cumulative fact's STORE must be empty whenever its fact is absent, or
    // a re-claim after retraction would mint revision 0 while carrying real
    // reader-visible content -- a silent missed movement. Retiring an
    // activation clears its slot, which keeps this true.
    debug_assert!(
        world.has_fact(&FactKey::ReturnType(activation.clone()))
            || world.activation_return_evidence(activation).is_none(),
        "a ReturnType claim is absent while its store holds content -- revision-0 minting would lie"
    );
    let held = std::mem::take(&mut walk.claims).into_held(&analysis_calls);
    world.replace_map_warnings(activation, warnings);
    world.hold_refusals(tel, Job::AnalyzeActivation(activation.clone()), held);
    if !walk.withholds_return() {
        let return_changed = super::super::drive::ExecutionContext::new(world, tel)
            .define_activation_return(activation, return_evidence.evidence())
            .map_err(|diverged| emit_return_did_not_converge(world, function, diverged))?;
        let return_fact = FactKey::ReturnType(activation.clone());
        outputs.push(return_fact.clone());
        if return_changed {
            changed.push(return_fact);
        }
    }

    emit_semantic_walk(
        tel,
        activation,
        walks.entries_walked,
        world.take_reachability_tally(),
        return_evidence,
        walk.withholds_return(),
    );
    let trimmed = TrimmedPlans::of(world.types(), entry_edges, std::mem::take(&mut walks.cases));
    outputs.extend([FactKey::NameableModules, FactKey::Raisable(activation.root)]);
    let written = std::mem::take(&mut walks.raised);
    let calls_a_value_that_can_fail = walks.calls_a_value_that_can_fail;
    let written = written
        .iter()
        .flat_map(|ty| world.raised_by(ty))
        .map(|raised| (RaiseKind::Error, raised))
        .collect::<Vec<_>>();
    for (kind, raised) in written.into_iter().chain(raises_of(
        world,
        function,
        &trimmed,
        &analysis_calls,
        &input_rows,
        calls_a_value_that_can_fail,
    )) {
        world.note_raisable(activation.root, kind, raised, &mut changed);
    }
    let analysis_changed = super::super::drive::ExecutionContext::new(world, tel).define_activation_analysis(
        activation,
        ActivationAnalysis {
            input_rows,
            entry_reachability,
            answering_clauses,
            trimmed,
            reachable_entries: {
                let mut entries = walks.answers.keys().copied().collect::<Vec<_>>();
                entries.sort_by_key(|entry| entry.as_u32());
                entries
            },
            unreachable_call_tails: walks
                .empty_call_tails
                .into_iter()
                .filter_map(|(id, empty)| empty.then_some(id))
                .collect(),

            // The callsites this analysis RESOLVED. An unresolved edge names
            // no targets, so the products keyed off this list -- materialized
            // call edges, runtime demand, the canonical call-edge snapshot --
            // see exactly what they always saw.
            callsites: analysis_calls
                .iter()
                .filter_map(|call| call.resolution.resolved().map(|_| call.key.callsite))
                .collect(),
            value_types,
        },
    );
    let analyzed_fact = FactKey::ActivationAnalyzed(activation.clone());
    outputs.push(analyzed_fact.clone());
    if analysis_changed || callsite_summary_changed {
        changed.push(analyzed_fact);
    }

    let (reads, waits) = uses.into_reads_waits();
    Ok(JobEffects {
        reads,
        waits: waits.into_iter().collect(),
        outputs: dedupe_facts(outputs),
        changed: dedupe_facts(changed),
        activation_input_contributions,
        withdrawn_activations,
        ..JobEffects::default()
    })
}

/// The activations this analysis's callsites used to name and a resolved
/// callsite now replaces: their input rows from this publisher are stale.
/// Only knowledge withdraws. A callsite that is unresolved now, or that the
/// walk no longer reaches, is silent, so the callees it last named stand.
fn superseded_activations(world: &World, activation: &ActivationKey, calls: &[CallEmission]) -> Vec<ActivationKey> {
    let named_by = |callsite: &CallSiteKey| -> Vec<ActivationKey> {
        world
            .callsite_summary(callsite)
            .map(|summary| {
                summary
                    .targets
                    .iter()
                    .filter_map(|target| target.activation.clone())
                    .collect()
            })
            .unwrap_or_default()
    };
    let mut resolved_now = HashSet::default();
    let mut named_now = HashSet::<ActivationKey>::default();
    let mut previously_named = Vec::new();
    for call in calls {
        let Some(summary) = call.resolution.resolved() else {
            continue;
        };
        resolved_now.insert(call.key.callsite);
        named_now.extend(summary.targets.iter().filter_map(|target| target.activation.clone()));
        previously_named.extend(named_by(&call.key));
    }
    let mut silent_about = HashSet::<ActivationKey>::default();
    if let Some(previous) = world.activation_analysis(activation) {
        for callsite in previous
            .callsites
            .iter()
            .filter(|callsite| !resolved_now.contains(*callsite))
        {
            silent_about.extend(named_by(&CallSiteKey {
                activation: activation.clone(),
                callsite: *callsite,
            }));
        }
    }
    let mut superseded = Vec::new();
    for key in previously_named {
        if key != *activation && !named_now.contains(&key) && !silent_about.contains(&key) && !superseded.contains(&key)
        {
            superseded.push(key);
        }
    }
    superseded
}

/// What this activation can raise. A decision the types leave able to fail,
/// a call whose receiver reaches beyond every target, a call through a value
/// not proven to be a function of its arity, and the failure an extern declares each raise an
/// error of one exception module. An extern
/// that delivers its argument raises whatever it is called with, under the
/// kind it declares.
fn raises_of(
    world: &mut World,
    function: FunctionId,
    trimmed: &TrimmedPlans,
    calls: &[CallEmission],
    input_rows: &[Vec<Ty>],
    calls_a_value_that_can_fail: bool,
) -> Vec<(RaiseKind, Raised)> {
    let failing_plans = trimmed
        .entry
        .iter()
        .chain(trimmed.cases.values())
        .filter(|plan| plan.can_fail())
        .filter_map(|plan| plan.last_resort.as_ref());
    let summaries = calls.iter().filter_map(|call| call.resolution.resolved());
    let call_misses = summaries.clone().filter_map(|summary| summary.last_resort.as_ref());
    let calls_nothing = summaries
        .flat_map(|summary| &summary.targets)
        .any(|target| matches!(target.callee, SelectedCallee::Undefined(_)));
    let mut atoms = failing_plans
        .chain(call_misses)
        .filter_map(LastResort::exception)
        .map(str::to_string)
        .collect::<Vec<_>>();
    if calls_nothing {
        atoms.extend(["Elixir.UndefinedFunctionError", "Elixir.ArgumentError"].map(str::to_string));
    }
    if calls_a_value_that_can_fail {
        atoms.push("Elixir.ErlangError".to_string());
    }
    let (source, surface) = world.function_definition(function);
    let delivers = surface.extern_delivers;
    if let Some(raises) = &surface.extern_raises {
        let (namespace, exception) = (source.namespace, raises.exception.clone());
        atoms.push(world.module_alias_atom(namespace, &exception));
    }
    let mut raises = atoms
        .into_iter()
        .map(|atom| {
            let name = ModuleName::from_atom_name(&atom).expect("an exception's atom names a module");
            (RaiseKind::Error, Raised::Exception(world.reference_module(name)))
        })
        .collect::<Vec<_>>();
    if let Some(kind) = delivers {
        for delivered in input_rows.iter().filter_map(|row| row.first()) {
            raises.extend(world.raised_by(delivered).into_iter().map(|raised| (kind, raised)));
        }
    }
    raises
}

/// How many distinct (entry, scope) pairs this activation's walk actually
/// visited. A join reached again with a scope the walk table already answered
/// costs nothing further, so this count grows with the entries the body
/// contains rather than with the number of paths that reach them.
/// `reachability_asks` counts the clause-reachability questions the run put to
/// the world, `reachability_repeats` those answered from memory, and
/// `reachability_live` the answers the world holds when the run ends.
fn emit_semantic_walk(
    tel: &impl crate::telemetry::Telemetry,
    activation: &ActivationKey,
    entries_walked: u64,
    reachability: fz_types::AnswerCounts,
    result: PathResult,
    withheld: bool,
) {
    let (kind, why) = result.kind();
    tel.dispatch(
        &["fz", "compiler2", "semantic", "walk"],
        &crate::measurements! {
            entries_walked: entries_walked,
            reachability_asks: reachability.asks,
            reachability_repeats: reachability.repeats,
            reachability_live: reachability.live,
        },
        &crate::metadata! {
            function_id: u64::from(activation.function.as_u32()),
            root_id: u64::from(activation.root.as_u32()),
            arrow: u64::from(activation.arrow.as_u32()),
            return_kind: kind.to_string(),
            return_why: why.to_string(),
            return_withheld: withheld,
        },
    );
}

/// Every fact use the body walk has made, and whether it has crossed an
/// awaited call on any path. An unknown absorbs the return: once
/// [`Self::mark_unknown`] is called, [`Self::withholds_return`] answers true
/// for the rest of this activation's analysis.
struct SemanticWalk<'a> {
    possible_family: Option<FactKey>,
    family: Option<FamilyInputs>,
    uses: &'a mut UseCollector,
    reached_unknown: bool,
    claims: WalkClaims,
}

struct CallResolution<'a> {
    values: &'a SemanticValues,
    site: CallSiteId,
    uses: &'a mut UseCollector,
    claims: &'a mut WalkClaims,
    reached: Vec<Alternative>,
}

impl CallResolution<'_> {
    /// Publishes a target with the verdict its contract gave it: the one place
    /// a target and its verdict meet. A rejection is claimed here, so a path
    /// that reaches the target stands behind it.
    fn reach(&mut self, callee: &SelectedCallee, activation: Option<&ActivationKey>, rejection: Option<Diagnostic>) {
        let (SelectedCallee::Function(function) | SelectedCallee::ProviderBoundary(function)) = callee else {
            return;
        };
        let verdict = match rejection {
            Some(diagnostic) => Verdict::Rejected(vec![Rejection {
                claim: self.claims.reject(),
                diagnostic,
            }]),
            None => Verdict::Admitted,
        };
        self.reached.push(Alternative {
            function: *function,
            activation: activation.cloned(),
            verdict,
        });
    }

    /// The call's reached targets, for the emission of a resolved call.
    fn take_reached(&mut self, resolution: &CallSiteResolution<CallSiteSummary>) -> Vec<Alternative> {
        let reached = std::mem::take(&mut self.reached);
        if resolution.is_unresolved() {
            Vec::new()
        } else {
            reached
        }
    }
}

impl<'a> SemanticWalk<'a> {
    fn new(uses: &'a mut UseCollector) -> Self {
        Self {
            possible_family: None,
            family: None,
            uses,
            reached_unknown: false,
            claims: WalkClaims::default(),
        }
    }

    fn call<'b>(&'b mut self, site: CallSiteId, values: &'b SemanticValues) -> CallResolution<'b> {
        CallResolution {
            values,
            site,
            uses: self.uses,
            claims: &mut self.claims,
            reached: Vec::new(),
        }
    }

    fn mark_unknown(&mut self) {
        self.reached_unknown = true;
    }

    fn withholds_return(&self) -> bool {
        self.reached_unknown
    }
}

fn analyze_entry(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    entries: &[LoweredEntry],
    entry_id: super::super::body::ControlEntryId,
    values: SemanticValues,
    walks: &mut EntryWalkTable,
    value_types: &mut ValueTypes,
    calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<PathResult, WalkStop> {
    // What this walk finds depends only on the entry and the scope flowing
    // in. A join reached again with the same scope answers with the same
    // evidence it already recorded -- walking it again would record nothing
    // new (`merge_value_types` and every call-emission join are idempotent on
    // equal input), so the second arrival just returns the stored answer.
    if let Some(answer) = walks.get(entry_id, &values) {
        walk.claims.selected.extend_from_slice(&answer.claims);
        return Ok(answer.ty);
    }
    let mark = walk.claims.selected.len();
    let entry = &entries[entry_id.as_u32() as usize];
    let mut local = values.clone();
    apply_steps(world, &entry.steps, &mut local, calls, activation, walk)?;
    merge_value_types(world, value_types, &local);
    let answer = analyze_tail(
        world,
        tel,
        entries,
        entry_id,
        &entry.tail,
        &local,
        walks,
        value_types,
        calls,
        activation,
        walk,
    )?;
    let mut claims = walk.claims.selected[mark..].to_vec();
    claims.sort_unstable();
    claims.dedup();
    walks.record(
        entry_id,
        values,
        EntryAnswer {
            ty: answer,
            claims: claims.into_boxed_slice(),
        },
    );
    Ok(answer)
}

fn apply_steps(
    world: &mut World,
    steps: &[LoweredStep],
    values: &mut SemanticValues,
    calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<(), WalkStop> {
    for step in steps {
        apply_step(world, step, values, calls, activation, walk)?;
    }
    Ok(())
}

/// Run one step, then spread "unknown" from its inputs to its outputs.
fn apply_step(
    world: &mut World,
    step: &LoweredStep,
    values: &mut SemanticValues,
    calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<(), WalkStop> {
    let mut used = Vec::new();
    super::super::body::step_used_values(step, &mut used);
    let step_saw_unknown = values.any_unknown(used);
    apply_step_evidence(world, step, values, calls, activation)?;
    if step_saw_unknown {
        walk.mark_unknown();
        for defined in super::super::body::step_defined_values(step) {
            values.mark_unknown(defined);
        }
    }
    Ok(())
}

fn apply_step_evidence(
    world: &mut World,
    step: &LoweredStep,
    values: &mut SemanticValues,
    _calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
) -> Result<(), WalkStop> {
    match step {
        LoweredStep::Const { value, literal } => {
            let literal_ty = literal_term_ty(world, literal);
            if let LiteralTerm::Ground(crate::ground_value::GroundValue::Int(n)) = literal {
                values.int_constants.insert(*value, *n);
            }
            values.insert(*value, literal_ty);
        }
        LoweredStep::Tuple { value, items } => {
            if let Some(tuple) = tuple_ty(world.types_mut(), values, items) {
                values.insert(*value, tuple);
            }
        }
        LoweredStep::List { value, items, tail, .. } => {
            if let Some(list) = list_ty(world, values, items, *tail, activation) {
                values.insert(*value, list);
            }
        }
        LoweredStep::Map { value, entries, .. } => {
            if let Some(map) = map_ty(world, values, entries) {
                values.insert(*value, map);
            }
        }
        LoweredStep::MapUpdate {
            value,
            ok,
            base,
            entries,
            ..
        } => {
            let Some(base_ty) = value_ty(values, *base) else {
                return Ok(());
            };
            let mut map_ty = base_ty;
            let mut keys = Vec::with_capacity(entries.len());
            let mut keys_are_literal = true;
            for (entry_key, item) in entries {
                let Some(key) = lowered_map_key(world, values, entry_key) else {
                    return Ok(());
                };
                let Some(item_ty) = value_ty(values, *item) else {
                    return Ok(());
                };
                if let Some(key) = key {
                    map_ty = world.types_mut().refine_map_field(&map_ty, &key, &item_ty);
                    keys.push(key);
                } else {
                    keys_are_literal = false;
                    let Some(key_ty) = value_ty(values, entry_key.value) else {
                        return Ok(());
                    };
                    map_ty = match world.types_mut().widen_map_at_key_type(&map_ty, &key_ty, &item_ty) {
                        Some(widened) => widened,
                        None => world.types_mut().map_top(),
                    };
                }
            }
            let types = world.types_mut();
            let cannot_miss = keys_are_literal
                && keys
                    .into_iter()
                    .all(|key| !types.can_miss(&base_ty, &KeyAt::Exact(key)));
            let ok_ty = if cannot_miss {
                types.bool_lit(true)
            } else {
                types.bool()
            };
            values.insert(*ok, ok_ty);
            values.insert(*value, map_ty);
        }
        LoweredStep::Struct { value, module, fields } => {
            let Some(field_tys) = fields
                .iter()
                .map(|(_, value)| value_ty(values, *value))
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(());
            };
            // `fields` is already ordered against the struct's schema by body
            // lowering (which waited on `StructDefined` before producing this
            // step), so the field names travel with the step itself — no
            // separate schema lookup needed here.
            let field_names = fields.iter().map(|(name, _)| name.clone()).collect::<Vec<_>>();
            let struct_ty = world.struct_module_value_ty(*module, &field_names, &field_tys);
            values.insert(*value, struct_ty);
        }
        LoweredStep::Bitstring { value, fields } => {
            let Some(ty) = constructed_bitstring_ty(world, values, fields) else {
                return Ok(());
            };
            values.insert(*value, ty);
        }
        LoweredStep::FunctionRef { value, function } => {
            let arity = world.function_arity(*function);
            values.insert(
                *value,
                world.types_mut().fn_ref_lit(ClosureTarget(function.as_u32()), arity),
            );
        }
        LoweredStep::Lambda {
            value,
            function,
            captures,
        } => {
            let Some(captures) = captures
                .iter()
                .map(|capture| value_ty(values, *capture))
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(());
            };
            let closure = world.closure_ty(*function, captures);
            values.insert(*value, closure);
        }
        LoweredStep::BinaryOp { value, op, left, right } => {
            let (Some(left), Some(right)) = (value_ty(values, *left), value_ty(values, *right)) else {
                return Ok(());
            };
            values.insert(*value, lowered_binop_ty(world, *op, left, right));
        }
        LoweredStep::UnaryOp { value, op, input } => {
            let Some(input) = value_ty(values, *input) else {
                return Ok(());
            };
            values.insert(*value, lowered_unop_ty(world, *op, input));
        }
        LoweredStep::MapIndex {
            value,
            base,
            key: index_key,
        } => {
            let Some(base_ty) = value_ty(values, *base) else {
                return Ok(());
            };
            let Some(key) = lowered_map_key(world, values, index_key) else {
                return Ok(());
            };
            let key = match key {
                Some(key) => KeyAt::Exact(key),
                None => match value_ty(values, index_key.value) {
                    Some(key_ty) => KeyAt::OfType(key_ty),
                    None => {
                        values.insert(*value, any_ty(world));
                        return Ok(());
                    }
                },
            };
            values.insert(*value, map_read_ty(world, &base_ty, &key));
        }
        LoweredStep::FieldAccess { value, base, field } => {
            let Some(base_ty) = value_ty(values, *base) else {
                return Ok(());
            };
            let key = KeyAt::Exact(MapKey::Atom(field.clone()));
            values.insert(*value, map_read_ty(world, &base_ty, &key));
        }
        LoweredStep::PopHandler => {}
        LoweredStep::Open { .. } | LoweredStep::Fill { .. } => {
            unreachable!("destination steps are derived for an executable after its activation is analysed")
        }
    }
    Ok(())
}

/// The types the enclosing scope holds a dispatch's pinned values at, by pin.
fn pinned_tys(values: &SemanticValues, pinned: &[ValueId]) -> Vec<Option<Ty>> {
    pinned.iter().map(|pin| value_ty(values, *pin)).collect()
}

/// What `base[key]` and `base.key` answer: the value the key holds when
/// present, beside `nil` when `base` may lack it. `any` when no member of
/// `base` can hold the key.
fn map_read_ty(world: &mut World, base: &Ty, key: &KeyAt) -> Ty {
    let types = world.types_mut();
    let Some(value) = types.value_at(base, key) else {
        return types.any();
    };
    if !types.can_miss(base, key) {
        return value;
    }
    let nil = types.nil();
    types.union(value, nil)
}

/// Join two stored return facts. `None` (no value) is the identity; values
/// join by union, which preserves closure identities. The walk's own paths
/// join through [`join_path_results`], which also keeps the reason a path has
/// no value.
fn join_evidence(world: &mut World, a: Option<Ty>, b: Option<Ty>) -> Option<Ty> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(a), Some(b)) if a == b => Some(a),
        (Some(a), Some(b)) => Some(world.types_mut().union(a, b)),
    }
}

/// Why a path has no value yet. Every reason is the absence of a fact the walk
/// needs, so the path may still answer once that fact arrives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum UnknownWhy {
    /// The clause's joined input evidence has fewer columns than its params.
    ClauseInputShort,
    /// A direct call's argument has no type in scope.
    DirectCallOperand,
    /// A module-value call's module has no type in scope.
    ModuleValueOperand,
    /// A closure call's callee or argument has no type in scope.
    ClosureCallOperand,
    /// A dispatch input has no type in scope.
    DispatchOperand,
    /// A delivered value has no type in scope.
    DeliveredValue,
    /// The callee is a partner in this climb and has not yet produced a value.
    PartnerRead,
    /// The callee's type still has variables, so no target can be named.
    CalleeTypeOpen,
    /// An extern, which has no body to walk, whose declared contract applied
    /// to none of its input rows, so nothing yet witnesses its return.
    ExternWithoutContract,
}

/// Why a path provably does not return.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum NoReturnWhy {
    /// No path contributed: no clause of the body was reached, a dispatch or
    /// receive had no reachable arm, or the join folded no results (the seed of
    /// every fold). It is the weakest reason and the identity of the join.
    NoPath,
    /// A callee list that came out empty: no target to return from.
    NoTargets,
    /// The lowered body says control never gets here.
    Unreachable,
    /// A protocol call no implementation provides the callback for.
    NoImpl,
    /// A callee whose concluded answer produced no value.
    CalleeNeverReturns,
}

/// What a path through the walk answers, with the reason when it answers no
/// value. [`Self::Value`] is evidence; the other variants contribute no value
/// to a join but keep apart why, which stored facts (`Option<Ty>`) cannot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PathResult {
    /// No evidence yet; more facts may produce some.
    Unknown(UnknownWhy),
    /// A wait is registered that will wake this run.
    Awaited,
    /// The path provably does not return.
    NeverReturns(NoReturnWhy),
    Value(Ty),
}

impl PathResult {
    /// The join of no paths.
    const NO_PATH: Self = PathResult::NeverReturns(NoReturnWhy::NoPath);

    /// What the stored facts keep of a path: a value or nothing.
    fn evidence(self) -> Option<Ty> {
        match self {
            PathResult::Value(ty) => Some(ty),
            PathResult::Unknown(_) | PathResult::Awaited | PathResult::NeverReturns(_) => None,
        }
    }

    /// The telemetry name of the answer's kind.
    fn kind(self) -> (&'static str, &'static str) {
        match self {
            PathResult::Value(_) => ("value", ""),
            PathResult::Awaited => ("awaited", ""),
            PathResult::Unknown(why) => (
                "unknown",
                match why {
                    UnknownWhy::ClauseInputShort => "clause_input_short",
                    UnknownWhy::DirectCallOperand => "direct_call_operand",
                    UnknownWhy::ModuleValueOperand => "module_value_operand",
                    UnknownWhy::ClosureCallOperand => "closure_call_operand",
                    UnknownWhy::DispatchOperand => "dispatch_operand",
                    UnknownWhy::DeliveredValue => "delivered_value",
                    UnknownWhy::PartnerRead => "partner_read",
                    UnknownWhy::CalleeTypeOpen => "callee_type_open",
                    UnknownWhy::ExternWithoutContract => "extern_without_contract",
                },
            ),
            PathResult::NeverReturns(why) => (
                "never_returns",
                match why {
                    NoReturnWhy::NoPath => "no_path",
                    NoReturnWhy::NoTargets => "no_targets",
                    NoReturnWhy::Unreachable => "unreachable",
                    NoReturnWhy::NoImpl => "no_impl",
                    NoReturnWhy::CalleeNeverReturns => "callee_never_returns",
                },
            ),
        }
    }
}

/// Join two path results. A value is evidence and joins by union; every other
/// answer contributes no value, but the join keeps the strongest reason when
/// no side has a value: Awaited > Unknown > NeverReturns, so a join never
/// claims "never returns" while some path may still answer. Within a kind the
/// later-declared reason wins.
fn join_path_results(world: &mut World, a: PathResult, b: PathResult) -> PathResult {
    match (a, b) {
        (PathResult::Value(a), PathResult::Value(b)) if a == b => PathResult::Value(a),
        (PathResult::Value(a), PathResult::Value(b)) => PathResult::Value(world.types_mut().union(a, b)),
        (PathResult::Value(ty), PathResult::Awaited)
        | (PathResult::Value(ty), PathResult::Unknown(_))
        | (PathResult::Value(ty), PathResult::NeverReturns(_))
        | (PathResult::Awaited, PathResult::Value(ty))
        | (PathResult::Unknown(_), PathResult::Value(ty))
        | (PathResult::NeverReturns(_), PathResult::Value(ty)) => PathResult::Value(ty),
        (PathResult::Awaited, PathResult::Awaited)
        | (PathResult::Awaited, PathResult::Unknown(_))
        | (PathResult::Awaited, PathResult::NeverReturns(_))
        | (PathResult::Unknown(_), PathResult::Awaited)
        | (PathResult::NeverReturns(_), PathResult::Awaited) => PathResult::Awaited,
        (PathResult::Unknown(a), PathResult::Unknown(b)) => PathResult::Unknown(a.max(b)),
        (PathResult::Unknown(why), PathResult::NeverReturns(_))
        | (PathResult::NeverReturns(_), PathResult::Unknown(why)) => PathResult::Unknown(why),
        (PathResult::NeverReturns(a), PathResult::NeverReturns(b)) => PathResult::NeverReturns(a.max(b)),
    }
}

/// What a called function's return currently is, for the caller resolving
/// the call. [`World::answer_use`] decides which a given read becomes: a
/// partner's current answer or a concluded one is `Known` when it has a value,
/// and otherwise says why it has none (`Unknown` mid-climb, `NeverReturns`
/// once concluded); anything still waited for is `Awaited`.
///
/// `Unknown` and `NeverReturns` end the path. `Awaited` does not: the caller
/// marks the delivered value unknown and keeps walking past it, so a later,
/// independent call in the same body is still discovered this run, and the
/// run's own return publishes nothing new, so it never rises from a path
/// whose true value nobody has seen yet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CallReturn {
    Known(Ty),
    Awaited,
    Unknown(UnknownWhy),
    NeverReturns(NoReturnWhy),
}

impl CallReturn {
    fn evidence(self) -> Option<Ty> {
        self.path().evidence()
    }

    fn path(self) -> PathResult {
        match self {
            CallReturn::Known(ty) => PathResult::Value(ty),
            CallReturn::Awaited => PathResult::Awaited,
            CallReturn::Unknown(why) => PathResult::Unknown(why),
            CallReturn::NeverReturns(why) => PathResult::NeverReturns(why),
        }
    }

    fn of_path(path: PathResult) -> Self {
        match path {
            PathResult::Value(ty) => CallReturn::Known(ty),
            PathResult::Awaited => CallReturn::Awaited,
            PathResult::Unknown(why) => CallReturn::Unknown(why),
            PathResult::NeverReturns(why) => CallReturn::NeverReturns(why),
        }
    }

    /// The only constructor that mints `Awaited`. Every production site
    /// reaches it with `uses` already carrying the wait that will wake this
    /// run, so a path that mints `Awaited` with nothing left to wake it
    /// fails here immediately.
    fn awaited(uses: &UseCollector) -> Self {
        debug_assert!(
            uses.has_waits(),
            "CallReturn::Awaited minted with no wait registered to wake it"
        );
        CallReturn::Awaited
    }
}

/// Which parameters of a function feed a `reads:` extern's tuple and index.
#[derive(Clone, Copy)]
struct ForwardedRead {
    tuple: usize,
    index: usize,
    /// What the function adds to its index parameter before the extern reads
    /// with it: `-1` for `g(t, i - 1)`.
    index_offset: i64,
}

/// The `reads:` extern a function's first clause forwards two of its own
/// parameters to, as `tuple_param` and `index_param`: `def f(t, i) ... do
/// g(t, i)` where `g` is declared `reads: :field`. The extern's property is
/// then the function's, on those parameters.
fn forwarded_read(world: &mut World, function: FunctionId) -> Option<ForwardedRead> {
    world.function_defined_revision(function)?;
    let (namespace, name, arity, forwarded) = forwarding_head(world, function)?;
    let callee = match world.lookup_callable_namespace(namespace, &name, arity)? {
        NamespaceSymbol::Function(callee) | NamespaceSymbol::Callable(callee) => callee,
        NamespaceSymbol::Macro(_)
        | NamespaceSymbol::Module(_)
        | NamespaceSymbol::Type(_)
        | NamespaceSymbol::Splice(_) => return None,
    };
    world.function_defined_revision(callee)?;
    matches!(surface_reads(world, callee), Some(ExternReads::TupleField)).then_some(forwarded)
}

/// What the first clause of `function` says before anything is looked up: the
/// namespace it is written in, the name and arity of the unqualified call that
/// is its whole body, and which parameters that call's two arguments are.
fn forwarding_head(world: &World, function: FunctionId) -> Option<(Namespace, String, usize, ForwardedRead)> {
    let (source, surface) = world.function_definition(function);
    let clause = surface.clauses.first()?;
    let body = match &clause.body.node {
        Expr::Block(exprs) if exprs.len() == 1 => &exprs[0].node,
        other => other,
    };
    let Expr::Call(target, call_args) = body else {
        return None;
    };
    let callee = CallableName::for_call(&target.node, call_args.len())?;
    if callee.module.is_some() {
        return None;
    }
    let param_of = |arg: &Spanned<Expr>| match &arg.node {
        Expr::Var(var) => clause
            .params
            .iter()
            .position(|param| matches!(&param.node, Pattern::Var(bound) if bound == var)),
        _ => None,
    };
    // The index may be a parameter shifted by a constant: `i + 1`, `i - 1`.
    let shifted_param_of = |arg: &Spanned<Expr>| match &arg.node {
        Expr::BinOp(op @ (BinOp::Add | BinOp::Sub), base, shift) => {
            let Expr::Int(shift) = shift.node else {
                return None;
            };
            let offset = if *op == BinOp::Sub { shift.checked_neg()? } else { shift };
            Some((param_of(base)?, offset))
        }
        _ => Some((param_of(arg)?, 0)),
    };
    let [tuple, index] = call_args.as_slice() else {
        return None;
    };
    let (index, index_offset) = shifted_param_of(index)?;
    let forwarded = ForwardedRead {
        tuple: param_of(tuple)?,
        index,
        index_offset,
    };
    Some((source.namespace, callee.name, call_args.len(), forwarded))
}

/// The first clause is the one that reads; every other clause of such a
/// function must be one that never answers a value.
const READING_CLAUSE: u32 = 0;

/// Whether every clause of `function` that `activation` reaches, other than
/// the reading one, answers no value: only then is the call's value the
/// reading clause's alone.
fn only_reading_clause_answers(
    world: &World,
    activations: &[ActivationContribution],
    function: FunctionId,
    uses: &mut UseCollector,
) -> bool {
    let mut callee_activations = activations
        .iter()
        .filter(|callee| callee.key.function == function)
        .peekable();
    if callee_activations.peek().is_none() {
        return false;
    }
    callee_activations.all(|callee| {
        uses.read(FactKey::ActivationAnalyzed(callee.key.clone()));
        world.activation_analysis(&callee.key).is_some_and(|analysis| {
            analysis
                .answering_clauses
                .iter()
                .all(|clause| *clause == READING_CLAUSE)
        })
    })
}

/// The one function a call reaches: the one it names, or, for `m.f(a)`, the one
/// every callee of the module value resolved to.
fn callee_function(callee: &DirectCallee, emission: Option<&CallEmission>) -> Option<FunctionId> {
    match callee {
        DirectCallee::Function(function) => Some(*function),
        DirectCallee::ModuleValue { .. } => {
            let mut functions = emission?.activations.iter().map(|callee| callee.key.function);
            let first = functions.next()?;
            functions.all(|function| function == first).then_some(first)
        }
    }
}

/// A call to a function that forwards its parameters to a `reads:` extern,
/// with a constant index: the call holds field `index` of the tuple's type,
/// provided no other clause of the function can answer a value.
/// When the tuple is known to be a tuple and none the type admits has that
/// field, no value can come back: the call is a proven fault, reported at the
/// call as a spec violation, as a call outside a spec's domain is. A library
/// body is not judged (`function_contract_is_enforced`).
#[allow(clippy::too_many_arguments)]
fn narrow_forwarded_read(
    world: &mut World,
    activation: &ActivationKey,
    callsite: CallSiteId,
    emission: Option<&CallEmission>,
    callee: &DirectCallee,
    args: &[CallArg],
    values: &SemanticValues,
    call_return: CallReturn,
    uses: &mut UseCollector,
) -> Result<CallReturn, WalkStop> {
    let CallReturn::Known(ty) = call_return else {
        return Ok(call_return);
    };
    let Some(function) = callee_function(callee, emission) else {
        return Ok(call_return);
    };
    let Some(read) = forwarded_read(world, function) else {
        return Ok(call_return);
    };
    let Some(written) = args
        .get(read.index)
        .and_then(|arg| values.int_constants.get(&arg.value))
    else {
        return Ok(call_return);
    };
    let sound =
        emission.is_some_and(|emission| only_reading_clause_answers(world, &emission.activations, function, uses));
    if !sound {
        return Ok(call_return);
    }
    let Some(tuple) = args.get(read.tuple).and_then(|arg| value_ty(values, arg.value)) else {
        return Ok(call_return);
    };
    // An index below the first field is past every tuple as surely as one
    // above the last.
    let field = match written
        .checked_add(read.index_offset)
        .and_then(|at| usize::try_from(at).ok())
    {
        Some(index) => world.types_mut().tuple_field_type(&tuple, index),
        None => none_ty(world),
    };
    if world.types().is_empty(&field) {
        let judged = world.types().is_tuple_type(&tuple)
            && !world.types().is_empty(&tuple)
            && !world.is_bootstrap(world.function_definition(activation.function).0.owner);
        if judged {
            return Err(emit_field_past_every_arity(world, &tuple, *written, callsite.span()));
        }
        return Ok(call_return);
    }
    let narrowed = world.types_mut().intersect(ty, field);
    Ok(CallReturn::Known(narrowed))
}

fn emit_field_past_every_arity(world: &World, tuple: &Ty, index: i64, span: Span) -> WalkStop {
    let observed = world.types().display_for_diag(tuple);
    WalkStop::failed(
        Diagnostic::error(
            codes::SPEC_VIOLATION,
            format!("field {index} lies outside every tuple the argument can be, {observed}"),
            span,
        )
        .with_label("this read always fails"),
    )
}

/// Join two targets of the same call (several protocol targets, or several
/// closure clauses). A target with no value is the identity, exactly like
/// `join_evidence`, and keeps its reason (see [`join_path_results`]);
/// `Awaited` dominates, because the call's true return depends on every
/// target's, and one target left unanswered leaves the whole call unanswered
/// too.
fn join_call_return(world: &mut World, a: CallReturn, b: CallReturn) -> CallReturn {
    match (a, b) {
        (CallReturn::Awaited, _) | (_, CallReturn::Awaited) => CallReturn::Awaited,
        (a @ (CallReturn::Known(_) | CallReturn::Unknown(_) | CallReturn::NeverReturns(_)), b) => {
            CallReturn::of_path(join_path_results(world, a.path(), b.path()))
        }
    }
}

/// The paths that reach each outcome, in outcome order. Reachability yields one
/// row per path -- a clause `%{b: b}` is missed by non-maps and by maps
/// without `b` -- and every path of one outcome binds the same clause.
fn outcome_paths(outcome_inputs: &[(OutcomeId, Vec<Ty>)]) -> Vec<(OutcomeId, Vec<Vec<Ty>>)> {
    let mut grouped: Vec<(OutcomeId, Vec<Vec<Ty>>)> = Vec::new();
    for (outcome, roots) in outcome_inputs {
        match grouped.last_mut() {
            Some((last, paths)) if last == outcome => paths.push(roots.clone()),
            _ => grouped.push((*outcome, vec![roots.clone()])),
        }
    }
    grouped
}

/// Analyzes one outcome's clause once per path that reaches it, and judges a
/// spec violation on the outcome as a whole: the call is refused only when
/// every path refuses it, because the clause body sees all of its paths at
/// once. A surviving path supplies the return evidence; an all-faulting call keeps its real targets.
fn analyze_paths(
    world: &mut World,
    walk: &mut SemanticWalk,
    mut paths: Vec<Vec<Ty>>,
    mut analyze: impl FnMut(&mut World, &mut SemanticWalk, Vec<Ty>) -> Result<PathResult, WalkStop>,
) -> Result<PathResult, WalkStop> {
    if paths.len() == 1 {
        return analyze(world, walk, paths.remove(0));
    }
    analyze_each_path(world, walk, paths, &mut analyze)
}

fn analyze_each_path(
    world: &mut World,
    walk: &mut SemanticWalk,
    paths: Vec<Vec<Ty>>,
    analyze: &mut impl FnMut(&mut World, &mut SemanticWalk, Vec<Ty>) -> Result<PathResult, WalkStop>,
) -> Result<PathResult, WalkStop> {
    let mut joined = PathResult::NO_PATH;
    let mut refused_joined = PathResult::NO_PATH;
    let mut survivors = 0;
    let mut refusals = Vec::new();
    for path in paths {
        let mark = walk.claims.selected.len();
        let ty = analyze(world, walk, path)?;
        let claims = walk.claims.selected.split_off(mark);
        if claims.is_empty() {
            survivors += 1;
            joined = join_path_results(world, joined, ty);
        } else {
            refusals.extend(claims);
            refused_joined = join_path_results(world, refused_joined, ty);
        }
    }
    if survivors == 0 {
        walk.claims.selected.extend(refusals);
        return Ok(refused_joined);
    }
    Ok(joined)
}

/// Analyze one entry reached as a plain branch (no delivered value).
#[allow(clippy::too_many_arguments)]
fn analyze_branch(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    entries: &[LoweredEntry],
    entry_id: super::super::body::ControlEntryId,
    values: &SemanticValues,
    params: &[(ValueId, Ty)],
    walks: &mut EntryWalkTable,
    value_types: &mut ValueTypes,
    calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<PathResult, WalkStop> {
    let scope = entry_scope(entries, entry_id, values, None, params);
    analyze_entry(
        world,
        tel,
        entries,
        entry_id,
        scope,
        walks,
        value_types,
        calls,
        activation,
        walk,
    )
}

/// Whether a call's callee or any of its arguments still carries an
/// awaited call's placeholder rather than a value the call can resolve
/// against.
fn call_inputs_unknown(values: &SemanticValues, callee: Option<ValueId>, args: &[CallArg]) -> bool {
    callee.is_some_and(|callee| values.is_unknown(callee)) || values.any_unknown(args.iter().map(|arg| arg.value))
}

#[allow(clippy::too_many_arguments)]
fn analyze_tail(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    entries: &[LoweredEntry],
    entry_id: super::super::body::ControlEntryId,
    tail: &LoweredTail,
    values: &SemanticValues,
    walks: &mut EntryWalkTable,
    value_types: &mut ValueTypes,
    calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<PathResult, WalkStop> {
    match tail {
        LoweredTail::Value { value, dest } => deliver_tail_value(
            world,
            tel,
            entries,
            dest,
            *value,
            values,
            walks,
            value_types,
            calls,
            activation,
            walk,
        ),
        LoweredTail::DirectCall {
            value,
            callsite,
            callee,
            args,
            dest,
        } => {
            let direct_return =
                matches!(callee, DirectCallee::Function(_)) && matches!(dest, ControlDestination::Return);
            if direct_return && let Some(fact) = walk.possible_family.take() {
                walk.uses.read(fact);
            }
            let proof_site = direct_return && walk.family.is_some();
            let Some(arg_types) = args
                .iter()
                .map(|arg| value_ty(values, arg.value))
                .collect::<Option<Vec<_>>>()
            else {
                if proof_site {
                    walks.observe_call_tail(entry_id, false);
                }
                calls.push(reached_but_unresolved(activation, *callsite));
                return Ok(PathResult::Unknown(UnknownWhy::DirectCallOperand));
            };
            let (emission, call_return) = if call_inputs_unknown(values, callee.module_value(), args) {
                if proof_site {
                    walks.observe_call_tail(entry_id, false);
                }
                calls.push(reached_but_unresolved(activation, *callsite));
                (None, CallReturn::awaited(walk.uses))
            } else {
                match callee {
                    DirectCallee::Function(callee) => {
                        let site = PublishingSite {
                            source: activation.function,
                            entry: entry_id,
                            destination: *callee,
                        };
                        let alternatives = walk
                            .family
                            .as_ref()
                            .and_then(|family| call_rows(family, world, activation, site, values, &arg_types));
                        if proof_site {
                            walks
                                .observe_call_tail(entry_id, alternatives.as_ref().is_some_and(|rows| rows.is_empty()));
                        }
                        let mut resolution = walk.call(*callsite, values);
                        match alternatives {
                            Some(rows) => resolve_stack_call(world, tel, activation, *callee, rows, &mut resolution)?,
                            None => resolve_direct_call(
                                world,
                                tel,
                                activation,
                                *callsite,
                                *callee,
                                arg_types,
                                &mut resolution,
                            )?,
                        }
                    }
                    DirectCallee::ModuleValue { module, function } => {
                        let Some(module_ty) = value_ty(values, *module) else {
                            calls.push(reached_but_unresolved(activation, *callsite));
                            return Ok(PathResult::Unknown(UnknownWhy::ModuleValueOperand));
                        };
                        resolve_module_value_call(
                            world,
                            tel,
                            activation,
                            *callsite,
                            module_ty,
                            function,
                            arg_types,
                            &mut walk.call(*callsite, values),
                        )?
                    }
                }
            };
            let call_return = narrow_forwarded_read(
                world,
                activation,
                *callsite,
                emission.as_ref(),
                callee,
                args,
                values,
                call_return,
                walk.uses,
            )?;
            if let Some(mut emission) = emission {
                let passed = args
                    .iter()
                    .map(|arg| values.entered(world.types(), arg.value))
                    .collect::<Vec<_>>();
                emission.passed_as(&passed);
                calls.push(emission);
            }
            deliver_call_return(
                world,
                tel,
                entries,
                dest,
                *value,
                call_return,
                values,
                walks,
                value_types,
                calls,
                activation,
                walk,
            )
        }
        LoweredTail::ClosureCall {
            value,
            callsite,
            callee,
            args,
            dest,
        } => {
            let (Some(callee_ty), Some(arg_types)) = (
                value_ty(values, *callee),
                args.iter()
                    .map(|arg| value_ty(values, arg.value))
                    .collect::<Option<Vec<_>>>(),
            ) else {
                calls.push(reached_but_unresolved(activation, *callsite));
                return Ok(PathResult::Unknown(UnknownWhy::ClosureCallOperand));
            };
            let (emission, call_return) = if call_inputs_unknown(values, Some(*callee), args) {
                calls.push(reached_but_unresolved(activation, *callsite));
                (None, CallReturn::awaited(walk.uses))
            } else {
                resolve_closure_call(
                    world,
                    tel,
                    activation,
                    *callsite,
                    callee_ty,
                    arg_types,
                    &mut walk.call(*callsite, values),
                )?
            };
            if let Some(mut emission) = emission {
                let settled = matches!(emission.resolution, CallSiteResolution::Resolved(_))
                    || callee_is_a_dynamic_edge(world, callee_ty)
                    || callee_takes_no_call_of_arity(world.types(), callee_ty, args.len());
                if settled {
                    let check = callee_check(world.types(), callee_ty, args.len());
                    walks.calls_a_value_that_can_fail |= check.can_fail();
                }
                let passed = args
                    .iter()
                    .map(|arg| values.entered(world.types(), arg.value))
                    .collect::<Vec<_>>();
                emission.passed_as(&passed);
                calls.push(emission);
            }
            deliver_call_return(
                world,
                tel,
                entries,
                dest,
                *value,
                call_return,
                values,
                walks,
                value_types,
                calls,
                activation,
                walk,
            )
        }
        LoweredTail::If {
            then_entry, else_entry, ..
        } => {
            let then_ty = analyze_branch(
                world,
                tel,
                entries,
                *then_entry,
                values,
                &[],
                walks,
                value_types,
                calls,
                activation,
                walk,
            )?;
            let else_ty = analyze_branch(
                world,
                tel,
                entries,
                *else_entry,
                values,
                &[],
                walks,
                value_types,
                calls,
                activation,
                walk,
            )?;
            Ok(join_path_results(world, then_ty, else_ty))
        }
        LoweredTail::Dispatch {
            inputs,
            dispatch,
            bindings,
            ..
        } => {
            let Some(input_tys) = inputs
                .iter()
                .map(|input| value_ty(values, *input))
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(PathResult::Unknown(UnknownWhy::DispatchOperand));
            };
            if values.any_unknown(inputs.iter().copied()) {
                // A dispatch picks its path from the value itself; an
                // awaited call's placeholder cannot stand in for that
                // choice, so the walk stops here rather than guessing a
                // branch the real value might not take.
                walk.mark_unknown();
                return Ok(PathResult::Awaited);
            }
            let pins = pinned_tys(values, &bindings.pinned);
            let reachability = world.ask_reachability(activation.function, &dispatch.plan, &input_tys, &pins);
            if let Some(site) = &dispatch.map_base {
                let at_site = world.types().map_reach(&input_tys[0]);
                let entered = values.entered(world.types(), inputs[0]);
                walks.observe_map_base(
                    world,
                    BaseObservation {
                        site: site.clone(),
                        row: values.row.clone(),
                        at_site,
                        shown: Some(input_tys[0]),
                        entered,
                    },
                );
            }
            walks
                .cases
                .entry(entry_id)
                .or_insert_with(|| ReachedEdges::of(dispatch.plan.clone()))
                .absorb(&reachability);
            let fail_reachable = reachability.fail_reachable;
            if fail_reachable && dispatch.plan.last_resort == Some(LastResort::Raise) {
                walks.raised.push(input_tys[0]);
            }
            let mut merged = PathResult::NO_PATH;
            for (outcome, paths) in outcome_paths(&reachability.outcome_inputs) {
                let edge = dispatch.outcome(outcome);
                let arm_entry = edge.target;
                let arm_ty = analyze_paths(world, walk, paths, |world, walk, refined_inputs| {
                    let params = edge
                        .arguments
                        .iter()
                        .map(|argument| {
                            (
                                argument.parameter,
                                super::super::dispatch_reachability::project_subject(
                                    world.types_mut(),
                                    &dispatch.plan,
                                    &refined_inputs,
                                    &pins,
                                    argument.subject,
                                ),
                            )
                        })
                        .collect::<Vec<_>>();
                    let mut refined_values = values.clone();
                    for (input, ty) in inputs.iter().copied().zip(refined_inputs) {
                        refined_values.narrow(world.types(), input, ty);
                    }
                    analyze_branch(
                        world,
                        tel,
                        entries,
                        arm_entry,
                        &refined_values,
                        &params,
                        walks,
                        value_types,
                        calls,
                        activation,
                        walk,
                    )
                })?;
                merged = join_path_results(world, merged, arm_ty);
            }
            let Some(miss_entry) = dispatch.miss_entry.filter(|_| fail_reachable) else {
                return Ok(merged);
            };
            let miss_ty = analyze_branch(
                world,
                tel,
                entries,
                miss_entry,
                values,
                &[],
                walks,
                value_types,
                calls,
                activation,
                walk,
            )?;
            Ok(join_path_results(world, merged, miss_ty))
        }
        LoweredTail::Receive(receive) => {
            // Mailbox messages are a runtime boundary: `any` is earned here.
            let any = world.types_mut().any();
            let mut merged = PathResult::NO_PATH;
            let pins = pinned_tys(values, &receive.bindings.pinned);
            let reachability = world.ask_reachability(activation.function, &receive.dispatch, &[any], &pins);
            for (outcome, paths) in outcome_paths(&reachability.outcome_inputs) {
                let edge = receive.outcomes.get(outcome.0 as usize).expect("winning receive edge");
                let clause_ty = analyze_paths(world, walk, paths, |world, walk, refined_inputs| {
                    let clause_params = edge
                        .arguments
                        .iter()
                        .map(|argument| {
                            (
                                argument.parameter,
                                super::super::dispatch_reachability::project_subject(
                                    world.types_mut(),
                                    &receive.dispatch,
                                    &refined_inputs,
                                    &pins,
                                    argument.subject,
                                ),
                            )
                        })
                        .collect::<Vec<_>>();
                    analyze_branch(
                        world,
                        tel,
                        entries,
                        edge.target,
                        values,
                        &clause_params,
                        walks,
                        value_types,
                        calls,
                        activation,
                        walk,
                    )
                })?;
                merged = join_path_results(world, merged, clause_ty);
            }
            if let Some(after) = &receive.after {
                let after_ty = analyze_branch(
                    world,
                    tel,
                    entries,
                    after.entry,
                    values,
                    &[],
                    walks,
                    value_types,
                    calls,
                    activation,
                    walk,
                )?;
                merged = join_path_results(world, merged, after_ty);
            }
            Ok(merged)
        }
        LoweredTail::Try { body, handler, .. } => {
            let body_ty = analyze_branch(
                world,
                tel,
                entries,
                *body,
                values,
                &[],
                walks,
                value_types,
                calls,
                activation,
                walk,
            )?;
            // The handler runs once for each kind of raise its program can
            // make, on what that kind hands over. The reason of an error and
            // the exception name beside it are `any`; the reason of a throw or
            // an exit is its value.
            let any = world.types_mut().any();
            walk.uses.read(FactKey::Raisable(activation.root));
            let mut joined = body_ty;
            for kind in RaiseKind::ALL {
                let Some(raised) = world.raisable_ty(activation.root, kind) else {
                    continue;
                };
                let kind_is_error = kind == RaiseKind::Error;
                let kind = world.types_mut().atom_lit(kind.name());
                let params = entries[handler.as_u32() as usize]
                    .params
                    .iter()
                    .enumerate()
                    .map(|(index, param)| {
                        (
                            *param,
                            match index {
                                0 => kind,
                                1 => raised,
                                2 if kind_is_error => any,
                                2 => raised,
                                _ => any,
                            },
                        )
                    })
                    .collect::<Vec<_>>();
                let handler_ty = analyze_branch(
                    world,
                    tel,
                    entries,
                    *handler,
                    values,
                    &params,
                    walks,
                    value_types,
                    calls,
                    activation,
                    walk,
                )?;
                joined = join_path_results(world, joined, handler_ty);
            }
            Ok(joined)
        }
        // Control no execution reaches contributes no value: the join
        // identity, not a type.
        LoweredTail::Unreachable => Ok(PathResult::NeverReturns(NoReturnWhy::Unreachable)),
    }
}

#[allow(clippy::too_many_arguments)]
fn deliver_tail_value(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    entries: &[LoweredEntry],
    dest: &ControlDestination,
    value: ValueId,
    values: &SemanticValues,
    walks: &mut EntryWalkTable,
    value_types: &mut ValueTypes,
    calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<PathResult, WalkStop> {
    // The value may have picked up its unknown mark anywhere upstream in
    // this entry's steps, not only at a call tail, so a plain `Value` tail
    // delivering it flags the run too.
    if values.is_unknown(value) {
        walk.mark_unknown();
    }
    // No evidence for the delivered value means no evidence for the path.
    let Some(delivered) = value_ty(values, value) else {
        return Ok(PathResult::Unknown(UnknownWhy::DeliveredValue));
    };
    // A proven-empty value is evidence: nothing flows past this point, the
    // path is dead.
    if world.types().is_empty(&delivered) {
        return Ok(PathResult::Value(delivered));
    }
    match dest {
        ControlDestination::Return => Ok(PathResult::Value(delivered)),
        ControlDestination::Deliver(entry_id) => {
            let scope = entry_scope(entries, *entry_id, values, Some((value, delivered)), &[]);
            analyze_entry(
                world,
                tel,
                entries,
                *entry_id,
                scope,
                walks,
                value_types,
                calls,
                activation,
                walk,
            )
        }
    }
}

/// Delivers a resolved call's [`CallReturn`] into the walk that reached it.
#[allow(clippy::too_many_arguments)]
fn deliver_call_return(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    entries: &[LoweredEntry],
    dest: &ControlDestination,
    value: ValueId,
    call_return: CallReturn,
    values: &SemanticValues,
    walks: &mut EntryWalkTable,
    value_types: &mut ValueTypes,
    calls: &mut Vec<CallEmission>,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<PathResult, WalkStop> {
    let delivered_ty = match call_return {
        CallReturn::Known(ty) => ty,
        CallReturn::Awaited => {
            walk.mark_unknown();
            any_ty(world)
        }
        CallReturn::Unknown(why) => return Ok(PathResult::Unknown(why)),
        CallReturn::NeverReturns(why) => return Ok(PathResult::NeverReturns(why)),
    };
    let mut delivered = values.clone();
    delivered.insert(value, delivered_ty);
    if matches!(call_return, CallReturn::Awaited) {
        delivered.mark_unknown(value);
    }
    merge_value_types(world, value_types, &delivered);
    deliver_tail_value(
        world,
        tel,
        entries,
        dest,
        value,
        &delivered,
        walks,
        value_types,
        calls,
        activation,
        walk,
    )
}

/// Build an entry's scope from whatever evidence exists. Captures are the
/// TRANSITIVE free-value closure (`compute_entry_captures`): an entry lists
/// values only its children read, so a missing capture must not suppress the
/// entry — every read enforces its own availability via `value_ty`, and a
/// child entry re-scopes and gates itself.
fn entry_scope(
    entries: &[LoweredEntry],
    entry_id: super::super::body::ControlEntryId,
    values: &SemanticValues,
    delivered: Option<(ValueId, Ty)>,
    params: &[(ValueId, Ty)],
) -> SemanticValues {
    let entry = &entries[entry_id.as_u32() as usize];
    let mut scope = values.empty_scope();
    if let Some((source, value)) = delivered
        && let Some(input) = entry.origin.input_value()
    {
        scope.insert(input, value);
        // The delivered value crosses into the child entry under a new
        // name; its unknown-ness must cross with it, or a value built from
        // an awaited call would look like ordinary evidence one step later.
        if values.is_unknown(source) {
            scope.mark_unknown(input);
        }
    }
    for (param, value) in params {
        scope.insert(*param, *value);
    }
    for capture in &entry.captures {
        if scope.contains_key(capture) {
            continue;
        }
        scope.inherit(values, *capture);
    }
    scope
}

/// The walk reached this callsite and could not even build its call: an
/// operand on the path has no evidence yet. The edge still publishes — that
/// is the law that lets an omitted edge mean "no longer reached".
fn reached_but_unresolved(activation: &ActivationKey, callsite: CallSiteId) -> CallEmission {
    CallEmission {
        key: CallSiteKey {
            activation: activation.clone(),
            callsite,
        },
        resolution: CallSiteResolution::Unresolved,
        activations: Vec::new(),
        unnamed_return: None,
        reached: Vec::new(),
    }
}

fn call_rows(
    family: &FamilyInputs,
    world: &mut World,
    caller: &ActivationKey,
    site: PublishingSite,
    values: &SemanticValues,
    actual: &[Ty],
) -> Option<Vec<Vec<Ty>>> {
    let (clause, inputs) = values.source.as_ref()?;
    let body = world.lowered_body(caller.function);
    let LoweredBody::Clauses { clauses, .. } = &*body;
    let params = &clauses.get(*clause)?.params;
    family.publish(
        world.types_mut(),
        site,
        |slot| values.get(params.get(slot)?).or_else(|| inputs.get(slot)).copied(),
        actual,
    )
}

fn resolve_stack_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    function: FunctionId,
    rows: Vec<Vec<Ty>>,
    call: &mut CallResolution,
) -> Result<(Option<CallEmission>, CallReturn), WalkStop> {
    let mut combined = None;
    let mut answer = CallReturn::NeverReturns(NoReturnWhy::NoTargets);
    for row in rows {
        let (emission, returned) = resolve_direct_call(world, tel, caller, call.site, function, row, call)?;
        answer = join_call_return(world, answer, returned);
        if let Some(emission) = emission {
            if let Some(first) = &mut combined {
                merge_call_emission(world, first, emission)?;
            } else {
                combined = Some(emission);
            }
        }
    }
    Ok((combined, answer))
}

fn resolve_direct_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    callsite: CallSiteId,
    function: FunctionId,
    arg_types: Vec<Ty>,
    call: &mut CallResolution,
) -> Result<(Option<CallEmission>, CallReturn), WalkStop> {
    // A proven-empty argument type is a real fact: no value can reach this
    // call, the path is dead. (Absence cannot arrive here — an unresolved
    // upstream call already short-circuited the path.) A call that never
    // happens is no edge, so it publishes nothing: that is the one thing the
    // fact's absence still says (fz-kdt.69.2).
    if world.types().has_empty_argument(&arg_types) {
        return Ok((None, CallReturn::Known(none_ty(world))));
    }

    let (resolution, activations, call_return) =
        resolve_function_call(world, tel, caller, function, arg_types, callsite.span(), call)?;
    let reached = call.take_reached(&resolution);
    Ok((
        Some(CallEmission {
            key: CallSiteKey {
                activation: caller.clone(),
                callsite,
            },
            resolution,
            activations,
            unnamed_return: None,
            reached,
        }),
        call_return,
    ))
}

/// Resolves `m.f(a)` from the type of `m`: one target per module the type
/// names, each selected by its module's atom.
///
/// The type has to be a finite set of atoms. One atom leaves one target, an
/// ordinary direct call; several leave a choice the run-time dispatch makes
/// by reading the module value.
#[allow(clippy::too_many_arguments)]
fn resolve_module_value_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    callsite: CallSiteId,
    module_ty: Ty,
    function: &str,
    arg_types: Vec<Ty>,
    call: &mut CallResolution,
) -> Result<(Option<CallEmission>, CallReturn), WalkStop> {
    if callee_has_no_inhabitants(world.types(), module_ty) || arg_types.iter().any(|arg| world.types().is_empty(arg)) {
        return Ok((None, CallReturn::Known(none_ty(world))));
    }
    let emission = |resolution, activations, reached| CallEmission {
        key: CallSiteKey {
            activation: caller.clone(),
            callsite,
        },
        resolution,
        activations,
        unnamed_return: None,
        reached,
    };
    if world.types().has_vars(&module_ty) {
        return Ok((
            Some(emission(CallSiteResolution::Unresolved, Vec::new(), Vec::new())),
            CallReturn::Unknown(UnknownWhy::CalleeTypeOpen),
        ));
    }
    let receiver = module_value_receiver(
        world,
        caller,
        module_ty,
        function,
        arg_types.len(),
        callsite.span(),
        call.uses,
    )?;
    let Some(receiver) = receiver else {
        return Ok((
            Some(emission(CallSiteResolution::Unresolved, Vec::new(), Vec::new())),
            CallReturn::awaited(call.uses),
        ));
    };
    let origin = CallOrigin {
        caller: caller.function,
        span: callsite.span(),
    };
    if !every_module_callee_ready(world, &receiver.callees, origin, call.uses) {
        return Ok((
            Some(emission(CallSiteResolution::Unresolved, Vec::new(), Vec::new())),
            CallReturn::awaited(call.uses),
        ));
    }
    // Every callee is keyed before any is prepared: preparing one waits on
    // its return, and a call that then turns out unready would leave that
    // wait standing with no row of the caller's behind it.
    let mut planned = Vec::new();
    for (selector, callee) in receiver.callees {
        let plan = if world.protocol_callback(callee).is_some() {
            None
        } else {
            Some(plan_direct_call(
                world,
                caller,
                callee,
                arg_types.clone(),
                callsite.span(),
                call,
            )?)
        };
        planned.push((selector, callee, plan));
    }
    if let Some(unready) = planned.iter().find_map(|(_, _, plan)| match plan {
        Some(DirectCallPlan::Done((CallSiteResolution::Unresolved, _, awaited))) => Some(*awaited),
        _ => None,
    }) {
        return Ok((
            Some(emission(CallSiteResolution::Unresolved, Vec::new(), Vec::new())),
            unready,
        ));
    }
    let mut targets = Vec::new();
    let mut activations = Vec::new();
    let mut call_return = CallReturn::NeverReturns(NoReturnWhy::NoTargets);
    for (selector, callee, plan) in planned {
        let (resolution, callee_activations, callee_return) = match plan {
            None => resolve_function_call(world, tel, caller, callee, arg_types.clone(), callsite.span(), call)?,
            Some(DirectCallPlan::Done(resolved)) => resolved,
            Some(DirectCallPlan::Keyed(keyed)) => prepare_keyed_call(world, call, caller, keyed),
        };
        let CallSiteResolution::Resolved(summary) = resolution else {
            return Ok((
                Some(emission(CallSiteResolution::Unresolved, Vec::new(), Vec::new())),
                callee_return,
            ));
        };
        targets.extend(summary.targets.into_iter().map(|target| CallTargetSummary {
            selector: Some(selector),
            ..target
        }));
        activations.extend(callee_activations);
        call_return = join_call_return(world, call_return, callee_return);
    }
    if let Some((selector, undefined)) = receiver.miss {
        let never = none_ty(world);
        if targets.is_empty() {
            call_return = CallReturn::Known(never);
        }
        targets.push(CallTargetSummary {
            selector: Some(selector),
            ..call_target_summary(
                world,
                SelectedCallee::Undefined(std::rc::Rc::new(undefined)),
                arg_types,
                None,
                None,
                Some(never),
            )
        });
    }
    let return_ty = call_return.evidence();
    let resolution = CallSiteResolution::Resolved(CallSiteSummary {
        targets,
        return_ty,
        last_resort: None,
    });
    let reached = call.take_reached(&resolution);
    Ok((Some(emission(resolution, activations, reached)), call_return))
}

/// What the receiver of `m.f(a)` can be: the modules that have `f`, each
/// beside the atom type that selects it, and the rest of the receiver's type,
/// on which the call raises.
struct ModuleValueReceiver {
    callees: Vec<(Ty, FunctionId)>,
    miss: Option<(Ty, UndefinedFunction)>,
}

/// Reads the receiver's type. A type that lists its atoms names its modules
/// itself. Any other atom can be any module a value can name, so the call
/// chooses among those that have the function. `None` while one of those
/// modules is still to be defined.
#[allow(clippy::too_many_arguments)]
fn module_value_receiver(
    world: &mut World,
    caller: &ActivationKey,
    module_ty: Ty,
    function: &str,
    arity: usize,
    call_span: Span,
    uses: &mut UseCollector,
) -> Result<Option<ModuleValueReceiver>, WalkStop> {
    let any_atom = world.types_mut().atom();
    let atoms = world.types_mut().intersect(module_ty, any_atom);
    if world.types().is_empty(&atoms) {
        return Err(emit_never_a_module(world, module_ty, function, arity, call_span));
    }
    let listed = world.types().atom_literals(&atoms);
    let ModuleCallees {
        callees,
        modules_without,
    } = if listed.is_empty() {
        let call = ReferencingCall {
            caller: caller.function,
            name: function.to_string(),
            arity,
        };
        let Some(nameable) = nameable_module_callees(world, atoms, &call, call_span, uses) else {
            return Ok(None);
        };
        nameable
    } else {
        ModuleCallees {
            callees: listed_module_callees(world, caller, listed, function, arity, call_span)?,
            modules_without: Vec::new(),
        }
    };
    let mut rest = module_ty;
    for (selector, _) in &callees {
        rest = world.types_mut().difference(rest, *selector);
    }
    let miss = (!world.types().is_empty(&rest)).then(|| {
        let undefined = UndefinedFunction {
            function: function.to_string(),
            arity,
            modules_without,
        };
        (rest, undefined)
    });
    Ok(Some(ModuleValueReceiver { callees, miss }))
}

/// The function `function/arity` of each module the receiver's type lists,
/// beside the atom type that selects it.
fn listed_module_callees(
    world: &mut World,
    caller: &ActivationKey,
    atoms: Vec<String>,
    function: &str,
    arity: usize,
    call_span: Span,
) -> Result<Vec<(Ty, FunctionId)>, WalkStop> {
    let requester = InterfaceRequester {
        owner: world.function_definition(caller.function).0.owner,
        module: world.function_module(caller.function),
        span: call_span,
    };
    atoms
        .into_iter()
        .map(|atom| {
            let Some(name) = ModuleName::from_atom_name(&atom) else {
                return Err(emit_atom_names_no_module(&atom, function, arity, call_span));
            };
            let module = world.reference_module(name);
            world.note_module_reference_expectation(module, requester.clone());
            let callee = world
                .module_public_function(module, function, arity, requester.clone())
                .map_err(|diagnostic| WalkStop::failed(*diagnostic))?;
            Ok((world.types_mut().atom_lit(&atom), callee))
        })
        .collect()
}

/// The modules that have a function, each beside the atom type that selects
/// it, and the atoms of the modules that lack it.
struct ModuleCallees {
    callees: Vec<(Ty, FunctionId)>,
    modules_without: Vec<String>,
}

/// The function whose body makes a call, and where.
#[derive(Clone, Copy)]
struct CallOrigin {
    caller: FunctionId,
    span: Span,
}

/// A call that waits on `module` remembers who made it, so a stall on that
/// module can name the call.
fn note_call_into(world: &mut World, module: ModuleId, call: ReferencingCall, call_span: Span) {
    let requester = InterfaceRequester {
        owner: world.function_definition(call.caller).0.owner,
        module: world.function_module(call.caller),
        span: call_span,
    };
    world.note_module_call_expectation(module, requester, call);
}

/// The function `function/arity` of each module a value can name whose atom
/// is in `atoms`, and the modules among them that lack it. The set of nameable modules grows as
/// source is indexed and bodies are lowered, so it is read whether or not it
/// holds anything yet. `None` while a module's definition is awaited.
fn nameable_module_callees(
    world: &mut World,
    atoms: Ty,
    call: &ReferencingCall,
    call_span: Span,
    uses: &mut UseCollector,
) -> Option<ModuleCallees> {
    let (function, arity) = (call.name.as_str(), call.arity);
    uses.read(FactKey::NameableModules);
    let modules = world.nameable_modules().collect::<Vec<_>>();
    let mut callees = Vec::new();
    let mut modules_without = Vec::new();
    let mut awaited = false;
    for module in modules {
        let Some(atom) = world.module_name(module).map(ModuleName::atom_name) else {
            continue;
        };
        let selector = world.types_mut().atom_lit(&atom);
        if !world.types().is_subtype(&selector, &atoms) {
            continue;
        }
        if world.module_defined_revision(module).is_none() {
            if world.can_be_defined(module) {
                note_call_into(world, module, call.clone(), call_span);
                uses.wait(FactKey::ModuleDefined(module));
                awaited = true;
            } else {
                uses.read(FactKey::ModuleIndexed(module));
            }
            continue;
        }
        uses.read(FactKey::ModuleDefined(module));
        match world
            .module_interface(module)
            .public_function_with_name_arity(function, arity)
        {
            Some(callee) => callees.push((selector, callee)),
            None => modules_without.push(atom),
        }
    }
    (!awaited).then_some(ModuleCallees {
        callees,
        modules_without,
    })
}

/// Every callee is asked before any is resolved, so a call learns all it
/// waits for in one run. A protocol callback asks for its own prerequisites
/// when it is resolved.
fn every_module_callee_ready(
    world: &mut World,
    callees: &[(Ty, FunctionId)],
    origin: CallOrigin,
    uses: &mut UseCollector,
) -> bool {
    let mut all_ready = true;
    for (_, callee) in callees {
        if world.protocol_callback(*callee).is_some() {
            continue;
        }
        let module_ready = !wait_for_unresolved_function_module(world, *callee, origin, uses);
        let prerequisites_ready = require_direct_call_prerequisites(world, *callee, uses).is_some();
        all_ready &= module_ready && prerequisites_ready;
    }
    all_ready
}

/// The receiver of `m.f(a)` holds no atom, so it is never a module.
fn emit_never_a_module(world: &World, module_ty: Ty, function: &str, arity: usize, span: Span) -> WalkStop {
    let shown = world.types().display_for_diag(&module_ty);
    let message = format!("call to `{function}/{arity}` on a value of type `{shown}`, which is never a module");
    WalkStop::failed(Diagnostic::error(codes::MODULE_VALUE_CALL, message, span).with_label("a module is an atom"))
}

/// A return that climbed `RETURN_ASCENT_BOUND` rounds without repeating
/// itself. The compile stops here rather than settle on a type the program
/// never earned.
fn emit_return_did_not_converge(
    world: &World,
    function: FunctionId,
    diverged: crate::compiler2::semantic::ReturnDiverged,
) -> WalkStop {
    let denotation = world.function_ref(function);
    let name = match world.module_name(denotation.module) {
        Some(module) => format!("{module}.{}/{}", denotation.display_name(), denotation.arity),
        None => format!("{}/{}", denotation.display_name(), denotation.arity),
    };
    let reached = world.types().display_for_diag(&diverged.reached);
    let message = format!(
        "the return type of `{name}` did not converge: it grew for {} rounds without repeating itself, \
         and had reached `{reached}`",
        crate::compiler2::semantic::RETURN_ASCENT_BOUND,
    );
    WalkStop::failed(Diagnostic::error(
        codes::TYPE_RETURN_DID_NOT_CONVERGE,
        message,
        Span::DUMMY,
    ))
}

fn emit_atom_names_no_module(atom: &str, function: &str, arity: usize, span: Span) -> WalkStop {
    WalkStop::failed(
        Diagnostic::error(
            codes::MODULE_VALUE_CALL,
            format!("call to `{function}/{arity}` on the atom `:{atom}`, which names no module"),
            span,
        )
        .with_label("an atom that starts with `Elixir.` needs a module path after it"),
    )
}

/// Merge one path's observed value types into the activation's published
/// summary. Paths join by clause-preserving UNION: the summary is what
/// materialization reads to resolve escaped callables, so a case that yields
/// `add_a` on one arm and `add_b` on the other must publish both closure
/// identities — `refine_widen` merges the arrows into an anonymous clause
/// and belongs to activation-key canonicalization.
fn merge_value_types(world: &mut World, merged: &mut ValueTypes, observed: &SemanticValues) {
    for (&value, &ty) in &observed.types {
        // An unknown value carries only a placeholder, not evidence: joining
        // it in would union a stale guess into the published summary, and
        // that union never retracts once the real type arrives.
        if observed.is_unknown(value) {
            continue;
        }
        match merged.get(&value).copied() {
            Some(current) if current != ty => {
                let joined = world.types_mut().union(current, ty);
                merged.insert(value, joined);
            }
            Some(_) => {}
            None => {
                merged.insert(value, ty);
            }
        }
    }
}

fn coalesce_call_emissions(world: &mut World, calls: Vec<CallEmission>) -> Result<Vec<CallEmission>, WalkStop> {
    let mut order = Vec::new();
    let mut grouped = HashMap::<CallSiteKey, CallEmission>::default();
    for call in calls {
        match grouped.entry(call.key.clone()) {
            Entry::Vacant(entry) => {
                order.push(call.key.clone());
                entry.insert(call);
            }
            Entry::Occupied(mut entry) => {
                merge_call_emission(world, entry.get_mut(), call)?;
            }
        }
    }

    let mut coalesced = Vec::with_capacity(order.len());
    for key in order {
        let mut grouped = grouped
            .remove(&key)
            .expect("callsite order should resolve to a coalesced call");
        join_passed_across_scopes(&mut grouped);
        coalesced.push(grouped);
    }
    Ok(coalesced)
}

/// One callsite reached down several rows or arms is ONE edge. The
/// resolutions join on the same lattice the store uses: `Unresolved` is
/// bottom, so an arm that resolved nothing never erases an arm that did.
/// A row that names no target joins its answer into the merged return, so the
/// summary agrees with the value type the same rows produce.
/// Activation contributions retain the original walked rows; the joined
/// transport surface is not another call and supplies no new input evidence.
fn merge_call_emission(world: &mut World, current: &mut CallEmission, observed: CallEmission) -> Result<(), WalkStop> {
    current.unnamed_return = join_evidence(world, current.unnamed_return, observed.unnamed_return);
    merge_reached(&mut current.reached, observed.reached);
    match (&mut current.resolution, observed.resolution) {
        (CallSiteResolution::Resolved(current_summary), CallSiteResolution::Resolved(observed_summary)) => {
            merge_call_targets(world, &mut current_summary.targets, observed_summary.targets)?;
            current_summary.return_ty = join_evidence(world, current_summary.return_ty, observed_summary.return_ty);
        }
        (CallSiteResolution::Unresolved, observed @ CallSiteResolution::Resolved(_)) => {
            current.resolution = observed;
        }
        (_, CallSiteResolution::Unresolved) => {}
    }
    current.activations.extend(observed.activations);
    if let CallSiteResolution::Resolved(summary) = &mut current.resolution {
        summary.return_ty = join_evidence(world, summary.return_ty, current.unnamed_return);
    }
    Ok(())
}

/// One callsite's reached targets across scopes: a target reached again
/// folds its verdicts.
fn merge_reached(current: &mut Vec<Alternative>, observed: Vec<Alternative>) {
    for observed in observed {
        match current
            .iter_mut()
            .find(|reached| reached.function == observed.function && reached.activation == observed.activation)
        {
            Some(reached) => reached.verdict.fold(observed.verdict),
            None => current.push(observed),
        }
    }
}

fn resolve_function_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    function: FunctionId,
    input_types: Vec<Ty>,
    call_span: Span,
    call: &mut CallResolution,
) -> Result<ResolvedCall, WalkStop> {
    if let Some(callback) = world.protocol_callback(function) {
        return resolve_protocol_call(
            world,
            tel,
            caller,
            function,
            callback.protocol,
            input_types,
            call_span,
            call,
        );
    }
    match plan_direct_call(world, caller, function, input_types, call_span, call)? {
        DirectCallPlan::Done(resolved) => Ok(resolved),
        DirectCallPlan::Keyed(keyed) => Ok(prepare_keyed_call(world, call, caller, keyed)),
    }
}

/// A direct call whose callee's keying facts are all present: preparing it
/// mints the activation and waits on its return, which cannot block.
struct KeyedCall {
    function: FunctionId,
    input_types: Vec<Ty>,
    contract_return_ty: Option<Ty>,
    /// The diagnostic of the callee's contract rejecting this call.
    rejection: Option<Diagnostic>,
}

enum DirectCallPlan {
    /// The call answered without minting an activation.
    Done(ResolvedCall),
    Keyed(KeyedCall),
}

/// Everything a direct call needs before its activation is minted. Minting
/// registers a wait on the callee's return, so a caller of several callees
/// plans every one before it prepares any.
fn plan_direct_call(
    world: &mut World,
    caller: &ActivationKey,
    function: FunctionId,
    input_types: Vec<Ty>,
    call_span: Span,
    call: &mut CallResolution,
) -> Result<DirectCallPlan, WalkStop> {
    let origin = CallOrigin {
        caller: caller.function,
        span: call_span,
    };
    if wait_for_unresolved_function_module(world, function, origin, call.uses) {
        return Ok(DirectCallPlan::Done((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        )));
    }
    let Some(shape) = require_direct_call_prerequisites(world, function, call.uses) else {
        // The callee's contract or body is not ready yet, but its keying
        // facts (Recursive, InputDemand) may already be settled for the row
        // this call holds -- asked here, in the same pass, rather than
        // waiting for a second run to learn them. A provider boundary never
        // consumes keying facts, so it is excluded. The ask after contract
        // refinement below is the correctness gate; this one only shortens
        // the wait when the refined row turns out to need nothing more.
        if !world.function_is_provider_boundary(function) {
            let _ = world.require_call_key_facts(caller.root, function, &input_types, call.uses);
        }
        return Ok(DirectCallPlan::Done((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        )));
    };
    let input_types = if shape == CalleeShape::Activation {
        let (refined, carrier_ready) =
            refine_inspected_list_arguments(world, caller, function, Cow::Owned(input_types), call);
        if !carrier_ready {
            let _ = world.require_call_key_facts(caller.root, function, &refined, call.uses);
            return Ok(DirectCallPlan::Done((
                CallSiteResolution::Unresolved,
                Vec::new(),
                CallReturn::awaited(call.uses),
            )));
        }
        refined.into_owned()
    } else {
        input_types
    };
    let caller_owner = world.function_definition(caller.function).0.owner;
    let (input_types, applied_contract, rejection) =
        refine_function_call_surface(world, function, input_types, Some((caller_owner, call_span)));
    let contract_return_ty = applied_contract_return(applied_contract);
    if shape == CalleeShape::Boundary {
        // The provider boundary is the public dynamic edge: `any` is earned
        // here (and only here and at unresolvable callable values).
        let return_ty = contract_return_ty.unwrap_or_else(|| any_ty(world));
        call.reach(&SelectedCallee::ProviderBoundary(function), None, rejection);
        return Ok(DirectCallPlan::Done((
            CallSiteResolution::Resolved(CallSiteSummary {
                targets: vec![call_target_summary(
                    world,
                    SelectedCallee::ProviderBoundary(function),
                    input_types,
                    None,
                    None,
                    Some(return_ty),
                )],
                return_ty: Some(return_ty),
                last_resort: None,
            }),
            Vec::new(),
            CallReturn::Known(return_ty),
        )));
    }
    if !world.require_call_key_facts(caller.root, function, &input_types, call.uses) {
        return Ok(DirectCallPlan::Done((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        )));
    }
    Ok(DirectCallPlan::Keyed(KeyedCall {
        function,
        input_types,
        contract_return_ty,
        rejection,
    }))
}

fn prepare_keyed_call(
    world: &mut World,
    call: &mut CallResolution,
    caller: &ActivationKey,
    keyed: KeyedCall,
) -> ResolvedCall {
    let KeyedCall {
        function,
        input_types,
        contract_return_ty,
        rejection,
    } = keyed;
    let (activation, observed_return) = prepare_function_call(world, call.uses, caller, function, &input_types);
    call.reach(&SelectedCallee::Function(function), Some(&activation), rejection);
    let call_return = refine_call_return(world, observed_return, contract_return_ty);
    let return_ty = call_return.evidence();
    (
        CallSiteResolution::Resolved(CallSiteSummary {
            targets: vec![CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(function),
                surface_inputs: input_types.clone(),
                activation: Some(activation.clone()),
                activation_inputs: Some(input_types.clone()),
                extern_params: callee_extern_params(world, function),
                extern_projects: callee_extern_projects(world, function),
                return_ty,
            }],
            return_ty,
            last_resort: None,
        }),
        vec![ActivationContribution::new(activation, input_types.clone())],
        call_return,
    )
}

/// Demands every `defimpl` whose target overlaps the receiver, so the arm set
/// read next is complete whatever order the drive defined the impls in. Each
/// `defimpl` is its own typed implementation owner recorded in the provider
/// index at scope time (including built-ins co-located with the protocol, and
/// impls in a module the program never otherwise reaches by name); the impl is
/// the unit of demand. The provider index grows across the drive as more source
/// is scoped, so the read is registered unconditionally -- even before any
/// provider has been indexed -- or a later `defimpl` would never re-wake the
/// callsite. Returns whether any overlapping provider is still undefined.
fn demand_overlapping_impl_providers(
    world: &mut World,
    protocol: ModuleId,
    receiver_ty: Ty,
    uses: &mut UseCollector,
) -> bool {
    uses.read(FactKey::ProtocolImplProviders(protocol));
    let mut any_undefined = false;
    for (target, provider) in world.protocol_impl_providers(protocol) {
        let mut target_reads = Vec::new();
        let target_ty = world.module_impl_target_ty(target, &mut target_reads);
        for read in target_reads {
            uses.read(read);
        }
        if !protocol_receiver_target_overlaps(world, receiver_ty, target_ty) {
            continue;
        }
        if world.module_defined_revision(provider).is_none() {
            uses.wait(FactKey::ModuleDefined(provider));
            any_undefined = true;
        }
    }
    any_undefined
}

/// Whether `receiver_ty` allows a value outside `covered`.
fn reaches_beyond(types: &mut Types, receiver_ty: Ty, covered: Ty) -> bool {
    let remainder = types.difference(receiver_ty, covered);
    !types.is_empty(&remainder)
}

/// What the call raises for the part of the receiver no implementation takes,
/// when there is one.
fn protocol_miss(world: &mut World, protocol: ModuleId, receiver_ty: Ty, covered: Ty) -> Option<LastResort> {
    if !reaches_beyond(world.types_mut(), receiver_ty, covered) {
        return None;
    }
    let name = world.module_name(protocol).expect("a defined protocol has a name");
    Some(LastResort::protocol_undefined(name.atom_name()))
}

/// One protocol target after its contract was applied, before its activation
/// is minted.
struct PlannedTarget {
    function: FunctionId,
    refined: Vec<Ty>,
    contract_return_ty: Option<Ty>,
    narrowed: bool,
    rejection: Option<Diagnostic>,
}

fn resolve_protocol_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    callback_function: FunctionId,
    protocol: ModuleId,
    input_types: Vec<Ty>,
    call_span: Span,
    call: &mut CallResolution,
) -> Result<ResolvedCall, WalkStop> {
    // VERDICT (fz-rh2.17.5.9): body readiness, not interface visibility.
    // Defining the protocol module is what registers its callbacks and
    // publishes ProtocolDispatch — the precise fact read just below. This
    // gate bootstraps that demand (including runtime code ensure/indexing);
    // it is not a stand-in for ModuleInterface.
    let protocol_fact = FactKey::ModuleDefined(protocol);
    if world.module_defined_revision(protocol).is_none() {
        wait_for_protocol_module(world, tel, protocol, call.uses);
        return Ok((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        ));
    }
    call.uses.read(protocol_fact);
    let dispatch_fact = FactKey::ProtocolDispatch(protocol);
    if !world.has_fact(&dispatch_fact) {
        // `ProtocolDispatch` is a co-output of the same `Job::DefineModule`
        // run that publishes `ModuleDefined` for a protocol module
        // (`source_publish::publish_protocol_surface` pushes both into one
        // `JobEffects`), so it carries no arm of its own in
        // `demand_fact_producer` — its demand rides `ModuleDefined`'s. Since
        // `module_defined_revision(protocol)` is already proven `Some` above,
        // `Job::DefineModule(protocol)` has already run and already claimed
        // this fact for a true protocol module; this branch is defensive
        // (unreachable in practice) rather than provably dead by construction,
        // so it stays a bare wait instead of an assert/panic.
        call.uses.wait(dispatch_fact);
        return Ok((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        ));
    }
    call.uses.read(dispatch_fact);

    let receiver_ty = input_types.first().cloned().unwrap_or_else(|| any_ty(world));

    if demand_overlapping_impl_providers(world, protocol, receiver_ty, call.uses) {
        return Ok((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        ));
    }

    let mut matches = Vec::new();
    let arms = world
        .protocol_dispatch(protocol)
        .expect("protocol dispatch fact should be stored before semantic reads it")
        .arms
        .iter()
        .map(|arm| (arm.target, arm.callbacks.get(&callback_function).copied()))
        .collect::<Vec<_>>();
    let mut covered = world.types_mut().none();
    for (target, callback) in arms {
        let mut target_reads = Vec::new();
        let target_ty = world.module_impl_target_ty(target, &mut target_reads);
        for read in target_reads {
            call.uses.read(read);
        }
        if !protocol_receiver_target_overlaps(world, receiver_ty, target_ty) {
            continue;
        }
        let overlap = world.types_mut().intersect(receiver_ty, target_ty);
        covered = world.types_mut().union(covered, overlap);
        if let Some(callback) = callback {
            matches.push((callback, overlap));
        }
    }

    if matches.is_empty() {
        let last_resort = protocol_miss(world, protocol, receiver_ty, covered);
        let resolution = match last_resort {
            Some(last_resort) => CallSiteResolution::Resolved(CallSiteSummary {
                targets: Vec::new(),
                return_ty: None,
                last_resort: Some(last_resort),
            }),
            None => CallSiteResolution::Unresolved,
        };
        return Ok((resolution, Vec::new(), CallReturn::NeverReturns(NoReturnWhy::NoImpl)));
    }

    let matches = merge_protocol_matches_by_function(world, matches);
    let last_resort = protocol_miss(world, protocol, receiver_ty, covered);

    let origin = CallOrigin {
        caller: caller.function,
        span: call_span,
    };
    if !every_target_ready(world, &matches, origin, call.uses) {
        // Mirrors the same-pass ask in `resolve_function_call`: a target not
        // yet ready may still have its keying facts settled for the row this
        // call holds, asked here rather than waited for a second run.
        for (selected, overlap) in &matches {
            let held = refine_protocol_target_inputs(world, &input_types, *overlap);
            let _ = world.require_call_key_facts(caller.root, selected.function, &held, call.uses);
        }
        return Ok((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        ));
    }

    // Every target's keying facts are checked BEFORE any target is resolved:
    // resolving one target here seeds its activation and demands its body,
    // side effects a later target's missing keying facts cannot strand.
    let mut keyed = true;
    let mut planned = Vec::with_capacity(matches.len());
    let caller_owner = world.function_definition(caller.function).0.owner;
    for (selected, overlap) in matches {
        let (sent, carrier_ready) =
            refine_inspected_list_arguments(world, caller, selected.function, Cow::Borrowed(&input_types), call);
        keyed &= carrier_ready;
        let refined = refine_protocol_target_inputs(world, &sent, overlap);
        let (refined, contract, rejection) =
            refine_function_call_surface(world, selected.function, refined, Some((caller_owner, call_span)));
        keyed &= world.require_call_key_facts(caller.root, selected.function, &refined, call.uses);
        let narrowed = narrows_an_argument(world.types(), &sent, &refined);
        planned.push(PlannedTarget {
            function: selected.function,
            refined,
            contract_return_ty: applied_contract_return(contract),
            narrowed,
            rejection,
        });
    }
    if !keyed {
        return Ok((
            CallSiteResolution::Unresolved,
            Vec::new(),
            CallReturn::awaited(call.uses),
        ));
    }

    // Every target is ready, so resolving one here cannot strand another's
    // side effects (seeding its activation, demanding its body).
    let mut targets = Vec::new();
    let mut activations = Vec::new();
    let mut call_return = CallReturn::NeverReturns(NoReturnWhy::NoTargets);
    for PlannedTarget {
        function,
        refined: refined_inputs,
        contract_return_ty,
        narrowed,
        rejection,
    } in planned
    {
        let (activation, observed_return) = prepare_function_call(world, call.uses, caller, function, &refined_inputs);
        call.reach(&SelectedCallee::Function(function), Some(&activation), rejection);
        let target_return = refine_call_return(world, observed_return, contract_return_ty);
        call_return = join_call_return(world, call_return, target_return);
        targets.push(CallTargetSummary {
            narrowed,
            ..call_target_summary(
                world,
                SelectedCallee::Function(function),
                refined_inputs.clone(),
                Some(activation.clone()),
                Some(refined_inputs.clone()),
                target_return.evidence(),
            )
        });
        activations.push(ActivationContribution::new(activation, refined_inputs));
    }
    let return_ty = call_return.evidence();
    Ok((
        CallSiteResolution::Resolved(CallSiteSummary {
            targets,
            return_ty,
            last_resort,
        }),
        activations,
        call_return,
    ))
}

/// A protocol call asks every matching target for its return, or none of
/// them: resolving one target and then discarding that work because a later
/// target is not ready would seed the first target's activation for
/// nothing. Every target is still checked, never short-circuited, so a
/// caller missing more than one target's prerequisites learns about all of
/// them at once.
///
/// Gated per function: holding a `ProtocolCallbackImpl` already proves the
/// impl fragment published its function, so each target's own module is
/// the readiness this call needs, not `owner_module` as a whole.
fn every_target_ready(
    world: &mut World,
    matches: &[(ProtocolCallbackImpl, Ty)],
    origin: CallOrigin,
    uses: &mut UseCollector,
) -> bool {
    let mut all_ready = true;
    for (selected, _) in matches {
        let module_ready = !wait_for_unresolved_function_module(world, selected.function, origin, uses);
        let prerequisites_ready = require_callee_prerequisites(world, selected.function, uses);
        all_ready &= module_ready && prerequisites_ready;
    }
    all_ready
}

fn protocol_receiver_target_overlaps(world: &mut World, receiver_ty: Ty, target_ty: Ty) -> bool {
    let receiver = world.types().runtime_type_predicate(&receiver_ty);
    let target = world.types().runtime_type_predicate(&target_ty);
    receiver.overlaps(&target) && {
        let overlap = world.types_mut().intersect(receiver_ty, target_ty);
        !world.types().is_empty(&overlap)
    }
}

fn merge_protocol_matches_by_function(
    world: &mut World,
    matches: Vec<(ProtocolCallbackImpl, Ty)>,
) -> Vec<(ProtocolCallbackImpl, Ty)> {
    let mut merged = Vec::<(ProtocolCallbackImpl, Ty)>::new();
    for (selected, overlap) in matches {
        if let Some((_, existing_overlap)) = merged
            .iter_mut()
            .find(|(existing, _)| existing.function == selected.function)
        {
            *existing_overlap = world.types_mut().union(*existing_overlap, overlap);
        } else {
            merged.push((selected, overlap));
        }
    }
    merged
}

/// Can any runtime value arrive in this callee slot at all?
///
/// Two shapes say no, for one reason: nothing inhabits them. The proven-empty
/// type has no members by definition. A *value template* — a bare type variable
/// — has no runtime representation, so an activation keyed with one at a callee
/// slot is a specialization for an argument no caller can ever supply
/// (fz-hwn.23). Either way the call cannot happen, and the Kleene reading of a
/// call that never happens is the empty type: evidence, not absence.
///
/// The distinction from [`callee_is_a_dynamic_edge`] is inhabitation, not
/// groundness. A callable that merely *carries* variables — `(int) -> a` — is a
/// perfectly representable value (a pointer); its analysis is simply pending,
/// which is absence. Only a bare variable is uninhabitable (fz-f98.18).
fn callee_has_no_inhabitants(types: &Types, callee_ty: Ty) -> bool {
    types.is_empty(&callee_ty) || types.is_value_template(&callee_ty)
}

/// Is an unresolved callee a genuine dynamic edge — the one place a closure
/// call may EARN `any`?
///
/// Only when its type is GROUND, or denotes every value, and no declared arrow
/// answers for it. A declared arrow of the call's arity names no target, but its
/// return is a statement about the call: when that return is ground it is the
/// answer, evidence that is consulted before the variable test below. Only a
/// callee with no such arrow falls to this predicate.
///
/// A ground callable the engine cannot resolve to closure targets really could
/// be anything at runtime, exactly as at a provider boundary. A callee whose
/// type still carries type VARIABLES is a different thing entirely: the slot
/// has not been instantiated yet, so the call has no evidence, precisely like a
/// named target whose analysis is still pending.
///
/// The distinction is load-bearing because the value-type join is cumulative.
/// `any` unioned in from a not-yet-instantiated slot is never retracted once the
/// slot grounds, so the callsite ends up holding two disagreeing facts — a
/// precisely-resolved `CallSiteSummary` and an `any` value type (fz-f98.17).
///
/// A callee that denotes every value is ground in the sense that matters, even
/// when a closure literal carrying variables is written beside it: `any ∨ λ`
/// is `any`, nothing grounding the literal can narrow it, and `any` is never
/// retracted. The head of `[fun | funs]` over an unconstrained `funs` is that
/// type, since the tail's own elements are elements of the list.
fn callee_is_a_dynamic_edge(world: &World, callee_ty: Ty) -> bool {
    !world.types().has_vars(&callee_ty) || world.types().is_top(&callee_ty)
}

/// The join of `returns` when it carries no type variable; a variable return
/// is still unknown, which is no answer.
fn ground_join(world: &mut World, returns: Vec<Ty>) -> Option<Ty> {
    let mut returns = returns.into_iter();
    let first = returns.next()?;
    let joined = returns.fold(first, |acc, ret| world.types_mut().union(acc, ret));
    (!world.types().has_vars(&joined)).then_some(joined)
}

fn resolve_closure_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    callsite: CallSiteId,
    callee_ty: Ty,
    arg_types: Vec<Ty>,
    call: &mut CallResolution,
) -> Result<(Option<CallEmission>, CallReturn), WalkStop> {
    let key = CallSiteKey {
        activation: caller.clone(),
        callsite,
    };
    if callee_has_no_inhabitants(world.types(), callee_ty) || world.types().has_empty_argument(&arg_types) {
        // Uninhabitable callee or proven-empty argument: the call site is dead.
        // This is evidence (the empty type), not absence — absence
        // short-circuits upstream before any argument reaches a call. A call
        // that never happens is no edge, so it publishes nothing: that is the
        // one thing the fact's absence still says (fz-kdt.69.2).
        return Ok((None, CallReturn::Known(none_ty(world))));
    }
    let unresolved = |call_return| {
        Ok((
            Some(CallEmission {
                key: key.clone(),
                resolution: CallSiteResolution::Unresolved,
                activations: Vec::new(),
                unnamed_return: None,
                reached: Vec::new(),
            }),
            call_return,
        ))
    };
    let answers_without_target = |returned: Ty| {
        Ok((
            Some(CallEmission {
                key: key.clone(),
                resolution: CallSiteResolution::Unresolved,
                activations: Vec::new(),
                unnamed_return: Some(returned),
                reached: Vec::new(),
            }),
            CallReturn::Known(returned),
        ))
    };
    if callee_takes_no_call_of_arity(world.types(), callee_ty, arg_types.len()) {
        return answers_without_target(none_ty(world));
    }
    let Some(clauses) = world.types_mut().callable_value_clauses(&callee_ty) else {
        if !callee_is_a_dynamic_edge(world, callee_ty) {
            return unresolved(CallReturn::Unknown(UnknownWhy::CalleeTypeOpen));
        }
        return answers_without_target(any_ty(world));
    };
    if clauses.len() > 1 && wait_for_callback_prerequisites(world, caller.root, &clauses, &arg_types, call.uses) {
        return unresolved(CallReturn::awaited(call.uses));
    }
    let mut selected_targets = Vec::new();
    let mut activations = Vec::new();
    let mut call_return = CallReturn::NeverReturns(NoReturnWhy::NoTargets);

    // A closure-shaped clause whose arity matches names a concrete target. Its
    // analysis may still be pending this round (no summary yet), which is
    // *absence of evidence*, not proof of a dynamic edge. We must not manufacture
    // `any` from that absence: the cumulative `ReturnType` join would union the
    // stale `any` and never retract it once the target settles to its real type.
    let mut named_concrete_target = false;
    // A clause with no closure is a bare arrow: a declared surface naming no
    // target. Its return is the one thing it says about the call.
    let mut bare_arrow_returns = Vec::new();
    for clause in clauses {
        if clause.args.len() != arg_types.len() {
            continue;
        }
        let Some(closure) = clause.closure else {
            bare_arrow_returns.push(clause.ret);
            continue;
        };
        named_concrete_target = true;
        let function = FunctionId::from_closure_target(closure.target);

        // The ARGUMENT the callsite sends decides the target, and nothing
        // narrows it here (fz-kdt.132). A closure clause's arrow parameters are
        // EVIDENCE -- the surface this lambda has already been analyzed at --
        // not a contract the caller is checked against, so intersecting the
        // observed argument with them is not a refinement but a loss: it names
        // a specialization whose domain does not contain the value. A reducer
        // minted beside a `{[], []}` accumulator keeps that arrow while the
        // fold's accumulator ascends, and every later call was clamped back
        // onto the initial specialization -- so the ascent stopped one rung
        // short, the grown accumulator got no specialization at all, and the
        // construction wrapper's members did not cover the value the fold
        // actually produced. `refine_observed_return` already refuses the
        // mirror of this narrowing on the return side; the argument side owes
        // the same. Declared `@spec` contracts still refine, in
        // `refine_function_call_surface`, where the surface is enforced.
        let mut inputs = closure.captures;
        inputs.extend(arg_types.iter().copied());
        let reached_before = call.reached.len();
        let (resolution, clause_activations, observed_return) =
            resolve_function_call(world, tel, caller, function, inputs, callsite.span(), call)?;
        if resolution.is_unresolved() {
            call.reached.truncate(reached_before);
        }
        let clause_return = refine_call_return(world, observed_return, Some(clause.ret));
        call_return = join_call_return(world, call_return, clause_return);

        if let CallSiteResolution::Resolved(summary) = resolution {
            for target in summary.targets {
                let rebuilt_target = call_target_summary(
                    world,
                    target.callee,
                    arg_types.clone(),
                    target.activation,
                    target.activation_inputs,
                    clause_return.evidence(),
                );
                if !selected_targets.contains(&rebuilt_target) {
                    selected_targets.push(rebuilt_target);
                }
            }
            activations.extend(clause_activations);
        }
    }

    if selected_targets.is_empty() {
        // Two ways to reach here without a target, and both are absence of
        // evidence: a matching closure clause named a concrete target whose
        // analysis is still pending, or the callee is not known yet at all.
        // Report the evidence gathered so far and let the reads/waits
        // registered above re-wake this call; only a genuine dynamic edge
        // earns `any`.
        if named_concrete_target {
            return unresolved(call_return);
        }
        if let Some(declared) = ground_join(world, bare_arrow_returns) {
            return answers_without_target(declared);
        }
        // No closure clause named a target (`named_concrete_target` is
        // false), so `call_return` is still the empty fold's seed; what the
        // call lacks is a callee type without variables.
        if !callee_is_a_dynamic_edge(world, callee_ty) {
            return unresolved(CallReturn::Unknown(UnknownWhy::CalleeTypeOpen));
        }
        return answers_without_target(any_ty(world));
    };
    let resolution = CallSiteResolution::Resolved(CallSiteSummary {
        targets: selected_targets,
        return_ty: call_return.evidence(),
        last_resort: None,
    });
    let reached = call.take_reached(&resolution);
    Ok((
        Some(CallEmission {
            key,
            resolution,
            activations,
            unnamed_return: None,
            reached,
        }),
        call_return,
    ))
}

/// The contract half of a callee's prerequisites: a function that declares
/// one cannot have its call surface refined until `FunctionContract` is
/// present. An absent declaration never demands a contract.
fn require_function_contract(world: &mut World, function: FunctionId, uses: &mut UseCollector) -> bool {
    if !world.function_declares_contract(function) {
        return true;
    }
    let contract_fact = FactKey::FunctionContract(function);
    if world.function_contract_revision(function).is_none() {
        uses.wait(contract_fact);
        return false;
    }
    uses.read(contract_fact);
    true
}

fn wait_for_callback_prerequisites(
    world: &mut World,
    root: crate::compiler2::RootId,
    clauses: &[fz_types::types::CallableClause<Ty>],
    args: &[Ty],
    uses: &mut UseCollector,
) -> bool {
    let mut waiting = false;
    for clause in clauses.iter().filter(|clause| clause.args.len() == args.len()) {
        let Some(closure) = &clause.closure else { continue };
        let function = FunctionId::from_closure_target(closure.target);
        if let Some(body) = missing_callee_body(world, function) {
            uses.wait(body);
            require_function_contract(world, function, uses);
            let inputs = [closure.captures.as_slice(), args].concat();
            world.require_call_key_facts(root, function, &inputs, uses);
            waiting = true;
        }
    }
    waiting
}

fn missing_callee_body(world: &World, function: FunctionId) -> Option<FactKey> {
    let body = FactKey::LoweredBody(function);
    (!world.has_fact(&body)
        && matches!(world.function_body_shape(function), BodyShape::Clauses)
        && !world.function_is_provider_boundary(function))
    .then_some(body)
}

/// A reached callee must have its declared contract and, for an ordinary
/// function, a lowered body. Callers observe the contract even when absent:
/// a new spec can reject an existing call whose return type stayed the same.
fn require_callee_prerequisites(world: &mut World, function: FunctionId, uses: &mut UseCollector) -> bool {
    let contract_ready = require_function_contract(world, function, uses);
    let shape = world.function_body_shape(function);
    if let Some(gate) = shape.undefined_gate(function) {
        // The caller here is never a provider boundary or a protocol
        // callback: both are ruled out before this runs (`resolve_function_call`
        // checks the callback, `require_direct_call_prerequisites` the
        // boundary), and both are the only functions that stay undefined
        // forever, so this wait always has a producer that ends it. This
        // bundles with the two waits already registered above so this caller
        // settles all three together in one re-run, instead of discovering
        // them one gate at a time.
        uses.wait(gate);
        return false;
    }
    if let Some(body) = missing_callee_body(world, function) {
        uses.wait(body);
        return false;
    }
    if !world.function_declares_contract(function) {
        uses.read(FactKey::FunctionContract(function));
    }
    contract_ready
}

/// Which call a named callee becomes once its prerequisites are in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CalleeShape {
    /// The public dynamic edge: a boundary names no compiler2 activation.
    Boundary,
    /// An ordinary function, whose activation this caller keys.
    Activation,
}

/// Registers what a direct call consumes and names the shape it will take, or
/// `None` while a prerequisite is still missing. The boundary test is
/// contract-independent, so it precedes the ask: a boundary asks for the
/// contract alone, because the keying facts are readiness it never consumes.
fn require_direct_call_prerequisites(
    world: &mut World,
    function: FunctionId,
    uses: &mut UseCollector,
) -> Option<CalleeShape> {
    if world.function_is_provider_boundary(function) {
        return require_function_contract(world, function, uses).then_some(CalleeShape::Boundary);
    }
    require_callee_prerequisites(world, function, uses).then_some(CalleeShape::Activation)
}

/// Pure contract APPLICATION. Readiness was asked for and proven by
/// `require_function_contract`, so nothing here waits or reads.
///
/// `judged_at` names the caller's owner and the call's span when this is a
/// call whose rejection is to be answered; it is absent when only the
/// contract's refinement is wanted.
///
/// A call is rejected when the columns the caller knows fit no clause. A
/// column of unknown type is evidence neither for nor against, so the
/// rejection is judged again with each unknown column widened to `any`, the
/// widest overlap: a row the contract still refuses is refused whatever the
/// unknown columns turn out to be.
fn refine_function_call_surface(
    world: &mut World,
    function: FunctionId,
    input_types: Vec<Ty>,
    judged_at: Option<(SourceOwner, Span)>,
) -> RefinedCallSurface {
    if !world.function_declares_contract(function) {
        return (input_types, None, None);
    }
    let judged_at = judged_at.filter(|(caller_owner, _)| function_contract_is_enforced(world, function, *caller_owner));
    let (contract, types) = world
        .function_contract_and_types_mut(function)
        .expect("a declared contract must be proven present before the call surface is refined");
    let application = contract.apply(types, &input_types);
    let refused = judged_at.is_some()
        && !application.enforceable_satisfied
        && match widen_unknown_columns(types, &input_types) {
            None => true,
            Some(known) => !contract.apply(types, &known).enforceable_satisfied,
        };
    let rejection = judged_at
        .filter(|_| refused)
        .map(|(_, span)| spec_violation(world, function, &input_types, span));
    let refined_inputs = instantiate_open_inputs(
        world,
        input_types,
        application.matched_arrows.iter().map(|params| params.as_slice()),
    );
    (refined_inputs, Some(application), rejection)
}

/// The type a contract answered for this call, once its verdict is known. A
/// callee with no contract at all carries no verdict (`None`); a rejected row
/// that reached here without being diagnosed (still underconstrained, or the
/// library/user gate held it back) answered no type either — its rejection
/// stays a fact on the verdict rather than becoming this `None`.
fn applied_contract_return(applied: Option<AppliedFunctionContract>) -> Option<Ty> {
    applied.and_then(|application| application.result)
}

/// A spec violation is enforced (fatal) unconditionally for an extern: its
/// declaration IS its whole definition, and the row it is applied to comes
/// straight from the one caller that made it, never joined evidence from
/// several callers. A rejected extern row is therefore always a real fault,
/// in the declaration or in the call.
///
/// For an ordinary function the violation is enforced only at USER
/// callsites. Calls written inside library code are validated for
/// refinement but never diagnosed: shared library bodies currently carry
/// JOINED activation evidence — one evidence row unioned across uncorrelated
/// users — so a callsite there can observe a phantom argument combination no
/// runtime call makes (one user's callable paired with another user's
/// element type). The matcher verdict on that row is correct, but as a
/// diagnostic it is false, and its span points into library source where the
/// user can act on nothing. The gate retires when activation evidence
/// becomes correlation-sound. The lexical source owner is carried separately
/// from the callsite's exact source-version span.
fn function_contract_is_enforced(world: &World, function: FunctionId, caller_owner: SourceOwner) -> bool {
    let (_source, surface) = world.function_definition(function);
    surface.extern_abi.is_some() || !world.is_bootstrap(caller_owner)
}

/// The row with every unknown column widened to `any`, or `None` when every
/// column is known.
fn widen_unknown_columns(types: &mut Types, input_types: &[Ty]) -> Option<Vec<Ty>> {
    let any = types.any();
    let unknown = |column: &Ty| !column_is_judgeable(types, column, &any);
    input_types.iter().any(unknown).then(|| {
        input_types
            .iter()
            .map(|column| if unknown(column) { any } else { *column })
            .collect()
    })
}

/// A column can be judged against a spec's domain when its value is known: it
/// is not `any` and carries no type variable that evidence still has to solve.
/// A callable column is a known value, a closure or a capture, and its own
/// arrow variables are what the contract instantiates, not unknowns about the
/// argument.
fn column_is_judgeable(types: &Types, column: &Ty, any: &Ty) -> bool {
    !types.is_equivalent(column, any) && (types.is_pure_callable(column) || !types.has_open_vars(column))
}

fn activation_contract_return(
    world: &mut World,
    function: FunctionId,
    input_types: &[Ty],
    uses: &mut UseCollector,
) -> Option<Ty> {
    if !require_function_contract(world, function, uses) {
        return None;
    }
    let (_, applied_contract, _) = refine_function_call_surface(world, function, input_types.to_vec(), None);
    let declared = applied_contract_return(applied_contract);
    declared.map(|declared| match surface_reads(world, function) {
        Some(reads) => reads_return(world.types_mut(), reads, input_types, declared),
        None => declared,
    })
}

/// What a `reads:` extern returns for one row of input types: the part of
/// argument 0 its tail names, met with its declared return.
fn reads_return(types: &mut Types, reads: ExternReads, input_types: &[Ty], declared: Ty) -> Ty {
    let Some(argument) = input_types.first() else {
        return declared;
    };
    let read = match reads {
        ExternReads::TupleField => Some(types.tuple_any_field_type(argument)),
        ExternReads::Map(reading) => types.read_map(argument, reading),
    };
    match read {
        Some(read) => types.intersect(declared, read),
        None => declared,
    }
}

fn surface_reads(world: &World, function: FunctionId) -> Option<ExternReads> {
    world.function_definition(function).1.extern_reads
}

/// A map update whose base can be no map at all, by the type the base has.
/// The verdict on every map update the walk reached, once the walk has seen
/// every scope that reaches it. Errors belong to this activation until the
/// drive judges its claims. Each analysis replaces its map warnings.
fn judge_map_bases(
    world: &mut World,
    mut observed: Vec<BaseObservation>,
    claims: &mut WalkClaims,
    warnings: &mut Vec<Diagnostic>,
) {
    observed.sort_by_key(|base| {
        (
            base.site.span.source_version.as_u32(),
            base.site.span.start,
            base.site.span.end,
        )
    });
    for base in &observed {
        match base.verdict() {
            BaseVerdict::Silent => {}
            BaseVerdict::Warn => warnings.push(maybe_not_a_map_warning(&base.site)),
            BaseVerdict::Error => {
                let shown = base.shown.expect("an update judged on a base it saw");
                claims.fault(not_a_map_error(world.types(), &base.site, &shown));
            }
        }
    }
}

fn spec_violation(world: &mut World, function: FunctionId, input_types: &[Ty], span: Span) -> Diagnostic {
    let (contract, types) = world
        .function_contract_and_types_mut(function)
        .expect("a violated contract is present");
    let domain_rows = contract.matched_domain_rows(types, input_types.len());
    let function_ref = world.function_ref(function);
    let observed = input_types
        .iter()
        .map(|ty| world.types().display_for_diag(ty))
        .collect::<Vec<_>>()
        .join(", ");
    let domain = domain_rows.join(" | ");
    Diagnostic::error(
        codes::SPEC_VIOLATION,
        format!(
            "call to `{}/{}` violates its @spec for arguments ({observed}); the declared domain is ({domain})",
            function_ref.display_name(),
            function_ref.arity,
        ),
        span,
    )
    .with_label("no declared @spec accepts these arguments")
}

/// A column is open when its observed type still carries a type variable that
/// evidence has to solve. A callable column's own arrow variables count, since
/// they are what the contract instantiates; a closure carried inside a list, a
/// tuple or a map is a value, and its arrow variables belong to it.
fn column_is_open(types: &Types, column: &Ty) -> bool {
    if types.is_pure_callable(column) {
        types.has_vars(column)
    } else {
        types.has_open_vars(column)
    }
}

/// Instantiates the open columns of a call's inputs from the matched clauses.
/// A column whose observed type is open is evidence in flight, and
/// intersecting it with what the clauses instantiated for it is how a contract
/// tells a callable argument what it will be called with:
/// `make_resource(42, fn x -> ... end)` turns the lambda's `fp[va0] a0` into
/// the integer its `(t) -> nil` parameter instantiates to.
///
/// A ground column is what the caller has, and is never touched, whether it is
/// `any`, `int | nil` or `int`. A spec's domain must not stand in for it: keyed
/// on the domain, the callee's plan would prove its clauses cover and drop its
/// arm of last resort, and a value outside the spec would run a clause it does
/// not belong to.
fn instantiate_open_inputs<'a>(
    world: &mut World,
    observed: Vec<Ty>,
    arrows: impl Iterator<Item = &'a [Ty]>,
) -> Vec<Ty> {
    let mut joined = Vec::<Option<Ty>>::new();
    for params in arrows {
        if joined.len() < params.len() {
            joined.resize(params.len(), None);
        }
        for (index, ty) in params.iter().copied().enumerate() {
            joined[index] = Some(match joined[index].take() {
                Some(current) => world.types_mut().union(current, ty),
                None => ty,
            });
        }
    }
    observed
        .into_iter()
        .enumerate()
        .map(|(index, input)| {
            let Some(surface) = joined.get(index).and_then(|ty| *ty) else {
                return input;
            };
            if !column_is_open(world.types(), &input) {
                return input;
            }
            let refined = world.types_mut().intersect(input, surface);
            if world.types().is_empty(&refined) {
                input
            } else {
                refined
            }
        })
        .collect()
}

/// Apply a declared contract on top of the callee's observed return. A
/// contract only ever narrows a return that evidence already witnessed:
/// `Awaited`, `Unknown` and `NeverReturns` all mean no value has been
/// observed, so the contract does not get to manufacture one in evidence's place.
fn refine_call_return(world: &mut World, observed: CallReturn, contract: Option<Ty>) -> CallReturn {
    match observed {
        CallReturn::Known(observed) => CallReturn::Known(refine_observed_return(world, observed, contract)),
        awaited_or_bottom => awaited_or_bottom,
    }
}

fn refine_observed_return(world: &mut World, observed: Ty, contract: Option<Ty>) -> Ty {
    let Some(contract) = contract else {
        return observed;
    };
    if world.types().is_empty(&observed) {
        return observed;
    }
    // a contract that still carries a variable doesn't know its result yet, so it doesn't refine.
    if world.types().has_vars(&contract) {
        return observed;
    }
    let any = world.types_mut().any();
    let observed_is_unconstrained = world.types().is_equivalent(&observed, &any);
    if !observed_is_unconstrained
        && world.types().is_subtype(&contract, &observed)
        && !world.types().is_subtype(&observed, &contract)
    {
        return observed;
    }
    let refined = world.types_mut().intersect(observed, contract);
    if world.types().is_empty(&refined) {
        observed
    } else {
        refined
    }
}

/// Keys the callee's activation and classifies what this caller may do with
/// its return. The key is built from facts `require_callee_prerequisites`
/// already proved present, so keying cannot block; reading the return
/// itself, through `World::answer_use`, can still come back `Awaited`. Two
/// partners read each other's current, unfinished answer instead of
/// waiting, so mutual recursion cannot deadlock.
fn prepare_function_call(
    world: &mut World,
    uses: &mut UseCollector,
    caller: &ActivationKey,
    function: FunctionId,
    arg_types: &[Ty],
) -> (ActivationKey, CallReturn) {
    let activation = call_key(world, caller, function, arg_types);
    let fact = FactKey::ReturnType(activation.clone());
    let call_return = match uses.answer(world, fact) {
        AnswerUse::Partner(_) => match world.activation_return(&activation) {
            Some(ty) => CallReturn::Known(ty),
            None => CallReturn::Unknown(UnknownWhy::PartnerRead),
        },
        AnswerUse::Concluded(_) => match world.activation_return(&activation) {
            Some(ty) => CallReturn::Known(ty),
            None => CallReturn::NeverReturns(NoReturnWhy::CalleeNeverReturns),
        },
        AnswerUse::Wait(_) => CallReturn::awaited(uses),
    };
    (activation, call_return)
}

/// The activation a call is keyed as: its arguments' key, except at the slots
/// the callee's call cycle supplies.
///
/// A call back to the entry function uses its supplied columns to key the
/// call. If a fixed column selects a disjoint domain, the call keeps the
/// entry in a seat and leaves supplied slots open, just as for another
/// function in the cycle. The actual arguments still flow into the callee's
/// input evidence unchanged.
fn call_key(world: &mut World, caller: &ActivationKey, function: FunctionId, arg_types: &[Ty]) -> ActivationKey {
    let supplied = cycle_supplied_slots(world, caller, function, arg_types);
    if supplied.is_empty() {
        return world.activation_key(caller.root, function, arg_types);
    }
    let entry = caller.seat.map_or((caller.function, caller.arrow), |seat| seat.entry);
    if function == entry.0 {
        let mut key_types = arg_types.to_vec();
        let own = world.types().arrow_params(&entry.1);
        for &slot in &supplied {
            if let (Some(key_type), Some(own_type)) = (key_types.get_mut(slot), own.get(slot)) {
                *key_type = *own_type;
            }
        }
        let key = world.activation_key(caller.root, function, &key_types);
        let types = world.types();
        let separates_entry = key.arrow != entry.1
            && types
                .arrow_params(&key.arrow)
                .iter()
                .zip(types.arrow_params(&entry.1))
                .enumerate()
                .any(|(slot, (new, original))| {
                    !supplied.contains(&slot) && new != original && types.is_disjoint(new, original)
                });
        if !separates_entry {
            return key;
        }
    }
    let seat = CycleSeat {
        entry,
        supplied: SuppliedSlots::from_slots(supplied.iter().copied()),
    };
    world.seated_activation_key(caller.root, function, arg_types, seat)
}

/// The slots of a call from `caller` to `function` that the callee's call
/// cycle supplies; none when the call leaves the cycle, or when no argument
/// carries a constructor, since only such an argument can be a rung of an
/// ascent.
fn cycle_supplied_slots(world: &World, caller: &ActivationKey, function: FunctionId, arg_types: &[Ty]) -> Vec<usize> {
    if !world.types().any_carries_constructors(arg_types) {
        return Vec::new();
    }
    let in_cycle = world.reach_returns_to(function, caller.function);
    let mask = if in_cycle {
        world
            .body_keying(function)
            .map_or(SuppliedSlots::default(), |keying| keying.cycle_supplied)
    } else {
        SuppliedSlots::default()
    };
    let demand = world.input_demand(function);
    (0..arg_types.len().min(u64::BITS as usize))
        .filter(|&slot| mask.contains(slot))
        .filter(|&slot| {
            let inspected = demand
                .and_then(|d| d.local_dispatch.get(slot))
                .is_some_and(|d| d.asks_anything());
            !inspected
                || world
                    .types()
                    .any_carries_constructors(std::slice::from_ref(&arg_types[slot]))
        })
        .collect()
}

/// VERDICT (fz-rh2.17.5.9): body readiness. A runtime module's defimpls
/// register during its definition, so a receiver type implying an unloaded
/// runtime module genuinely needs DefineModule — this is demand
/// bootstrapping, not a ModuleInterface stand-in.
fn wait_for_protocol_module(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    protocol: ModuleId,
    uses: &mut UseCollector,
) {
    if let Some(source_owner) = super::super::drive::ExecutionContext::new(world, tel).ensure_runtime_module(protocol) {
        let indexed_fact = FactKey::CodeIndexed(source_owner);
        if !world.has_fact(&indexed_fact) {
            uses.wait(indexed_fact);
        }
    }
    uses.wait(FactKey::ModuleDefined(protocol));
}

/// VERDICT (fz-rh2.17.5.9): body readiness. The caller holds a FunctionId
/// and needs its DEFINITION, which module scope publication produces; the
/// exported-callable surface (ModuleInterface) answers a different question
/// and is consumed where names resolve — body lowering — not here.
fn wait_for_unresolved_function_module(
    world: &mut World,
    function: FunctionId,
    origin: CallOrigin,
    uses: &mut UseCollector,
) -> bool {
    if world.function_defined_revision(function).is_some() {
        return false;
    }
    let module = world.function_module(function);
    if module.is_global() || world.module_defined_revision(module).is_some() {
        return false;
    }
    if !world.can_be_defined(module) {
        return false;
    }
    // This site needs the function's module DEFINED (its scope walked), not its
    // body expanded: a protocol callback has no body of its own, so pulling
    // `ExpandFunctionSource` here would chase a source that never exists. The
    // wait names `ModuleDefined(module)` directly — its
    // producer arm is `Job::DefineModule`, which bootstraps a runtime
    // module's code (`World::ensure_runtime_module`) itself when it runs, so
    // this site does not need to call `demand_function_scope` for that side
    // effect. `demand_function_scope`'s `CodeScoped`/`ScopeCode` branch (for
    // `module.is_global()`) is unreachable from here: the early return above
    // already rules out a global module before this wait registers.
    let callee = world.function_ref(function);
    let call = ReferencingCall {
        caller: origin.caller,
        name: callee.name().to_string(),
        arity: callee.arity,
    };
    note_call_into(world, module, call, origin.span);
    uses.wait(FactKey::ModuleDefined(module));
    true
}

fn merge_call_targets(
    world: &mut World,
    current: &mut Vec<CallTargetSummary>,
    observed: Vec<CallTargetSummary>,
) -> Result<(), WalkStop> {
    for observed_target in observed {
        if let Some(current_target) = current
            .iter_mut()
            .find(|target| same_call_target(target, &observed_target))
        {
            merge_summary_input_vec(
                world,
                &mut current_target.surface_inputs,
                &observed_target.surface_inputs,
            );
            merge_optional_summary_input_vec(
                world,
                &mut current_target.activation_inputs,
                observed_target.activation_inputs.as_deref(),
            );
            current_target.return_ty = join_evidence(world, current_target.return_ty, observed_target.return_ty);
            current_target.narrowed &= observed_target.narrowed;
            continue;
        }
        current.push(observed_target);
    }
    if current.is_empty() {
        return Err(FatalError.into());
    }
    Ok(())
}

fn same_call_target(left: &CallTargetSummary, right: &CallTargetSummary) -> bool {
    left.callee == right.callee && left.activation == right.activation
}

/// Published call-edge summaries live on the semantic/artifact plane, not the
/// activation-key plane. They must preserve every shape the callsite can send,
/// so later materialization can see the full semantic call surface. Key
/// coarsening belongs to activation-key canonicalization; callee input
/// contributions retain their original whole rows.
fn merge_summary_input_vec(world: &mut World, current: &mut Vec<Ty>, observed: &[Ty]) {
    if current.len() < observed.len() {
        current.resize_with(observed.len(), || any_ty(world));
    }
    for (slot, next_ty) in observed.iter().copied().enumerate() {
        if current[slot] == next_ty {
            continue;
        }
        if world.types().is_equivalent(&current[slot], &next_ty) {
            continue;
        } else {
            current[slot] = world.types_mut().union(current[slot], next_ty);
        }
    }
}

fn merge_optional_summary_input_vec(world: &mut World, current: &mut Option<Vec<Ty>>, observed: Option<&[Ty]>) {
    match (current, observed) {
        (Some(current), Some(observed)) => merge_summary_input_vec(world, current, observed),
        (current @ None, Some(observed)) => *current = Some(observed.to_vec()),
        _ => {}
    }
}

/// Whether a target's input is strictly narrower than an argument the caller
/// sent: the target was chosen by narrowing that argument, so nothing says the
/// value ever reaches it.
fn narrows_an_argument(types: &Types, sent: &[Ty], input: &[Ty]) -> bool {
    sent.iter()
        .zip(input)
        .any(|(sent, input)| types.is_subtype(input, sent) && !types.is_subtype(sent, input))
}

fn refine_protocol_target_inputs(world: &mut World, input_types: &[Ty], target_ty: Ty) -> Vec<Ty> {
    let mut refined = input_types.to_vec();
    if let Some(receiver) = refined.first_mut() {
        *receiver = world.types_mut().intersect(*receiver, target_ty);
    }
    refined
}

fn call_target_summary(
    world: &World,
    callee: SelectedCallee,
    surface_inputs: Vec<Ty>,
    activation: Option<ActivationKey>,
    activation_inputs: Option<Vec<Ty>>,
    return_ty: Option<Ty>,
) -> CallTargetSummary {
    let extern_params = match callee {
        SelectedCallee::Function(function) => callee_extern_params(world, function),
        SelectedCallee::ProviderBoundary(_) | SelectedCallee::Undefined(_) => None,
    };
    let extern_projects = match callee {
        SelectedCallee::Function(function) => callee_extern_projects(world, function),
        SelectedCallee::ProviderBoundary(_) | SelectedCallee::Undefined(_) => None,
    };
    CallTargetSummary {
        selector: None,
        narrowed: false,
        callee,
        surface_inputs,
        activation,
        activation_inputs,
        extern_params,
        extern_projects,
        return_ty,
    }
}

fn callee_extern_params(world: &World, function: FunctionId) -> Option<Vec<crate::fz_ir::ExternTy>> {
    world.extern_wire(function).map(|signature| signature.params)
}

fn callee_extern_projects(world: &World, function: FunctionId) -> Option<ProjectedProperty> {
    world.extern_wire(function).and_then(|signature| signature.projects)
}

fn value_ty(values: &SemanticValues, value: ValueId) -> Option<Ty> {
    values.get(&value).copied()
}

/// The type of a constant, by the rules a tuple, list or map step types the
/// value it builds from its parts' types.
fn literal_term_ty(world: &mut World, term: &LiteralTerm) -> Ty {
    match term {
        LiteralTerm::Ground(value) => literal_ty(world, value),
        LiteralTerm::Function { .. } => unreachable!("a constant holds no function"),
        LiteralTerm::Tuple(items) => {
            let items = items
                .iter()
                .map(|item| literal_term_ty(world, item))
                .collect::<Vec<_>>();
            world.types_mut().tuple(&items)
        }
        LiteralTerm::List(items) => {
            let items: Vec<Ty> = items.iter().map(|item| literal_term_ty(world, item)).collect();
            let end = world.types_mut().empty_list();
            cells_ty(world, &items, end)
        }
        LiteralTerm::Map(entries) => {
            let mut written = Vec::with_capacity(entries.len());
            for (key, value) in entries {
                let value = literal_term_ty(world, value);
                let named = match key {
                    LiteralTerm::Ground(key) => literal_map_key(key),
                    _ => None,
                };
                match named {
                    Some(key) => written.push(MapTypeEntry {
                        key: MapTypeKey::Literal(key),
                        optional: false,
                        value,
                    }),
                    None => {
                        let key_ty = literal_term_ty(world, key);
                        match unnamed_key_entries(world, key_ty, value) {
                            Some(entries) => written.extend(entries),
                            None => return world.types_mut().map_top(),
                        }
                    }
                }
            }
            world.types_mut().map_literal_of_entries(&written)
        }
    }
}

/// A clause that looks past a list head can distinguish a constructed frame from
/// a shorter list with the same elements. Materialize the prefix it inspects,
/// and the whole of a literal passed as the stack of a stack family. The flag
/// is `false` while the callee's stack family is still awaited: the wait is
/// recorded, the inputs come back without the stack's cells, and the caller
/// asks the callee's keying facts in the same pass before it stands down.
fn refine_inspected_list_arguments<'a>(
    world: &mut World,
    caller: &ActivationKey,
    function: FunctionId,
    mut inputs: Cow<'a, [Ty]>,
    call: &mut CallResolution,
) -> (Cow<'a, [Ty]>, bool) {
    if !matches!(world.function_body_shape(function), BodyShape::Clauses) {
        return (inputs, true);
    }
    let body = world.lowered_body(caller.function);
    let Some(args) = body.call_args(call.site) else {
        return (inputs, true);
    };
    let list_source = |arg: &CallArg| match body.value_definition(arg.value) {
        Some(
            step @ LoweredStep::Const {
                literal: LiteralTerm::List(items),
                ..
            },
        ) if !items.is_empty() => Some(step),
        Some(step @ LoweredStep::List { items, .. }) if !items.is_empty() => Some(step),
        _ => None,
    };
    if !args.iter().any(|arg| list_source(arg).is_some()) {
        return (inputs, true);
    }
    call.uses.read(FactKey::EntryDispatch(function));
    let plan = world.entry_dispatch(function);
    let mode = body
        .call_input_mode(call.site)
        .expect("a call with positional arguments has an input mode");
    let Some(first_arg) = mode.semantic_index(inputs.len(), args.len(), 0) else {
        return (inputs, true);
    };
    for &InspectedListPrefix { input: slot, depth } in plan.inspected_list_prefixes() {
        if let Some(source) = slot
            .checked_sub(first_arg)
            .and_then(|i| args.get(i))
            .and_then(list_source)
        {
            match source {
                LoweredStep::Const {
                    literal: LiteralTerm::List(items),
                    ..
                } => {
                    inputs.to_mut()[slot] = literal_prefix_ty(world, items, depth, inputs[slot]);
                }
                LoweredStep::List { items, tail, .. } => {
                    if let Some(prefix) = constructed_prefix_ty(world, call.values, items, *tail, depth, caller) {
                        inputs.to_mut()[slot] = world.types_mut().intersect(inputs[slot], prefix);
                    }
                }
                _ => unreachable!("list_source selected a list constructor"),
            }
        }
    }
    let carrier = match stack_carrier(world, function, call.uses) {
        Ok(carrier) => carrier,
        Err(awaited) => {
            for wait in awaited {
                call.uses.record_wait(wait);
            }
            return (inputs, false);
        }
    };
    if let Some(slot) = carrier
        && let Some(LoweredStep::Const {
            literal: LiteralTerm::List(items),
            ..
        }) = slot
            .checked_sub(first_arg)
            .and_then(|i| args.get(i))
            .and_then(list_source)
    {
        inputs.to_mut()[slot] = literal_prefix_ty(world, items, items.len(), inputs[slot]);
    }
    (inputs, true)
}

/// Rebuild the cells the pattern examines in the current caller row.
fn constructed_prefix_ty(
    world: &mut World,
    values: &SemanticValues,
    items: &[ValueId],
    tail: Option<ValueId>,
    depth: usize,
    caller: &ActivationKey,
) -> Option<Ty> {
    let (prefix, rest) = items.split_at(depth.min(items.len()));
    let mut suffix = list_ty(world, values, rest, tail, caller)?;
    for &item in prefix.iter().rev() {
        suffix = world.types_mut().cons_cell(value_ty(values, item)?, suffix);
    }
    Some(suffix)
}

fn literal_prefix_ty(world: &mut World, items: &[LiteralTerm], depth: usize, summary: Ty) -> Ty {
    let prefix = &items[..depth.min(items.len())];
    let rest = if prefix.len() == items.len() {
        world.types_mut().empty_list()
    } else {
        let elements = world.types_mut().list_element_type(&summary);
        world.types_mut().non_empty_list(elements)
    };
    prefix.iter().rev().fold(rest, |tail, item| {
        let head = literal_term_ty(world, item);
        world.types_mut().cons_cell(head, tail)
    })
}

fn literal_ty(world: &mut World, literal: &GroundValue) -> Ty {
    use crate::ground_value::BodyLiteral;
    match literal
        .as_body_literal()
        .expect("literal_ty only ever sees a lowered-body literal")
    {
        BodyLiteral::Int(value) => world.types_mut().int_lit(value),
        BodyLiteral::Float(bits) => world.types_mut().float_lit(f64::from_bits(bits)),
        BodyLiteral::Binary(_) => world.types_mut().str_t(),
        BodyLiteral::Atom(name) => world.types_mut().atom_lit(name),
        BodyLiteral::Bool(value) => world.types_mut().bool_lit(value),
        BodyLiteral::Nil => world.types_mut().nil(),
    }
}

fn tuple_ty(types: &mut Types, values: &SemanticValues, items: &[crate::fz_ir::OwnershipUse<ValueId>]) -> Option<Ty> {
    let fields = items
        .iter()
        .map(|item| value_ty(values, item.value))
        .collect::<Option<Vec<_>>>()?;
    let mut positions: smallvec::SmallVec<[usize; 8]> = (0..items.len()).collect();
    positions.sort_unstable_by_key(|&position| (items[position].value, position));
    let mut equal_fields: smallvec::SmallVec<[(usize, usize); 4]> = smallvec::SmallVec::new();
    for group in positions.chunk_by(|&left, &right| items[left].value == items[right].value) {
        if let Some((&first, repeated)) = group.split_first() {
            equal_fields.extend(repeated.iter().map(|&position| (first, position)));
        }
    }
    Some(types.tuple_with_equal_fields(&fields, &equal_fields))
}

/// `[a, b | t]` is `cons(a, cons(b, t))`, and with no `| t` the tail is `[]`.
fn list_ty(
    world: &mut World,
    values: &SemanticValues,
    items: &[ValueId],
    tail: Option<ValueId>,
    caller: &ActivationKey,
) -> Option<Ty> {
    let tail_ty = match tail {
        Some(tail) => value_ty(values, tail)?,
        None => world.types_mut().empty_list(),
    };
    if items.is_empty() {
        return Some(tail_ty);
    }
    if tail.is_some() && (items.len() > 1 || tail_ty != world.types_mut().empty_list()) {
        let finite_spine = world.types().has_finite_spine(tail_ty)
            && (caller.seat.is_none() || world.types().has_single_spine(tail_ty));
        let preserve_prefix = finite_spine
            || match items {
                [_] => world.types().has_bounded_nonempty_spine(tail_ty),
                [_, _] => world.types().has_signed_bounded_spine(tail_ty),
                _ => false,
            };
        if preserve_prefix || (caller.seat.is_none() && world.types().has_constructed_prefix(&tail_ty)) {
            let prefixed = items.iter().rev().try_fold(tail_ty, |tail, &item| {
                Some(world.types_mut().cons_cell(value_ty(values, item)?, tail))
            })?;
            if preserve_prefix || world.types().row_column_dominates(&prefixed, &tail_ty) {
                return Some(prefixed);
            }
        }
    }
    let items = items
        .iter()
        .map(|item| value_ty(values, *item))
        .collect::<Option<Vec<_>>>()?;
    Some(cells_ty(world, &items, tail_ty))
}

/// The list of cells typed `items` ending in `tail`: the first cell keeps its
/// own type and the cells after it are the union of theirs. The cells after
/// the first are all one `cons`, so a literal of n items interns two list
/// types, not n.
fn cells_ty(world: &mut World, items: &[Ty], tail: Ty) -> Ty {
    let Some((first, rest)) = items.split_first() else {
        return tail;
    };
    let Some((second, others)) = rest.split_first() else {
        return world.types_mut().cons(*first, tail);
    };
    let after = others
        .iter()
        .fold(*second, |acc, item| world.types_mut().union(acc, *item));
    let after = world.types_mut().cons(after, tail);
    world.types_mut().cons(*first, after)
}

/// What a map literal's entry says when its key is not an atom or integer
/// literal: the entry's value types every key of each kind the key's type
/// reaches. `None` when a part of the key's type is no kind of key.
fn unnamed_key_entries(world: &World, key_ty: Ty, value: Ty) -> Option<Vec<MapTypeEntry>> {
    let kinds = world.types().map_key_kinds(&key_ty)?;
    let atoms = kinds.atoms.into_iter().map(MapTypeKey::Literal);
    let domains = kinds.domains.into_iter().map(MapTypeKey::Domain);
    Some(
        atoms
            .chain(domains)
            .map(|key| MapTypeEntry {
                key,
                optional: true,
                value,
            })
            .collect(),
    )
}

fn map_ty(world: &mut World, values: &SemanticValues, entries: &[(LoweredMapKey, ValueId)]) -> Option<Ty> {
    let mut written = Vec::with_capacity(entries.len());
    for (key, value) in entries {
        let value = value_ty(values, *value)?;
        match lowered_map_key(world, values, key)? {
            Some(key) => written.push(MapTypeEntry {
                key: MapTypeKey::Literal(key),
                optional: false,
                value,
            }),
            None => {
                let key_ty = value_ty(values, key.value)?;
                match unnamed_key_entries(world, key_ty, value) {
                    Some(entries) => written.extend(entries),
                    None => return Some(world.types_mut().map_top()),
                }
            }
        }
    }
    if written.is_empty() && !entries.is_empty() {
        // An empty literal has zero source entries. A dynamic key can
        // contribute zero observed key kinds.
        return Some(world.types().plain_map());
    }
    Some(world.types_mut().map_literal_of_entries(&written))
}

/// The map key at a lowered key position. Outer `None` = no evidence yet for
/// the key value (the reader contributes nothing this round); inner `None` =
/// evidence exists but the key is not a singleton. The key is the carried
/// compile-time constant when the source wrote a literal (keys are values),
/// falling back to the observed singleton type.
fn lowered_map_key(
    world: &mut World,
    values: &SemanticValues,
    key: &LoweredMapKey,
) -> Option<Option<super::super::types::MapKey>> {
    if let Some(literal) = &key.literal {
        return Some(literal_map_key(literal));
    }
    let key_ty = value_ty(values, key.value)?;
    Some(map_key_from_ty(world, key_ty))
}

fn map_key_from_ty(world: &World, ty: Ty) -> Option<super::super::types::MapKey> {
    world.types().as_map_key(&ty)
}

fn literal_map_key(literal: &GroundValue) -> Option<super::super::types::MapKey> {
    use crate::ground_value::BodyLiteral;
    match literal
        .as_body_literal()
        .expect("literal_map_key only ever sees a lowered-body literal")
    {
        BodyLiteral::Int(value) => Some(super::super::types::MapKey::Int(value)),
        BodyLiteral::Atom(name) => Some(super::super::types::MapKey::Atom(name.to_string())),
        BodyLiteral::Float(_) | BodyLiteral::Binary(_) | BodyLiteral::Bool(_) | BodyLiteral::Nil => None,
    }
}

/// The type of a bitstring built from `fields`, by the bits they add: a binary
/// where they come to whole bytes, a bitstring that is not a binary where they
/// come to a known partial byte, and any bitstring where a size or an unsized
/// `bits` segment of unknown alignment leaves it open. `None` while the type
/// of a value an unsized `bits` segment writes is not yet known.
fn constructed_bitstring_ty(
    world: &mut World,
    values: &SemanticValues,
    fields: &[crate::compiler2::body::LoweredBitField],
) -> Option<Ty> {
    let binary = world.types_mut().str_t();
    let mut remainder = Some(0);
    for field in fields {
        let source_is_binary = match (field.spec.ty, &field.spec.size) {
            (crate::ast::BitType::Bits, None) => world.types().is_subtype(&value_ty(values, field.value)?, &binary),
            _ => false,
        };
        remainder = remainder
            .zip(field.spec.bit_remainder(source_is_binary))
            .map(|(total, bits)| total + bits);
    }
    Some(world.types_mut().bitstring_of_len(remainder))
}

fn lowered_binop_ty(world: &mut World, op: BinOp, _left: Ty, _right: Ty) -> Ty {
    match op {
        BinOp::In | BinOp::NotIn => world.types_mut().bool(),
        BinOp::Cons | BinOp::ListConcat | BinOp::ListSubtract | BinOp::BinConcat | BinOp::Range | BinOp::RangeStep => {
            any_ty(world)
        }
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Rem
        | BinOp::Eq
        | BinOp::Neq
        | BinOp::Lt
        | BinOp::LtEq
        | BinOp::Gt
        | BinOp::GtEq => panic!("lowering should route {op:?} through direct calls"),
        BinOp::And | BinOp::Or => panic!("lowering should route {op:?} through a case"),
    }
}

fn lowered_unop_ty(world: &mut World, op: UnOp, input: Ty) -> Ty {
    match op {
        UnOp::Not => panic!("lowering should route {op:?} through a case"),
        UnOp::Neg => {
            let int = world.types_mut().int();
            let float = world.types_mut().float();
            if world.types().is_subtype(&input, &int) {
                world.types_mut().int()
            } else if world.types().is_subtype(&input, &float) {
                world.types_mut().float()
            } else {
                any_ty(world)
            }
        }
    }
}

/// One body can demand the same callee activation from several call sites;
/// those duplicates are the same fact. Dedup preserves first-occurrence
/// order (a round trip through `HashSet` would scramble it to a per-process
/// `RandomState` order): this list becomes a job's published reads/waits and
/// its `changed` outputs, and the scheduler drains `changed` facts off a
/// stack (`Scheduler::complete`'s `pending_changes.pop()`), so the order
/// facts appear in here decides the interleaving of the dependent jobs each
/// one wakes.
fn dedupe_facts(facts: Vec<FactKey>) -> Vec<FactKey> {
    let mut seen = HashSet::with_capacity_and_hasher(facts.len(), Default::default());
    facts.into_iter().filter(|fact| seen.insert(fact.clone())).collect()
}

fn any_ty(world: &mut World) -> Ty {
    world.types_mut().any()
}

fn none_ty(world: &mut World) -> Ty {
    world.types_mut().none()
}

#[cfg(test)]
#[path = "semantic_test.rs"]
mod semantic_test;
