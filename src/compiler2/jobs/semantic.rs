//! Compiler2 semantic-analysis jobs.
//!
//! This module walks lowered function bodies through already-planned entry
//! dispatch, derives direct-call summaries, and settles per-activation return
//! types without calling the legacy whole-program pipeline.

use crate::compiler2::ValueMap;
use crate::fast_hash::{HashMap, HashSet};
use std::borrow::Cow;
use std::collections::{BTreeMap, hash_map::Entry};
use std::rc::Rc;

use crate::ast::{BinOp, CallableName, Expr, Pattern, Spanned, UnOp};
use crate::diag::{Diagnostic, codes};
use crate::dispatch_matrix::pattern::{LastResort, PatternDispatchPlan};
use crate::dispatch_matrix::pattern::guard_fact::GuardFact;
use crate::dispatch_matrix::{OutcomeId, ProjectedProperty};
use crate::function_surface::ExternReads;
use crate::literal_term::LiteralTerm;
use crate::modules::identity::ModuleName;
use crate::source::Span;
use crate::telemetry::TelemetryExt as _;

use super::super::body::{
    CallArg, CallSiteId, ControlDestination, DirectCallee, HandlerBinds, LoweredBody, LoweredEntry, LoweredMapKey,
    LoweredStep, LoweredTail, ValueId,
};
use super::super::call_arms::callee_bodies;
use super::super::dispatch_reachability::{
    ReachedEdges, calculate_dispatch_reachability, calculate_dispatch_reachability_knowing,
};
use super::super::drive::{AnswerUse, FactKey, Job, JobEffects, UseCollector, current_uses, emit_job_diagnostic};
use super::super::identity::{ActivationKey, CycleSeat, FunctionId, ModuleId, Raised};
use super::super::map_base::{BaseObservation, BaseVerdict, MapReach, maybe_not_a_map_warning, not_a_map_error};
use super::super::module_interface::{InterfaceRequester, ReferencingCall};
use super::super::namespace::NamespaceSymbol;
use super::super::param_set::ParamSet;
use super::super::protocol::ProtocolCallbackImpl;
use super::super::semantic::{
    ActivationAnalysis, ActivationInput, ActivationInputRow, Alternative, CallSiteAnswer, CallSiteKey, CallSiteSummary,
    CallTargetSummary, CallVerdicts, ClauseOutcome, NoReturnWhy, PathResult, Refusal, Refused, Rejection,
    ReturnEvidence, Rung, SelectedCallee, TrimmedPlans, UndefinedFunction, UnknownWhy, Verdict, join_path_results,
};
use super::super::semantic::{callee_check, callee_takes_no_call_of_arity};
use super::super::types::{ClosureTarget, KeyAt, MapKey, MapTypeEntry, MapTypeKey, Ty, Types};
use super::super::world::{BodyShape, World};
use super::super::{Namespace, SourceOwner};
use super::keying;
use fz_engine::FatalError;
use fz_runtime::failure::RaiseKind;

/// The event that lends each dispatch an activation's walk reaches: the plan,
/// the input types the walk reaches it at, and the edges of each of its tests
/// those types can take, which are the decisions the activation's trimmed
/// plans keep. A test whose miss edge no input can take was decided at compile
/// time.
const DISPATCH_REACHED: &[&str] = &["fz", "compiler2", "semantic", "dispatch_reached"];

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

/// A body has one table of numbered values on its unique path. Each projected
/// scope holds just its incoming names, ordered so it can key an answer.
type LinearScope = Scope<ValueMap<Held>>;
type ProjectedScope = Scope<BTreeMap<ValueId, Held>>;
type SemanticValues = Scope<dyn Bindings>;

trait Bindings {
    fn get(&self, id: &ValueId) -> Option<&Held>;
    fn insert(&mut self, id: ValueId, held: Held);
}

impl Bindings for ValueMap<Held> {
    fn get(&self, id: &ValueId) -> Option<&Held> {
        self.get(id)
    }

    fn insert(&mut self, id: ValueId, held: Held) {
        self.insert(id, held);
    }
}

impl Bindings for BTreeMap<ValueId, Held> {
    fn get(&self, id: &ValueId) -> Option<&Held> {
        self.get(id)
    }

    fn insert(&mut self, id: ValueId, held: Held) {
        self.insert(id, held);
    }
}

#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Scope<B: ?Sized> {
    /// Integer constants the source wrote, by value.
    int_constants: BTreeMap<ValueId, i64>,
    /// What a narrowed value admitted before the narrowing, where that differs
    /// from what its type now admits. A value absent here entered as typed.
    entered: BTreeMap<ValueId, MapReach>,
    /// What each input of the row this walk follows admitted where its callers
    /// passed it. It tells the walks of one function's different callers apart.
    row: Rc<[MapReach]>,
    /// The guards a call already answered about this scope's values, each
    /// reading them by their `ValueId`.
    facts: Vec<GuardFact>,
    held: B,
}

/// What a walk holds of one value.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Held {
    /// The type the walk worked out for it.
    Known(Ty),
    /// An awaited call's result, or a value built from one: nobody knows it
    /// on this walk, so it has no type to read.
    Unknown,
}

impl<B: Bindings + ?Sized> Scope<B> {
    /// The value's type, when the walk knows it.
    fn get(&self, value: &ValueId) -> Option<&Ty> {
        match self.held.get(value) {
            Some(Held::Known(ty)) => Some(ty),
            Some(Held::Unknown) | None => None,
        }
    }

    fn insert(&mut self, value: ValueId, ty: Ty) {
        self.hold(value, Held::Known(ty));
    }

    fn insert_unknown(&mut self, value: ValueId) {
        self.hold(value, Held::Unknown);
    }

    fn hold(&mut self, value: ValueId, held: Held) {
        self.held.insert(value, held);
        self.entered.remove(&value);
    }

    /// Binds an input of the row: typed as `ty`, which a clause head may have
    /// narrowed from what the caller `entered` it as.
    fn bind_input(&mut self, types: &Types, value: ValueId, ty: Ty, entered: MapReach) {
        self.held.insert(value, Held::Known(ty));
        self.keep_entry(types, value, ty, entered);
    }

    fn keep_entry(&mut self, types: &Types, value: ValueId, ty: Ty, entered: MapReach) {
        if MapReach::of(types, &ty) == entered {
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
            None => self.get(&value).map_or(MapReach::NONE, |ty| MapReach::of(types, ty)),
        }
    }

    /// Binds the input a delivery hands an entry to what the deliverer held,
    /// known or unknown alike.
    fn bind_delivery(&mut self, input: ValueId, held: Held) {
        self.int_constants.clear();
        self.hold(input, held);
    }

    /// Binds a delivered input as [`Self::bind_delivery`] does, keeping what
    /// the delivered value admitted where it entered: a delivery moves a value,
    /// it does not narrow it.
    fn deliver_from<S: Bindings + ?Sized>(&mut self, input: ValueId, held: Held, from: &Scope<S>, source: ValueId) {
        self.bind_delivery(input, held);
        if let Some(entered) = from.entered.get(&source) {
            self.entered.insert(input, *entered);
        }
    }

    fn is_unknown(&self, value: ValueId) -> bool {
        matches!(self.held.get(&value), Some(Held::Unknown))
    }

    fn any_unknown(&self, values: impl IntoIterator<Item = ValueId>) -> bool {
        values.into_iter().any(|value| self.is_unknown(value))
    }

    /// A scope holding nothing yet but the row this walk follows. What it
    /// holds of each value arrives with that value, so two walks that reach an
    /// entry with the same values are the same walk, whatever else differed
    /// on the paths that brought them.
    fn empty_scope(&self) -> ProjectedScope {
        ProjectedScope {
            held: BTreeMap::new(),
            int_constants: BTreeMap::new(),
            entered: BTreeMap::new(),
            row: self.row.clone(),
            facts: self.facts.clone(),
        }
    }
}

impl<B: Bindings + ?Sized> Scope<B> {
    /// Narrows a value the scope holds to `ty`, keeping what it admitted where
    /// it entered.
    fn narrow_held(&mut self, types: &Types, value: ValueId, ty: Ty) {
        let Some(Held::Known(previous)) = self.held.get(&value).copied() else {
            return;
        };
        let entered = self
            .entered
            .get(&value)
            .copied()
            .unwrap_or_else(|| MapReach::of(types, &previous));
        self.held.insert(value, Held::Known(ty));
        self.keep_entry(types, value, ty, entered);
    }

    /// Adds what a call's outcome answered about this scope's values.
    fn learn(&mut self, facts: impl IntoIterator<Item = GuardFact>) {
        for fact in facts {
            if !self.facts.contains(&fact) {
                self.facts.push(fact);
            }
        }
    }
}

impl LinearScope {
    /// The same values, held as a scope that keys a shared entry's answer.
    fn projected(&self) -> ProjectedScope {
        ProjectedScope {
            int_constants: self.int_constants.clone(),
            entered: self.entered.clone(),
            row: self.row.clone(),
            facts: self.facts.clone(),
            held: self.held.iter().map(|(value, held)| (value, *held)).collect(),
        }
    }
}

impl ProjectedScope {
    /// A delivered input or an arm parameter already binds its own name.
    fn inherit(&mut self, from: &SemanticValues, value: ValueId) {
        let std::collections::btree_map::Entry::Vacant(slot) = self.held.entry(value) else {
            return;
        };
        if let Some(held) = from.held.get(&value) {
            slot.insert(*held);
        }
        if let Some(entered) = from.entered.get(&value) {
            self.entered.insert(value, *entered);
        }
    }

    /// Only inputs carried into this arm can be narrowed here.
    fn narrow(&mut self, types: &Types, value: ValueId, ty: Ty) {
        let Some(Held::Known(previous)) = self.held.get_mut(&value) else {
            return;
        };
        let entered = self
            .entered
            .get(&value)
            .copied()
            .unwrap_or_else(|| MapReach::of(types, previous));
        *previous = ty;
        self.keep_entry(types, value, ty, entered);
    }
}

/// A shared entry reached with a given incoming scope answers with
/// the same return evidence every time, because that evidence is derived from
/// nothing else. The first arrival walks and records the answer. A later
/// arrival with an equal scope reuses it and walks nothing below it. The
/// table lives for one [`analyze_activation`] call. Its keys give
/// `ActivationAnalysis.reachable_entries`, including the entries reached
/// exactly once whose answer maps stay empty.
#[derive(Default)]
struct EntryWalkTable {
    answers: HashMap<super::super::body::ControlEntryId, HashMap<ProjectedScope, EntryAnswer>>,
    scope_bindings: u64,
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

    fn get(&self, entry: super::super::body::ControlEntryId, values: &ProjectedScope) -> Option<&EntryAnswer> {
        self.answers.get(&entry)?.get(values)
    }

    fn record(
        &mut self,
        entry: super::super::body::ControlEntryId,
        memo: Option<(ProjectedScope, usize)>,
        ty: PathResult,
        selected: &[usize],
    ) {
        let answers = self.answers.entry(entry).or_default();
        if let Some((scope, mark)) = memo {
            let mut claims = selected[mark..].to_vec();
            claims.sort_unstable();
            claims.dedup();
            answers.insert(
                scope,
                EntryAnswer {
                    ty,
                    claims: claims.into_boxed_slice(),
                },
            );
        }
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
    /// A read of field `index` that no tuple has, joined over the tuples of
    /// every path that faults there, so one read is reported once.
    FieldPastEveryArity { site: Span, index: i64, tuples: Ty },
    /// A contract's rejection of a call, held through the call's verdicts.
    Rejection,
}

impl WalkClaims {
    fn fault(&mut self, diagnostic: Diagnostic) {
        self.claim(Claim::Fault(diagnostic));
    }

    /// Claims a read past every arity of `tuple`. A path that faults at a
    /// read another path already claimed stands behind that same claim,
    /// which widens to cover its tuples too.
    fn field_past_every_arity(&mut self, types: &mut Types, site: Span, index: i64, tuple: Ty) {
        let held = self.claims.iter_mut().enumerate().find_map(|(id, claim)| match claim {
            Claim::FieldPastEveryArity {
                site: at,
                index: read,
                tuples,
            } if *at == site && *read == index => Some((id, tuples)),
            _ => None,
        });
        match held {
            Some((id, tuples)) => {
                *tuples = types.union(*tuples, tuple);
                self.selected.push(id);
            }
            None => {
                self.claim(Claim::FieldPastEveryArity {
                    site,
                    index,
                    tuples: tuple,
                });
            }
        }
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
    fn into_held(mut self, types: &Types, calls: &[CallEmission]) -> Vec<Refusal> {
        self.selected.sort_unstable();
        self.selected.dedup();
        let selected = self.selected;
        let mut held: Vec<_> = self
            .claims
            .into_iter()
            .enumerate()
            .filter_map(|(id, claim)| match claim {
                _ if selected.binary_search(&id).is_err() => None,
                Claim::Fault(diagnostic) => Some(Refusal::Body(diagnostic)),
                Claim::FieldPastEveryArity { site, index, tuples } => {
                    Some(Refusal::Body(field_past_every_arity(types, &tuples, index, site)))
                }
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
/// A callee's refined argument surface and the diagnostic of its contract
/// rejecting the call. The diagnostic is present when the call is proven to
/// fault in this callee, and becomes a claim only when the call reaches the
/// callee ([`CallResolution::reach`]).
type RefinedCallSurface = (Vec<Ty>, Option<Refused>);
/// One reached call: what it resolved to, the activation demand it
/// contributes, and its return.
type ResolvedCall = (CallSiteAnswer, Vec<ActivationContribution>, PathResult);

/// A call the walk REACHED. It exists for every live call on a reached path;
/// a call proven dead never happens and so has no emission at all.
#[derive(Debug, Clone)]
struct CallEmission {
    key: CallSiteKey,
    resolution: CallSiteAnswer,
    activations: Vec<ActivationContribution>,
    /// Some row answers a value without naming a target: a callee nothing can
    /// narrow, a declared arrow.
    answers_unnamed: bool,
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
        let rejects = alternatives
            .iter()
            .any(|alternative| matches!(alternative.verdict, Verdict::Rejected(_)));
        (rejects || self.answers_unnamed).then_some(CallVerdicts {
            alternatives,
            answers_unnamed: self.answers_unnamed,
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
    /// The row from outside the caller's recursion that the caller's row it
    /// was walked from descends from. Set once that row's walk ends.
    origin: Option<Rc<[Ty]>>,
}

impl ActivationContribution {
    fn new(key: ActivationKey, inputs: Vec<Ty>) -> Self {
        Self {
            key,
            inputs,
            passed: Vec::new(),
            origin: None,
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
    // Lowering already waits for dispatch after the function is defined.
    if matches!(shape, BodyShape::Clauses) && !world.has_fact(&FactKey::LoweredBody(function)) {
        gates.push(FactKey::LoweredBody(function));
    } else if !world.has_fact(&FactKey::EntryDispatch(function)) {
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
    match job {
        Job::DeriveRuntimeDemand(executable) => {
            // Nothing claims the activation, so the demand is known to ask
            // nothing of its inputs, and a demand still waiting on it hears
            // that. It has no demand for transport. Its activation read wakes
            // it if a caller supplies this key again.
            return Some(JobEffects {
                reads: current_uses([activation_fact]),
                outputs: vec![FactKey::RuntimeDemandInputs(executable.clone())],
                retired: true,
                ..JobEffects::default()
            });
        }
        Job::DeriveExecutableReach(_)
        | Job::DeriveExecutableFacts(_)
        | Job::DeriveTransportLayout(..)
        | Job::DeriveMaterializedExecutable(_)
        | Job::DeriveUnseenCaller(_) => {
            // Nothing claims the executable, so it has no facts, builds nothing
            // and nothing is laid out for it: the job publishes nothing, and its readers hear
            // that what it answers does not exist.
            return Some(JobEffects {
                reads: current_uses([activation_fact]),
                retired: true,
                ..JobEffects::default()
            });
        }
        _ => {}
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
    // Which rows of a call are one arm is known only once every path to the
    // call has been walked, and a joined arm answers with its own return. A
    // call's rows turn on the calls before it and never on its own, so each
    // walk settles at least the next call in order.
    let mut joins = CallJoins::default();
    loop {
        match walk_activation(world, tel, activation, &joins).map_err(|stop| stop.into_fatal(tel))? {
            Walked::Concluded(effects) => return Ok(*effects),
            Walked::Rejoined(next) => joins = next,
        }
    }
}

/// The inputs a call's rows are keyed by where several rows are one arm.
#[derive(Debug, Default, PartialEq, Eq)]
struct CallJoins(HashMap<(CallSiteId, FunctionId, Vec<Ty>), Vec<Ty>>);

impl CallJoins {
    fn key_inputs<'a>(&'a self, site: CallSiteId, function: FunctionId, row: &'a [Ty]) -> &'a [Ty] {
        if self.0.is_empty() {
            return row;
        }
        self.0.get(&(site, function, row.to_vec())).map_or(row, Vec::as_slice)
    }

    /// The joins the rows of `calls` need. They are read off the rows alone,
    /// so the order the rows were walked in and the joins that stood while
    /// they were walked take no part. `None` while a joined arm's key stands
    /// on a fact the run has to wait for.
    fn of(world: &mut World, caller: &ActivationKey, calls: &[CallEmission], uses: &mut UseCollector) -> Option<Self> {
        let mut ready = true;
        let mut joins = HashMap::default();
        for call in calls.iter().filter(|call| call.activations.len() > 1) {
            let mut by_function = Vec::<(FunctionId, Vec<&[Ty]>)>::new();
            for sent in &call.activations {
                let function = sent.key.function;
                let at = by_function
                    .iter()
                    .position(|(callee, _)| *callee == function)
                    .unwrap_or_else(|| {
                        by_function.push((function, Vec::new()));
                        by_function.len() - 1
                    });
                let rows = &mut by_function[at].1;
                if !rows.contains(&sent.inputs.as_slice()) {
                    rows.push(&sent.inputs);
                }
            }
            for (function, rows) in by_function.into_iter().filter(|(_, rows)| rows.len() > 1) {
                let bodies = callee_bodies(world, &rows, |world, row| call_key(world, caller, function, row));
                for arm in bodies
                    .into_iter()
                    .filter(|body| body.key.is_none())
                    .map(|body| body.arm)
                {
                    ready &= world.require_call_key_facts(caller.root, function, &arm.inputs, uses);
                    for row in arm.rows {
                        joins.insert((call.key.callsite, function, rows[row].to_vec()), arm.inputs.clone());
                    }
                }
            }
        }
        ready.then_some(Self(joins))
    }
}

enum Walked {
    Concluded(Box<JobEffects>),
    /// The calls' rows need other joins than the walk was given.
    Rejoined(CallJoins),
}

fn walk_activation(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    activation: &ActivationKey,
    joins: &CallJoins,
) -> Result<Walked, WalkStop> {
    let activation_inputs_fact = FactKey::ActivationInputs(activation.clone());
    let Some(alternatives) = world.activation_input_alternatives(activation) else {
        world.replace_map_warnings(activation, Vec::new());
        world.release_refusals(tel, &Job::AnalyzeActivation(activation.clone()));
        return Ok(Walked::Concluded(Box::new(JobEffects::wait_on_current(
            activation_inputs_fact,
        ))));
    };
    let input_rows: Vec<Rc<[Ty]>> = alternatives.rows().iter().map(|row| row.columns().into()).collect();
    let row_origins: Vec<Rc<[Ty]>> = alternatives.rows().iter().map(ActivationInputRow::origin).collect();
    let row_entries: Vec<Rc<[MapReach]>> = alternatives.rows().iter().map(|row| row.entry().into()).collect();
    let function = activation.function;
    let is_extern = world.function_body_shape(function).is_extern();
    let guarded = !is_extern
        && activation.seat.is_some()
        && input_rows.len() > 1
        && input_rows.iter().enumerate().all(|(index, row)| {
            input_rows[..index].iter().all(|other| {
                row.iter()
                    .zip(other.iter())
                    .any(|(left, right)| world.types().is_disjoint(left, right))
            })
        });

    // `FunctionDefined`, `EntryDispatch(function)`, and `LoweredBody`
    // (non-extern only) are this job's start gate (`analyze_activation_gates`,
    // demanded by `Job::missing_gates`): the scheduler never starts this job
    // until all three exist, so none of them is waited for here.
    let function_fact = FactKey::FunctionDefined(function);
    let lowered_fact = FactKey::LoweredBody(function);
    let dispatch_fact = FactKey::EntryDispatch(function);

    let mut uses = UseCollector::new(Job::AnalyzeActivation(activation.clone()));
    uses.read(FactKey::Activation(activation.clone()));
    uses.read(FactKey::ActivationInputs(activation.clone()));
    uses.read(function_fact);
    uses.read(dispatch_fact);
    if !is_extern {
        uses.read(lowered_fact);
    }
    let mut walk = SemanticWalk::new(&mut uses, joins);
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
        // A variadic extern's row goes on past the declared parameters its
        // dispatch tests.
        let tested = if is_extern {
            &columns[..entry_dispatch.input_count]
        } else {
            columns
        };
        let dispatch_reachability = calculate_dispatch_reachability(world.types_mut(), &entry_dispatch, tested, &[]);
        tel.raw_event3(DISPATCH_REACHED, &*entry_dispatch, columns, &dispatch_reachability);
        entry_edges.absorb(&dispatch_reachability);
        let clause_inputs = outcome_paths(dispatch_reachability.outcome_inputs)
            .into_iter()
            .filter_map(|(outcome, paths)| entry_dispatch.outcome(outcome).map(|outcome| (outcome.body_id, paths)))
            .collect::<Vec<_>>();
        reachable_clauses.extend(clause_inputs.iter().map(|(clause, _)| *clause));
        row_clause_inputs.push(clause_inputs);
    }
    let entry_reachability = super::super::semantic::EntryReachability::new(reachable_clauses);

    let mut analysis_calls = Vec::new();
    let mut clause_outcomes = BTreeMap::new();
    let mut clause_returns = BTreeMap::new();
    let mut guarded_returns = Vec::new();
    let mut walks = EntryWalkTable::new();
    let mut entries_walked = EntriesWalked::default();
    // The activation's return evidence. A path with no value yet is
    // `Unknown` or `NeverReturns`, never the type `none`, which
    // remains a provable fact (a body all of whose paths halt).
    let mut return_evidence = PathResult::NO_PATH;
    // An extern has no body to walk: this block never runs for it, and its
    // return evidence comes entirely from the loop over its rows that
    // follows, where its declaration answers for each.
    let lowered_body = (!is_extern).then(|| world.lowered_body(function));
    let value_count = lowered_body.as_ref().map_or(0, |body| body.value_count());
    let mut value_types = ValueMap::for_values(value_count);
    if let Some(LoweredBody::Clauses {
        clauses,
        entries,
        tables,
        ..
    }) = lowered_body.as_deref()
    {
        let path_count = row_clause_inputs.iter().flatten().map(|(_, paths)| paths.len()).sum();
        for (((row_entry, row_clauses), inputs), origin) in row_entries
            .iter()
            .zip(row_clause_inputs)
            .zip(&input_rows)
            .zip(&row_origins)
        {
            let first_call = analysis_calls.len();
            let mut row_return = PathResult::NO_PATH;
            for (clause_id, paths) in row_clauses {
                let clause = &clauses[clause_id as usize];
                let clause_return = analyze_paths(world, &mut walk, paths, |world, walk, clause_inputs| {
                    // Input evidence that has not caught up to the clause's
                    // arity cannot bind its params. Like an absent capture,
                    // incomplete evidence yields no evidence — the analysis
                    // re-runs when the joined inputs grow. Never `any`.
                    if clause.params.len() > clause_inputs.len() {
                        return Ok(PathResult::Unknown(UnknownWhy::ClauseInputShort));
                    }
                    let mut values = EntryScope::start(path_count, value_count, row_entry.clone());
                    for ((value, ty), entered) in clause
                        .params
                        .iter()
                        .copied()
                        .zip(clause_inputs.iter().cloned())
                        .zip(row_entry.iter().copied())
                    {
                        values.bind_input(world.types(), value, ty, entered);
                        merge_value_type(world, &mut value_types, value, ty);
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
                        merge_value_type(world, &mut value_types, argument.parameter, ty);
                    }
                    walk_entries(
                        &mut EntryWalker {
                            world,
                            tel,
                            entries: entries.as_slice(),
                            tables,
                            walks: &mut walks,
                            value_types: &mut value_types,
                            calls: &mut analysis_calls,
                            activation,
                            walk,
                        },
                        (clause.entry, values),
                        &mut entries_walked,
                    )
                })?;
                let joined = match clause_returns.remove(&clause_id) {
                    Some(earlier) => join_path_results(world.types_mut(), earlier, clause_return),
                    None => clause_return,
                };
                clause_returns.insert(clause_id, joined);
                let outcome = ClauseOutcome::of(clause_return, world.types());
                clause_outcomes
                    .entry(clause_id)
                    .and_modify(|joined: &mut ClauseOutcome| *joined = joined.join(outcome))
                    .or_insert(outcome);
                row_return = join_path_results(world.types_mut(), row_return, clause_return);
            }
            if guarded {
                guarded_returns.push((Rc::clone(inputs), row_return));
            } else {
                return_evidence = join_path_results(world.types_mut(), return_evidence, row_return);
            }
            for contribution in analysis_calls[first_call..]
                .iter_mut()
                .flat_map(|call: &mut CallEmission| &mut call.activations)
            {
                contribution.origin.get_or_insert_with(|| Rc::clone(origin));
            }
        }
        judge_map_bases(
            world,
            std::mem::take(&mut walks.map_bases),
            &mut walk.claims,
            &mut warnings,
        );
    }
    if is_extern {
        for columns in &input_rows {
            let row_return = extern_row_return(world, function, columns, walk.uses);
            return_evidence = join_path_results(world.types_mut(), return_evidence, row_return);
        }
    }

    #[cfg(test)]
    find_rows_in_another_order(&mut analysis_calls);
    analysis_calls = coalesce_call_emissions(world, analysis_calls)?;
    let Some(needed) = CallJoins::of(world, activation, &analysis_calls, walk.uses) else {
        let (reads, waits) = uses.into_reads_waits(world);
        return Ok(Walked::Concluded(Box::new(JobEffects {
            reads,
            waits: waits.into_iter().collect(),
            ..JobEffects::default()
        })));
    };
    if needed != *joins {
        return Ok(Walked::Rejoined(needed));
    }

    tel.raw_event2(
        &["fz", "compiler2", "semantic", "reached_calls"],
        activation,
        &analysis_calls,
    );
    // Read before the loop below overwrites each callsite's stored targets.
    let withdrawn_activations = superseded_activations(world, activation, &analysis_calls);
    let mut emitted_activations = HashSet::default();
    let mut emitted_activation_inputs = HashMap::<(&ActivationKey, &[Ty], Option<Rung>), usize>::default();
    let mut activation_input_contributions: Vec<(ActivationKey, ActivationInput)> = Vec::new();
    for call in &analysis_calls {
        // EVERY reached callsite defines its summary, resolved or not: the
        // unresolved answer is a value. The summary is world data, not a
        // fact: its readers wait for this activation's `ActivationAnalyzed`
        // to settle, and a summary still moving means it has not.
        super::super::drive::ExecutionContext::new(world, tel)
            .define_callsite_summary(call.key.clone(), call.resolution.clone());
        for callee_activation in &call.activations {
            if emitted_activations.insert(callee_activation.key.clone()) {
                outputs.push(FactKey::Activation(callee_activation.key.clone()));
                outputs.push(FactKey::ActivationInputs(callee_activation.key.clone()));
            }
            // One analysis is one publisher. The same exact evidence reached
            // through several rows or arms is therefore one contribution,
            // while another row for this key remains a distinct alternative.
            let literals = lowered_body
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
            let recursive = world.reach_returns_to(callee, function);
            let bounded = bounded && recursive;
            let rung = recursive.then(|| Rung {
                caller: function,
                callsite: call.key.callsite,
                origin: callee_activation
                    .origin
                    .clone()
                    .expect("a call's contribution carries the origin of the row it was walked from"),
            });
            match emitted_activation_inputs.entry((
                &callee_activation.key,
                callee_activation.inputs.as_slice(),
                rung.clone(),
            )) {
                Entry::Vacant(slot) => {
                    slot.insert(activation_input_contributions.len());
                    activation_input_contributions.push((
                        callee_activation.key.clone(),
                        ActivationInput {
                            columns: callee_activation.inputs.clone(),
                            passed: callee_activation.passed.clone(),
                            literals,
                            bounded,
                            rung,
                        },
                    ));
                }
                Entry::Occupied(slot) => {
                    let (_, standing) = &mut activation_input_contributions[*slot.get()];
                    standing.literals.retain(|i| literals.contains(i));
                    standing.bounded &= bounded;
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
        world.has_fact(&FactKey::ReturnType(activation.clone())) || !world.has_activation_return(activation),
        "a ReturnType claim is absent while its store holds content -- revision-0 minting would lie"
    );
    let held = std::mem::take(&mut walk.claims).into_held(world.types(), &analysis_calls);
    world.replace_map_warnings(activation, warnings);
    world.hold_refusals(tel, Job::AnalyzeActivation(activation.clone()), held);
    let evidence = if guarded {
        ReturnEvidence::Guarded(guarded_returns)
    } else {
        ReturnEvidence::Whole(return_evidence)
    };
    let withheld = walk.withholds_return();
    let walked = WalkOutcome {
        entries_walked: entries_walked.count(),
        scope_bindings: walks.scope_bindings,
        withheld,
    };
    // Raised before the publish takes the evidence, which the event only lends.
    tel.raw_event3(&["fz", "compiler2", "semantic", "walk"], activation, &evidence, &walked);
    if !withheld {
        for (fact, moved) in
            super::super::drive::ExecutionContext::new(world, tel).publish_activation_return(activation, evidence, clause_returns)
        {
            if moved {
                changed.push(fact.clone());
            }
            outputs.push(fact);
        }
    }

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
    let mut reachable_entries = walks.answers.keys().copied().collect::<Vec<_>>();
    reachable_entries.sort_by_key(|entry| entry.as_u32());
    if let Some(LoweredBody::Clauses { clauses, entries, .. }) = lowered_body.as_deref() {
        let reached = super::super::semantic::reached_entries(&reachable_entries, &entry_reachability, clauses);
        let none = world.types_mut().none();
        super::super::pruned_body::type_unreached_inputs(entries, &reached, none, &mut value_types);
    }
    let analysis_changed = super::super::drive::ExecutionContext::new(world, tel).define_activation_analysis(
        activation,
        ActivationAnalysis {
            input_rows,
            entry_reachability,
            clause_outcomes,
            trimmed,
            reachable_entries,
            unreachable_call_tails: Vec::new(),

            callsites: analysis_calls
                .iter()
                .filter_map(|call| call.resolution.resolved().map(|_| call.key.callsite))
                .collect(),
            unanswered_callsites: analysis_calls
                .iter()
                .filter(
                    |call| matches!(&call.resolution, CallSiteAnswer::Unresolved(answer) if answer.open().is_some()),
                )
                .map(|call| call.key.callsite)
                .collect(),
            value_types,
        },
    );
    let analyzed_fact = FactKey::ActivationAnalyzed(activation.clone());
    outputs.push(analyzed_fact.clone());
    if analysis_changed {
        changed.push(analyzed_fact);
    }

    let (reads, waits) = uses.into_reads_waits(world);
    Ok(Walked::Concluded(Box::new(JobEffects {
        reads,
        waits: waits.into_iter().collect(),
        outputs: dedupe_facts(outputs),
        changed: dedupe_facts(changed),
        activation_input_contributions,
        withdrawn_activations,
        ..JobEffects::default()
    })))
}

/// The activations this analysis's callsites used to name and a resolved
/// callsite now replaces: their input rows from this publisher are stale.
/// Only knowledge withdraws. A callsite that is unresolved now, or that the
/// walk no longer reaches, is silent, so the callees it last named stand.
fn superseded_activations(world: &World, activation: &ActivationKey, calls: &[CallEmission]) -> Vec<ActivationKey> {
    let mut resolved_now = HashSet::default();
    let mut named_now = HashSet::<ActivationKey>::default();
    let mut previously_named = Vec::new();
    for call in calls {
        let Some(summary) = call.resolution.resolved() else {
            continue;
        };
        resolved_now.insert(call.key.callsite);
        named_now.extend(summary.activations().cloned());
        previously_named.extend(world.callsite_activations(&call.key).cloned());
    }
    let mut silent_about = HashSet::<ActivationKey>::default();
    if let Some(previous) = world.activation_analysis(activation) {
        for callsite in previous
            .callsites
            .iter()
            .filter(|callsite| !resolved_now.contains(*callsite))
        {
            silent_about.extend(
                world
                    .callsite_activations(&CallSiteKey {
                        activation: activation.clone(),
                        callsite: *callsite,
                    })
                    .cloned(),
            );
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
/// error of one exception module, the exception its `defexception` declares. An extern
/// that delivers its argument raises whatever it is called with, under the
/// kind it declares.
fn raises_of(
    world: &mut World,
    function: FunctionId,
    trimmed: &TrimmedPlans,
    calls: &[CallEmission],
    input_rows: &[Rc<[Ty]>],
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
        let (namespace, exception) = (source.namespace(), raises.exception.clone());
        atoms.push(world.module_alias_atom(namespace, &exception));
    }
    let mut raises = atoms
        .into_iter()
        .map(|atom| {
            let name = ModuleName::from_atom_name(&atom).expect("an exception's atom names a module");
            (RaiseKind::Error, Raised::Declared(world.reference_module(name)))
        })
        .collect::<Vec<_>>();
    if let Some(kind) = delivers {
        for delivered in input_rows.iter().filter_map(|row| row.first()) {
            raises.extend(world.raised_by(delivered).into_iter().map(|raised| (kind, raised)));
        }
    }
    raises
}

/// What one walk of an activation did, beside the answer it came to. The event
/// `fz.compiler2.semantic.walk` lends it to its handlers.
pub struct WalkOutcome {
    /// How many distinct (entry, scope) pairs it visited. A join reached again
    /// with a scope the walk table already answered costs nothing further, so
    /// this grows with the entries the body contains rather than with the number
    /// of paths that reach them.
    pub entries_walked: u64,
    /// Type bindings copied for incoming scope keys or examined for the
    /// per-entry contribution to the activation's type summary.
    pub scope_bindings: u64,
    /// Whether it reached something it has to wait for, so that its answer is
    /// not published.
    pub withheld: bool,
}

/// Every fact use the body walk has made, and whether it has crossed an
/// awaited call on any path. An unknown absorbs the return: once
/// [`Self::mark_unknown`] is called, [`Self::withholds_return`] answers true
/// for the rest of this activation's analysis.
struct SemanticWalk<'a> {
    uses: &'a mut UseCollector,
    joins: &'a CallJoins,
    reached_unknown: bool,
    claims: WalkClaims,
}

struct CallResolution<'a> {
    values: &'a SemanticValues,
    /// The guards already answered about the call's arguments, each reading
    /// them by the callee's input ordinal.
    facts: Vec<GuardFact>,
    site: CallSiteId,
    uses: &'a mut UseCollector,
    joins: &'a CallJoins,
    claims: &'a mut WalkClaims,
    reached: Vec<Alternative>,
}

impl CallResolution<'_> {
    /// Publishes a target with the verdict its contract gave it: the one place
    /// a target and its verdict meet. A rejection is claimed here, so a path
    /// that reaches the target stands behind it.
    fn reach(&mut self, callee: &SelectedCallee, activation: Option<&ActivationKey>, rejection: Option<Refused>) {
        let (SelectedCallee::Function(function) | SelectedCallee::ProviderBoundary(function)) = callee else {
            return;
        };
        let verdict = match rejection {
            Some(refused) => Verdict::Rejected(vec![Rejection {
                claim: self.claims.reject(),
                refused,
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
    fn take_reached(&mut self, resolution: &CallSiteAnswer) -> Vec<Alternative> {
        let reached = std::mem::take(&mut self.reached);
        if resolution.is_unresolved() {
            Vec::new()
        } else {
            reached
        }
    }
}

impl<'a> SemanticWalk<'a> {
    fn new(uses: &'a mut UseCollector, joins: &'a CallJoins) -> Self {
        Self {
            uses,
            joins,
            reached_unknown: false,
            claims: WalkClaims::default(),
        }
    }

    fn call<'b>(&'b mut self, site: CallSiteId, values: &'b SemanticValues, args: &[ValueId]) -> CallResolution<'b> {
        CallResolution {
            values,
            facts: argument_facts(values, args),
            site,
            uses: self.uses,
            joins: self.joins,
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

fn apply_steps(
    world: &mut World,
    steps: &[LoweredStep],
    values: &mut SemanticValues,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<(), WalkStop> {
    for step in steps {
        apply_step(world, step, values, activation, walk)?;
    }
    Ok(())
}

/// Run one step. A step that reads an unknown value cannot work out what it
/// makes, so what it makes is unknown too.
fn apply_step(
    world: &mut World,
    step: &LoweredStep,
    values: &mut SemanticValues,
    activation: &ActivationKey,
    walk: &mut SemanticWalk,
) -> Result<(), WalkStop> {
    let mut step_saw_unknown = false;
    super::super::body::step_used_values(step, |value| step_saw_unknown |= values.is_unknown(value));
    if !step_saw_unknown {
        return apply_step_evidence(world, step, values, activation);
    }
    walk.mark_unknown();
    for defined in super::super::body::step_defined_values(step) {
        values.insert_unknown(defined);
    }
    Ok(())
}

fn apply_step_evidence(
    world: &mut World,
    step: &LoweredStep,
    values: &mut SemanticValues,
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
            let struct_ty = world.struct_literal_ty(*module, &field_names, &field_tys);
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
            let (Some(_), Some(_)) = (value_ty(values, *left), value_ty(values, *right)) else {
                return Ok(());
            };
            values.insert(*value, lowered_binop_ty(world, *op));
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
                    None => return Ok(()),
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
/// present, beside `nil` when `base` may lack it. `none` when no member of
/// `base` answers the read.
fn map_read_ty(world: &mut World, base: &Ty, key: &KeyAt) -> Ty {
    let types = world.types_mut();
    let value = types.value_at(base, key);
    if !types.can_miss(base, key) {
        return value;
    }
    let nil = types.nil();
    types.union(value, nil)
}

/// The answer of a call that waits for something. Every production site
/// reaches it with `uses` already carrying the wait that will wake this run, so
/// a path that waits with nothing left to wake it fails here immediately.
///
/// Any other answer without a value ends the path. This one does not: the
/// caller marks the delivered value unknown and keeps walking past it, so a
/// later, independent call in the same body is still discovered this run, and
/// the run's own return publishes nothing new, so it never rises from a path
/// whose true value nobody has seen yet.
fn awaited(uses: &UseCollector) -> PathResult {
    debug_assert!(uses.has_waits(), "a call waits with no wait registered to wake it");
    PathResult::Unknown(UnknownWhy::Awaited)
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
    Some((source.namespace(), callee.name, call_args.len(), forwarded))
}

/// The first clause is the one that reads; every other clause of such a
/// function must be one that never answers a value.
const READING_CLAUSE: u32 = 0;

/// What the clauses of `function` other than the reading one give, across
/// every activation the call reaches. A callee not analysed yet is open: what
/// it gives is not known, which is not the same as nothing.
fn other_clauses_outcome(
    world: &World,
    activations: &[ActivationContribution],
    function: FunctionId,
    uses: &mut UseCollector,
) -> ClauseOutcome {
    let mut callees = activations
        .iter()
        .filter(|callee| callee.key.function == function)
        .peekable();
    if callees.peek().is_none() {
        return ClauseOutcome::Open;
    }
    for callee in callees {
        uses.read(FactKey::ActivationAnalyzed(callee.key.clone()));
        let outcome = world
            .activation_analysis(&callee.key)
            .map_or(ClauseOutcome::Open, |analysis| analysis.outcome_without(READING_CLAUSE));
        if outcome != ClauseOutcome::Silent {
            return outcome;
        }
    }
    ClauseOutcome::Silent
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
/// field, no value can come back on this path: the path claims the fault, as
/// a path reaching a call outside a spec's domain claims its rejection, and
/// the walk refuses the program only when every path to the read claims it.
/// A library body is not judged (`function_contract_is_enforced`).
#[allow(clippy::too_many_arguments)]
fn narrow_forwarded_read(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    activation: &ActivationKey,
    callsite: CallSiteId,
    emission: Option<&CallEmission>,
    callee: &DirectCallee,
    args: &[CallArg],
    values: &SemanticValues,
    call_return: PathResult,
    walk: &mut SemanticWalk,
) -> PathResult {
    let Some(ty) = call_return.value_so_far() else {
        return call_return;
    };
    let Some(function) = callee_function(callee, emission) else {
        return call_return;
    };
    let Some(read) = forwarded_read(world, function) else {
        return call_return;
    };
    let Some(written) = args
        .get(read.index)
        .and_then(|arg| values.int_constants.get(&arg.value))
    else {
        return call_return;
    };
    let other_clauses = emission.map_or(ClauseOutcome::Open, |emission| {
        other_clauses_outcome(world, &emission.activations, function, walk.uses)
    });
    tel.dispatch(
        &["fz", "compiler2", "semantic", "forwarded_read"],
        &crate::measurements! {},
        &crate::metadata! { function_id: u64::from(function.as_u32()), other_clauses: other_clauses.name() },
    );
    if other_clauses != ClauseOutcome::Silent {
        return call_return;
    }
    let Some(tuple) = args.get(read.tuple).and_then(|arg| value_ty(values, arg.value)) else {
        return call_return;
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
            walk.claims
                .field_past_every_arity(world.types_mut(), callsite.span(), *written, tuple);
        }
        return call_return;
    }
    let narrowed = world.types_mut().intersect(ty, field);
    call_return.map_value(|_| narrowed)
}

fn field_past_every_arity(types: &Types, tuple: &Ty, index: i64, span: Span) -> Diagnostic {
    let observed = types.display(tuple);
    Diagnostic::error(
        codes::SPEC_VIOLATION,
        format!("field {index} lies outside every tuple the argument can be, {observed}"),
        span,
    )
    .with_label("this read always fails")
}

/// The rows that reach each outcome, in outcome order. Reachability yields the
/// rows of the outcome's node -- `(:b, :x)` and `(:a, :y)` stay two rows, as
/// their union would hold `(:a, :x)` -- and every row of one outcome binds the
/// same clause.
fn outcome_paths(outcome_inputs: Vec<(OutcomeId, Vec<Ty>)>) -> Vec<(OutcomeId, Vec<Vec<Ty>>)> {
    let mut grouped: Vec<(OutcomeId, Vec<Vec<Ty>>)> = Vec::new();
    for (outcome, inputs) in outcome_inputs {
        match grouped.last_mut() {
            Some((last, paths)) if *last == outcome => paths.push(inputs),
            _ => grouped.push((outcome, vec![inputs])),
        }
    }
    grouped
}

/// Walks each path into one clause, judged together as [`Paths`] judges them.
fn analyze_paths(
    world: &mut World,
    walk: &mut SemanticWalk,
    paths: Vec<Vec<Ty>>,
    mut analyze: impl FnMut(&mut World, &mut SemanticWalk, Vec<Ty>) -> Result<PathResult, WalkStop>,
) -> Result<PathResult, WalkStop> {
    let mut each = Paths::new(paths);
    while let Some(path) = each.next(walk) {
        let answer = analyze(world, walk, path)?;
        each.absorb(world, walk, answer);
    }
    Ok(each.finish(walk))
}

/// Whether a call's callee or any of its arguments is unknown on this walk,
/// so the call has nothing to resolve against.
fn call_inputs_unknown(values: &SemanticValues, callee: Option<ValueId>, args: &[CallArg]) -> bool {
    callee.is_some_and(|callee| values.is_unknown(callee)) || values.any_unknown(args.iter().map(|arg| arg.value))
}

/// An entry captures values that only its children read. A missing capture
/// therefore cannot rule out the whole entry. Build its scope from the
/// evidence available here. Each read checks availability through `value_ty`
/// and each child builds its own scope.
fn entry_scope(
    entries: &[LoweredEntry],
    entry_id: super::super::body::ControlEntryId,
    values: &SemanticValues,
    delivered: Option<ValueId>,
    params: &[(ValueId, Ty)],
) -> ProjectedScope {
    let entry = &entries[entry_id.as_u32() as usize];
    let mut scope = values.empty_scope();
    if let Some(source) = delivered
        && let Some(input) = entry.origin.input_value()
        && let Some(held) = values.held.get(&source)
    {
        scope.deliver_from(input, *held, values, source);
    }
    for (param, value) in params {
        scope.insert(*param, *value);
    }
    for capture in &entry.captures {
        scope.inherit(values, capture.value());
    }
    scope
}

/// The walk reached this callsite and could not even build its call: an
/// operand on the path has no evidence yet. The edge still publishes — that
/// is the law that lets an omitted edge mean "no longer reached".
fn reached_but_unresolved(activation: &ActivationKey, callsite: CallSiteId, answer: PathResult) -> CallEmission {
    unresolved_call(
        CallSiteKey {
            activation: activation.clone(),
            callsite,
        },
        answer,
    )
}

/// A reached call that names no target, beside what it answers.
fn unresolved_call(key: CallSiteKey, answer: PathResult) -> CallEmission {
    CallEmission {
        key,
        resolution: CallSiteAnswer::Unresolved(answer),
        activations: Vec::new(),
        answers_unnamed: answer.value_so_far().is_some(),
        reached: Vec::new(),
    }
}

/// A callee that names no target, with the return its call hands on.
fn unresolved_callee(call_return: PathResult) -> ResolvedCall {
    (CallSiteAnswer::Unresolved(call_return), Vec::new(), call_return)
}

fn resolve_direct_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    callsite: CallSiteId,
    function: FunctionId,
    arg_types: Vec<Ty>,
    call: &mut CallResolution,
) -> Result<(Option<CallEmission>, PathResult), WalkStop> {
    // A proven-empty argument type is a real fact: no value can reach this
    // call, the path is dead. (Absence cannot arrive here — an unresolved
    // upstream call already short-circuited the path.) A call that never
    // happens is no edge, so it publishes nothing: that is the one thing the
    // fact's absence still says (fz-kdt.69.2).
    if world.types().has_empty_argument(&arg_types) {
        return Ok((None, PathResult::Value(none_ty(world))));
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
            answers_unnamed: false,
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
///
/// When `m` is the `__struct__` of the argument at `struct_argument`, each
/// target is handed that argument narrowed to the maps that name its own
/// module, and a module no value of the argument names is no target. The
/// narrowing is what the target is analysed on. The run-time choice reads the
/// module value, and a surface narrowed the same way would have it test the
/// argument's struct again after the module named it.
#[allow(clippy::too_many_arguments)]
fn resolve_module_value_call(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    caller: &ActivationKey,
    callsite: CallSiteId,
    module_ty: Ty,
    function: &str,
    arg_types: Vec<Ty>,
    struct_argument: Option<usize>,
    call: &mut CallResolution,
) -> Result<(Option<CallEmission>, PathResult), WalkStop> {
    if callee_has_no_inhabitants(world.types(), module_ty) || arg_types.iter().any(|arg| world.types().is_empty(arg)) {
        return Ok((None, PathResult::Value(none_ty(world))));
    }
    let key = CallSiteKey {
        activation: caller.clone(),
        callsite,
    };
    let unresolved = |call_return: PathResult| Ok((Some(unresolved_call(key.clone(), call_return)), call_return));
    if world.types().has_vars(&module_ty) {
        return unresolved(PathResult::Unknown(UnknownWhy::CalleeTypeOpen));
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
        return unresolved(awaited(call.uses));
    };
    let origin = CallOrigin {
        caller: caller.function,
        span: callsite.span(),
    };
    if !every_module_callee_ready(world, &receiver.callees, origin, call.uses) {
        return unresolved(awaited(call.uses));
    }
    // Every callee is keyed before any is prepared: preparing one waits on
    // its return, and a call that then turns out unready would leave that
    // wait standing with no row of the caller's behind it.
    let mut planned = Vec::new();
    for (selector, callee) in receiver.callees {
        let inputs = match struct_argument {
            Some(index) => {
                let own_structs = world.types_mut().maps_naming(selector);
                narrow_input(world, &arg_types, index, own_structs)
            }
            None => arg_types.clone(),
        };
        if world.types().has_empty_argument(&inputs) {
            continue;
        }
        let plan = if world.protocol_callback(callee).is_some() {
            None
        } else {
            Some(plan_direct_call(
                world,
                caller,
                callee,
                inputs.clone(),
                callsite.span(),
                call,
            )?)
        };
        planned.push((selector, callee, inputs, plan));
    }
    if let Some(unready) = planned.iter().find_map(|(_, _, _, plan)| match plan {
        Some(DirectCallPlan::Done((CallSiteAnswer::Unresolved(_), _, awaited))) => Some(*awaited),
        _ => None,
    }) {
        return unresolved(unready);
    }
    let mut targets = Vec::new();
    let mut activations = Vec::new();
    let mut call_return = PathResult::NeverReturns(NoReturnWhy::NoTargets);
    for (selector, callee, inputs, plan) in planned {
        // A direct callee is chosen by the module value alone, so its surface
        // keeps the struct argument as the call holds it. A protocol
        // callback's impls are chosen among by that argument, so theirs keep
        // what each impl takes.
        let chosen_by_module_alone = struct_argument.filter(|_| plan.is_some());
        let (resolution, callee_activations, callee_return) = match plan {
            None => resolve_function_call(world, tel, caller, callee, inputs, callsite.span(), call)?,
            Some(DirectCallPlan::Done(resolved)) => resolved,
            Some(DirectCallPlan::Keyed(keyed)) => prepare_keyed_call(world, call, caller, keyed),
        };
        let CallSiteAnswer::Resolved(summary) = resolution else {
            return unresolved(callee_return);
        };
        targets.extend(summary.targets.into_iter().map(|mut target| {
            if let Some(index) = chosen_by_module_alone {
                target.surface_inputs[index] = arg_types[index];
            }
            CallTargetSummary {
                selector: Some(selector),
                ..target
            }
        }));
        activations.extend(callee_activations);
        call_return = join_path_results(world.types_mut(), call_return, callee_return);
    }
    if let Some((selector, undefined)) = receiver.miss {
        let never = none_ty(world);
        if targets.is_empty() {
            call_return = PathResult::Value(never);
        }
        targets.push(CallTargetSummary {
            selector: Some(selector),
            ..call_target_summary(
                world,
                SelectedCallee::Undefined(std::rc::Rc::new(undefined)),
                arg_types,
                None,
                None,
                PathResult::Value(never),
            )
        });
    }
    let resolution = CallSiteAnswer::Resolved(CallSiteSummary {
        targets,
        return_ty: call_return,
        last_resort: None,
    });
    let reached = call.take_reached(&resolution);
    Ok((
        Some(CallEmission {
            key,
            resolution,
            activations,
            answers_unnamed: false,
            reached,
        }),
        call_return,
    ))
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
        let prerequisites_ready = require_callee(world, *callee, uses).is_some();
        all_ready &= module_ready && prerequisites_ready;
    }
    all_ready
}

/// The receiver of `m.f(a)` holds no atom, so it is never a module.
fn emit_never_a_module(world: &World, module_ty: Ty, function: &str, arity: usize, span: Span) -> WalkStop {
    let shown = world.types().display(&module_ty);
    let message = format!("call to `{function}/{arity}` on a value of type `{shown}`, which is never a module");
    WalkStop::failed(Diagnostic::error(codes::MODULE_VALUE_CALL, message, span).with_label("a module is an atom"))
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
fn merge_value_types(world: &mut World, merged: &mut ValueTypes, observed: &ProjectedScope) {
    for (&value, held) in &observed.held {
        if let Held::Known(ty) = held {
            merge_value_type(world, merged, value, *ty);
        }
    }
}

fn merge_value_type(world: &mut World, merged: &mut ValueTypes, value: ValueId, ty: Ty) {
    let current = merged.entry(value).or_insert(ty);
    if *current != ty {
        *current = world.types_mut().union(*current, ty);
    }
}

/// Shuffles the rows of each callsite, and what each row names, under
/// `call_arms::arrival`. The callsites keep their own order, which is the body's.
#[cfg(test)]
fn find_rows_in_another_order(calls: &mut [CallEmission]) {
    use super::super::call_arms::arrival::shuffle;

    let sites = calls.iter().map(|call| call.key.clone()).collect::<Vec<_>>();
    for (first, site) in sites.iter().enumerate() {
        if sites[..first].contains(site) {
            continue;
        }
        let places = (first..sites.len())
            .filter(|at| sites[*at] == *site)
            .collect::<Vec<_>>();
        let mut found = places.clone();
        shuffle(&mut found);
        let rows = found.iter().map(|at| calls[*at].clone()).collect::<Vec<_>>();
        for (place, row) in places.into_iter().zip(rows) {
            calls[place] = row;
        }
    }
    for call in calls {
        shuffle(&mut call.activations);
        shuffle(&mut call.reached);
        if let CallSiteAnswer::Resolved(summary) = &mut call.resolution {
            shuffle(&mut summary.targets);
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

/// One callsite reached down several rows or arms is ONE edge. An arm that
/// named no target never erases the targets of an arm that did. What the arms
/// answer joins as any paths join, whether or not they named a target, so the
/// summary agrees with the value type the same rows produce, and an arm nobody
/// can answer for yet leaves the reason standing beside the others.
/// Activation contributions retain the original walked rows; the joined
/// transport surface is not another call and supplies no new input evidence.
fn merge_call_emission(world: &mut World, current: &mut CallEmission, observed: CallEmission) -> Result<(), WalkStop> {
    current.answers_unnamed |= observed.answers_unnamed;
    current.activations.extend(observed.activations);
    merge_reached(&mut current.reached, observed.reached);
    let answered = match observed.resolution {
        CallSiteAnswer::Unresolved(answer) => answer,
        CallSiteAnswer::Resolved(mut observed) => match &mut current.resolution {
            CallSiteAnswer::Resolved(current) => {
                merge_call_targets(world, &mut current.targets, observed.targets)?;
                observed.return_ty
            }
            CallSiteAnswer::Unresolved(standing) => {
                let answer = std::mem::replace(&mut observed.return_ty, *standing);
                current.resolution = CallSiteAnswer::Resolved(observed);
                answer
            }
        },
    };
    let standing = current.resolution.answer_mut();
    *standing = join_path_results(world.types_mut(), *standing, answered);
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
    /// The diagnostic of the callee's contract rejecting this call.
    rejection: Option<Refused>,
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
        return Ok(DirectCallPlan::Done(unresolved_callee(awaited(call.uses))));
    }
    let Some(shape) = require_callee(world, function, call.uses) else {
        // The callee's contract or body is not ready yet, but its keying
        // facts (Recursive, InputDemand) may already be settled for the row
        // this call holds -- asked here, in the same pass, rather than
        // waiting for a second run to learn them. The ask after contract
        // refinement below is the correctness gate; this one only shortens
        // the wait when the refined row turns out to need nothing more.
        let _ = world.require_call_key_facts(caller.root, function, &input_types, call.uses);
        return Ok(DirectCallPlan::Done(unresolved_callee(awaited(call.uses))));
    };
    if shape == CalleeShape::Boundary {
        // Nothing declares what a boundary takes or returns: no row can be
        // rejected, and what comes back may be any value at all. `any` is
        // earned here (and only here and at unresolvable callable values).
        let return_ty = PathResult::Value(any_ty(world));
        let callee = SelectedCallee::ProviderBoundary(function);
        call.reach(&callee, None, None);
        return Ok(DirectCallPlan::Done((
            CallSiteAnswer::Resolved(CallSiteSummary {
                targets: vec![call_target_summary(world, callee, input_types, None, None, return_ty)],
                return_ty,
                last_resort: None,
            }),
            Vec::new(),
            return_ty,
        )));
    }
    let Some(input_types) = refine_inspected_list_arguments(world, caller, function, Cow::Owned(input_types), call)
    else {
        return Ok(DirectCallPlan::Done(unresolved_callee(awaited(call.uses))));
    };
    let input_types = input_types.into_owned();
    let caller_owner = world.function_definition(caller.function).0.owner;
    let (input_types, rejection) =
        refine_function_call_surface(world, function, input_types, caller_owner, caller.function, call.site);
    if !world.require_call_key_facts(caller.root, function, &input_types, call.uses) {
        return Ok(DirectCallPlan::Done(unresolved_callee(awaited(call.uses))));
    }
    Ok(DirectCallPlan::Keyed(KeyedCall {
        function,
        input_types,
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
        rejection,
    } = keyed;
    let (activation, call_return) = prepare_function_call(world, call, caller, function, &input_types);
    call.reach(&SelectedCallee::Function(function), Some(&activation), rejection);
    (
        CallSiteAnswer::Resolved(CallSiteSummary {
            targets: vec![CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(function),
                surface_inputs: input_types.clone(),
                activation: Some(activation.clone()),
                activation_inputs: Some(input_types.clone()),
                extern_params: callee_extern_params(world, function),
                extern_projects: callee_extern_projects(world, function),
                return_ty: call_return,
            }],
            return_ty: call_return,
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
    narrowed: bool,
    rejection: Option<Refused>,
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
        return Ok(unresolved_callee(awaited(call.uses)));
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
        return Ok(unresolved_callee(awaited(call.uses)));
    }
    call.uses.read(dispatch_fact);

    let receiver_ty = *input_types
        .first()
        .expect("a protocol callback is declared with at least one parameter");

    if demand_overlapping_impl_providers(world, protocol, receiver_ty, call.uses) {
        return Ok(unresolved_callee(awaited(call.uses)));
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
        let call_return = PathResult::NeverReturns(NoReturnWhy::NoImpl);
        let Some(last_resort) = last_resort else {
            return Ok(unresolved_callee(call_return));
        };
        let resolution = CallSiteAnswer::Resolved(CallSiteSummary {
            targets: Vec::new(),
            return_ty: call_return,
            last_resort: Some(last_resort),
        });
        return Ok((resolution, Vec::new(), call_return));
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
            let held = narrow_input(world, &input_types, 0, *overlap);
            let _ = world.require_call_key_facts(caller.root, selected.function, &held, call.uses);
        }
        return Ok(unresolved_callee(awaited(call.uses)));
    }

    // Every target's keying facts are checked BEFORE any target is resolved:
    // resolving one target here seeds its activation and demands its body,
    // side effects a later target's missing keying facts cannot strand.
    let mut keyed = true;
    let mut planned = Vec::with_capacity(matches.len());
    let caller_owner = world.function_definition(caller.function).0.owner;
    for (selected, overlap) in matches {
        let Some(sent) =
            refine_inspected_list_arguments(world, caller, selected.function, Cow::Borrowed(&input_types), call)
        else {
            keyed = false;
            continue;
        };
        let refined = narrow_input(world, &sent, 0, overlap);
        let (refined, rejection) = refine_function_call_surface(
            world,
            selected.function,
            refined,
            caller_owner,
            caller.function,
            call.site,
        );
        keyed &= world.require_call_key_facts(caller.root, selected.function, &refined, call.uses);
        let narrowed = narrows_an_argument(world.types(), &sent, &refined);
        planned.push(PlannedTarget {
            function: selected.function,
            refined,
            narrowed,
            rejection,
        });
    }
    if !keyed {
        return Ok(unresolved_callee(awaited(call.uses)));
    }

    // Every target is ready, so resolving one here cannot strand another's
    // side effects (seeding its activation, demanding its body).
    let mut targets = Vec::new();
    let mut activations = Vec::new();
    let mut call_return = PathResult::NeverReturns(NoReturnWhy::NoTargets);
    for PlannedTarget {
        function,
        refined: refined_inputs,
        narrowed,
        rejection,
    } in planned
    {
        let (activation, target_return) = prepare_function_call(world, call, caller, function, &refined_inputs);
        call.reach(&SelectedCallee::Function(function), Some(&activation), rejection);
        call_return = join_path_results(world.types_mut(), call_return, target_return);
        targets.push(CallTargetSummary {
            narrowed,
            ..call_target_summary(
                world,
                SelectedCallee::Function(function),
                refined_inputs.clone(),
                Some(activation.clone()),
                Some(refined_inputs.clone()),
                target_return,
            )
        });
        activations.push(ActivationContribution::new(activation, refined_inputs));
    }
    Ok((
        CallSiteAnswer::Resolved(CallSiteSummary {
            targets,
            return_ty: call_return,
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
        let prerequisites_ready = require_callee(world, selected.function, uses) == Some(CalleeShape::Activation);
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
/// A closure literal's own argument and result variables are not such a slot
/// ([`Types::has_open_vars`]): nothing ever instantiates them. A callee that
/// may be a function no clause names, with a literal written beside it, is
/// ground: `any ∨ λ`, or any value but `:keep` ∨ λ, may be any function, and
/// nothing grounding the literal can narrow it.
fn callee_is_a_dynamic_edge(world: &World, callee_ty: Ty) -> bool {
    !world.types().has_open_vars(&callee_ty)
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
) -> Result<(Option<CallEmission>, PathResult), WalkStop> {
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
        return Ok((None, PathResult::Value(none_ty(world))));
    }
    let unresolved = |call_return: PathResult| Ok((Some(unresolved_call(key.clone(), call_return)), call_return));
    let answers_without_target = |returned: Ty| unresolved(PathResult::Value(returned));
    if callee_takes_no_call_of_arity(world.types(), callee_ty, arg_types.len()) {
        return answers_without_target(none_ty(world));
    }
    let Some(clauses) = world.types_mut().callable_clauses(&callee_ty) else {
        return match unnamed_answer(world, callee_ty, Vec::new()) {
            Some(answer) => answers_without_target(answer),
            None => unresolved(PathResult::Unknown(UnknownWhy::CalleeTypeOpen)),
        };
    };
    if clauses.len() > 1 && wait_for_callback_prerequisites(world, caller.root, &clauses, &arg_types, call.uses) {
        return unresolved(awaited(call.uses));
    }
    let mut selected_targets = Vec::new();
    let mut activations = Vec::new();
    let mut call_return = PathResult::NeverReturns(NoReturnWhy::NoTargets);

    // A closure-shaped clause whose arity matches names a concrete target. Its
    // analysis may still be pending this round (no summary yet), which is
    // *absence of evidence*, not proof of a dynamic edge. We must not manufacture
    // `any` from that absence: the cumulative `ReturnType` join would union the
    // stale `any` and never retract it once the target settles to its real type.
    let mut named_concrete_target = false;
    // A clause with no closure is a function no clause names: the call may
    // reach it whatever targets the literals name, and its return is the one
    // thing it says about the call.
    let mut unnamed_returns = Vec::new();
    for clause in clauses {
        if clause.args.len() != arg_types.len() {
            continue;
        }
        let Some(closure) = clause.closure else {
            unnamed_returns.push(clause.ret);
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
        // actually produced. The clause's return is evidence of the same kind
        // and narrows nothing either: the target answers with what its own
        // body returns. Declared `@spec` contracts still refine the inputs, in
        // `refine_function_call_surface`, where the surface is enforced.
        let mut inputs = closure.captures;
        inputs.extend(arg_types.iter().copied());
        let reached_before = call.reached.len();
        let (resolution, clause_activations, clause_return) =
            resolve_function_call(world, tel, caller, function, inputs, callsite.span(), call)?;
        if resolution.is_unresolved() {
            call.reached.truncate(reached_before);
        }
        call_return = join_path_results(world.types_mut(), call_return, clause_return);

        if let CallSiteAnswer::Resolved(summary) = resolution {
            for target in summary.targets {
                let rebuilt_target = call_target_summary(
                    world,
                    target.callee,
                    arg_types.clone(),
                    target.activation,
                    target.activation_inputs,
                    clause_return,
                );
                if !selected_targets.contains(&rebuilt_target) {
                    selected_targets.push(rebuilt_target);
                }
            }
            activations.extend(clause_activations);
        }
    }

    if selected_targets.is_empty() {
        // A matching closure clause named a concrete target whose analysis is
        // still pending: absence of evidence. Report what was gathered and let
        // the reads registered above re-wake this call.
        if named_concrete_target {
            return unresolved(call_return);
        }
        return match unnamed_answer(world, callee_ty, unnamed_returns) {
            Some(answer) => answers_without_target(answer),
            None => unresolved(PathResult::Unknown(UnknownWhy::CalleeTypeOpen)),
        };
    };
    let answers_unnamed = !unnamed_returns.is_empty();
    if answers_unnamed {
        let Some(answer) = unnamed_answer(world, callee_ty, unnamed_returns) else {
            return unresolved(PathResult::Unknown(UnknownWhy::CalleeTypeOpen));
        };
        call_return = join_path_results(world.types_mut(), call_return, PathResult::Value(answer));
    }
    let resolution = CallSiteAnswer::Resolved(CallSiteSummary {
        targets: selected_targets,
        return_ty: call_return,
        last_resort: None,
    });
    let reached = call.take_reached(&resolution);
    Ok((
        Some(CallEmission {
            key,
            resolution,
            activations,
            answers_unnamed,
            reached,
        }),
        call_return,
    ))
}

/// What a call answers through the functions no clause names, from their
/// returns: their join when it is ground, `any` when the callee is a dynamic
/// edge, and `None` while the callee still has open variables to wait for.
fn unnamed_answer(world: &mut World, callee_ty: Ty, returns: Vec<Ty>) -> Option<Ty> {
    ground_join(world, returns).or_else(|| callee_is_a_dynamic_edge(world, callee_ty).then(|| any_ty(world)))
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

/// What a direct call reaches, once everything the caller needs of it is there.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CalleeShape {
    /// A function with no source in this program. It declares nothing and has no
    /// body, so there is nothing of it to wait for and no activation to key.
    Boundary,
    /// A function this program defines, whose activation the caller keys.
    Activation,
}

/// The shape of the callee, or `None` while the caller waits for something of
/// it. The callee's analysis waits for its body. The caller watches the contract
/// even when absent because a new spec can reject an existing call whose return
/// type stayed the same.
fn require_callee(world: &mut World, function: FunctionId, uses: &mut UseCollector) -> Option<CalleeShape> {
    if world.function_is_provider_boundary(function) {
        return Some(CalleeShape::Boundary);
    }
    let contract_ready = require_function_contract(world, function, uses);
    let shape = world.function_body_shape(function);
    if let Some(gate) = shape.undefined_gate(function) {
        // Bundled with the waits registered above, so the call settles them
        // together in one run instead of discovering them one gate at a time.
        uses.wait(gate);
        return None;
    }
    if !world.function_declares_contract(function) {
        uses.read(FactKey::FunctionContract(function));
    }
    contract_ready.then_some(CalleeShape::Activation)
}

/// Pure contract APPLICATION. Readiness was asked for and proven by
/// `require_function_contract`, so nothing here waits or reads.
///
/// Gives back the inputs narrowed to the clauses that matched, and the
/// diagnostic of a rejection. What the contract says the call returns is a
/// claim nothing here proved, so no caller is handed it: the callee's body
/// answers.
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
    caller_owner: SourceOwner,
    caller: FunctionId,
    site: CallSiteId,
) -> RefinedCallSurface {
    if !world.function_declares_contract(function) {
        return (input_types, None);
    }
    let enforced = function_contract_is_enforced(world, function, caller_owner);
    let declared = declared_row(world, function, &input_types, enforced);
    let rejection = declared.refused.then(|| Refused {
        diagnostic: spec_violation(world, function, &input_types, caller, site),
        partial: declared.is_extern && declared.takes_some,
    });
    let refined_inputs = instantiate_open_inputs(
        world,
        input_types,
        declared.matched_arrows.iter().map(|params| params.as_slice()),
    );
    (refined_inputs, rejection)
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

/// What a function's contract says of one row of input types.
struct DeclaredRow {
    /// The instantiated parameters of each clause that admitted the row.
    matched_arrows: Vec<Vec<Ty>>,
    /// What the clauses that take some of the row declare it returns, nothing
    /// where none does. Only an extern is believed: it has no body to ask.
    returns: Option<Ty>,
    /// No clause takes the row, however its unknown columns turn out. Only
    /// asked of an enforced contract.
    refused: bool,
    /// The function takes at least some values of the row.
    takes_some: bool,
    /// The function has only its declaration: no body answers for it, or sorts
    /// the values it takes from the rest at run time.
    is_extern: bool,
}

/// Applies the contract of `function`, which has to be there, to one row.
///
/// A column of unknown type is evidence neither for nor against. Where the row
/// as it is known would be refused, or leaves an extern without an answer, the
/// contract is applied once more with each unknown column widened to `any`,
/// which is the widest overlap there is.
fn declared_row(world: &mut World, function: FunctionId, input_types: &[Ty], enforced: bool) -> DeclaredRow {
    let is_extern = world.function_definition(function).1.extern_abi.is_some();
    let (contract, types) = world
        .function_contract_and_types_mut(function)
        .expect("a declared contract is present once it is required");
    let applied = contract.apply(types, input_types);
    let refused = enforced && !applied.enforceable_satisfied;
    let unanswered = is_extern && applied.result.is_none();
    let widened = (refused || unanswered)
        .then(|| widen_unknown_columns(types, input_types))
        .flatten()
        .map(|known| contract.apply(types, &known));
    let judged = widened.as_ref().unwrap_or(&applied);
    DeclaredRow {
        returns: applied.result.or(judged.result),
        refused: refused && !judged.enforceable_satisfied,
        takes_some: judged.overlapped,
        is_extern,
        matched_arrows: applied.matched_arrows,
    }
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

/// What an extern returns for one row of input types. An extern has no body to
/// walk, so its declaration answers for it, and a value outside the declared
/// domain makes the call raise:
///
/// - Where part of the row may fit, the call can return, and what it returns
///   is the declared result.
/// - Where no part of it can, however its unknown columns turn out, the call
///   never returns.
/// - Where a column holds no value at all, no call is ever made with the row.
fn extern_row_return(
    world: &mut World,
    function: FunctionId,
    input_types: &[Ty],
    uses: &mut UseCollector,
) -> PathResult {
    if !require_function_contract(world, function, uses) {
        return awaited(uses);
    }
    match extern_row(world, function, input_types) {
        ExternRow::NoCall => PathResult::NO_PATH,
        ExternRow::Raises => PathResult::NeverReturns(NoReturnWhy::ContractRejects),
        ExternRow::Returns(returned) => PathResult::Value(returned),
        ExternRow::Undeclared => PathResult::Unknown(UnknownWhy::ExternWithoutContract),
    }
}

/// What an extern does for one row of input types, by its settled contract.
pub(crate) enum ExternRow {
    /// A column holds no value, so no call is made with the row.
    NoCall,
    /// No part of the row fits the declared domain: the call raises.
    Raises,
    /// The call can return, and returns a value of this type.
    Returns(Ty),
    /// The contract declares no result for the row.
    Undeclared,
}

/// What extern `function` does for `input_types`, read from its contract,
/// which must be settled.
pub(crate) fn extern_row(world: &mut World, function: FunctionId, input_types: &[Ty]) -> ExternRow {
    if world.types().has_empty_argument(input_types) {
        return ExternRow::NoCall;
    }
    let declared = declared_row(world, function, input_types, false);
    if !declared.takes_some {
        return ExternRow::Raises;
    }
    match declared.returns {
        Some(declared) => ExternRow::Returns(match surface_reads(world, function) {
            Some(reads) => reads_return(world.types_mut(), reads, input_types, declared),
            None => declared,
        }),
        None => ExternRow::Undeclared,
    }
}

/// What a `reads:` extern returns for one row of input types: the part of
/// argument 0 its tail names, met with its declared return.
fn reads_return(types: &mut Types, reads: ExternReads, input_types: &[Ty], declared: Ty) -> Ty {
    let Some(argument) = input_types.first() else {
        return declared;
    };
    let read = match reads {
        ExternReads::TupleField => types.tuple_any_field_type(argument),
        ExternReads::Map(reading) => types.read_map(argument, reading),
    };
    types.intersect(declared, read)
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

fn spec_violation(
    world: &mut World,
    function: FunctionId,
    input_types: &[Ty],
    caller: FunctionId,
    site: CallSiteId,
) -> Diagnostic {
    let (contract, types) = world
        .function_contract_and_types_mut(function)
        .expect("a violated contract is present");
    if let Some((index, actual, expected)) = contract.callback_arity_mismatch(types, input_types) {
        let body = world.lowered_body(caller);
        let operand_span = body.call_args(site).and_then(|args| {
            let mode = body.call_input_mode(site)?;
            args.iter().enumerate().find_map(|(i, arg)| {
                (mode.semantic_index(input_types.len(), args.len(), i) == Some(index) && arg.span != Span::DUMMY)
                    .then_some(arg.span)
            })
        });
        let function_ref = world.function_ref(function);
        let name = format!("{}/{}", function_ref.display_name(), function_ref.arity);
        let actual = arity_counts(&actual);
        let expected_count = arity_counts(&expected);
        let requirement = match expected.as_slice() {
            [0] => "a zero-argument function".to_owned(),
            _ => format!("a function taking {expected_count}"),
        };
        let diagnostic = Diagnostic::error(
            codes::SPEC_VIOLATION,
            format!(
                "{name} expects {requirement}, but argument {} takes {actual}",
                index + 1
            ),
            operand_span.unwrap_or(site.span()),
        );
        return if expected == [0] {
            diagnostic
                .with_help("Pass a zero-argument function, or wrap the call, for example `fn -> callback.(value) end`.")
        } else {
            diagnostic.with_help(format!("Pass a callback that takes {expected_count}."))
        };
    }
    let domain_rows = contract.matched_domain_rows(types, input_types.len());
    let function_ref = world.function_ref(function);
    let observed = input_types
        .iter()
        .map(|ty| world.types().display(ty))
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
        site.span(),
    )
    .with_label("no declared @spec accepts these arguments")
}

fn arity_counts(arities: &[usize]) -> String {
    let [arity] = arities else {
        let counts = arities.iter().map(usize::to_string).collect::<Vec<_>>().join(" or ");
        return format!("{counts} arguments");
    };
    let noun = if *arity == 1 { "argument" } else { "arguments" };
    format!("{arity} {noun}")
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
            let types = world.types_mut();
            let none = types.none();
            types
                .callable_alternatives(input)
                .into_iter()
                .fold(none, |joined, member| {
                    let member = instantiated_or_kept(types, member, surface);
                    types.union(joined, member)
                })
        })
        .collect()
}

/// One member of an open column as the contract's parameter instantiates it,
/// or as the caller holds it when the parameter accepts none of it. The value
/// may still be that member at run time, and only a callee keyed on it tests
/// for it.
fn instantiated_or_kept(types: &mut Types, member: Ty, surface: Ty) -> Ty {
    let instantiated = types.intersect(member, surface);
    if types.is_empty(&instantiated) {
        member
    } else {
        instantiated
    }
}

/// Keys the callee's activation and classifies what this caller may do with
/// its return. The key is built from facts `require_callee`
/// already proved present, so keying cannot block; reading the return
/// itself, through `World::answer_use`, can still come back awaited. Two
/// partners read each other's current, unfinished answer instead of
/// waiting, so mutual recursion cannot deadlock.
fn prepare_function_call(
    world: &mut World,
    call: &mut CallResolution,
    caller: &ActivationKey,
    function: FunctionId,
    arg_types: &[Ty],
) -> (ActivationKey, PathResult) {
    let keyed_by = call.joins.key_inputs(call.site, function, arg_types);
    let uses = &mut *call.uses;
    let activation = call_key(world, caller, function, keyed_by);
    let row = world.call_return_row(&activation, arg_types);
    let fact = match &row {
        Some((fact, _)) => fact.clone(),
        None => FactKey::ReturnType(activation.clone()),
    };
    let standing = |world: &mut World| match row {
        Some((_, answer)) => Some(answer),
        None => world.project_activation_return(&activation),
    };
    if let Some(answered) = answered_clauses(world, &call.facts, arg_types, &activation, uses) {
        return (activation, answered);
    }
    let call_return = match uses.answer(world, fact) {
        AnswerUse::Wait(_) => awaited(uses),
        AnswerUse::Partner(_) => standing(world).map_or(UNANSWERED, partner_return),
        AnswerUse::Concluded(_) => standing(world).map_or(UNANSWERED, PathResult::as_call_return),
    };
    (activation, call_return)
}

/// What a call answers when the guards already answered about its arguments
/// leave only some of the callee's clauses: the join of those clauses' own
/// returns. `None` when the facts leave every clause that answered.
fn answered_clauses(
    world: &mut World,
    facts: &[GuardFact],
    arg_types: &[Ty],
    activation: &ActivationKey,
    uses: &mut UseCollector,
) -> Option<PathResult> {
    if facts.is_empty() {
        return None;
    }
    let answered = world.clause_returns(activation);
    let plan = answered_dispatch(world, uses, activation)?;
    let mut bodies = clauses_reached_knowing(world, &plan, arg_types, facts);
    bodies.retain(|body| answered.iter().any(|(answering, _)| answering == body));
    if answered.iter().all(|(body, _)| bodies.contains(body)) {
        return None;
    }
    let mut call_return = PathResult::NO_PATH;
    for body in bodies {
        let answer = match uses.answer(world, FactKey::ClauseReturn(activation.clone(), body)) {
            AnswerUse::Wait(_) => return Some(awaited(uses)),
            AnswerUse::Partner(_) => clause_return(world, activation, body).map_or(UNANSWERED, partner_return),
            AnswerUse::Concluded(_) => clause_return(world, activation, body).map_or(UNANSWERED, PathResult::as_call_return),
        };
        call_return = join_path_results(world.types_mut(), call_return, answer);
    }
    Some(call_return)
}

/// The entry dispatch of an activation that has answered clause by clause,
/// read as a use: its analysis stood on that dispatch, so it is defined.
/// `None` while the activation has answered for no clause.
fn answered_dispatch(
    world: &World,
    uses: &mut UseCollector,
    activation: &ActivationKey,
) -> Option<Rc<PatternDispatchPlan<Ty>>> {
    if world.clause_returns(activation).is_empty() {
        return None;
    }
    uses.read(FactKey::EntryDispatch(activation.function));
    Some(world.entry_dispatch(activation.function))
}

/// The bodies an entry dispatch reaches from `inputs` when
/// `facts` are known of them.
fn clauses_reached_knowing(
    world: &mut World,
    plan: &PatternDispatchPlan<Ty>,
    inputs: &[Ty],
    facts: &[GuardFact],
) -> Vec<u32> {
    let reached = calculate_dispatch_reachability_knowing(world.types_mut(), plan, inputs, &[], facts);
    let mut bodies = outcome_paths(reached.outcome_inputs)
        .into_iter()
        .filter_map(|(outcome, _)| plan.outcome(outcome).map(|outcome| outcome.body_id))
        .collect::<Vec<_>>();
    bodies.sort_unstable();
    bodies.dedup();
    bodies
}

fn clause_return(world: &World, activation: &ActivationKey, body: u32) -> Option<PathResult> {
    world
        .clause_returns(activation)
        .into_iter()
        .find_map(|(answered, answer)| (answered == body).then_some(answer))
}

/// The guards `values` already answered about `args`, each renamed from the
/// value it reads to the first argument position that passes that value.
fn argument_facts(values: &SemanticValues, args: &[ValueId]) -> Vec<GuardFact> {
    let position = |value: u32| {
        args.iter()
            .position(|arg| arg.as_u32() == value)
            .map(|position| position as u32)
    };
    values.facts.iter().filter_map(|fact| fact.renamed(&position)).collect()
}

/// What a call answers while its callee has said nothing.
const UNANSWERED: PathResult = PathResult::Unknown(UnknownWhy::PartnerRead);

/// What a partner in the same climb answers so far. It is still deriving that
/// answer together with the caller, so the answer is open: a value may grow,
/// and one that last said it never returns may still get a value.
fn partner_return(answer: PathResult) -> PathResult {
    answer.as_call_return().left_open(UnknownWhy::PartnerRead)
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
    let supplied = call_supplied_slots(world, caller, function, arg_types);
    if supplied.is_empty() {
        return world.activation_key(caller.root, function, arg_types);
    }
    let entry = caller.cycle_entry();
    if function == entry.0 {
        let mut key_types = arg_types.to_vec();
        let own = world.types().arrow_params(&entry.1);
        for slot in supplied.positions() {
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
                    !supplied.contains(slot) && new != original && types.is_disjoint(new, original)
                });
        if !separates_entry {
            return key;
        }
    }
    let seat = CycleSeat { entry, supplied };
    world.seated_activation_key(caller.root, function, arg_types, seat)
}

/// The slots of a call from `caller` to `function` that the callee's call
/// cycle supplies; none when the call leaves the cycle, or when no argument
/// carries a constructor, since only such an argument can be a rung of an
/// ascent.
fn call_supplied_slots(world: &World, caller: &ActivationKey, function: FunctionId, arg_types: &[Ty]) -> ParamSet {
    if !world.types().any_carries_constructors(arg_types) {
        return ParamSet::default();
    }
    let supplied = world
        .body_keying(function)
        .map_or_else(ParamSet::default, |keying| keying.cycle_supplied);
    if supplied.is_empty() || !world.reach_returns_to(function, caller.function) {
        return ParamSet::default();
    }
    let demand = world.input_demand(function);
    ParamSet::from_positions(supplied.positions().filter(|&slot| {
        let inspected = demand
            .and_then(|d| d.local_dispatch.get(slot))
            .is_some_and(|d| d.asks_anything());
        !inspected
            || world
                .types()
                .any_carries_constructors(std::slice::from_ref(&arg_types[slot]))
    }))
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
            current_target.return_ty =
                join_path_results(world.types_mut(), current_target.return_ty, observed_target.return_ty);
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

/// `inputs` with the one at `index` narrowed to its overlap with `target`:
/// what a target chosen by that input's value is handed.
fn narrow_input(world: &mut World, inputs: &[Ty], index: usize, target: Ty) -> Vec<Ty> {
    let mut narrowed = inputs.to_vec();
    if let Some(input) = narrowed.get_mut(index) {
        *input = world.types_mut().intersect(*input, target);
    }
    narrowed
}

fn call_target_summary(
    world: &World,
    callee: SelectedCallee,
    surface_inputs: Vec<Ty>,
    activation: Option<ActivationKey>,
    activation_inputs: Option<Vec<Ty>>,
    return_ty: PathResult,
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
pub(super) fn literal_term_ty(world: &mut World, term: &LiteralTerm) -> Ty {
    match term {
        LiteralTerm::Ground(value) => value.ty(world.types_mut()),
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
            let written: Vec<WrittenEntry> = entries
                .iter()
                .map(|(key, value)| WrittenEntry {
                    literal: match key {
                        LiteralTerm::Ground(key) => key.as_map_key(),
                        _ => None,
                    },
                    key: literal_term_ty(world, key),
                    value: literal_term_ty(world, value),
                })
                .collect();
            written_map_ty(world, &written)
        }
    }
}

/// A clause that looks past a list head can distinguish a constructed frame from
/// a shorter list with the same elements. Materialize the prefix it inspects.
fn refine_inspected_list_arguments<'a>(
    world: &mut World,
    caller: &ActivationKey,
    function: FunctionId,
    mut inputs: Cow<'a, [Ty]>,
    call: &mut CallResolution,
) -> Option<Cow<'a, [Ty]>> {
    if !matches!(world.function_body_shape(function), BodyShape::Clauses) {
        return Some(inputs);
    }
    let body = world.lowered_body(caller.function);
    let Some(args) = body.call_args(call.site) else {
        return Some(inputs);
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
        return Some(inputs);
    }
    let dispatch = FactKey::EntryDispatch(function);
    if !world.has_fact(&dispatch) {
        call.uses.wait(dispatch);
        return None;
    }
    call.uses.read(dispatch);
    let plan = world.entry_dispatch(function);
    let mode = body
        .call_input_mode(call.site)
        .expect("a call with positional arguments has an input mode");
    let Some(first_arg) = mode.semantic_index(inputs.len(), args.len(), 0) else {
        return Some(inputs);
    };
    for &(slot, depth) in plan.inspected_list_prefixes() {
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
    Some(inputs)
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
pub(super) fn cells_ty(world: &mut World, items: &[Ty], tail: Ty) -> Ty {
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

/// One entry of a map literal: the key itself when it is written as a
/// constant, and the types of the key and the value.
pub(super) struct WrittenEntry {
    pub(super) literal: Option<MapKey>,
    pub(super) key: Ty,
    pub(super) value: Ty,
}

/// The type of the map `entries` build. A key that is no constant is still one
/// key when its type holds one value.
pub(super) fn written_map_ty(world: &mut World, entries: &[WrittenEntry]) -> Ty {
    let mut written = Vec::with_capacity(entries.len());
    for entry in entries {
        let key = entry.literal.clone().or_else(|| world.types().as_map_key(&entry.key));
        match key {
            Some(key) => written.push(MapTypeEntry {
                key: MapTypeKey::Literal(key),
                optional: false,
                value: entry.value,
            }),
            None => match unnamed_key_entries(world, entry.key, entry.value) {
                Some(entries) => written.extend(entries),
                None => return world.types_mut().map_top(),
            },
        }
    }
    if written.is_empty() && !entries.is_empty() {
        // An empty literal has zero source entries. A dynamic key can
        // contribute zero observed key kinds.
        return world.types().plain_map();
    }
    world.types_mut().map_literal_of_entries(&written)
}

/// `None` while the type of a key or a value is not yet known.
fn map_ty(world: &mut World, values: &SemanticValues, entries: &[(LoweredMapKey, ValueId)]) -> Option<Ty> {
    let entries = entries
        .iter()
        .map(|(key, value)| {
            Some(WrittenEntry {
                literal: key.literal.as_ref().and_then(|key| key.as_map_key()),
                key: value_ty(values, key.value)?,
                value: value_ty(values, *value)?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(written_map_ty(world, &entries))
}

/// The map key at a lowered key position. Outer `None` = no evidence yet for
/// the key value (the reader contributes nothing this round); inner `None` =
/// evidence exists but the key is not a singleton. The key is the carried
/// compile-time constant when the source wrote a literal (keys are values),
/// falling back to the observed singleton type.
fn lowered_map_key(world: &mut World, values: &SemanticValues, key: &LoweredMapKey) -> Option<Option<MapKey>> {
    if let Some(literal) = &key.literal {
        return Some(literal.as_map_key());
    }
    let key_ty = value_ty(values, key.value)?;
    Some(world.types().as_map_key(&key_ty))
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
    let remainders = fields
        .iter()
        .map(|field| {
            let source_is_binary = match (field.spec.ty, &field.spec.size) {
                (crate::ast::BitType::Bits, None) => world.types().is_subtype(&value_ty(values, field.value)?, &binary),
                _ => false,
            };
            Some(field.spec.bit_remainder(source_is_binary))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(
        world
            .types_mut()
            .bitstring_of_len(crate::ast::bits_past_whole_bytes(remainders)),
    )
}

fn lowered_binop_ty(world: &mut World, op: BinOp) -> Ty {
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

#[path = "semantic_entry_walk.rs"]
mod semantic_entry_walk;
use super::super::entry_walk::{EntriesWalked, walk_entries};
use semantic_entry_walk::{EntryScope, EntryWalker, Paths};
