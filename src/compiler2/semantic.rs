//! Compiler2's activation-local semantic facts.
//!
//! This module stores the keyed values the work graph owns: observed input
//! shapes, reachable callsites, settled return types, and runtime demand.

use super::SourceOwner;
use super::target::{CodeTarget, Host};
use crate::compiler2::ValueMap;
use crate::fast_hash::{HashMap, HashSet};
use std::cmp::Ordering;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::Hash;
use std::rc::Rc;

use crate::dispatch_matrix::ProjectedProperty;
use crate::dispatch_matrix::pattern::{LastResort, PatternDispatchPlan};
use crate::fz_ir::CalleeCheck;

use super::body::{CallSiteId, ControlEntryId, ValueId};
use super::dispatch_reachability::ReachedEdges;
use super::identity::{ActivationKey, ExecutableKey, ExecutableNeed, FunctionId, cmp_cycle_seat};
use super::map_base::{MapReach, join_reach_rows};
use super::types::{Ty, Types};
use fz_engine::SemanticOrd;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallSiteKey {
    pub activation: ActivationKey,
    pub callsite: CallSiteId,
}

/// What an activation stands behind when its walk concludes. A fault of its
/// own body belongs to the activation; a call's contract verdicts belong to
/// the callsite they were reached at.
#[derive(Debug, Clone)]
pub(crate) enum Refusal {
    Body(crate::diag::Diagnostic),
    Call { site: CallSiteId, verdicts: CallVerdicts },
}

/// Every alternative one callsite reached, each with the verdict its callee's
/// contract gave it, folded over every scope that reached the callsite.
#[derive(Debug, Clone)]
pub(crate) struct CallVerdicts {
    pub(crate) alternatives: Vec<Alternative>,
    /// Some scope reached the call and answered without naming a target (a
    /// callable nothing can narrow). That answer is one more alternative, and
    /// it does not fault.
    pub(crate) answers_unnamed: bool,
}

/// One target a call reached, with the verdict its contract gave it.
#[derive(Debug, Clone)]
pub(crate) struct Alternative {
    pub(crate) function: FunctionId,
    pub(crate) activation: Option<ActivationKey>,
    pub(crate) verdict: Verdict,
}

/// A callee's contract admits a call, or rejects it with the rejection of
/// every scope that was rejected. A target any scope admits is admitted.
#[derive(Debug, Clone)]
pub(crate) enum Verdict {
    Admitted,
    Rejected(Vec<Rejection>),
}

/// One scope's rejection of a call: the diagnostic, and the claim a walk path
/// that stands behind it holds.
#[derive(Debug, Clone)]
pub(crate) struct Rejection {
    pub(crate) claim: usize,
    pub(crate) refused: Refused,
}

/// A contract's refusal of one call.
#[derive(Debug, Clone)]
pub(crate) struct Refused {
    pub(crate) diagnostic: crate::diag::Diagnostic,
    /// Some values of the row are ones the callee takes, and the callee has
    /// no body to sort them at run time. Such a call cannot be compiled, so
    /// its refusal stands wherever the call is reached, not only where every
    /// path into it faults.
    pub(crate) partial: bool,
}

impl Verdict {
    /// Scopes that reach one target fold their verdicts: any scope that
    /// admits the target admits it.
    pub(crate) fn fold(&mut self, observed: Verdict) {
        match (&mut *self, observed) {
            (Verdict::Rejected(held), Verdict::Rejected(observed)) => held.extend(observed),
            (_, Verdict::Admitted) => *self = Verdict::Admitted,
            (Verdict::Admitted, Verdict::Rejected(_)) => {}
        }
    }

    /// The verdict once only the claims in `selected` (sorted) stand: a
    /// rejection no surviving path claimed is no rejection.
    pub(crate) fn standing(&self, selected: &[usize]) -> Verdict {
        match self {
            Verdict::Rejected(held) => {
                let standing: Vec<_> = held
                    .iter()
                    .filter(|rejection| selected.binary_search(&rejection.claim).is_ok())
                    .cloned()
                    .collect();
                if standing.is_empty() {
                    Verdict::Admitted
                } else {
                    Verdict::Rejected(standing)
                }
            }
            Verdict::Admitted => Verdict::Admitted,
        }
    }
}

impl CallVerdicts {
    /// The refusals of calls that cannot be compiled, over every alternative.
    pub(crate) fn partial_refusals(&self) -> impl Iterator<Item = &Refused> {
        self.alternatives
            .iter()
            .filter_map(|alternative| match &alternative.verdict {
                Verdict::Rejected(rejections) => Some(rejections),
                Verdict::Admitted => None,
            })
            .flatten()
            .map(|rejection| &rejection.refused)
            .filter(|refused| refused.partial)
    }

    /// The rejections of the alternative `function` at `activation`, if that
    /// alternative is rejected.
    pub(crate) fn rejection(&self, function: FunctionId, activation: Option<&ActivationKey>) -> Option<&[Rejection]> {
        self.alternatives
            .iter()
            .find(|alternative| alternative.function == function && alternative.activation.as_ref() == activation)
            .and_then(|alternative| match &alternative.verdict {
                Verdict::Rejected(rejections) => Some(rejections.as_slice()),
                Verdict::Admitted => None,
            })
    }
}

/// Why a path has no value yet. Every reason is the absence of a fact the walk
/// needs, so the path may still answer once that fact arrives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnknownWhy {
    /// The return of a callee is itself open, or not there yet. This says
    /// nothing of its own: the callee holds the reason.
    PartnerRead,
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
    /// The callee's type still has open variables, so no target can be named.
    CalleeTypeOpen,
    /// An extern, which has no body to walk, may take the arguments it was
    /// sent, but its declaration names no result for them.
    ExternWithoutContract,
    /// A wait is registered that will wake this run.
    Awaited,
}

impl UnknownWhy {
    /// The one reason kept of two paths that are both open. A wait is kept
    /// before any other, because it ends with this run made again. `PartnerRead`
    /// gives way to any other, so an answer that is still open for it waits on
    /// callees and on nothing else. Of two other reasons either would do. The one
    /// whose name sorts first is kept, which is arbitrary, but is the same one
    /// whichever path was looked at first.
    fn joined(self, other: Self) -> Self {
        match (self, other) {
            (UnknownWhy::Awaited, _) | (_, UnknownWhy::Awaited) => UnknownWhy::Awaited,
            (UnknownWhy::PartnerRead, why) | (why, UnknownWhy::PartnerRead) => why,
            (one, other) if one.name() <= other.name() => one,
            (_, other) => other,
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            UnknownWhy::PartnerRead => "partner_read",
            UnknownWhy::ClauseInputShort => "clause_input_short",
            UnknownWhy::DirectCallOperand => "direct_call_operand",
            UnknownWhy::ModuleValueOperand => "module_value_operand",
            UnknownWhy::ClosureCallOperand => "closure_call_operand",
            UnknownWhy::DispatchOperand => "dispatch_operand",
            UnknownWhy::DeliveredValue => "delivered_value",
            UnknownWhy::CalleeTypeOpen => "callee_type_open",
            UnknownWhy::ExternWithoutContract => "extern_without_contract",
            UnknownWhy::Awaited => "awaited",
        }
    }
}

/// Why a path provably does not return.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum NoReturnWhy {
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
    /// An extern whose declared contract takes none of the values it was sent,
    /// so the call raises whenever it is made.
    ContractRejects,
    /// A callee that provably never returns.
    CalleeNeverReturns,
}

impl NoReturnWhy {
    fn name(self) -> &'static str {
        match self {
            NoReturnWhy::NoPath => "no_path",
            NoReturnWhy::NoTargets => "no_targets",
            NoReturnWhy::Unreachable => "unreachable",
            NoReturnWhy::NoImpl => "no_impl",
            NoReturnWhy::ContractRejects => "contract_rejects",
            NoReturnWhy::CalleeNeverReturns => "callee_never_returns",
        }
    }
}

/// What a path through the walk answers, with the reason when it answers no
/// value. It is also what a return is stored as, so whoever reads the return
/// learns whether a value is missing because nobody knows it yet or because
/// there provably is none.
///
/// Several paths answer together. In `if ok, do: 1, else: f()`, where nobody
/// knows yet what `f/0` returns, the whole is not `1`: it is `1` so far, and
/// still open for the reason `f()` gave.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathResult {
    /// No evidence yet; more facts may produce some.
    Unknown(UnknownWhy),
    /// The path provably does not return.
    NeverReturns(NoReturnWhy),
    /// Some paths gave this value and at least one is open, for this reason. A
    /// reader in the middle of the derivation may go on with the value. Settled
    /// code may not take it for the whole.
    ValueSoFar(Ty, UnknownWhy),
    /// Every path that returns gives a value of this type. A path that ends in
    /// a call is such a path only when the callee's own return is whole.
    ///
    /// This is final only once the return is settled. Until then it is what the
    /// callees had answered when it was stored, and a caller may have been the
    /// first to pass a callee some of its inputs. Doing that queues the callee,
    /// and the caller is not settled until it has answered for them. If its
    /// return opens, or its value moves, the caller is woken and answers again.
    Value(Ty),
}

impl PathResult {
    /// The join of no paths.
    pub(crate) const NO_PATH: Self = PathResult::NeverReturns(NoReturnWhy::NoPath);

    /// The value answered up to now, when there is one. Whether more may come
    /// is for `open` to say.
    pub fn value_so_far(self) -> Option<Ty> {
        match self {
            PathResult::Value(ty) | PathResult::ValueSoFar(ty, _) => Some(ty),
            PathResult::Unknown(_) | PathResult::NeverReturns(_) => None,
        }
    }

    /// Why the answer may still change, when it may.
    pub(crate) fn open(self) -> Option<UnknownWhy> {
        match self {
            PathResult::Unknown(why) | PathResult::ValueSoFar(_, why) => Some(why),
            PathResult::Value(_) | PathResult::NeverReturns(_) => None,
        }
    }

    /// A value, beside a path that is open where `open` says why.
    fn of_value(ty: Ty, open: Option<UnknownWhy>) -> Self {
        match open {
            Some(why) => PathResult::ValueSoFar(ty, why),
            None => PathResult::Value(ty),
        }
    }

    /// The same answer with its value read as `read` says.
    pub(crate) fn map_value(self, read: impl FnOnce(Ty) -> Ty) -> Self {
        match self {
            PathResult::Value(ty) => PathResult::Value(read(ty)),
            PathResult::ValueSoFar(ty, why) => PathResult::ValueSoFar(read(ty), why),
            PathResult::Unknown(_) | PathResult::NeverReturns(_) => self,
        }
    }

    /// The telemetry name of the answer's kind, and of its reason.
    pub(crate) fn kind(self) -> (&'static str, &'static str) {
        match self {
            PathResult::Value(_) => ("value", ""),
            PathResult::Unknown(why) => ("unknown", why.name()),
            PathResult::ValueSoFar(_, why) => ("value_so_far", why.name()),
            PathResult::NeverReturns(why) => ("never_returns", why.name()),
        }
    }

    /// The same answer beside a path that is open for `why`.
    pub(crate) fn left_open(self, why: UnknownWhy) -> Self {
        match self {
            PathResult::Value(ty) => PathResult::ValueSoFar(ty, why),
            PathResult::ValueSoFar(ty, standing) => PathResult::ValueSoFar(ty, standing.joined(why)),
            PathResult::Unknown(standing) => PathResult::Unknown(standing.joined(why)),
            PathResult::NeverReturns(_) => PathResult::Unknown(why),
        }
    }

    /// What a function that answered this gives to a call of it. The value goes
    /// to the caller, and so does the openness: a caller of an open function is
    /// open too. The reason stays with the function that holds it.
    pub(crate) fn as_call_return(self) -> Self {
        match self {
            PathResult::Value(ty) => PathResult::Value(ty),
            PathResult::ValueSoFar(ty, _) => PathResult::ValueSoFar(ty, UnknownWhy::PartnerRead),
            PathResult::Unknown(_) => PathResult::Unknown(UnknownWhy::PartnerRead),
            PathResult::NeverReturns(_) => PathResult::NeverReturns(NoReturnWhy::CalleeNeverReturns),
        }
    }

    /// Whether a reader of `self` has to read again now that `next` stands: the
    /// value moved, or the answer was closed and is open now, so a reader that
    /// took it for the whole has to take that back. An answer that closes with
    /// the same value is nothing to read again: whoever stands on an open one
    /// asks `World::conclude_return`, which reads the callee as it is by then.
    /// Neither is another reason for being open.
    fn superseded_by(self, next: Self) -> bool {
        self.value_so_far() != next.value_so_far() || self.open().is_none() && next.open().is_some()
    }
}

/// Join two path results: the values by union, open while either side is. So a
/// join claims neither "never returns" nor "this is all it returns" while some
/// path may still answer. Of two proofs that nothing returns, the later-declared
/// reason is kept.
pub(crate) fn join_path_results(types: &mut Types, a: PathResult, b: PathResult) -> PathResult {
    match (a, b) {
        (PathResult::NeverReturns(a), PathResult::NeverReturns(b)) => PathResult::NeverReturns(a.max(b)),
        (PathResult::NeverReturns(_), answer) | (answer, PathResult::NeverReturns(_)) => answer,
        (PathResult::Unknown(why), answer) | (answer, PathResult::Unknown(why)) => answer.left_open(why),
        (PathResult::Value(a), PathResult::Value(b)) => PathResult::Value(join_values(types, a, b)),
        (PathResult::ValueSoFar(a, why), PathResult::Value(b))
        | (PathResult::Value(a), PathResult::ValueSoFar(b, why)) => {
            PathResult::ValueSoFar(join_values(types, a, b), why)
        }
        (PathResult::ValueSoFar(a, why), PathResult::ValueSoFar(b, other)) => {
            PathResult::ValueSoFar(join_values(types, a, b), why.joined(other))
        }
    }
}

fn join_values(types: &mut Types, a: Ty, b: Ty) -> Ty {
    if a == b { a } else { types.union(a, b) }
}

/// What one callsite the semantic walk REACHED knows about its targets.
///
/// Three answers, three representations. The fact's ABSENCE says the call
/// never happens: the walk never reached the callsite, or it proved the call
/// dead (an uninhabited callee, a proven-empty argument). Presence says the
/// walk reached a live call, and the two variants separate the pair that
/// absence used to carry together -- `Unresolved` is "no target is nameable
/// yet", which is NOT a provider boundary (a RESOLVED edge whose
/// `CallTargetEdge::activation` is `None`) and NOT an empty target list.
///
/// `Unresolved` carries what the call answers though it names no target: a
/// value where the callee's type says one, a proof that the call raises, or
/// why nothing is known yet.
///
/// `Unresolved` never overwrites the targets a resolved answer named.
/// [`CallSiteMap`] and `CallSiteTargetsMap` keep them, so an analysis round
/// that stopped resolving narrows nothing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallSiteResolution<T, U> {
    Unresolved(U),
    Resolved(T),
}

impl<T, U> CallSiteResolution<T, U> {
    pub fn resolved(&self) -> Option<&T> {
        match self {
            Self::Unresolved(_) => None,
            Self::Resolved(value) => Some(value),
        }
    }

    pub fn is_unresolved(&self) -> bool {
        matches!(self, Self::Unresolved(_))
    }
}

/// What the walk reached at a callsite: the call it resolved, or what the call
/// answers though it names no target.
pub type CallSiteAnswer = CallSiteResolution<CallSiteSummary, PathResult>;

impl CallSiteAnswer {
    /// What the call answers, whether or not it names a target.
    pub(crate) fn answer(&self) -> PathResult {
        match self {
            Self::Unresolved(answer) => *answer,
            Self::Resolved(summary) => summary.return_ty,
        }
    }

    /// Takes the answer of a round that named no target. The call answers
    /// `answer`. The targets an earlier round named stay, each with its own
    /// return: one that is an activation was not asked this round, so the value
    /// it gave may no longer be all, and a proof it gave is withdrawn. Whether
    /// anything changed.
    fn take_unnamed_answer(&mut self, answer: PathResult) -> bool {
        let mut changed = std::mem::replace(self.answer_mut(), answer) != answer;
        if let Self::Resolved(summary) = self {
            for target in summary.targets.iter_mut().filter(|target| target.activation.is_some()) {
                let unasked = target.return_ty.left_open(UnknownWhy::PartnerRead);
                changed |= std::mem::replace(&mut target.return_ty, unasked) != unasked;
            }
        }
        changed
    }

    pub(crate) fn answer_mut(&mut self) -> &mut PathResult {
        match self {
            Self::Unresolved(answer) => answer,
            Self::Resolved(summary) => &mut summary.return_ty,
        }
    }
}

/// The targets the same callsite names. An unresolved one names none and has
/// nothing to add.
pub type CallSiteMembership = CallSiteResolution<CallSiteTargets, ()>;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SelectedCallee {
    Function(FunctionId),
    ProviderBoundary(FunctionId),
    /// No function: the call raises. A call on a module value reaches this
    /// when the value names no module that has the function.
    Undefined(std::rc::Rc<UndefinedFunction>),
}

/// The function a call on a module value asked for and did not find.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UndefinedFunction {
    pub function: String,
    pub arity: usize,
    /// The atoms of the modules the program has that lack the function.
    /// Elixir words the failure one way for these and another way for an
    /// atom that names no module.
    pub modules_without: Vec<String>,
}

/// One target of a call. `R` is what the summary holds of the target's return:
/// a walk writes a [`PathResult`], because the callee may not have answered
/// yet, and settled code reads a [`Ty`] (`SettledTarget`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallTargetSummary<R = PathResult> {
    pub callee: SelectedCallee,
    /// The modules that choose this target when the call is made on a module
    /// value: the part of the receiver's type naming them. The receiver is
    /// read to choose and is not passed on, so it is no surface input.
    pub selector: Option<Ty>,
    /// The caller's argument is strictly wider than this target's input, so
    /// the target was chosen by narrowing it: nothing says the value ever
    /// reaches this target, and the call faulting here proves nothing about
    /// the call site. Only a protocol dispatch chooses targets by their
    /// argument. A call on a module value that is an argument's `__struct__`
    /// hands each target only that argument's structs of its own module, but
    /// the module value chose the target, and every value it chose it for
    /// reaches it.
    pub narrowed: bool,
    /// The semantic call surface this callsite can send to the callee.
    ///
    /// This is not the same thing as the bounded recursive activation key.
    /// Materialization follows `activation`; diagnostics, fixture contracts,
    /// and settled boundary facts describe the externally visible surface.
    pub surface_inputs: Vec<Ty>,
    /// The exact bounded activation this target demanded, when the callee is
    /// compiler-owned. Provider boundaries do not name a compiler2 activation.
    pub activation: Option<ActivationKey>,
    pub activation_inputs: Option<Vec<Ty>>,
    /// The wire type of each fixed positional input an extern body consumes;
    /// absent for ordinary executables and provider boundaries.
    pub extern_params: Option<Vec<crate::fz_ir::ExternTy>>,
    /// The one property an extern reads of its argument, when it declares
    /// `projects:`; absent for every other target.
    pub extern_projects: Option<ProjectedProperty>,
    pub return_ty: R,
}

/// A target whose return is known: its type, or `none` where it is proven that
/// the target never returns.
pub type SettledTarget = CallTargetSummary<Ty>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallTargetEdge {
    pub callee: SelectedCallee,
    pub activation: Option<ActivationKey>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallSiteTargets {
    pub targets: Vec<CallTargetEdge>,
}

impl CallTargetSummary {
    /// The activation whose own open return left this target's open.
    pub(crate) fn open_callee(&self) -> Option<&ActivationKey> {
        self.activation
            .as_ref()
            .filter(|_| self.return_ty.open() == Some(UnknownWhy::PartnerRead))
    }

    fn settled(self, ty: impl Fn(PathResult) -> Ty) -> SettledTarget {
        CallTargetSummary {
            callee: self.callee,
            selector: self.selector,
            narrowed: self.narrowed,
            surface_inputs: self.surface_inputs,
            activation: self.activation,
            activation_inputs: self.activation_inputs,
            extern_params: self.extern_params,
            extern_projects: self.extern_projects,
            return_ty: ty(self.return_ty),
        }
    }
}

impl<R> CallTargetSummary<R> {
    /// The type of each input a call hands this target under `need`: what the
    /// call surface sends, then the inputs the need adds. A call that builds
    /// `Into` a field adds one, the field's `destination`.
    pub(crate) fn call_inputs(&self, need: ExecutableNeed, destination: Ty) -> impl Iterator<Item = Ty> + '_ {
        let added = std::iter::repeat_n(destination, need.extra_inputs());
        self.surface_inputs.iter().copied().chain(added)
    }
}

impl CallSiteSummary {
    /// The same callsite with `ty` of every answer in place of the answer.
    pub(crate) fn settled(self, ty: impl Fn(PathResult) -> Ty) -> SettledCallSite {
        CallSiteSummary {
            return_ty: ty(self.return_ty),
            last_resort: self.last_resort,
            targets: self.targets.into_iter().map(|target| target.settled(&ty)).collect(),
        }
    }
}

impl<R> CallTargetSummary<R> {
    /// The runtime executable this target demands, if it names one at all.
    ///
    /// A provider boundary names no compiler2 activation, so it has no
    /// executable. Everything downstream that turns a settled call target into
    /// something the backend can emit — runtime-demand facts, transport positions,
    /// artifact call edges — comes through this one door, so the mapping is
    /// stated once (fz-f98.18).
    pub fn runtime_executable(&self, need: ExecutableNeed) -> Option<ExecutableKey> {
        self.activation
            .clone()
            .map(|activation| ExecutableKey { activation, need })
    }
}

/// What a call of `arg_count` arguments through a value of type `callee` has
/// to test at run time. Only closures the analysis has observed prove an
/// arity: a declared arrow is what a `@spec` claims of a value, not what the
/// value is, so a callee that is only that is a function of unproven arity.
/// A callee no value inhabits is never called. The clauses are the callee's
/// own, not the ones a declared arrow beside them refines: a value that may be
/// the arrow's is no closure the analysis has seen.
pub fn callee_check(types: &Types, callee: Ty, arg_count: usize) -> CalleeCheck {
    if types.is_empty(&callee) {
        return CalleeCheck::Proven;
    }
    if !types.holds_only_functions(&callee) {
        return CalleeCheck::KindAndArity;
    }
    match types.callable_clauses(&callee) {
        Some(clauses)
            if clauses
                .iter()
                .all(|clause| clause.closure.is_some() && clause.args.len() == arg_count) =>
        {
            CalleeCheck::Proven
        }
        _ => CalleeCheck::Arity,
    }
}

/// Whether every function the callee can be is a closure of another arity than
/// the call's `arg_count`. Such a call raises where it stands whatever else the
/// callee may be, so it settles no result and its return is the empty type.
/// The answer needs no ground type: a closure's arity is known while its
/// parameter types still carry variables.
pub fn callee_takes_no_call_of_arity(types: &Types, callee: Ty, arg_count: usize) -> bool {
    types.callable_clauses(&callee).is_some_and(|clauses| {
        !clauses.is_empty()
            && clauses
                .iter()
                .all(|clause| clause.closure.is_some() && clause.args.len() != arg_count)
    })
}

/// What a callsite resolved to. `R` is what it holds of the call's return, as
/// in [`CallTargetSummary`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallSiteSummary<R = PathResult> {
    pub targets: Vec<CallTargetSummary<R>>,
    pub return_ty: R,
    /// What the call raises for a receiver no target takes; present only when
    /// the receiver type reaches beyond every target.
    pub last_resort: Option<LastResort>,
}

/// A callsite of a settled activation, whose return and whose targets' returns
/// are known.
pub type SettledCallSite = CallSiteSummary<Ty>;

impl CallSiteSummary {
    fn coalesce_targets(&mut self, types: &mut Types) {
        let mut coalesced = Vec::<CallTargetSummary>::new();
        for target in self.targets.drain(..) {
            if let Some(current) = coalesced.iter_mut().find(|current| same_call_target(current, &target)) {
                merge_callsite_input_vec(types, &mut current.surface_inputs, &target.surface_inputs);
                merge_callsite_optional_input_vec(
                    types,
                    &mut current.activation_inputs,
                    target.activation_inputs.as_deref(),
                );
                current.return_ty = join_path_results(types, current.return_ty, target.return_ty);
            } else {
                coalesced.push(target);
            }
        }
        self.targets = coalesced;
    }
}

impl CallSiteTargets {
    /// The membership projection, resolution and all: an unresolved callsite
    /// names no members either, and saying so is what keeps the two facts two
    /// answers of one derivation.
    pub fn of(summary: &CallSiteAnswer) -> CallSiteMembership {
        match summary {
            CallSiteResolution::Unresolved(_) => CallSiteResolution::Unresolved(()),
            CallSiteResolution::Resolved(summary) => CallSiteResolution::Resolved(Self::from_summary(summary)),
        }
    }

    pub fn from_summary(summary: &CallSiteSummary) -> Self {
        let mut targets = Vec::new();
        for target in &summary.targets {
            let edge = CallTargetEdge {
                callee: target.callee.clone(),
                activation: target.activation.clone(),
            };
            if !targets.contains(&edge) {
                targets.push(edge);
            }
        }
        Self { targets }
    }
}

fn same_call_target(left: &CallTargetSummary, right: &CallTargetSummary) -> bool {
    left.callee == right.callee && left.activation == right.activation
}

/// Joins what two records of one call target say of its inputs, input by input.
fn merge_callsite_input_vec(types: &mut Types, current: &mut [Ty], observed: &[Ty]) {
    assert_eq!(
        current.len(),
        observed.len(),
        "two records of one call target name the same inputs"
    );
    for (current, &observed) in current.iter_mut().zip(observed) {
        if *current == observed {
            continue;
        }
        *current = if types.is_equivalent(current, &observed) {
            observed
        } else {
            types.union(*current, observed)
        };
    }
}

fn merge_callsite_optional_input_vec(types: &mut Types, current: &mut Option<Vec<Ty>>, observed: Option<&[Ty]>) {
    match (current, observed) {
        (Some(current), Some(observed)) => merge_callsite_input_vec(types, current, observed),
        (current @ None, Some(observed)) => *current = Some(observed.to_vec()),
        _ => {}
    }
}

/// One exact callable surface observed semantically at a call boundary.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallableSurface {
    pub inputs: Vec<Ty>,
}

impl CallableSurface {
    /// A surface is canonical by construction: its inputs are addressed
    /// whole-scope the moment it is built, so two same-shape surfaces intern to
    /// one identity and no separate normalization pass exists (fz-hwn.27.6, A).
    pub fn new(mut inputs: Vec<Ty>, types: &mut Types) -> Self {
        types.address_inputs(&mut inputs);
        Self { inputs }
    }
}

/// One place that builds a callable: the value `value` of `owner`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CallableConstructionKey {
    pub(crate) owner: ExecutableKey,
    pub(crate) value: ValueId,
}

impl SemanticOrd<Types> for CallableConstructionKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> Ordering {
        self.owner
            .semantic_cmp(&other.owner, types)
            .then_with(|| self.value.cmp(&other.value))
    }
}

/// Who may enter a callable. There is no "nobody else": code still to be
/// analyzed can always hand the callable on, so until the drive settles the
/// calls in view are only those found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnseenCaller {
    /// Only calls the compiler sees were found, each with the types of its
    /// arguments.
    OnlyInView(BTreeSet<CallableSurface>),
    /// A caller the compiler cannot see.
    MayEnter,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CallableConstructionTargetsKey {
    pub(crate) owner: ExecutableKey,
    pub(crate) value: ValueId,
    /// Every surface the callable is entered at, in semantic order: which of
    /// them are one body turns on them all.
    pub(crate) surfaces: Box<[CallableSurface]>,
}

impl CallableConstructionTargetsKey {
    pub(crate) fn new(
        types: &Types,
        owner: ExecutableKey,
        value: ValueId,
        surfaces: impl IntoIterator<Item = CallableSurface>,
    ) -> Self {
        let mut surfaces = surfaces.into_iter().collect::<Box<[_]>>();
        #[cfg(test)]
        super::call_arms::arrival::shuffle(&mut surfaces);
        surfaces.sort_by(|a, b| types.cmp_activation_tys(&a.inputs, &b.inputs));
        Self { owner, value, surfaces }
    }
}

/// One body a constructed callable enters, and the surface it is entered at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallableConstructionTarget {
    pub(crate) surface: CallableSurface,
    pub(crate) resolution: ExecutableKey,
}

impl SemanticOrd<Types> for CallableConstructionTargetsKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> Ordering {
        self.owner
            .semantic_cmp(&other.owner, types)
            .then_with(|| self.value.cmp(&other.value))
            .then_with(|| self.surfaces.len().cmp(&other.surfaces.len()))
            .then_with(|| {
                self.surfaces
                    .iter()
                    .zip(&other.surfaces)
                    .map(|(a, b)| types.cmp_activation_tys(&a.inputs, &b.inputs))
                    .find(|order| order.is_ne())
                    .unwrap_or(Ordering::Equal)
            })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallableTarget {
    pub surface: CallableSurface,
    pub activation: ActivationKey,
    pub activation_inputs: Vec<Ty>,
    pub need: ExecutableNeed,
}

/// Runtime demand specific to callable values, kept separate from generic
/// whole-value demand so semantic flow derivation can publish one exact
/// callable-flow fact per local producer.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct CallableDemand {
    /// The surfaces the value is called at that no target names: a call whose
    /// callee is unresolved, or a boundary type's surface. A surface that a
    /// target in `targets` names is carried by that target alone.
    pub unnamed: BTreeSet<CallableSurface>,
    pub targets: BTreeSet<CallableTarget>,
    pub opaque: bool,
    pub escape: bool,
}

impl CallableDemand {
    pub fn unnamed(inputs: Vec<Ty>, types: &mut Types) -> Self {
        let mut unnamed = BTreeSet::new();
        unnamed.insert(CallableSurface::new(inputs, types));
        Self {
            unnamed,
            targets: BTreeSet::new(),
            opaque: false,
            escape: false,
        }
    }

    pub fn opaque() -> Self {
        Self {
            unnamed: BTreeSet::new(),
            targets: BTreeSet::new(),
            opaque: true,
            escape: false,
        }
    }

    pub fn escaped() -> Self {
        Self {
            unnamed: BTreeSet::new(),
            targets: BTreeSet::new(),
            opaque: false,
            escape: true,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.unnamed.is_empty() && self.targets.is_empty() && !self.opaque && !self.escape
    }

    /// Whether the callable crosses a boundary that cannot carry a grounded
    /// call contract — it escapes first-class, or reaches an unknown callee.
    /// These are the cases a consumer must lower as a boxed first-class
    /// callable rather than a grounded direct surface.
    pub fn is_first_class(&self) -> bool {
        self.opaque || self.escape
    }

    /// Every surface this demand calls the value at: the surfaces no target
    /// names, and the surface of each target. A set, because consumers pair
    /// its canonical order with per-surface layouts.
    pub fn surfaces(&self) -> BTreeSet<CallableSurface> {
        self.surface_refs().into_iter().cloned().collect()
    }

    /// [`Self::surfaces`] read through borrows, for a consumer that only walks
    /// them.
    pub fn surface_refs(&self) -> BTreeSet<&CallableSurface> {
        self.unnamed
            .iter()
            .chain(self.targets.iter().map(|target| &target.surface))
            .collect()
    }

    pub fn join(&self, other: &Self) -> Self {
        let mut joined = self.clone();
        joined.join_assign(other);
        joined
    }

    pub fn join_assign(&mut self, other: &Self) {
        extend_missing(&mut self.unnamed, &other.unnamed);
        extend_missing(&mut self.targets, &other.targets);
        self.opaque |= other.opaque;
        self.escape |= other.escape;
    }
}

/// Adds what `other` has and `set` lacks, copying only those elements.
fn extend_missing<T: Ord + Clone>(set: &mut BTreeSet<T>, other: &BTreeSet<T>) {
    for element in other {
        if !set.contains(element) {
            set.insert(element.clone());
        }
    }
}

/// AXIS 1 — how much of a value's *data representation* a consumer needs.
///
/// A pure join-semilattice: `Ignore` is bottom, `Matched` is the absorbing top,
/// and `TupleFields` joins pointwise. The field vector is a PREFIX — a consumer
/// that reads field 0 names one field, and one that reads field 1 names two, so
/// the vectors two consumers of one tuple state are rarely the same length.
/// Joining them pads the shorter with `ignore` and joins field by field: the
/// fields nobody named are the fields nobody needs. Coarsening here is always
/// correctness-safe — it only means "materialize the whole box." Each field is a
/// full [`RuntimeDemand`], so a tuple of callables keeps each field's callable
/// obligations.
///
/// A field reading is bounded: one that asks for more than
/// `TUPLE_LANE_BUDGET` lanes is `Whole`. Every producer of the value hears
/// the same demand, so none of them leaves out a field the box needs.
///
/// `Matched` says that somebody takes a binary apart with a match. It sits
/// above `Whole`: a binary that is matched here and needed whole there still
/// travels as a source and a position, and the use that needs it whole makes
/// it one. A value that is not a proven binary reads `Matched` as `Whole`, and
/// so does every consumer that has no cursor to offer, which is why the join
/// of `Matched` with a tuple reading keeps `Matched`: the two lanes of a
/// cursor exist only for a type that is a binary, and the tuple reading is
/// then about a value this one is not.
///
/// `Projected` says that the consumer reads one property of the value and
/// nothing else: the call of an extern that declares `projects:`. The value
/// travels whole wherever it is delivered; only a decision that has already
/// read the property for its own question can hand the property on and leave
/// the value out. Two different properties, or a property and anything but
/// `Ignore`, join to `Whole`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub enum ShapeDemand {
    #[default]
    Ignore,
    Whole,
    Matched,
    Projected(ProjectedProperty),
    TupleFields(Vec<RuntimeDemand>),
}

/// The most lanes a tuple travels in field by field. A wider one travels as one
/// reference to the built tuple.
///
/// Fields ride in argument registers while there are registers for them. Past
/// that a field is a stack slot, which is memory as the tuple's own box is, and
/// each one is a parameter the code generator places. The count is the
/// target's: [`CodeTarget::TUPLE_LANE_BUDGET`].
pub(crate) const TUPLE_LANE_BUDGET: usize = Host::TUPLE_LANE_BUDGET;

impl ShapeDemand {
    pub fn is_ignore(&self) -> bool {
        matches!(self, Self::Ignore)
    }

    /// Whether the consumer reads the value's own representation, by holding
    /// it or by matching it: a callable read this way has escaped.
    pub fn reads_the_value(&self) -> bool {
        matches!(self, Self::Whole | Self::Matched | Self::Projected(_))
    }

    /// Whether the value is delivered as one value, as a consumer that holds
    /// it needs it.
    pub(crate) fn travels_whole(&self) -> bool {
        matches!(self, Self::Whole | Self::Projected(_))
    }

    /// This demand read against a tuple of `arity` fields: one demand per
    /// field, in order.
    ///
    /// The field vector is a prefix, so reading it is padding and trimming.
    /// Fields it does not name are not needed, and pad with `ignore`. Entries
    /// past `arity` describe a tuple this one is not -- a value whose type
    /// spans arities is read further in one clause than in another -- and are
    /// dropped: they name no field here. `Whole` needs every field, and
    /// `Ignore` is not a field reading at all.
    pub fn field_prefix(&self, arity: usize) -> Option<Vec<RuntimeDemand>> {
        let mut fields = match self {
            Self::TupleFields(fields) => fields.clone(),
            Self::Whole | Self::Matched | Self::Projected(_) => vec![RuntimeDemand::whole(); arity],
            Self::Ignore => return None,
        };
        fields.resize_with(arity, RuntimeDemand::ignore);
        Some(fields)
    }

    /// The canonical form of this demand. Because the field vector is a prefix,
    /// a trailing `ignore` says exactly what saying nothing says, so trimming
    /// them is what makes one demand one value: two consumers that ask for the
    /// same fields compare, hash and key alike however far either wrote out.
    fn normalize(&mut self) {
        let Self::TupleFields(fields) = self else {
            return;
        };
        for field in fields.iter_mut() {
            field.shape.normalize();
        }
        while fields.last().is_some_and(RuntimeDemand::is_ignore) {
            fields.pop();
        }
        if fields.is_empty() {
            *self = Self::Ignore;
        } else if self.lanes() > TUPLE_LANE_BUDGET {
            *self = Self::Whole;
        }
    }

    /// How many lanes this demand asks a value to travel in. A field wanted
    /// only as a callable still travels.
    fn lanes(&self) -> usize {
        match self {
            Self::Ignore => 0,
            Self::Whole | Self::Projected(_) => 1,
            // A cursor: the source binary and a position.
            Self::Matched => 2,
            Self::TupleFields(fields) => fields
                .iter()
                .map(|field| field.shape.lanes().max(usize::from(field.is_callable())))
                .sum(),
        }
    }

    fn normalized(mut self) -> Self {
        self.normalize();
        self
    }

    fn join_assign_in_lanes(&mut self, other: &Self, lanes: usize) {
        let every_lane_whole = || Self::TupleFields(vec![RuntimeDemand::whole(); lanes]);
        match (&*self, other) {
            (Self::Whole | Self::Projected(_), Self::TupleFields(_)) => *self = every_lane_whole(),
            (Self::TupleFields(_), Self::Whole | Self::Projected(_)) => {
                return self.join_assign(&every_lane_whole());
            }
            _ => {}
        }
        self.join_assign(other);
    }

    fn join_assign(&mut self, other: &Self) {
        match (&mut *self, other) {
            (_, Self::Ignore) => self.normalize(),
            (Self::Matched, _) => {}
            (_, Self::Matched) => *self = Self::Matched,
            (Self::Whole, _) => {}
            (Self::Ignore, _) => *self = other.clone().normalized(),
            (_, Self::Whole) => *self = Self::Whole,
            (Self::Projected(left), Self::Projected(right)) if left == right => {}
            (Self::Projected(_), _) | (_, Self::Projected(_)) => *self = Self::Whole,
            (Self::TupleFields(left), Self::TupleFields(right)) => {
                left.resize_with(left.len().max(right.len()), RuntimeDemand::ignore);
                for (left, right) in left.iter_mut().zip(right) {
                    left.join_assign(right);
                }
                self.normalize();
            }
        }
    }
}

/// The runtime demand on one semantic value: the **product** of an independent
/// data-shape axis and a callable-usage axis.
///
/// The two axes never share a representation, so coarsening the shape to `Whole`
/// cannot erase callable obligations, and accumulating callable obligations
/// cannot disturb the shape. This is what makes the join monotone — there is no
/// arm where one axis collapses the other, so callable surfaces, `opaque`, and
/// `escape` only ever grow.
///
/// That holds at every depth, because a field's demand is a `RuntimeDemand` of
/// its own and the shape join reaches it field by field. A callable sitting in
/// a tuple field keeps its axis however coarsely the tuple around it is read.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct RuntimeDemand {
    pub shape: ShapeDemand,
    pub callable: CallableDemand,
}

impl RuntimeDemand {
    /// The bottom demand: no data shape needed, never used as a callable.
    pub fn ignore() -> Self {
        Self::default()
    }

    /// The whole data representation, with no callable obligation. A callable
    /// value reaching a `whole` consumer escapes first-class — but that escape
    /// is recorded explicitly on the callable axis at the boundary (see
    /// `CallableDemand::escaped`), never inferred from `shape` being `Whole`.
    pub fn whole() -> Self {
        Self {
            shape: ShapeDemand::Whole,
            callable: CallableDemand::default(),
        }
    }

    /// This demand as a caller or a dispatch sees it. The property an extern
    /// reads of a clause's parameter is known only to the clause that applies
    /// the extern; anything that hands the value on, to a function or to a
    /// dispatch, hands it whole.
    pub fn handed_on(mut self) -> Self {
        if matches!(self.shape, ShapeDemand::Projected(_)) {
            self.shape = ShapeDemand::Whole;
        }
        self
    }

    /// One property of the value, which an extern that declares `projects:`
    /// reads, and nothing else of it.
    pub fn projected(property: ProjectedProperty) -> Self {
        Self {
            shape: ShapeDemand::Projected(property),
            callable: CallableDemand::default(),
        }
    }

    /// A binary that a match takes apart: the whole value where something
    /// needs it, and a source and a position everywhere else.
    pub fn matched() -> Self {
        Self {
            shape: ShapeDemand::Matched,
            callable: CallableDemand::default(),
        }
    }

    pub(crate) fn for_executable_need(need: ExecutableNeed) -> Self {
        match need {
            ExecutableNeed::Value => Self::whole(),
            ExecutableNeed::TupleFields(arity) => Self::tuple_fields(vec![Self::whole(); arity]),
            // The result is written into a field instead of returned.
            ExecutableNeed::Into(_) => Self::ignore(),
        }
    }

    pub fn tuple_fields(fields: Vec<RuntimeDemand>) -> Self {
        Self {
            shape: ShapeDemand::TupleFields(fields).normalized(),
            callable: CallableDemand::default(),
        }
    }

    pub fn callable(demand: CallableDemand) -> Self {
        Self {
            shape: ShapeDemand::Ignore,
            callable: demand,
        }
    }

    pub fn is_ignore(&self) -> bool {
        self.shape.is_ignore() && self.callable.is_empty()
    }

    /// Whether this demand carries a callable obligation — its callable axis is
    /// non-empty. The callable axis is populated only for values used as
    /// callables, so consumers that lower a callable lane branch on this and
    /// read `self.callable`, otherwise they read `self.shape`.
    pub fn is_callable(&self) -> bool {
        !self.callable.is_empty()
    }

    /// What a tuple built to meet this demand asks of each of its `arity`
    /// items, or `None` when it asks nothing of the tuple at all. A callable
    /// demand asks for the tuple as a value, to call it rather than to read
    /// fields out of it, so every item is needed whole. An item whose field is
    /// ignored is not read after the tuple is built: it is neither kept live
    /// for the construction nor given a lane in the tuple's layout.
    pub fn of_tuple_items(&self, arity: usize) -> Option<Vec<RuntimeDemand>> {
        if self.is_callable() {
            Some(vec![RuntimeDemand::whole(); arity])
        } else {
            self.shape.field_prefix(arity)
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        let mut joined = self.clone();
        joined.join_assign(other);
        joined
    }

    pub fn join_assign(&mut self, other: &Self) {
        self.shape.join_assign(&other.shape);
        self.callable.join_assign(&other.callable);
    }

    /// [`Self::join_assign`] on a value that travels in `lanes` lanes when
    /// its fields are read. A whole use -- returning the value, say -- needs
    /// every field, so beside a reading of some fields it asks for every lane
    /// whole, and the value still travels in lanes.
    pub(crate) fn join_assign_in_lanes(&mut self, other: &Self, lanes: usize) {
        self.shape.join_assign_in_lanes(&other.shape, lanes);
        self.callable.join_assign(&other.callable);
    }

    /// [`Self::join_assign`], answering whether this demand became a different
    /// one.
    pub(crate) fn widen_by(&mut self, other: &Self) -> bool {
        let joined = self.join(other);
        let changed = joined != *self;
        if changed {
            *self = joined;
        }
        changed
    }

    /// Ground this demand's callable dispatch surfaces (and those of any tuple
    /// fields) to the concrete runtime shapes, dropping phantom polymorphic
    /// templates when the same carried demand already names a concrete
    /// instantiation. See
    /// [`ground_dispatch_surfaces`].
    pub(crate) fn ground_callable_surfaces(&mut self, types: &Types) {
        if !self.callable.unnamed.is_empty() {
            self.callable.unnamed = ground_dispatch_surfaces(types, std::mem::take(&mut self.callable.unnamed));
        }
        if let ShapeDemand::TupleFields(fields) = &mut self.shape {
            for field in fields {
                field.ground_callable_surfaces(types);
            }
        }
    }
}

/// Upstream callable-flow evidence for one local callable producer.
///
/// Transport may project these facts, but it must not rediscover them from
/// callable type or lowered callsites.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableFlowFact {
    pub function: FunctionId,
    pub captures: Box<[ValueId]>,
    pub direct_surfaces: BTreeSet<CallableSurface>,
    pub first_class_surfaces: BTreeSet<CallableSurface>,
    pub direct_edges: Vec<CallableFlowEdge>,
    pub first_class_edges: Vec<CallableFlowEdge>,
    pub opaque: bool,
    pub escape: bool,
    pub resolutions: Vec<ExecutableKey>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableFlowEdge {
    pub surface: CallableSurface,
    pub resolution: ExecutableKey,
    pub capture_semantic_inputs: Box<[usize]>,
    pub surface_semantic_inputs: Box<[usize]>,
}

/// One authoritative activation-input row projected into the callable frame:
/// addressed captures followed by the standalone addressed call surface.
/// Runtime-demand formulas compare these immutable identities; they never
/// re-address activation evidence in the shared type world.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableActivationInput {
    pub captures: Vec<Ty>,
    pub surface: CallableSurface,
    /// Whether each capture is invoked with this callable's own parameters.
    pub capture_called_with_own_surface: Box<[bool]>,
}

/// Canonical type-bearing inputs settled before RuntimeDemand runs.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct RuntimeDemandTypeInputs {
    pub(crate) any: Ty,
    pub(crate) destination: Ty,
    pub(crate) surfaces: HashMap<Vec<Ty>, CallableSurface>,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct RuntimeDemandTypeProjection {
    pub(crate) boundary: RuntimeDemand,
    pub(crate) dispatch: RuntimeDemand,
    /// Whether a value of this type can be something other than a callable.
    /// A callable at such a position has to be told apart from the rest, so
    /// it travels boxed.
    pub(crate) admits_non_callable: bool,
    /// The lanes a value of this type can travel in.
    pub(crate) lanes: Lanes,
}

/// The lanes a value of a type can travel in, each named by its type, in
/// order.
#[derive(Debug, Clone, PartialEq, Default)]
pub(crate) enum Lanes {
    /// No lanes: the value travels as one built value.
    #[default]
    None,
    /// The fields of a type whose values are all tuples of one arity.
    Tuple(Vec<Ty>),
    /// A union of tagged tuples and bare atoms ([`Types::lane_union`]): the
    /// tag, then each field position of its widest member.
    Union(Vec<Ty>),
}

impl Lanes {
    pub(crate) fn tys(&self) -> &[Ty] {
        match self {
            Self::None => &[],
            Self::Tuple(tys) | Self::Union(tys) => tys,
        }
    }
}

impl RuntimeDemandTypeInputs {
    pub(crate) fn new(any: Ty, destination: Ty) -> Self {
        Self {
            any,
            destination,
            surfaces: HashMap::default(),
        }
    }

    pub(crate) fn surface(&self, inputs: &[Ty]) -> CallableSurface {
        self.surfaces
            .get(inputs)
            .unwrap_or_else(|| panic!("settled executable facts omitted callable surface for {inputs:?}"))
            .clone()
    }
}

/// Resolve callable `surfaces` to the ground runtime dispatch shapes the program
/// actually invokes, drawing concrete instantiations from the same producer
/// flow's `ground_source`.
///
/// A callable surface that publishes a transport boundary names a runtime
/// dispatch site, so it must be ground. When a callable escapes through a
/// generic parameter slot (e.g. `Enum.reduce`'s reducer) analysis collects both
/// the polymorphic template that slot is typed at and the concrete surfaces a
/// real call instantiates it to. The template is not a distinct dispatch site;
/// the same flow's concrete surface is what the runtime invokes. Keeping both
/// mints a phantom boundary that collapses onto the concrete surface after type
/// erasure and forces an impossible multi-boundary publication in native (one
/// boxed value has exactly one entry).
///
/// So where any surface in the set is ground, only the ground ones are
/// published. A callable with none is a genuinely polymorphic escape, and its
/// templates are the only surfaces it is published at.
///
/// The set must already hold every surface the callable is entered at. A
/// surface is never filled in from some other call, whose argument types say
/// nothing about this one's.
pub(crate) fn ground_dispatch_surfaces(
    types: &Types,
    surfaces: BTreeSet<CallableSurface>,
) -> BTreeSet<CallableSurface> {
    let is_ground = |surface: &CallableSurface| !types.key_has_open_vars(&surface.inputs);
    if !surfaces.iter().any(is_ground) {
        return surfaces;
    }
    surfaces.into_iter().filter(is_ground).collect()
}

/// The full runtime-demand projection for one analyzed executable.
#[cfg_attr(test, derive(Clone))]
#[derive(Debug, PartialEq, Eq)]
pub struct ExecutableRuntimeDemand {
    pub callable_activation_inputs: Vec<CallableActivationInput>,
    pub return_demand: RuntimeDemand,
    pub input_demands: Vec<RuntimeDemand>,
    /// What the executable needs of each value: every read of it, including what
    /// a clause's dispatch reads of a clause parameter to make the arguments
    /// the clause is handed. Layouts are chosen from it.
    pub value_demands: ValueMap<RuntimeDemand>,
    /// What each clause body itself reads of its own parameter, without the
    /// dispatch's reads that `value_demands` also holds. A parameter the body
    /// never reads has none, and the clause is entered without it.
    pub clause_param_reads: HashMap<ValueId, RuntimeDemand>,
    pub entry_capture_demands: HashMap<ControlEntryId, Vec<RuntimeDemand>>,
    pub call_arg_demands: HashMap<CallSiteId, Vec<RuntimeDemand>>,
    pub callable_flows: ValueMap<CallableFlowFact>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct TargetDemandContribution {
    pub(crate) return_demand: Option<RuntimeDemand>,
}

impl JoinContribution for TargetDemandContribution {
    type Ctx = Types;

    fn bottom() -> Self {
        Self::default()
    }

    fn join_assign(&mut self, other: &Self, _ctx: &mut Types) -> bool {
        let mut changed = false;
        if let Some(other_return) = &other.return_demand {
            match &mut self.return_demand {
                Some(current) => changed |= current.widen_by(other_return),
                None => {
                    self.return_demand = Some(other_return.clone());
                    changed = true;
                }
            }
        }
        changed
    }
}

pub(crate) type RuntimeDemandInputMap<P> = ContributionMap<ExecutableKey, P, TargetDemandContribution>;

impl ExecutableRuntimeDemand {
    /// No demand yet on anything of a body that mints `value_count` values.
    pub(crate) fn for_values(value_count: usize) -> Self {
        Self {
            callable_activation_inputs: Vec::new(),
            return_demand: RuntimeDemand::default(),
            input_demands: Vec::new(),
            value_demands: ValueMap::for_values(value_count),
            clause_param_reads: HashMap::default(),
            entry_capture_demands: HashMap::default(),
            call_arg_demands: HashMap::default(),
            callable_flows: ValueMap::for_values(value_count),
        }
    }

    /// Ground every callable dispatch surface this demand carries to the concrete
    /// runtime shapes the program invokes. A boundary published from a surface is
    /// a runtime dispatch site, so a phantom polymorphic template that a grounded
    /// sibling already covers must not survive into representation. The
    /// `callable_flows` are grounded at construction (against their direct
    /// surfaces); this settles the remaining axes a consumer publishes from.
    pub(crate) fn ground_callable_surfaces(&mut self, types: &Types) {
        self.return_demand.ground_callable_surfaces(types);
        for demand in &mut self.input_demands {
            demand.ground_callable_surfaces(types);
        }
        for demand in self.value_demands.values_mut() {
            demand.ground_callable_surfaces(types);
        }
        for demand in self.clause_param_reads.values_mut() {
            demand.ground_callable_surfaces(types);
        }
        for demands in self.entry_capture_demands.values_mut() {
            for demand in demands {
                demand.ground_callable_surfaces(types);
            }
        }
        for demands in self.call_arg_demands.values_mut() {
            for demand in demands {
                demand.ground_callable_surfaces(types);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryReachability {
    clauses: Vec<u32>,
}

impl EntryReachability {
    /// Reachability is a SET: clauses union across the correlated input rows
    /// an activation collects, so which row arrived first is schedule, not
    /// meaning. The stored order is therefore the clauses' own identity —
    /// `body_id`, minted in source order by `jobs::dispatch::entry_source_patterns`
    /// and required to ascend with source priority by the dispatch planner —
    /// which leaves the fact, and every artifact materialized from it,
    /// schedule-independent (fz-kdt.91).
    pub fn new(mut clauses: Vec<u32>) -> Self {
        clauses.sort_unstable();
        clauses.dedup();
        Self { clauses }
    }

    pub fn clauses(&self) -> &[u32] {
        &self.clauses
    }
}

/// What one reachable clause of an activation answers, as far as its walk
/// knows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClauseOutcome {
    /// The clause gives a value.
    Answers,
    /// The clause is proven to give none: it never returns, or what it
    /// returns is `none`.
    Silent,
    /// The clause has given no value so far, and one of its paths is still
    /// open: whether it gives one waits on an answer nobody has yet.
    Open,
}

impl ClauseOutcome {
    /// What a clause whose paths answered `result` gives. A path with no value
    /// that is still open is not proof that none will come.
    pub fn of(result: PathResult, types: &Types) -> Self {
        match result {
            PathResult::Value(ty) | PathResult::ValueSoFar(ty, _) if !types.is_empty(&ty) => Self::Answers,
            PathResult::Value(_) | PathResult::NeverReturns(_) => Self::Silent,
            PathResult::Unknown(_) | PathResult::ValueSoFar(..) => Self::Open,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Answers => "answers",
            Self::Silent => "silent",
            Self::Open => "open",
        }
    }

    /// What a clause reached by several input rows gives: a value from any row
    /// answers, and otherwise any row still open leaves it open.
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Answers, _) | (_, Self::Answers) => Self::Answers,
            (Self::Open, _) | (_, Self::Open) => Self::Open,
            (Self::Silent, Self::Silent) => Self::Silent,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationAnalysis {
    /// Correlated rows already read by the activation analysis.
    pub input_rows: Vec<Rc<[Ty]>>,
    pub entry_reachability: EntryReachability,
    /// What each reachable clause answers.
    pub clause_outcomes: BTreeMap<u32, ClauseOutcome>,
    /// The dispatch plans these inputs leave.
    pub(crate) trimmed: TrimmedPlans,
    pub reachable_entries: Vec<ControlEntryId>,
    /// Tail entries whose direct call was explicitly proved unreachable by
    /// source analysis, even though the generated dispatch can name them.
    pub unreachable_call_tails: Vec<ControlEntryId>,
    /// The callsites this analysis resolved, and no others. A callsite it did
    /// not resolve may keep the targets an earlier one named, whose returns
    /// nobody asked for again, so settled code is made from this list and not
    /// from every summary there is.
    pub callsites: Vec<CallSiteId>,
    /// The callsites it reached and learned nothing of: they name no target,
    /// and what they answer is unknown.
    pub unanswered_callsites: Vec<CallSiteId>,
    pub value_types: ValueMap<Ty>,
}

impl ActivationAnalysis {
    /// What the reachable clauses other than `clause` give together.
    pub fn outcome_without(&self, clause: u32) -> ClauseOutcome {
        self.clause_outcomes
            .iter()
            .filter(|(other, _)| **other != clause)
            .fold(ClauseOutcome::Silent, |joined, (_, outcome)| joined.join(*outcome))
    }
}

/// The dispatch plans an activation's inputs leave, which are the plans it
/// runs: one for its entry dispatch, and one for each `case` it reaches. A
/// plan its types narrow nothing in is the shared plan itself.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct TrimmedPlans {
    /// `None` only for a hand-built analysis that ran no entry dispatch.
    pub(crate) entry: Option<Rc<PatternDispatchPlan<Ty>>>,
    pub(crate) cases: BTreeMap<ControlEntryId, Rc<PatternDispatchPlan<Ty>>>,
    /// How many questions the types answered, over the entry and the cases.
    pub(crate) trimmed_tests: usize,
    /// How many of those plans no longer have a decision that ends with no
    /// outcome.
    pub(crate) removed_fails: usize,
}

impl ActivationAnalysis {
    /// The entries control reaches: each the walk answered, and the entry of
    /// each clause the dispatch reaches.
    pub(crate) fn reached_entries(&self, clauses: &[super::body::LoweredClause]) -> Vec<ControlEntryId> {
        reached_entries(&self.reachable_entries, &self.entry_reachability, clauses)
    }

    /// Whether some decision of the entry dispatch ends with no clause.
    pub fn fail_reachable(&self) -> bool {
        self.trimmed.entry.as_ref().is_some_and(|plan| plan.can_fail())
    }
}

/// The entries control reaches, sorted: `walked`, and the entry of each
/// clause `reachability` reaches.
pub(crate) fn reached_entries(
    walked: &[ControlEntryId],
    reachability: &EntryReachability,
    clauses: &[super::body::LoweredClause],
) -> Vec<ControlEntryId> {
    let mut entries = walked.to_vec();
    entries.extend(
        reachability
            .clauses()
            .iter()
            .map(|clause| clauses[*clause as usize].entry),
    );
    entries.sort_by_key(|entry| entry.as_u32());
    entries.dedup();
    entries
}

impl TrimmedPlans {
    pub(crate) fn of(types: &Types, entry: ReachedEdges, cases: BTreeMap<ControlEntryId, ReachedEdges>) -> Self {
        let mut plans = Self::default();
        plans.entry = Some(plans.trim(types, &entry));
        plans.cases = cases
            .into_iter()
            .map(|(entry, reached)| (entry, plans.trim(types, &reached)))
            .collect();
        plans
    }

    fn trim(&mut self, types: &Types, reached: &ReachedEdges) -> Rc<PatternDispatchPlan<Ty>> {
        let shared = reached.shared();
        let trimmed = reached.trimmed(types);
        if !Rc::ptr_eq(shared, &trimmed) {
            self.trimmed_tests += shared.graph.test_count() - trimmed.graph.test_count();
            self.removed_fails += usize::from(shared.can_fail() && !trimmed.can_fail());
        }
        trimmed
    }
}

pub(crate) struct GuardedReturnChanges {
    pub(crate) whole: bool,
    pub(crate) rows: Vec<(Rc<[Ty]>, bool)>,
}

pub(crate) enum ReturnEvidence {
    Whole(PathResult),
    Guarded(Vec<(Rc<[Ty]>, PathResult)>),
}

#[derive(Debug, Clone)]
pub struct ActivationSlot {
    first_submission: Option<SourceOwner>,
    /// The last answer published for every row at once, `None` before there is
    /// one. Beside a guarded partition only a value stands here: what earlier
    /// answers and retired rows add to the rows below.
    return_base: Option<PathResult>,
    /// The join of the base and the guarded rows, once something asked for it.
    whole_return: Option<PathResult>,
    whole_observed: bool,
    guarded_returns: Vec<(Rc<[Ty]>, PathResult)>,
    analysis: Option<ActivationAnalysis>,
}

#[derive(Debug, Default)]
pub struct ActivationMap {
    submission: Option<SourceOwner>,
    slots: HashMap<ActivationKey, ActivationSlot>,
    /// The activations whose open paths are proven never to answer more. A proof
    /// covers every activation whose answer and calls it stands on, so it stands
    /// until one of those is analysed again.
    proven_closed: HashSet<ActivationKey>,
}

impl SemanticOrd<Types> for ActivationKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> Ordering {
        self.root
            .cmp(&other.root)
            .then_with(|| types.cmp_function(self.function.into(), other.function.into()))
            .then_with(|| types.cmp_activation_ty(self.arrow, other.arrow))
            .then_with(|| cmp_cycle_seat(types, self.seat, other.seat))
    }
}

impl SemanticOrd<Types> for FunctionId {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> Ordering {
        types.cmp_function((*self).into(), (*other).into())
    }
}

impl SemanticOrd<Types> for CallSiteKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> Ordering {
        self.activation
            .semantic_cmp(&other.activation, types)
            .then_with(|| self.callsite.cmp(&other.callsite))
    }
}

impl SemanticOrd<Types> for ExecutableKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> Ordering {
        self.activation
            .semantic_cmp(&other.activation, types)
            .then_with(|| self.need.cmp(&other.need))
    }
}

/// A value that composes by monotone join within a context. The contribution
/// store joins every publisher's entry for one key into a single aggregate;
/// `Ctx` carries whatever the join needs — the type store for input vectors,
/// nothing for runtime demand.
pub trait JoinContribution: Clone + PartialEq {
    type Ctx;
    /// The join is an exact set union: its result is the same whatever order
    /// contributions arrive in and however they are grouped, so a contribution
    /// that grows extends the aggregate in place instead of re-folding every
    /// contributor in publisher order.
    const EXACT: bool = false;
    /// The empty aggregate: the join of zero contributors (lattice bottom).
    fn bottom() -> Self;
    /// Monotone join: `self ⊔= other`. Answers whether `self` changed, so a
    /// store never recomputes from an entry that stood still.
    fn join_assign(&mut self, other: &Self, ctx: &mut Self::Ctx) -> bool;
    /// The join of every value, in the order given: `bottom` joined with each.
    /// A join that can fold many values more cheaply than one at a time
    /// overrides it.
    fn join_all<'a>(ctx: &mut Self::Ctx, values: impl Iterator<Item = &'a Self>) -> Self
    where
        Self: 'a,
    {
        let mut joined = Self::bottom();
        for value in values {
            joined.join_assign(value, ctx);
        }
        joined
    }
    /// Semantic equality for scheduler dirtiness. Some joins preserve a stable
    /// representative even when equivalent type handles differ.
    fn equivalent(&self, other: &Self, _ctx: &Self::Ctx) -> bool {
        self == other
    }
}

/// One key's per-publisher contributions and their joined aggregate.
#[derive(Debug, Clone)]
struct ContributionSlot<P, V> {
    /// Held in publisher semantic order, so folding them in order is
    /// deterministic by construction and a publisher is found by bisection.
    contributors: Vec<(P, V)>,
    joined: V,
    /// How many contributors ask from outside the key's group, in a grouped
    /// store; unused otherwise.
    outside: usize,
}

/// A multi-publisher contribution store: each key's value is the join over
/// every publisher's contribution. `ActivationInputMap` is its instance.
///
/// The store does NOT own a per-publisher output-key index. The scheduler's
/// work graph already tracks every job's published facts under the identical
/// accumulate-on-extend / replace-on-conclude rule, so it is the single source
/// of truth for a publisher's frontier; `conclude` takes that frontier as
/// `previous_output_keys`.
pub struct ContributionMap<K, P, V> {
    slots: HashMap<K, ContributionSlot<P, V>>,
    /// In a grouped store, whether a publisher contributes to a key from
    /// inside the key's own group. Such contributions cannot make a group's
    /// standing: only one from outside can. So a key's slot also moves when
    /// its first outside contributor arrives or its last one leaves, and, while
    /// it has none, when an inside contributor arrives or leaves.
    from_inside: Option<fn(&K, &P) -> bool>,
}

impl<P, V> ContributionSlot<P, V> {
    /// Counts `publisher` arriving (or leaving) and answers whether that moves
    /// the slot in a grouped store: an outside contributor when it is the
    /// first to arrive or the last to leave, an inside one while no outside
    /// contributor stands (once one does, the key's standing does not rest on
    /// its inside contributors).
    fn membership_moves<K>(
        &mut self,
        from_inside: Option<fn(&K, &P) -> bool>,
        key: &K,
        publisher: &P,
        arrives: bool,
    ) -> bool {
        let Some(from_inside) = from_inside else {
            return false;
        };
        if from_inside(key, publisher) {
            return self.outside == 0;
        }
        if arrives {
            self.outside += 1;
            self.outside == 1
        } else {
            self.outside -= 1;
            self.outside == 0
        }
    }
}

impl<K, P, V> Default for ContributionMap<K, P, V> {
    fn default() -> Self {
        Self {
            slots: HashMap::default(),
            from_inside: None,
        }
    }
}

/// A conclusion/extension's effect: the publisher's new output-key frontier,
/// the keys whose joined aggregate moved, and how many keys had every
/// contributor folded again to find out.
#[derive(Debug)]
pub struct ContributionReplace<K> {
    pub output_keys: HashSet<K>,
    pub changed_keys: HashSet<K>,
    pub refolds: u64,
}

impl<K> Default for ContributionReplace<K> {
    fn default() -> Self {
        Self {
            output_keys: HashSet::default(),
            changed_keys: HashSet::default(),
            refolds: 0,
        }
    }
}

/// The activation-input contribution store: per-publisher correlated input
/// rows, joined as a canonical antichain of alternatives (fz-9i4.7.10.2).
pub type ActivationInputMap<P> = ContributionMap<ActivationKey, P, ActivationInputAlternatives>;

/// Maximum number of rows analyzed at an activation. When exact factoring
/// cannot fit the members within this budget, analysis uses the column-wise join.
pub const ACTIVATION_INPUT_ROW_BUDGET: usize = 8;

/// One correlated publication of an activation's inputs: these columns arrived
/// together from one call analysis and may only be read together. A row is
/// never synthesized by mixing columns of different rows — that Cartesian
/// combination is exactly what this type exists to make unrepresentable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationInputRow {
    columns: Vec<Ty>,
    /// What each column's value admitted where its caller passed it, before any
    /// clause head, guard or arm of the caller's own narrowed it. The row's
    /// `columns` are what the callee is typed at; `entry` is what the callers
    /// of this row stood to send. Rows that merge join their entries, so it
    /// only grows. It is judged, never keyed: the two rows of one function
    /// that differ only here are one row.
    entry: Vec<MapReach>,
}

impl ActivationInputRow {
    pub fn new(columns: Vec<Ty>, entry: Vec<MapReach>) -> Self {
        debug_assert_eq!(columns.len(), entry.len());
        Self { columns, entry }
    }

    pub fn columns(&self) -> &[Ty] {
        &self.columns
    }

    pub(crate) fn entry(&self) -> &[MapReach] {
        &self.entry
    }

    /// Takes in the entry of a row this one stands for. Answers whether it
    /// grew.
    fn absorb_entry(&mut self, other: &[MapReach]) -> bool {
        join_reach_rows(&mut self.entry, other)
    }
}

/// One caller's contribution to an activation's inputs: the columns it types
/// and, per column, what the caller passed before narrowing it. A column with
/// no `passed` entry was passed as typed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationInput {
    pub columns: Vec<Ty>,
    /// The submitting call is internal to a proved bounded input cycle.
    pub bounded: bool,
    pub passed: Vec<MapReach>,
    /// Positions whose source operand is a literal at every contributing site.
    pub(super) literals: smallvec::SmallVec<[usize; 2]>,
}

impl ActivationInput {
    /// Capture entry evidence before canonicalization changes the column types.
    pub(super) fn record_entry_reach(&mut self, types: &Types) {
        self.passed.resize(self.columns.len(), MapReach::NONE);
        for (entry, column) in self.passed.iter_mut().zip(&self.columns) {
            *entry = entry.join(MapReach::of(types, column));
        }
    }
}

impl From<Vec<Ty>> for ActivationInput {
    fn from(columns: Vec<Ty>) -> Self {
        Self {
            columns,
            passed: Vec::new(),
            literals: smallvec::SmallVec::new(),
            bounded: false,
        }
    }
}

/// A finite canonical antichain of correlated input rows, plus the derived
/// column-wise joined projection.
///
/// The `members` are the antichain of every row contributed; the rows are
/// derived from them. Above `ACTIVATION_INPUT_ROW_BUDGET`, analysis reads
/// exact factored products when they fit the budget, or the single joined row.
/// The `joined` projection exists for consumers whose question is genuinely
/// uncorrelated — per-column transport typing after semantic decisions — and
/// is maintained at the single write point (`rebuild`), where the type store
/// is at hand, so reads stay borrow-free.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActivationInputAlternatives {
    /// The antichain of every row contributed. Never truncated, so the
    /// budget decision is a function of the contribution set.
    members: Vec<ActivationInputRow>,
    budgeted: Option<BudgetedInputRows>,
    joined: Vec<Ty>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum BudgetedInputRows {
    Factored(Vec<ActivationInputRow>),
    Widened(ActivationInputRow),
}

impl ActivationInputAlternatives {
    pub fn from_row(row: ActivationInputRow) -> Self {
        Self {
            joined: row.columns.clone(),
            members: vec![row],
            budgeted: None,
        }
    }

    pub(crate) fn collapsed_members(&self) -> Option<&[ActivationInputRow]> {
        match self.budgeted {
            Some(BudgetedInputRows::Widened(_)) => Some(&self.members),
            _ => None,
        }
    }

    /// The correlated products analyzed one at a time.
    pub fn rows(&self) -> &[ActivationInputRow] {
        match &self.budgeted {
            Some(BudgetedInputRows::Factored(rows)) => rows,
            Some(BudgetedInputRows::Widened(row)) => std::slice::from_ref(row),
            None => &self.members,
        }
    }

    /// The column-wise joined projection: each column is the union of that
    /// column across every row. Correlation-blind by construction — only
    /// consumers whose question is genuinely per-column may read it.
    pub fn joined(&self) -> &[Ty] {
        &self.joined
    }

    /// Alternate recursive calls can grow the same input under different constructors.
    /// With all sibling inputs and entry evidence fixed, their union is the
    /// complete step of one equation. Folding the alternatives separately
    /// instead gives each constructor its own partial recursion.
    pub(super) fn fold_joint_step<'a>(
        &self,
        types: &mut Types,
        mut offers: impl Iterator<Item = &'a ActivationInput> + Clone,
    ) -> Option<(usize, Ty)> {
        let mut distinct = offers.clone();
        let first = distinct.next()?;
        let other = distinct.find(|row| row.columns != first.columns)?;
        let slot = first.columns.iter().zip(&other.columns).position(|(a, b)| a != b)?;
        let same_context = |columns: &[Ty], entry: &[MapReach]| {
            first.passed == entry
                && first.columns[..slot] == columns[..slot]
                && first.columns[slot + 1..] == columns[slot + 1..]
        };
        if !offers
            .clone()
            .all(|row| !row.literals.contains(&slot) && same_context(&row.columns, &row.passed))
            || !self.members.iter().all(|row| same_context(row.columns(), row.entry()))
        {
            return None;
        }
        let step = offers
            .clone()
            .map(|row| row.columns[slot])
            .reduce(|a, b| types.union(a, b))?;
        let folded = types.fold_joint_input(self.joined[slot], step)?;
        offers
            .all(|row| types.row_column_dominates(&row.columns[slot], &folded))
            .then_some((slot, folded))
    }

    pub fn push_row(&mut self, types: &mut Types, row: ActivationInputRow) {
        self.insert_row(types, row);
        self.rebuild(types);
    }

    /// Insert one alternative. A covering row takes over the incoming row's
    /// entry evidence. If the new row covers standing rows it replaces them
    /// and takes their entry evidence. Both directions use the same relation,
    /// including when the two rows have equivalent runtime value types.
    fn insert_row(&mut self, types: &mut Types, row: ActivationInputRow) -> bool {
        if !self.members.is_empty() {
            assert_eq!(
                self.members[0].columns.len(),
                row.columns.len(),
                "one activation input fact cannot receive differing arities from one publisher",
            );
        }
        // A row that is not inserted still stands for its callers: the row
        // that covers it takes in its entry, so no caller's passed type is
        // lost to the antichain, and a change of entry is a change.
        let mut row = row;
        if let Some(standing) = self
            .members
            .iter_mut()
            .find(|standing| types.row_dominates(&row.columns, &standing.columns))
        {
            return standing.absorb_entry(&row.entry);
        }
        self.members.retain(|standing| {
            let dominated = types.row_dominates(&standing.columns, &row.columns);
            if dominated {
                row.absorb_entry(&standing.entry);
            }
            !dominated
        });
        if let Some((index, fused, entry)) = self.fusion_with(types, &row) {
            self.members.remove(index);
            self.insert_row(types, ActivationInputRow::new(fused, entry));
            return true;
        }
        self.members.push(row);
        true
    }

    /// Find the standing row that can fuse with `row` at one list coordinate.
    /// Empty and nonempty accumulator rows can fuse, as can list alternatives
    /// with matching element and terminator types when both rows have the
    /// same siblings and passed-value evidence.
    fn fusion_with(&self, types: &mut Types, row: &ActivationInputRow) -> Option<(usize, Vec<Ty>, Vec<MapReach>)> {
        self.members.iter().enumerate().find_map(|(index, standing)| {
            let same_entry = row.entry == standing.entry;
            let fused = types
                .fuse_list_rows(&row.columns, &standing.columns, same_entry)
                .or_else(|| types.fuse_list_rows(&standing.columns, &row.columns, same_entry))?;
            let mut entry = standing.entry.clone();
            join_reach_rows(&mut entry, &row.entry);
            Some((index, fused, entry))
        })
    }

    /// Restore the row-set form: surviving incomparable rows in the type
    /// store's semantic order, the budget widening applied, and the joined
    /// projection recomputed.
    fn rebuild(&mut self, types: &mut Types) {
        self.members
            .sort_by(|left, right| types.cmp_activation_tys(&left.columns, &right.columns));
        let mut joined = Vec::new();
        for row in &self.members {
            joined.join_assign(&row.columns, types);
        }
        self.joined = joined;
        if self.members.len() <= ACTIVATION_INPUT_ROW_BUDGET {
            self.budgeted = None;
            return;
        }
        if let Some(rows) = self.factor_within_budget(types) {
            self.budgeted = Some(BudgetedInputRows::Factored(rows));
            return;
        }
        if !matches!(self.budgeted, Some(BudgetedInputRows::Widened(_))) {
            types.note_activation_input_collapse();
        }
        let mut entry = self.members[0].entry.clone();
        for row in &self.members[1..] {
            join_reach_rows(&mut entry, &row.entry);
        }
        self.budgeted = Some(BudgetedInputRows::Widened(ActivationInputRow::new(
            self.joined.clone(),
            entry,
        )));
    }

    /// Factor a coordinate only when the other columns and entry evidence
    /// agree within each cohort, and a common sibling separates the cohorts.
    fn factor_within_budget(&self, types: &mut Types) -> Option<Vec<ActivationInputRow>> {
        (0..self.joined.len())
            .filter_map(|column| self.factor_at(types, column))
            .min_by_key(Vec::len)
    }

    fn factor_at(&self, types: &mut Types, column: usize) -> Option<Vec<ActivationInputRow>> {
        let mut groups = Vec::<Vec<&ActivationInputRow>>::new();
        let mut by_siblings = HashMap::default();
        for row in &self.members {
            let key = (&row.columns[..column], &row.columns[column + 1..], &row.entry);
            let group = *by_siblings.entry(key).or_insert(groups.len());
            if group == groups.len() {
                groups.push(Vec::new());
            }
            groups[group].push(row);
        }
        if groups.len() < 2 || groups.len() > ACTIVATION_INPUT_ROW_BUDGET {
            return None;
        }
        let separated = (0..self.joined.len()).filter(|&axis| axis != column).any(|axis| {
            groups.iter().enumerate().all(|(index, left)| {
                groups[..index].iter().all(|right| {
                    let left = left[0].columns();
                    let right = right[0].columns();
                    types.is_disjoint(&left[axis], &right[axis])
                        || (left[..column] == right[..column] && left[column + 1..] == right[column + 1..])
                })
            })
        });
        if !separated {
            return None;
        }
        let mut rows = Vec::with_capacity(groups.len());
        for group in groups {
            if group.len() > 1
                && let Some(joined) = types.exact_ground_union(group.iter().map(|row| row.columns[column]))
            {
                let mut row = group[0].clone();
                row.columns[column] = joined;
                rows.push(row);
            } else {
                rows.extend(group.into_iter().cloned());
            }
            if rows.len() > ACTIVATION_INPUT_ROW_BUDGET {
                return None;
            }
        }
        Some(rows)
    }
}

impl JoinContribution for ActivationInputAlternatives {
    type Ctx = Types;

    fn bottom() -> Self {
        Self {
            members: Vec::new(),
            budgeted: None,
            joined: Vec::new(),
        }
    }

    /// Antichain union. Rows never cross-pollinate columns; the join is row
    /// insertion under `insert_row`'s equivalence and dominance judgements,
    /// then one canonical rebuild when a row went in.
    fn join_assign(&mut self, other: &Self, types: &mut Types) -> bool {
        if self.members.is_empty() {
            self.clone_from(other);
            return !other.members.is_empty();
        }
        let mut changed = false;
        for row in &other.members {
            changed |= self.insert_row(types, row.clone());
        }
        if changed {
            self.rebuild(types);
        }
        changed
    }

    /// The same rows `join_assign` would settle on, rebuilt once at the end
    /// instead of after every value. The budget is applied by `rebuild` to the
    /// whole antichain, so batching cannot change which rows collapse.
    fn join_all<'a>(types: &mut Types, values: impl Iterator<Item = &'a Self>) -> Self {
        let mut joined = Self::bottom();
        let mut unsorted = false;
        for value in values {
            if joined.members.is_empty() {
                joined.clone_from(value);
                continue;
            }
            for row in &value.members {
                unsorted |= joined.insert_row(types, row.clone());
            }
        }
        if unsorted {
            joined.rebuild(types);
        }
        joined
    }

    fn equivalent(&self, other: &Self, types: &Types) -> bool {
        self.members.len() == other.members.len()
            && self.members.iter().zip(&other.members).all(|(left, right)| {
                left.entry == right.entry
                    && types.row_dominates(&left.columns, &right.columns)
                    && types.row_dominates(&right.columns, &left.columns)
            })
    }
}

/// What applying one entry to one key did.
#[derive(Default)]
pub(super) struct Applied {
    /// The key's joined aggregate moved.
    pub(super) moved: bool,
    /// Every contributor was folded again to find out.
    pub(super) refolded: bool,
}

/// One publisher's entry for a key in a conclusion's `next` map.
enum SlotEntry<V> {
    Upsert(V),
    Withdraw,
}

#[derive(Debug, Default)]
pub struct CallSiteMap {
    slots: HashMap<CallSiteKey, CallSiteAnswer>,
}

#[derive(Debug, Default)]
pub struct CallSiteTargetsMap {
    slots: HashMap<CallSiteKey, CallSiteMembership>,
}

impl ActivationMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn begin_submission(&mut self, owner: SourceOwner) {
        self.submission = Some(owner);
    }

    pub fn current_submission(&self) -> Option<SourceOwner> {
        self.submission
    }

    pub fn retained_from_prior_submission(&self, key: &ActivationKey) -> bool {
        self.get(key)
            .is_some_and(|slot| slot.first_submission != self.submission)
    }

    /// Whether a proof stands that no open path of `key` ever answers more.
    pub(crate) fn is_proven_closed(&self, key: &ActivationKey) -> bool {
        self.proven_closed.contains(key)
    }

    pub(crate) fn keep_proof(&mut self, closed: Vec<ActivationKey>) {
        self.proven_closed.extend(closed);
    }

    /// The answer and the calls of `key` are replaced. A proof stands on those
    /// of every activation it covers, and proofs stand on each other, so when
    /// one covers `key` none is kept.
    pub(crate) fn withdraw_proofs_about(&mut self, key: &ActivationKey) {
        if self.is_proven_closed(key) {
            self.proven_closed.clear();
        }
    }

    /// The slot of `key`, to define what it holds.
    fn slot(&mut self, key: &ActivationKey) -> &mut ActivationSlot {
        self.slots
            .entry(key.clone())
            .or_insert_with(|| ActivationSlot::new(self.submission))
    }

    pub fn retire(&mut self, key: &ActivationKey) {
        self.slots.remove(key);
    }

    /// Drops the values an activation has answered, so that its next answer
    /// may be narrower. Whether there was one. A return without a value holds
    /// nothing back, since the next answer replaces it, so it stands: only
    /// against it can that answer be seen to withdraw a proof.
    pub fn reset_return(&mut self, key: &ActivationKey) -> bool {
        let Some(slot) = self.slots.get_mut(key) else {
            return false;
        };
        if !slot.has_return_value() {
            return false;
        }
        slot.return_base = None;
        slot.whole_return = None;
        slot.whole_observed = false;
        slot.guarded_returns.clear();
        true
    }

    pub(crate) fn project_return(
        &mut self,
        types: &mut Types,
        key: &ActivationKey,
        observe: bool,
    ) -> Option<PathResult> {
        let slot = self.slots.get_mut(key)?;
        slot.whole_observed |= observe;
        slot.project_whole(types)
    }

    pub fn get(&self, key: &ActivationKey) -> Option<&ActivationSlot> {
        self.slots.get(key)
    }

    /// Install one round's answer: the single join point of the fixpoint. A
    /// value JOINS the standing one by union (which preserves closure
    /// identities; `refine_widen` does not and is not idempotent), and an
    /// answer without a value adds nothing to it, so within an epoch the
    /// stored value only ascends: descent is unrepresentable. Whether the
    /// answer is open, and why, is always what the latest round said: a round
    /// walks every path, so it knows of each that is open. A `rebased`
    /// publisher REPLACES whatever stands: the only narrowing path, taken when
    /// its ground shifted.
    ///
    /// Returns whether the readers of the return have to read it again.
    ///
    /// A ladder that repeats itself ends at its clash fold. Any other is
    /// climbed one join at a time for as many rounds as it has: nothing here
    /// counts them, and no type is written that the evidence did not earn.
    pub fn define_return(
        &mut self,
        types: &mut Types,
        key: &ActivationKey,
        evidence: PathResult,
        rebased: bool,
    ) -> bool {
        let slot = self.slot(key);
        let prior = slot.project_whole(types);
        slot.guarded_returns.clear();
        let next = join_return(types, prior, evidence, rebased);
        slot.return_base = Some(next);
        slot.whole_return = None;
        return_moved(prior, next)
    }

    pub(crate) fn define_guarded_returns(
        &mut self,
        types: &mut Types,
        key: &ActivationKey,
        mut observed: Vec<(Rc<[Ty]>, PathResult)>,
        rebased: bool,
    ) -> GuardedReturnChanges {
        let slot = self.slot(key);
        let had_value = slot.has_return_value();
        let prior_whole = if slot.whole_observed {
            slot.project_whole(types)
        } else {
            None
        };
        let standing = std::mem::take(&mut slot.guarded_returns);
        let mut output = Vec::with_capacity(observed.len());
        for (inputs, answer) in &mut observed {
            let prior = standing
                .iter()
                .find(|(guard, _)| guard == inputs)
                .map(|(_, answer)| *answer);
            *answer = join_return(types, prior, *answer, rebased);
            output.push((Rc::clone(inputs), return_moved(prior, *answer)));
        }
        if !rebased && standing == observed {
            slot.guarded_returns = standing;
            return GuardedReturnChanges {
                whole: false,
                rows: output,
            };
        }
        if rebased {
            slot.return_base = None;
        } else {
            // What is open is for the rows analysed now to say; a row that is
            // gone leaves only the values it gave.
            let given = |answer: PathResult| answer.value_so_far().map(PathResult::Value);
            slot.return_base = slot.return_base.and_then(given);
            for (guard, answer) in standing {
                if let Some(answer) = given(answer)
                    && !observed.iter().any(|(current, _)| *current == guard)
                {
                    slot.return_base = Some(join_return(types, slot.return_base, answer, false));
                }
            }
        }
        slot.guarded_returns = observed;
        slot.whole_return = None;
        let whole_changed = match prior_whole {
            Some(prior) => {
                let current = slot.project_whole(types).expect("a published partition has an answer");
                let joined = join_return(types, Some(prior), current, rebased);
                slot.whole_return = Some(joined);
                prior.superseded_by(joined)
            }
            None => had_value != slot.has_return_value(),
        };
        GuardedReturnChanges {
            whole: whole_changed,
            rows: output,
        }
    }

    pub fn define_analysis(&mut self, key: &ActivationKey, analysis: ActivationAnalysis) -> bool {
        let slot = self.slot(key);
        let changed = slot.analysis.as_ref() != Some(&analysis);
        if changed {
            slot.analysis = Some(analysis);
        }
        changed
    }
}

impl<K, P, V> ContributionMap<K, P, V>
where
    K: Clone + Eq + Hash + SemanticOrd<V::Ctx>,
    P: Clone + Eq + Hash + SemanticOrd<V::Ctx>,
    V: JoinContribution,
{
    pub fn new() -> Self {
        Self::default()
    }

    /// A store whose keys belong to groups, `from_inside` telling whether a
    /// publisher contributes to a key from inside that key's group.
    pub fn grouped(from_inside: fn(&K, &P) -> bool) -> Self {
        Self {
            slots: HashMap::default(),
            from_inside: Some(from_inside),
        }
    }

    /// Whether some contributor to `key` contributes from outside its group.
    pub fn has_outside_contributor(&self, key: &K) -> bool {
        self.slots.get(key).is_some_and(|slot| slot.outside > 0)
    }

    /// The joined aggregate for a key, or `None` before any publisher
    /// contributes. Read a bottom-defaulting value with
    /// `get(key).cloned().unwrap_or_else(V::bottom)`.
    pub fn get(&self, key: &K) -> Option<&V> {
        self.slots.get(key).map(|slot| &slot.joined)
    }

    pub fn contributors(&self, key: &K) -> impl Iterator<Item = &(P, V)> {
        self.slots.get(key).into_iter().flat_map(|slot| &slot.contributors)
    }

    pub fn contribution(&self, ctx: &V::Ctx, key: &K, publisher: &P) -> Option<&V> {
        let slot = self.slots.get(key)?;
        let index = find_contributor(ctx, &slot.contributors, publisher).ok()?;
        Some(&slot.contributors[index].1)
    }

    pub(super) fn reset_contribution(&mut self, ctx: &mut V::Ctx, key: &K, publisher: &P) -> Applied {
        if self.contribution(ctx, key, publisher).is_none() {
            return Applied::default();
        }
        self.apply(ctx, key, publisher, SlotEntry::Upsert(V::bottom()), false)
    }

    /// The concluding-completion arm: the publisher's contribution key set is
    /// replaced — dropping a key withdraws that contribution, the only path by
    /// which a sole publisher retracts — while entry values JOIN with the
    /// publisher's prior entry unless its ground shifted (`rebased`), the only
    /// path by which contributed values may narrow. `previous_output_keys` is
    /// the publisher's prior frontier, owned by the work graph.
    ///
    /// Withdrawal-on-conclude is correct only where a publisher's absence of a
    /// key genuinely retracts a contribution it alone made (e.g. a `SeedRoot`
    /// that stops seeding a body's input edge). For a fact whose contributions
    /// only ever grow within an epoch as upstream evidence ascends — a callee
    /// or demand transiently unreachable, not impossible — a non-rebased absence
    /// is NOT a retraction; those callers conclude through
    /// `conclude_preserving_frontier` so the frontier survives the round.
    pub fn conclude(
        &mut self,
        ctx: &mut V::Ctx,
        publisher: P,
        previous_output_keys: HashSet<K>,
        next: HashMap<K, V>,
        rebased: bool,
    ) -> ContributionReplace<K> {
        let next_output_keys = next.keys().cloned().collect::<HashSet<_>>();
        let mut touched = next
            .into_iter()
            .map(|(key, value)| (key, SlotEntry::Upsert(value)))
            .collect::<Vec<_>>();
        touched.extend(
            previous_output_keys
                .into_iter()
                .filter(|key| !next_output_keys.contains(key))
                .map(|key| (key, SlotEntry::Withdraw)),
        );
        touched.sort_by(|(left, _), (right, _)| left.semantic_cmp(right, &*ctx));
        self.apply_each(ctx, &publisher, touched, !rebased, next_output_keys)
    }

    /// Replace this publisher's complete frontier and each listed value.
    pub fn conclude_exact(
        &mut self,
        ctx: &mut V::Ctx,
        publisher: P,
        previous_output_keys: HashSet<K>,
        next: HashMap<K, V>,
    ) -> ContributionReplace<K> {
        self.conclude(ctx, publisher, previous_output_keys, next, true)
    }

    /// A cumulative concluding-completion arm for evidence whose absence in a
    /// rerun is not a proof of impossibility. Previous output keys stay in the
    /// publisher's frontier unless `withdrawn` names them: those are keys the
    /// publisher now KNOWS it no longer feeds, and their contributions leave.
    /// New entries join with the publisher's prior entries unless its ground
    /// shifted (`rebased`), when they replace them, as in `conclude`.
    pub fn conclude_preserving_frontier(
        &mut self,
        ctx: &mut V::Ctx,
        publisher: P,
        previous_output_keys: HashSet<K>,
        next: HashMap<K, V>,
        withdrawn: &HashSet<K>,
        rebased: bool,
    ) -> ContributionReplace<K> {
        let mut ordered_next = next.into_iter().collect::<Vec<_>>();
        ordered_next.sort_by(|(left, _), (right, _)| left.semantic_cmp(right, &*ctx));
        let mut output_keys = previous_output_keys;
        output_keys.extend(ordered_next.iter().map(|(key, _)| key.clone()));
        let mut leaving = output_keys
            .iter()
            .filter(|key| withdrawn.contains(*key) && !ordered_next.iter().any(|(next_key, _)| next_key == *key))
            .cloned()
            .collect::<Vec<_>>();
        leaving.sort_by(|left, right| left.semantic_cmp(right, &*ctx));
        let mut entries = ordered_next
            .into_iter()
            .map(|(key, value)| (key, SlotEntry::Upsert(value)))
            .collect::<Vec<_>>();
        for key in leaving {
            output_keys.remove(&key);
            entries.push((key, SlotEntry::Withdraw));
        }
        self.apply_each(ctx, &publisher, entries, !rebased, output_keys)
    }

    /// The waiting-completion arm: listed keys gain (or widen) this publisher's
    /// entry; unlisted keys it previously contributed stand untouched. A blocked
    /// publisher recants nothing.
    pub fn extend(&mut self, ctx: &mut V::Ctx, publisher: P, next: HashMap<K, V>) -> ContributionReplace<K> {
        if next.is_empty() {
            return ContributionReplace::default();
        }
        let next_output_keys = next.keys().cloned().collect::<HashSet<_>>();
        let mut ordered_next = next.into_iter().collect::<Vec<_>>();
        ordered_next.sort_by(|(left, _), (right, _)| left.semantic_cmp(right, &*ctx));
        let entries = ordered_next
            .into_iter()
            .map(|(key, value)| (key, SlotEntry::Upsert(value)))
            .collect();
        self.apply_each(ctx, &publisher, entries, true, next_output_keys)
    }

    /// Apply a publisher's entries in the order given, collecting the keys
    /// whose aggregate moved and the keys that had every contributor folded
    /// again to learn it.
    fn apply_each(
        &mut self,
        ctx: &mut V::Ctx,
        publisher: &P,
        entries: Vec<(K, SlotEntry<V>)>,
        join: bool,
        output_keys: HashSet<K>,
    ) -> ContributionReplace<K> {
        let mut changed_keys = HashSet::default();
        let mut refolds = 0;
        for (key, entry) in entries {
            let applied = self.apply(ctx, &key, publisher, entry, join);
            refolds += u64::from(applied.refolded);
            if applied.moved {
                changed_keys.insert(key);
            }
        }
        ContributionReplace {
            output_keys,
            changed_keys,
            refolds,
        }
    }

    /// Apply one publisher's entry (or withdrawal) to one key and report whether
    /// the joined aggregate moved. An emptied slot is dropped, and its move to
    /// bottom is reported so a multi-publisher retraction is observed; a sole
    /// publisher's retraction is reported too, though the fact table neutralizes
    /// it through the vanished publisher set.
    fn apply(&mut self, ctx: &mut V::Ctx, key: &K, publisher: &P, entry: SlotEntry<V>, join: bool) -> Applied {
        if !self.slots.contains_key(key) {
            let empty = ContributionSlot {
                contributors: Vec::new(),
                joined: V::bottom(),
                outside: 0,
            };
            self.slots.insert(key.clone(), empty);
        }
        let slot = self.slots.get_mut(key).expect("slot was just ensured");
        let had_contributors = !slot.contributors.is_empty();
        let position = find_contributor(ctx, &slot.contributors, publisher);
        let membership_moved = match (&entry, position) {
            (SlotEntry::Upsert(_), Err(_)) => slot.membership_moves(self.from_inside, key, publisher, true),
            (SlotEntry::Withdraw, Ok(_)) => slot.membership_moves(self.from_inside, key, publisher, false),
            _ => false,
        };
        match entry {
            SlotEntry::Upsert(value) => {
                let only_adds = V::EXACT && (join || position.is_err());
                let moved = only_adds && (slot.joined.join_assign(&value, ctx) || !had_contributors);
                let changed = upsert_contribution(ctx, &mut slot.contributors, position, publisher, value, join);
                if only_adds || !changed {
                    return Applied {
                        moved: moved || membership_moved,
                        refolded: false,
                    };
                }
            }
            SlotEntry::Withdraw => {
                if let Ok(index) = position {
                    slot.contributors.remove(index);
                }
            }
        }
        // The fold runs in publisher semantic order, not hash order: a join such
        // as pointwise `Types::union` is not guaranteed to be
        // representative-stable across fold order, so two runs folding the same
        // contributors differently could settle on equivalent-but-differently-
        // interned `Ty`s. `SemanticOrd` (not raw ids) is the order because a
        // `Job` embeds an `ActivationKey` arrow, and two runs can number an
        // equal arrow differently.
        let joined = V::join_all(ctx, slot.contributors.iter().map(|(_, value)| value));
        let moved = membership_moved || !(had_contributors && slot.joined.equivalent(&joined, ctx));
        if slot.contributors.is_empty() {
            self.slots.remove(key);
        } else if moved {
            slot.joined = joined;
        }
        Applied { moved, refolded: true }
    }
}

fn join_return(types: &mut Types, prior: Option<PathResult>, evidence: PathResult, rebased: bool) -> PathResult {
    let Some(prior) = prior.and_then(PathResult::value_so_far).filter(|_| !rebased) else {
        return evidence;
    };
    let value = match evidence.value_so_far() {
        Some(next) if next != prior => {
            let joined = types.union(prior, next);
            if joined == prior {
                prior
            } else {
                types.clash_fold(prior, joined).unwrap_or(joined)
            }
        }
        Some(_) | None => prior,
    };
    PathResult::of_value(value, evidence.open())
}

/// Whether publishing `next` over `prior` gives the return's readers something
/// to read again. A first answer without a value does not: they have all read
/// that there is none.
fn return_moved(prior: Option<PathResult>, next: PathResult) -> bool {
    match prior {
        Some(prior) => prior.superseded_by(next),
        None => next.value_so_far().is_some(),
    }
}

impl ActivationSlot {
    fn new(first_submission: Option<SourceOwner>) -> Self {
        Self {
            first_submission,
            return_base: None,
            whole_return: None,
            whole_observed: false,
            guarded_returns: Vec::new(),
            analysis: None,
        }
    }

    /// The published answer, `None` before the first and while a guarded
    /// partition's rows have not been joined.
    pub fn return_answer(&self) -> Option<PathResult> {
        if self.guarded_returns.is_empty() {
            self.return_base
        } else {
            self.whole_return
        }
    }

    pub(crate) fn has_return_value(&self) -> bool {
        self.return_values().next().is_some()
    }

    /// Whether the activation has published an answer.
    pub(crate) fn has_answered(&self) -> bool {
        self.return_base.is_some() || !self.guarded_returns.is_empty()
    }

    /// Why the published answer may still change, over all its rows; `None` when
    /// all of it stands.
    pub(crate) fn return_open(&self) -> Option<UnknownWhy> {
        self.return_answers()
            .filter_map(PathResult::open)
            .reduce(UnknownWhy::joined)
    }

    fn return_answers(&self) -> impl Iterator<Item = PathResult> + '_ {
        self.return_base
            .into_iter()
            .chain(self.guarded_returns.iter().map(|(_, answer)| *answer))
    }

    fn return_values(&self) -> impl Iterator<Item = Ty> + '_ {
        self.return_answers().filter_map(PathResult::value_so_far)
    }

    fn project_whole(&mut self, types: &mut Types) -> Option<PathResult> {
        if self.guarded_returns.is_empty() {
            return self.return_base;
        }
        Some(*self.whole_return.get_or_insert_with(|| {
            self.return_base
                .into_iter()
                .chain(self.guarded_returns.iter().map(|(_, answer)| *answer))
                .fold(PathResult::NO_PATH, |left, right| join_path_results(types, left, right))
        }))
    }

    pub(crate) fn covers_whole_return(&self, types: &Types, answer: Ty) -> bool {
        if let Some(whole) = self.whole_return {
            return whole
                .value_so_far()
                .is_some_and(|whole| types.is_equivalent(&whole, &answer));
        }
        self.return_values().all(|part| types.is_subtype(&part, &answer))
    }

    pub(crate) fn guarded_returns(&self) -> &[(Rc<[Ty]>, PathResult)] {
        &self.guarded_returns
    }

    pub fn analysis(&self) -> Option<&ActivationAnalysis> {
        self.analysis.as_ref()
    }
}

impl CallSiteMap {
    pub(crate) fn resolved_sites(&self) -> impl Iterator<Item = (&CallSiteKey, &CallSiteSummary)> {
        self.slots
            .iter()
            .filter_map(|(key, resolution)| Some((key, resolution.resolved()?)))
    }

    pub fn new() -> Self {
        Self::default()
    }

    /// A run's observation of a callsite replaces what it last observed, with
    /// one exception. A site that stops resolving keeps the targets it last
    /// named, so that when it resolves again `superseded_activations` withdraws
    /// the ones it no longer names; what the call answers is this run's.
    /// Returns whether the stored summary changed.
    pub fn define(&mut self, types: &mut Types, key: CallSiteKey, observed: CallSiteAnswer) -> bool {
        let mut summary = match observed {
            CallSiteResolution::Resolved(summary) => summary,
            CallSiteResolution::Unresolved(answer) => return self.define_unresolved(key, answer),
        };
        summary.coalesce_targets(types);
        let summary = CallSiteResolution::Resolved(summary);
        self.slots.insert(key, summary.clone()).as_ref() != Some(&summary)
    }

    fn define_unresolved(&mut self, key: CallSiteKey, answer: PathResult) -> bool {
        match self.slots.entry(key) {
            Entry::Occupied(mut slot) => slot.get_mut().take_unnamed_answer(answer),
            Entry::Vacant(slot) => {
                slot.insert(CallSiteResolution::Unresolved(answer));
                true
            }
        }
    }

    pub fn get(&self, key: &CallSiteKey) -> Option<&CallSiteAnswer> {
        self.slots.get(key)
    }

    pub fn resolved(&self, key: &CallSiteKey) -> Option<&CallSiteSummary> {
        self.get(key).and_then(CallSiteResolution::resolved)
    }
}

impl CallSiteTargetsMap {
    pub fn new() -> Self {
        Self::default()
    }

    /// See [`CallSiteMap::define`]: same lattice, and a resolved membership set
    /// replaces rather than joins, exactly as it always did.
    pub fn define(&mut self, key: CallSiteKey, observed: CallSiteMembership) -> bool {
        if observed.is_unresolved() {
            if self.slots.contains_key(&key) {
                return false;
            }
            self.slots.insert(key, observed);
            return true;
        }
        let changed = self.slots.get(&key) != Some(&observed);
        self.slots.insert(key, observed);
        changed
    }

    pub fn get(&self, key: &CallSiteKey) -> Option<&CallSiteMembership> {
        self.slots.get(key)
    }

    pub fn resolved(&self, key: &CallSiteKey) -> Option<&CallSiteTargets> {
        self.get(key).and_then(CallSiteResolution::resolved)
    }
}

impl<R> CallSiteSummary<R> {
    /// How many values the choice among targets can read: the arguments,
    /// and ahead of them the module value when the call is made on one. A
    /// call with no target reads what its last resort shows.
    pub fn arity(&self) -> usize {
        self.targets.first().map_or_else(
            || self.last_resort.as_ref().map_or(0, LastResort::consumed_inputs),
            |target| target.selector.iter().len() + target.surface_inputs.len(),
        )
    }

    /// Whether the callsite chooses at runtime: several targets, or one that
    /// a receiver beyond it can miss.
    pub fn is_decision(&self) -> bool {
        self.targets.len() > 1 || self.last_resort.is_some()
    }

    /// Whether the call is made on a module value, which the choice among
    /// targets reads ahead of the arguments.
    pub fn selects_by_module(&self) -> bool {
        self.targets.iter().any(|target| target.selector.is_some())
    }

    /// Whether the call can find no function to call: the module value it is
    /// made on may name no module that has one. The failure shows that value.
    pub fn may_be_undefined(&self) -> bool {
        self.targets
            .iter()
            .any(|target| matches!(target.callee, SelectedCallee::Undefined(_)))
    }

    pub fn single_target(&self) -> Option<&CallTargetSummary<R>> {
        (self.targets.len() == 1).then_some(&self.targets[0])
    }

    /// The one compiler-owned activation this callsite resolves to, if it
    /// resolves to exactly one.
    ///
    /// Three conditions say that, and every consumer needs all three: one
    /// target, a compiler-owned callee (a provider boundary is somebody
    /// else's code), and a named activation (the executable to call). A
    /// closure callsite that answers here is the only kind that can be
    /// grounded — the artifact edge and the return claim both ask this
    /// question, so they ask it once. The demand pass asks it too: a closure
    /// call that does not answer here is opaque, and transport calls it
    /// through the boxed apply seam. A target's `activation` and
    /// `activation_inputs` are always set together.
    pub fn single_owned_target(&self) -> Option<(&CallTargetSummary<R>, &ActivationKey)> {
        let target = self.single_target()?;
        let (SelectedCallee::Function(_), Some(activation)) = (&target.callee, &target.activation) else {
            return None;
        };
        Some((target, activation))
    }
}

/// Install one publisher's contribution into a key's contributor table and
/// answer whether the publisher's entry changed. `join` widens the publisher's
/// prior entry (the within-epoch ascent); without it the entry replaces (the
/// rebase path).
fn upsert_contribution<P, V>(
    ctx: &mut V::Ctx,
    contributors: &mut Vec<(P, V)>,
    position: Result<usize, usize>,
    publisher: &P,
    value: V,
    join: bool,
) -> bool
where
    P: Clone,
    V: JoinContribution,
{
    match position {
        Ok(index) if join => contributors[index].1.join_assign(&value, ctx),
        Ok(index) => {
            let changed = contributors[index].1 != value;
            contributors[index].1 = value;
            changed
        }
        Err(index) => {
            contributors.insert(index, (publisher.clone(), value));
            true
        }
    }
}

/// Where `publisher` stands in the semantically ordered contributors: its
/// index, or the index it would be inserted at.
fn find_contributor<P, V>(ctx: &V::Ctx, contributors: &[(P, V)], publisher: &P) -> Result<usize, usize>
where
    P: Eq + SemanticOrd<V::Ctx>,
    V: JoinContribution,
{
    let found = contributors.binary_search_by(|(standing, _)| standing.semantic_cmp(publisher, ctx));
    debug_assert!(
        found.is_err() || found.is_ok_and(|index| contributors[index].0 == *publisher),
        "semantic order must tell publishers apart",
    );
    found
}

impl JoinContribution for Vec<Ty> {
    type Ctx = Types;

    fn bottom() -> Self {
        Vec::new()
    }

    /// Pointwise union over a shared arity. Bottom (the empty vector) seeds
    /// from the first contributor; thereafter every contributor carries the
    /// same arity.
    fn join_assign(&mut self, other: &Self, types: &mut Types) -> bool {
        if self.is_empty() {
            self.clone_from(other);
            return !other.is_empty();
        }
        assert_eq!(
            self.len(),
            other.len(),
            "one activation cannot receive contributions with different arities",
        );
        let mut changed = false;
        for (current, next) in self.iter_mut().zip(other.iter()) {
            if *current != *next {
                let joined = types.union(*current, *next);
                changed |= joined != *current;
                *current = joined;
            }
        }
        changed
    }

    fn equivalent(&self, other: &Self, types: &Types) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .zip(other)
                .all(|(left, right)| types.is_equivalent(left, right))
    }
}

impl JoinContribution for RuntimeDemand {
    type Ctx = ();

    fn bottom() -> Self {
        RuntimeDemand::ignore()
    }

    fn join_assign(&mut self, other: &Self, _ctx: &mut ()) -> bool {
        self.widen_by(other)
    }
}

#[cfg(test)]
#[path = "semantic_test.rs"]
mod semantic_test;
