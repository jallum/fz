//! Compiler2's owned world state.
//!
//! Compiler-owned identities are total here. A `SourceOwner`, `ModuleId`,
//! `FunctionId`, or `RootId` that came from Compiler2 must resolve; a bad id is
//! a bug and should panic at the lookup boundary. `Option` is reserved for
//! legitimate state absence like "this known function is still a placeholder"
//! or "this known code has not been indexed yet".

mod map_warnings;
mod refusal_proof;
mod return_proof;

pub(crate) use return_proof::{ConcludedReturn, Unanswered};

use crate::fast_hash::{HashMap, HashSet};
use std::any::Any;
#[cfg(test)]
use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::FunctionSurface;
use crate::diag::diagnostic::Severity;
use crate::diag::driver::emit_through;
use crate::diag::{Diagnostic, codes};
use crate::dispatch_matrix::pattern::{GuardCallee, PatternDispatchPlan};
use crate::modules::identity::{Mfa, ModuleName};
use crate::modules::runtime_library;
use crate::source::{SourceMap, Span};
use crate::telemetry::{Telemetry, TelemetryExt as _};

use super::SourceOwner;
use super::artifact::{BackendProgram, TransportLayouts};
use super::body::{HandlerBinds, LoweredBody, LoweredBodyMap, LoweredExtern};
use super::code::{CodeMap, CodeState, QuotedCodeSource};
use super::contract::{FunctionContract, FunctionContractMap};
use super::definition_cycle::{DefinitionCycle, WaitForGraph};
use super::definition_time;
use super::dispatch::{EntryDispatchMap, GuardDispatchMap};
use super::drive::{DependencyKey, emit_job_diagnostic, fact_dependency};
use super::drive::{ExecutionContext, FactKey, Job, JobEffects, UseCollector, WorkGraph};
use super::env_projection::{self, CallSite};
use super::identity::{
    ActivationKey, CycleSeat, DeclaredCallableKind, ExecutableKey, ExecutableNeed, ExpandedFunctionSourceMap,
    FunctionBody, FunctionId, FunctionMap, FunctionRef, FunctionSource, KeySlot, ModuleId, ModuleMap, ModuleSourceKind,
    ModuleState, NameableModules, NotedCallback, NotedTypeDecl, Raisable, Raised, RootEntry, RootId, RootKind, RootMap,
    SourceDeclarationMap, SourceDeclarations, TypeDeclMap, TypeName, TypeRefMap,
};
use super::incoming_inputs::{IncomingInputSource, IncomingInputSources, InputSlot, ReturnReceiver, ReturnReceivers};
use super::keying::{BodyKeying, BodyKeyingMap, InputDemand, InputDemandMap, StaticCalleeMap, StaticReachMap};
use super::macro_run::{ExpansionAnswer, MacroExpansion, MacroRun, MacroRunOutput};
use super::module_interface::{
    InterfaceCallableKind, InterfaceExpectation, InterfaceRequester, ModuleInterface, ModuleReferenceExpectation,
    ModuleReferenceExpectationMap, ReferencingCall,
};
use super::namespace::{
    BareCallable, CallableOrigin, ENCLOSING_MODULE, ImportOf, Met, Namespace, NamespaceStore, NamespaceSymbol, Rival,
};
use super::protocol::{
    ProtocolCallback, ProtocolCallbackImpl, ProtocolCallbackMap, ProtocolDispatch, ProtocolDispatchArm,
    ProtocolDispatchMap, ProtocolImpl, ProtocolImplKey, ProtocolImplMap, ProtocolImplProviderMap,
};
use super::pull::ProductScope;
use super::quoted_expander::{ExpansionContext, surface_read_diagnostic};
use super::quoted_surface::{ReservedSourceDefinition, ScopeForm, ScopeSurface, reserved_source_definition};
use super::reach::{ExecutableGraph, ReachSeed};
use super::runtime::{self, RuntimeModuleCode};
use super::scope::ScopeSnapshot;
use super::semantic::{
    ActivationAnalysis, ActivationInput, ActivationInputAlternatives, ActivationInputMap, ActivationInputRow,
    ActivationMap, ActivationSlot, CallSiteAnswer, CallSiteKey, CallSiteMap, CallSiteSummary, CallableConstructionKey,
    CallableConstructionTarget, CallableConstructionTargetsKey, ContributionMap, ContributionReplace,
    ExecutableRuntimeDemand, JoinContribution, PathResult, RuntimeDemand, RuntimeDemandInputMap,
    RuntimeDemandTypeProjection, TargetDemandContribution, UnseenCaller,
};
use super::source::{QuotedSourceBuilder, QuotedSourceError, QuotedSourceRoot};
use super::source_publish::first_clause_span;
use super::structdef::{StructDef, StructDefMap, StructExpectationMap, StructReferenceExpectation};
use super::transport::{
    BoundaryDescr, BoundaryId, CallableDescr, CallableId, LaneDescr, LaneId, ShapeDescr, ShapeId, TransportLayout,
    TransportStore,
};
use super::typedef::{TypeDef, TypeDefMap};
use super::types::ClashFold;
use super::types::{ClosureTarget, KeyDemand, MapKey, Ty, Types};
use super::work_start::{WorkLedger, WorkStartReason, WorkStartTally};
use crate::ir_interp::AnyValue as RuntimeValue;
use fz_engine::ExternalDependencyStates;
use fz_engine::FactUse;
use fz_engine::OrderedSet;
use fz_engine::UnresolvedWait;
use fz_engine::{CompletionEffects, FatalError, SemanticOrd};
use fz_runtime::any_value::Stored;
use fz_runtime::failure::{EXCEPTION_FIELD, RaiseKind};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum UnresolvedIssueKey {
    DefinitionCycle(ModuleId),
    Module(ModuleId),
    Struct(ModuleId),
    Function(FunctionId),
    Export(FunctionId),
    Type(TypeName),
    Internal(&'static str),
}

struct UnresolvedIssue {
    key: UnresolvedIssueKey,
    diagnostic: Diagnostic,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct WarningDiagnosticKey {
    code: &'static str,
    message: String,
    primary: Span,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct MacroInvocationKey {
    source: QuotedSourceRoot,
    scope: ScopeSnapshot,
    context: ExpansionContext,
    call_site: CallSite,
}

struct MemoizedMacroExpansion {
    product: Weak<BackendProgram>,
    output: MacroExpansion,
}

/// An evaluator a walk built, with what it was built for.
struct RememberedEvaluator {
    expr: QuotedSourceRoot,
    bindings: Vec<definition_time::BodyBinding>,
    evaluator: definition_time::Evaluator,
}

/// What the World remembers of one macro function: its runs by invocation, and
/// when the macro is a module body's evaluator, the evaluator a walk built for
/// it with the expression it was built for. All of it ends together, when the
/// macro's root is retired.
#[derive(Default)]
struct MacroMemo {
    expansions: HashMap<MacroInvocationKey, MemoizedMacroExpansion>,
    evaluator: Option<RememberedEvaluator>,
}

impl WarningDiagnosticKey {
    fn from_diagnostic(diagnostic: &Diagnostic) -> Self {
        Self {
            code: diagnostic.code.0,
            message: diagnostic.message.clone(),
            primary: diagnostic.primary.span,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CallableMatchScore {
    VariadicPrefix(usize),
    Exact,
}

/// One slot of one function whose activation key named a kind where its
/// evidence named a literal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct LiteralWidening {
    pub(crate) function: FunctionId,
    pub(crate) slot: usize,
    pub(crate) before: Ty,
    pub(crate) after: Ty,
}

/// Where in the fixpoint a clash fold fired.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClashSite {
    /// An activation's standing evidence row met a new contribution.
    Evidence,
    /// An activation's previous return met the next round's.
    Return,
}

impl ClashSite {
    pub(crate) fn label(self) -> &'static str {
        match self {
            ClashSite::Evidence => "evidence",
            ClashSite::Return => "return",
        }
    }
}

/// One clash fold, with the function whose evidence or return it folded.
#[derive(Clone, Debug)]
pub(crate) struct ClashReport {
    pub(crate) site: ClashSite,
    pub(crate) function: FunctionId,
    pub(crate) fold: ClashFold,
}

pub struct World {
    code: CodeMap,
    modules: ModuleMap,
    functions: FunctionMap,
    expanded_function_sources: ExpandedFunctionSourceMap,
    type_decls: TypeDeclMap,
    source_declarations: SourceDeclarationMap,
    /// Every submitted source, in submission order.
    submissions: Vec<SourceOwner>,
    type_refs: TypeRefMap,
    type_defs: TypeDefMap,
    struct_defs: StructDefMap,
    struct_expectations: StructExpectationMap,
    module_reference_expectations: ModuleReferenceExpectationMap,
    function_contracts: FunctionContractMap,
    bodies: LoweredBodyMap,
    guard_dispatches: GuardDispatchMap,
    entry_dispatches: EntryDispatchMap,
    body_keying: BodyKeyingMap,
    input_demands: InputDemandMap,
    static_callees: StaticCalleeMap,
    static_reach: StaticReachMap,
    executable_reach: HashMap<ReachSeed, std::rc::Rc<ExecutableGraph>>,
    transport_inputs: HashMap<ExecutableKey, std::rc::Rc<TransportLayouts>>,
    transport_returns: HashMap<ExecutableKey, std::rc::Rc<TransportLayouts>>,
    materialized: HashMap<ExecutableKey, std::rc::Rc<super::MaterializedExecutable>>,
    transport_bodies: HashMap<ExecutableKey, std::rc::Rc<TransportLayouts>>,
    protocol_callbacks: ProtocolCallbackMap,
    protocol_impls: ProtocolImplMap,
    protocol_dispatches: ProtocolDispatchMap,
    protocol_impl_providers: ProtocolImplProviderMap,
    nameable_modules: NameableModules,
    raisable: HashMap<RootId, Raisable>,
    activations: ActivationMap,
    activation_inputs: ActivationInputMap<Job>,
    callsites: CallSiteMap,
    executable_facts: HashMap<ExecutableKey, std::rc::Rc<super::executable_facts::ExecutableFacts>>,
    callable_construction_targets: HashMap<CallableConstructionTargetsKey, Box<[CallableConstructionTarget]>>,
    unseen_callers: HashMap<CallableConstructionKey, UnseenCaller>,
    /// A projection is a function of its type alone: it reads the type
    /// calculator and no fact, so an entry never goes stale and any job may
    /// add one.
    runtime_demand_type_projections: HashMap<Ty, std::rc::Rc<RuntimeDemandTypeProjection>>,
    runtime_demands: HashMap<ExecutableKey, std::rc::Rc<ExecutableRuntimeDemand>>,
    runtime_demand_inputs: HashMap<ExecutableKey, StampedRuntimeDemandInputs>,
    runtime_demand_input_contributions: RuntimeDemandInputMap<Job>,
    incoming_input_contributions: ContributionMap<InputSlot, Job, IncomingInputSources>,
    return_receiver_contributions: ContributionMap<ExecutableKey, Job, ReturnReceivers>,
    roots: RootMap,
    macro_roots: HashMap<FunctionId, RootId>,
    macro_memos: HashMap<FunctionId, MacroMemo>,
    /// Where the compile's prints go: a program's own, and what a macro run
    /// prints while the program is compiled.
    output: Box<dyn fz_runtime::output::OutputSink>,
    namespaces: NamespaceStore,
    /// `Kernel`'s identity, once its name has been interned.
    kernel: Option<ModuleId>,
    types: Types,
    pub(super) whole_value_lane_counts: HashMap<Ty, usize>,
    transport: TransportStore,
    runtime_prelude: SourceOwner,
    /// Additional user-surface preludes scoped in over the runtime prelude, in
    /// registration order. Each is ordinary user source (read + expanded like
    /// any submission, unlike the bootstrap runtime prelude) whose scope
    /// advances `prelude_head`, so every later submission sees its bindings
    /// without any textual splicing into the user's own source buffer. The
    /// `fz2 test` front door registers exactly one — the `test` item macro —
    /// scoped into that run's world only, never the global Kernel bootstrap.
    extra_preludes: Vec<SourceOwner>,
    runtime_modules: HashMap<ModuleId, RuntimeModuleCode>,
    reported_unresolved: HashSet<UnresolvedIssueKey>,
    map_warnings: HashMap<ActivationKey, Vec<Diagnostic>>,
    reported_warnings: HashSet<WarningDiagnosticKey>,
    warning_diagnostics: Vec<Diagnostic>,
    /// The refusals each job stands behind right now. A refusal is a verdict
    /// on evidence that may still climb, so it is a claim of the job that
    /// judged it: every completion of that job replaces its claim, and the
    /// drive reports only the claims still standing when it settles.
    held_refusals: HashMap<Job, Vec<super::semantic::Refusal>>,
    /// Every slot an activation key widened a literal in, reported once, and
    /// the ones not yet drained. A key is minted from a `World` method that
    /// holds no telemetry handle, so the mint records and the execution context
    /// reports -- the same split `warning_diagnostics` uses.
    widened_literal_slots: HashSet<LiteralWidening>,
    unreported_literal_slots: Vec<LiteralWidening>,
    /// Clash folds the fixpoint made and the execution context has not yet
    /// reported -- the same producer/drain split as the literal widenings.
    unreported_clash_folds: Vec<ClashReport>,
    /// Which publisher rows have been withdrawn and re-added, and the
    /// withdrawals that guard refused and the execution context has not yet
    /// reported.
    row_withdrawals: RowWithdrawals,
    /// Readiness steps the drain arbiter produced since the last flush
    /// (`drive::settle_quiescent`). `World` owns the mutation; the execution
    /// context observes it — the same split `warning_diagnostics` uses, and
    /// what lets a settled question be arbitrated from a `World` method that
    /// holds no telemetry handle.
    quiescence_steps: Vec<fz_engine::AppliedStep<Job, DependencyKey>>,
    pub(crate) work_graph: WorkGraph,
    #[cfg(test)]
    telemetry_query_count: Cell<u64>,
}

/// Why a job concluded without running its body.
pub(crate) enum RetirementGround {
    /// The job is about a generated function whose owner's lowering no longer
    /// mints it.
    OrphanedLambda { function: FunctionId, owner: FunctionId },
    /// The job analyzes an activation no caller claims.
    UnclaimedActivation,
}

impl RetirementGround {
    pub(crate) fn name(&self) -> &'static str {
        match self {
            Self::OrphanedLambda { .. } => "orphaned_lambda",
            Self::UnclaimedActivation => "unclaimed_activation",
        }
    }
}

/// A job that concluded without running its body, and the ground it lost.
pub(crate) struct JobRetirement {
    pub(crate) job: Job,
    pub(crate) ground: RetirementGround,
}

#[derive(Default)]
struct RecursiveReset {
    shifts: Vec<DependencyKey>,
    refolds: u64,
    returns: usize,
}

#[derive(Debug, Clone)]
struct StampedRuntimeDemandInputs {
    demands: Vec<RuntimeDemand>,
    submission: Option<SourceOwner>,
}

#[derive(Default)]
pub(crate) struct DemandGroupRun {
    pub(crate) shifts: Vec<DependencyKey>,
    pub(crate) members: usize,
    pub(crate) answers_cleared: usize,
    pub(crate) asks_reset: usize,
}

pub(crate) struct JobCompletion {
    pub(crate) runtime_demand_evaluations: u64,
    pub(crate) job: Job,
    pub(crate) step: fz_engine::AppliedStep<Job, DependencyKey>,
    pub(crate) activation_input_changed: HashSet<ActivationKey>,
    pub(crate) rebased: bool,
    /// How many activation-input keys had every contributor folded again.
    pub(crate) activation_input_refolds: u64,
    pub(crate) recursive_returns_reset: usize,
    /// How many derivations the completion filed with the work graph.
    pub(crate) derivations: u64,
    /// The reads those derivations handed the work graph, counted per derivation.
    pub(crate) reads_handed: u64,
    /// The job concluded without running: its ground fact was gone.
    pub(crate) retired: bool,
}

impl std::ops::Deref for JobCompletion {
    type Target = fz_engine::AppliedStep<Job, DependencyKey>;

    fn deref(&self) -> &Self::Target {
        &self.step
    }
}

struct RuntimeModuleRegistration {
    owner: SourceOwner,
    inserted: bool,
}

impl std::fmt::Debug for World {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("World")
            .field("code", &self.code)
            .field("modules", &self.modules)
            .field("functions", &self.functions)
            .field("function_contracts", &self.function_contracts)
            .field("bodies", &self.bodies)
            .field("roots", &self.roots)
            .field("namespaces", &self.namespaces)
            .field("transport", &self.transport)
            .field("runtime_prelude", &self.runtime_prelude)
            .field("runtime_modules", &self.runtime_modules)
            .field("work_graph", &self.work_graph)
            .finish()
    }
}

impl Default for World {
    fn default() -> Self {
        Self::new()
    }
}

/// `World::protocol_callback_surface`'s answer: a protocol's own callback
/// surface is either not yet knowable (the module hasn't been indexed, so it
/// might still turn out to be a protocol) or definitely known one way or the
/// other (it is a `defprotocol`'s surface, or it is something else and never
/// will be). Only `Unindexed` is worth waiting on.
pub(crate) enum ProtocolCallbackSurface<'a> {
    Declared(&'a ScopeSurface),
    NotAProtocol,
    Unindexed,
}

/// `World::function_body_shape`'s answer to "extern or body, or not known
/// yet". `Unknown` is a real, distinct case -- not a stand-in `false` -- so a
/// caller can never mistake "this function isn't defined yet" for "this
/// function is not an extern". `ProtocolCallback` and `Extern` both have no
/// `LoweredBody` of their own, but for different reasons and different
/// lifetimes: an extern settles the moment its definition lands, while a
/// protocol callback is never defined at all, so it must never fall out of
/// `Unknown`'s wait-for-definition case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BodyShape {
    Unknown,
    ProtocolCallback,
    Extern,
    Clauses,
}

impl BodyShape {
    /// The one wait every `Unknown` answer resolves to: `function`'s own
    /// definition. `None` once the shape is settled, including forever for a
    /// protocol callback -- callers do not need to check that exemption
    /// themselves.
    pub(crate) fn undefined_gate(self, function: FunctionId) -> Option<FactKey> {
        matches!(self, BodyShape::Unknown).then(|| FactKey::FunctionDefined(function))
    }

    pub(crate) fn is_extern(self) -> bool {
        matches!(self, BodyShape::Extern)
    }
}

impl World {
    pub(crate) fn work_graph_and_types(&mut self) -> (&mut WorkGraph, &Types) {
        (&mut self.work_graph, &self.types)
    }

    #[cfg(test)]
    pub(crate) fn telemetry_query_count(&self) -> u64 {
        self.telemetry_query_count.get()
    }

    pub fn new() -> Self {
        let mut types = Types::new();
        let transport = TransportStore::new(&mut types);
        let mut code = CodeMap::new();
        let mut modules = ModuleMap::new();
        let runtime_modules = runtime::bootstrap(&mut modules, &mut code);
        let runtime_prelude = code.define(
            Some("runtime:runtime.fz".to_string()),
            runtime_library::prelude_source().to_string(),
        );
        Self {
            code,
            modules,
            functions: FunctionMap::new(),
            expanded_function_sources: ExpandedFunctionSourceMap::new(),
            type_decls: TypeDeclMap::new(),
            source_declarations: SourceDeclarationMap::default(),
            submissions: Vec::new(),
            type_refs: TypeRefMap::new(),
            type_defs: TypeDefMap::new(),
            struct_defs: StructDefMap::new(),
            struct_expectations: StructExpectationMap::new(),
            module_reference_expectations: ModuleReferenceExpectationMap::new(),
            function_contracts: FunctionContractMap::new(),
            bodies: LoweredBodyMap::new(),
            guard_dispatches: GuardDispatchMap::new(),
            entry_dispatches: EntryDispatchMap::new(),
            body_keying: BodyKeyingMap::new(),
            input_demands: InputDemandMap::new(),
            static_callees: StaticCalleeMap::new(),
            static_reach: StaticReachMap::new(),
            executable_reach: HashMap::default(),
            transport_inputs: HashMap::default(),
            transport_returns: HashMap::default(),
            materialized: HashMap::default(),
            transport_bodies: HashMap::default(),
            protocol_callbacks: ProtocolCallbackMap::new(),
            protocol_impls: ProtocolImplMap::new(),
            protocol_dispatches: ProtocolDispatchMap::new(),
            protocol_impl_providers: ProtocolImplProviderMap::new(),
            nameable_modules: NameableModules::default(),
            raisable: HashMap::default(),
            activations: ActivationMap::new(),
            activation_inputs: ActivationInputMap::new(),
            callsites: CallSiteMap::new(),
            executable_facts: HashMap::default(),
            callable_construction_targets: HashMap::default(),
            unseen_callers: HashMap::default(),
            runtime_demand_type_projections: HashMap::default(),
            runtime_demands: HashMap::default(),
            runtime_demand_inputs: HashMap::default(),
            runtime_demand_input_contributions: runtime_demand_asks(),
            incoming_input_contributions: ContributionMap::new(),
            return_receiver_contributions: ContributionMap::new(),
            roots: RootMap::new(),
            macro_roots: HashMap::default(),
            macro_memos: HashMap::default(),
            output: Box::new(fz_runtime::output::StdoutOutput),
            namespaces: NamespaceStore::new(),
            kernel: None,
            types,
            whole_value_lane_counts: HashMap::default(),
            transport,
            runtime_prelude,
            extra_preludes: Vec::new(),
            runtime_modules,
            reported_unresolved: HashSet::default(),
            map_warnings: HashMap::default(),
            reported_warnings: HashSet::default(),
            warning_diagnostics: Vec::new(),
            held_refusals: HashMap::default(),
            widened_literal_slots: HashSet::default(),
            unreported_literal_slots: Vec::new(),
            unreported_clash_folds: Vec::new(),
            row_withdrawals: RowWithdrawals::default(),
            quiescence_steps: Vec::new(),
            work_graph: WorkGraph::new(),
            #[cfg(test)]
            telemetry_query_count: Cell::new(0),
        }
    }

    pub fn root_function(&self, root: RootId) -> FunctionId {
        self.roots.get(root).function
    }

    pub(crate) fn types(&self) -> &Types {
        &self.types
    }

    pub(crate) fn telemetry_counts(&self) -> (usize, usize) {
        (self.code.len(), self.roots.len())
    }

    pub(crate) fn types_mut(&mut self) -> &mut Types {
        &mut self.types
    }

    pub(crate) fn runtime_demand_type_projection(&self, ty: Ty) -> Option<&std::rc::Rc<RuntimeDemandTypeProjection>> {
        self.runtime_demand_type_projections.get(&ty)
    }

    /// The types of `tys` that have no runtime-demand projection yet.
    pub(crate) fn types_missing_runtime_demand_projection(&self, tys: &[Ty]) -> Vec<Ty> {
        tys.iter()
            .copied()
            .filter(|ty| !self.runtime_demand_type_projections.contains_key(ty))
            .collect()
    }

    pub(crate) fn runtime_demand_type_projections(&self) -> &HashMap<Ty, std::rc::Rc<RuntimeDemandTypeProjection>> {
        &self.runtime_demand_type_projections
    }

    pub(crate) fn memoize_runtime_demand_type_projection(
        &mut self,
        ty: Ty,
        projection: RuntimeDemandTypeProjection,
    ) -> std::rc::Rc<RuntimeDemandTypeProjection> {
        match self.runtime_demand_type_projections.entry(ty) {
            std::collections::hash_map::Entry::Occupied(current) => {
                assert_eq!(
                    current.get().as_ref(),
                    &projection,
                    "one interned type has one runtime-demand projection"
                );
                std::rc::Rc::clone(current.get())
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                let projection = std::rc::Rc::new(projection);
                entry.insert(std::rc::Rc::clone(&projection));
                projection
            }
        }
    }

    /// The runtime boundary: hand the backend interpreter the types, the
    /// transport store and where the program prints, together. This is the
    /// *only* place the whole store leaves World — every compiler-internal
    /// access goes through the interning gateway below, never the raw
    /// interners.
    pub(crate) fn types_transport_and_output(
        &mut self,
    ) -> (&mut Types, &TransportStore, &dyn fz_runtime::output::OutputSink) {
        (&mut self.types, &self.transport, self.output.as_ref())
    }

    // ---- Transport interning gateway ------------------------------------
    //
    // World is the sole owner of the transport interners. A transport id
    // (`ShapeId`/`LaneId`/`CallableId`/`BoundaryId`) is only ever minted by an
    // `intern_*` method here, which *guarantees* the descriptor is interned, and
    // is only ever resolved by the matching lookup here. The interning mechanism
    // (`TransportStore::interners`) is never exposed, so no caller can fabricate
    // an id or reach a descriptor without going through this contract.

    pub fn intern_shape(&mut self, descr: ShapeDescr) -> ShapeId {
        self.transport.interners_mut().intern_shape(descr)
    }

    pub fn shape(&self, id: ShapeId) -> &ShapeDescr {
        self.transport.interners().shape(id)
    }

    pub fn shape_width(&self, shape: ShapeId) -> usize {
        self.transport.interners().shape_width(shape)
    }

    pub fn layout_width(&self, layout: TransportLayout) -> usize {
        self.transport.interners().layout_width(layout)
    }

    pub fn shape_lane_ids(&self, shape: ShapeId) -> Vec<LaneId> {
        self.transport.interners().shape_lane_ids(shape)
    }

    pub fn layout_lane_ids(&self, layout: TransportLayout) -> Vec<LaneId> {
        self.transport.interners().layout_lane_ids(layout)
    }

    pub fn shape_physical_lanes(&self, shape: ShapeId) -> Vec<super::transport::PhysicalLane> {
        self.transport.interners().shape_physical_lanes(shape)
    }

    pub fn shape_contains_callable(&self, shape: ShapeId) -> bool {
        self.transport.interners().shape_contains_callable(shape)
    }

    pub fn layout_physical_lanes(&self, layout: TransportLayout) -> Vec<super::transport::PhysicalLane> {
        self.transport.interners().layout_physical_lanes(layout)
    }

    pub fn field_layouts(&self, shape: ShapeId) -> Option<&[TransportLayout]> {
        self.transport.interners().field_layouts(shape)
    }

    pub fn field_spans(
        &self,
        shape: ShapeId,
    ) -> Option<impl Iterator<Item = (TransportLayout, std::ops::Range<usize>)> + '_> {
        self.transport.interners().field_spans(shape)
    }

    pub fn tuple_arity(&self, shape: ShapeId) -> Option<usize> {
        self.transport.interners().tuple_arity(shape)
    }

    /// The members of a union shape, or `None` for every other shape.
    pub fn union_variants(&self, shape: ShapeId) -> Option<Rc<[super::types::LaneVariant]>> {
        self.transport.interners().union_variants(shape)
    }

    pub fn shape_count(&self) -> usize {
        self.transport.interners().shape_count()
    }

    pub fn intern_lane(&mut self, descr: LaneDescr) -> LaneId {
        self.transport.interners_mut().intern_lane(descr)
    }

    /// The one-word lane a value of `ty` travels in.
    pub fn intern_value_lane(&mut self, ty: Ty) -> LaneId {
        self.transport.interners_mut().intern_value_lane(&mut self.types, ty)
    }

    /// A binary of type `ty` taken apart, as its source and bit position.
    pub fn intern_cursor_shape(&mut self, ty: Ty) -> ShapeId {
        self.transport.interners_mut().intern_cursor(&mut self.types, ty)
    }

    /// The cursor shape a matched binary rest travels in.
    pub fn binary_cursor_shape(&self) -> ShapeId {
        self.transport.binary_cursor()
    }

    pub fn lane(&self, id: LaneId) -> &LaneDescr {
        self.transport.interners().lane(id)
    }

    pub fn lane_count(&self) -> usize {
        self.transport.interners().lane_count()
    }

    pub fn intern_callable(&mut self, descr: CallableDescr) -> CallableId {
        self.transport.interners_mut().intern_callable(descr)
    }

    pub fn callable(&self, id: CallableId) -> &CallableDescr {
        self.transport.interners().callable(id)
    }

    pub fn intern_boundary(&mut self, descr: BoundaryDescr) -> BoundaryId {
        self.transport.interners_mut().intern_boundary(descr)
    }

    pub fn boundary(&self, id: BoundaryId) -> &BoundaryDescr {
        self.transport.interners().boundary(id)
    }

    /// Leaves `job` waiting on `waits` without running it.
    pub(crate) fn park_without_running(&mut self, job: Job, waits: fz_engine::StandingWaits<DependencyKey, Job>) {
        self.work_graph.wait_without_running(job, waits);
    }

    pub(crate) fn complete_job(&mut self, job: Job, effects: JobEffects) -> JobCompletion {
        self.complete_job_with_external(job, effects, &fz_engine::NoExternalDependencyStates)
    }

    pub(crate) fn complete_job_with_external(
        &mut self,
        job: Job,
        effects: JobEffects,
        external: &impl ExternalDependencyStates<DependencyKey>,
    ) -> JobCompletion {
        // This run replaced the answer and the calls of its activation.
        if let Job::AnalyzeActivation(activation) = &job {
            self.activations.withdraw_proofs_about(activation);
        }
        // The answers this run reached on the way to its own conclusion. Each
        // carries the ground it stood on at that point, so a walk that blocks
        // later leaves them standing and a reader of one never inherits the
        // reads of another.
        let reached = effects
            .derivations
            .into_iter()
            .map(|derivation| fz_engine::DerivationEffects {
                publisher: super::drive::Derivation::of(job.clone(), derivation.key),
                reads: derivation
                    .reads
                    .into_iter()
                    .map(fact_dependency)
                    .chain(
                        derivation
                            .product_reads
                            .into_iter()
                            .map(|address| FactUse::current(DependencyKey::Product(address))),
                    )
                    .collect(),
                outputs: derivation.outputs.into_iter().map(DependencyKey::Fact).collect(),
                changed: derivation.changed.into_iter().map(DependencyKey::Fact).collect(),
            })
            .collect::<Vec<_>>();
        let reads = effects
            .reads
            .into_iter()
            .map(fact_dependency)
            .chain(
                effects
                    .product_reads
                    .into_iter()
                    .map(|address| FactUse::current(DependencyKey::Product(address))),
            )
            .collect();
        let waits = self.standing_waits(
            effects.waits.into_iter().map(fact_dependency).chain(
                effects
                    .product_waits
                    .into_iter()
                    .map(|address| FactUse::settled(DependencyKey::Product(address))),
            ),
        );
        // Waiting completions extend: a blocked job's prior contributions
        // stand untouched (the scheduler likewise keeps its claims standing).
        // A wait-free conclusion normally replaces the contribution key set.
        // Activation-input evidence from semantic analysis is cumulative
        // under silence: a rerun can add or widen, but a callsite that is
        // unresolved or no longer reached cannot lower and re-raise the same
        // body input edge. It withdraws on knowledge: a resolved callsite that
        // now names another activation, an activation nothing calls any more,
        // and a rebased conclusion that drops its claim on the activation
        // (`claims_a_rebase_drops`). Non-semantic publishers
        // use normal replacement so source/root changes can withdraw
        // genuinely stale external contributions.
        let retired_demand_answered = if effects.retired
            && let Job::DeriveRuntimeDemand(key) = &job
        {
            self.runtime_demands.remove(key);
            self.answer_that_nothing_is_asked(key)
        } else {
            None
        };
        let rebased = self.work_graph.rebased(&job);
        // The work graph is the single source of truth for each publisher's
        // prior output frontier (it tracks every job's facts under the identical
        // accumulate-on-extend / replace-on-conclude rule). The contribution
        // stores read their retraction frontier from it, filtered to their fact.
        let previous_output_keys = self
            .work_graph
            .output_keys(&job)
            .filter_map(|key| key.fact().cloned())
            .collect::<OrderedSet<FactKey>>();
        let previous_activation_input_outputs = previous_output_keys
            .iter()
            .filter_map(|fact| match fact {
                FactKey::ActivationInputs(key) => Some(key.clone()),
                _ => None,
            })
            .collect::<HashSet<_>>();
        let previous_runtime_demand_input_outputs = previous_output_keys
            .iter()
            .filter_map(|fact| match fact {
                FactKey::RuntimeDemandInput(key) => Some(key.clone()),
                _ => None,
            })
            .collect::<HashSet<_>>();
        self.row_withdrawals
            .reinstate_added(&job, &effects.activation_input_contributions);
        let withdrawn = if waits.is_empty() {
            let mut withdrawn =
                self.row_withdrawals
                    .permitted(&job, effects.withdrawn_activations, &previous_activation_input_outputs);
            withdrawn.extend(claims_a_rebase_drops(
                &previous_output_keys,
                &effects.outputs,
                &previous_activation_input_outputs,
                rebased,
            ));
            withdrawn
        } else {
            HashSet::default()
        };
        let mut recursive_reset = RecursiveReset {
            shifts: effects.ground_shifts,
            ..RecursiveReset::default()
        };
        let ContributionReplace {
            output_keys: activation_input_outputs,
            changed_keys: activation_input_changed,
            refolds: activation_input_refolds,
        } = if waits.is_empty() {
            self.conclude_activation_input_contributions(
                &job,
                previous_activation_input_outputs,
                effects.activation_input_contributions,
                rebased,
                &withdrawn,
                &mut recursive_reset,
            )
        } else {
            self.extend_activation_input_contributions(&job, effects.activation_input_contributions)
        };
        let runtime_demand_input_contributions = effects
            .runtime_demand_input_contributions
            .into_iter()
            .collect::<HashMap<_, _>>();
        let ContributionReplace {
            output_keys: runtime_demand_input_outputs,
            changed_keys: runtime_demand_input_changed,
            ..
        } = if waits.is_empty() {
            self.runtime_demand_input_contributions.conclude_exact(
                &mut self.types,
                job.clone(),
                previous_runtime_demand_input_outputs,
                runtime_demand_input_contributions,
            )
        } else {
            self.runtime_demand_input_contributions.extend(
                &mut self.types,
                job.clone(),
                runtime_demand_input_contributions,
            )
        };
        let previous_incoming = previous_output_keys
            .iter()
            .filter_map(|fact| match fact {
                FactKey::IncomingInputSlot(slot) => Some(slot.clone()),
                _ => None,
            })
            .collect();
        let incoming = publish_links(
            &mut self.incoming_input_contributions,
            &mut self.types,
            &job,
            waits.is_empty().then_some(previous_incoming),
            effects.incoming_input_contributions,
        );
        let previous_receivers = previous_output_keys
            .iter()
            .filter_map(|fact| match fact {
                FactKey::ReturnReceivers(executable) => Some(executable.clone()),
                _ => None,
            })
            .collect();
        let receivers = publish_links(
            &mut self.return_receiver_contributions,
            &mut self.types,
            &job,
            waits.is_empty().then_some(previous_receivers),
            effects.return_receiver_contributions,
        );
        let mut outputs = effects.outputs;
        let mut changed = effects.changed;
        changed.extend(retired_demand_answered);
        outputs.extend(incoming.output_keys.into_iter().map(FactKey::IncomingInputSlot));
        changed.extend(incoming.changed_keys.into_iter().map(FactKey::IncomingInputSlot));
        outputs.extend(receivers.output_keys.into_iter().map(FactKey::ReturnReceivers));
        changed.extend(receivers.changed_keys.into_iter().map(FactKey::ReturnReceivers));
        let contribution_derivations = if waits.is_empty() {
            let sends = split_runtime_demand_sends(
                &job,
                effects.send_reads,
                runtime_demand_input_outputs,
                &runtime_demand_input_changed,
            );
            outputs.extend(sends.on_the_run);
            changed.extend(sends.on_the_run_changed);
            sends.apart
        } else {
            outputs.extend(
                runtime_demand_input_outputs
                    .into_iter()
                    .map(FactKey::RuntimeDemandInput),
            );
            changed.extend(
                runtime_demand_input_changed
                    .into_iter()
                    .map(FactKey::RuntimeDemandInput),
            );
            Vec::new()
        };
        outputs.extend(activation_input_outputs.into_iter().map(FactKey::ActivationInputs));
        if waits.is_empty() && !rebased {
            outputs.extend(preserved_analysis_claims(&job, &previous_output_keys));
        }
        outputs.retain(|fact| match fact {
            FactKey::Activation(key) | FactKey::ActivationInputs(key) => !withdrawn.contains(key),
            _ => true,
        });
        let outputs = dedupe_job_facts(outputs);
        changed.extend(activation_input_changed.iter().cloned().map(FactKey::ActivationInputs));
        let changed = dedupe_job_facts(changed);
        // Captured before `outputs` moves into `complete`: `demand_recorded_needs`
        // demands the first analysis of each activation this run published.
        let activation_published: Vec<ActivationKey> = outputs
            .iter()
            .filter_map(|fact| match fact {
                FactKey::Activation(key) => Some(key.clone()),
                _ => None,
            })
            .collect();
        let derivations = reached
            .into_iter()
            .chain(contribution_derivations)
            .chain([fz_engine::DerivationEffects {
                publisher: super::drive::Derivation::of(job.clone(), super::drive::DerivationKey::Job),
                reads,
                outputs: outputs.into_iter().map(DependencyKey::Fact).collect(),
                changed: changed.into_iter().map(DependencyKey::Fact).collect(),
            }])
            .collect::<Vec<_>>();
        let (derivation_count, reads_handed) = if effects.retired {
            (0, 0)
        } else {
            (
                derivations.len() as u64,
                derivations.iter().map(|derivation| derivation.reads.len() as u64).sum(),
            )
        };
        let step = self.work_graph.complete_with_ground_shifts(
            recursive_reset.shifts,
            &job,
            CompletionEffects {
                derivations,
                waits,
                retired: effects.retired,
            },
            external,
            &self.types,
        );
        self.demand_recorded_needs(&job, activation_published);
        JobCompletion {
            runtime_demand_evaluations: effects.runtime_demand_evaluations,
            job,
            step,
            activation_input_changed,
            rebased,
            activation_input_refolds: activation_input_refolds + recursive_reset.refolds,
            recursive_returns_reset: recursive_reset.returns,
            derivations: derivation_count,
            reads_handed,
            retired: effects.retired,
        }
    }

    /// The claims a job already holds, and the reads standing behind them.
    ///
    /// A conclusion REPLACES a publisher's outputs and reads, so a run with no
    /// ground to stand on must re-list BOTH or corrupt one of two invariants:
    /// omitting the claims silently retracts them; omitting the reads leaves
    /// the claims subscribed to nothing, and a publisher whose only read is an
    /// absent fact is quiet -- the claims would settle, manufacturing finality
    /// from amnesia (measured, fz-kdt.69.1's review). Re-listing both keeps
    /// every claim published at its own revision under the subscriptions that
    /// derived it: nothing moves, nobody rebases, nothing settles early.
    pub(crate) fn standing_claims_and_reads(&self, job: &Job) -> (Vec<FactKey>, HashSet<fz_engine::FactUse<FactKey>>) {
        let claims = self
            .work_graph
            .output_keys(job)
            .filter_map(|key| key.fact().cloned())
            .collect::<OrderedSet<FactKey>>()
            .into_iter()
            .collect();
        let reads = self
            .work_graph
            .reads(job)
            .cloned()
            .filter_map(super::drive::as_fact_use)
            .collect();
        (claims, reads)
    }

    /// Seeds `job` on the agenda as an outside caller would: a test is a
    /// client of the compiler, so the start carries `Ignition`. The front door
    /// in production is `submit_code`/`submit_module_interface`/`submit_root`,
    /// and every internal expansion carries its own `WorkStartReason`.
    #[cfg(test)]
    pub fn demand(&mut self, job: Job) -> bool {
        self.work_graph
            .enqueue(job, fz_engine::WorkStart::Client(WorkStartReason::Ignition))
    }

    /// The cumulative work-start attribution snapshot for this world: how many
    /// jobs entered the agenda under each `WorkStartReason`, plus the
    /// whole-fact-table-scan count. See `WorkStartReason` for the taxonomy.
    pub fn work_start_tally(&self) -> WorkStartTally {
        self.work_graph.work_start_tally()
    }

    /// The cumulative request accounting for this world: every request to
    /// queue a job by reason, and what became of the entries it started.
    pub fn work_ledger(&self) -> WorkLedger {
        self.work_graph.work_ledger()
    }

    pub(crate) fn clear_unresolved_diagnostics(&mut self) {
        self.reported_unresolved.clear();
    }

    pub(crate) fn clear_reported_warnings(&mut self) {
        self.reported_warnings.clear();
        self.warning_diagnostics.clear();
    }

    /// Replaces what `job` stands behind: its latest completion's refusals,
    /// none when that run found no fault.
    pub(crate) fn hold_refusals(&mut self, tel: &impl Telemetry, job: Job, refusals: Vec<super::semantic::Refusal>) {
        if refusals.is_empty() {
            self.release_refusals(tel, &job);
        } else {
            if !self.held_refusals.contains_key(&job) {
                tel.raw_event2(&["fz", "compiler2", "refusal", "held"], &*self, &job);
            }
            self.held_refusals.insert(job, refusals);
        }
    }

    pub(crate) fn release_refusals(&mut self, tel: &impl Telemetry, job: &Job) {
        if self.held_refusals.remove(job).is_some() {
            tel.raw_event2(&["fz", "compiler2", "refusal", "withdrawn"], &*self, job);
        }
    }

    /// The refusals still standing, one per distinct fault in source order,
    /// with the job that first holds them.
    fn standing_refusals(&self, root: Option<RootId>) -> Option<(Job, Vec<Diagnostic>)> {
        let mut standing = self.proven_refusals(root);
        standing.sort_by(|(left_job, left), (right_job, right)| {
            let (left_span, right_span) = (left.primary.span, right.primary.span);
            left_span
                .source_version
                .as_u32()
                .cmp(&right_span.source_version.as_u32())
                .then(left_span.start.cmp(&right_span.start))
                .then(left_span.end.cmp(&right_span.end))
                .then(left.code.0.cmp(right.code.0))
                .then(left.message.cmp(&right.message))
                .then_with(|| fz_engine::SemanticOrd::semantic_cmp(*left_job, *right_job, self.types()))
        });
        standing
            .dedup_by(|(_, a), (_, b)| a.primary.span == b.primary.span && a.code == b.code && a.message == b.message);
        let job = standing.first()?.0.clone();
        Some((job, standing.into_iter().map(|(_, refusal)| refusal.clone()).collect()))
    }

    pub(crate) fn note_warning_once(&mut self, diagnostic: Diagnostic) {
        debug_assert_eq!(diagnostic.severity, Severity::Warning);
        if self
            .reported_warnings
            .insert(WarningDiagnosticKey::from_diagnostic(&diagnostic))
        {
            self.warning_diagnostics.push(diagnostic);
        }
    }

    pub fn code_text(&self, id: SourceOwner) -> std::sync::Arc<str> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.code.text(id)
    }

    pub(crate) fn source_version(&self, owner: SourceOwner) -> Option<crate::source::SourceVersion> {
        self.code.version(owner)
    }

    pub(crate) fn source_map(&self) -> std::rc::Rc<std::cell::RefCell<crate::source::SourceMap>> {
        self.code.source_map()
    }

    pub fn root_entry(&self, id: RootId) -> RootEntry {
        self.roots.get(id).clone()
    }

    pub(crate) fn activation_key(&mut self, root: RootId, function: FunctionId, inputs: &[Ty]) -> ActivationKey {
        self.canonical_activation_key(root, function, inputs)
    }

    /// The key of a call to a member of a call cycle, holding `seat`. The key
    /// is minted from the inputs it holds: at a slot the seat supplies the
    /// minter is given `any`, which it keeps as it is, so the argument there
    /// takes no part in the key, and the seat then leaves the slot's address
    /// variable in that place.
    pub(crate) fn seated_activation_key(
        &mut self,
        root: RootId,
        function: FunctionId,
        inputs: &[Ty],
        seat: CycleSeat,
    ) -> ActivationKey {
        let any = self.types.any();
        let held: Vec<Ty> = inputs
            .iter()
            .enumerate()
            .map(|(slot, input)| if seat.supplied.contains(slot) { any } else { *input })
            .collect();
        self.canonical_activation_key(root, function, &held)
            .seated(seat, &mut self.types)
    }

    /// The correlated body-input evidence of an activation, once its fact
    /// exists: the canonical antichain of publisher rows. Semantic analysis
    /// reads THIS — each row is analyzed independently, never a column mix.
    pub(crate) fn activation_input_alternatives(&self, key: &ActivationKey) -> Option<&ActivationInputAlternatives> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.fact_revision(&FactKey::ActivationInputs(key.clone()))?;
        self.activation_inputs.get(key)
    }

    /// The column-wise joined projection of the activation's input rows —
    /// correlation-blind by construction. Only for consumers whose question is
    /// genuinely per-column (transport lane typing), after semantic decisions.
    pub(crate) fn activation_inputs_joined(&self, key: &ActivationKey) -> Option<&[Ty]> {
        self.fact_revision(&FactKey::ActivationInputs(key.clone()))?;
        Some(self.activation_inputs.get(key)?.joined())
    }

    /// Whether `key`'s executables stand only while a caller claims it: it has
    /// no input types of its own (`activation_input_types`), so its inputs come
    /// from a caller's evidence alone. A key that names its inputs is the
    /// truth by itself, and its executables stand without a caller.
    pub(crate) fn needs_a_claim(&self, key: &ActivationKey) -> bool {
        self.activation_input_types(key).is_none()
    }

    /// The types an activation's inputs carry: the joined evidence its callers
    /// published, or, for an activation with no input rows, the columns of its
    /// key. `None` when there are no rows and the key's cycle supplies a slot:
    /// that slot has no type to give.
    pub(crate) fn activation_input_types<'a>(&'a self, key: &'a ActivationKey) -> Option<&'a [Ty]> {
        self.activation_inputs_joined(key)
            .or_else(|| key.type_inputs(&self.types))
    }

    pub fn activation_analysis(&self, key: &ActivationKey) -> Option<&ActivationAnalysis> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.activations.get(key).and_then(|slot| slot.analysis())
    }

    /// What the activation last answered: a value, or why it has none. `None`
    /// means nothing is published. Whether a missing value is a proof that
    /// there is none is for `World::conclude_return` to say. A return
    /// published as rows answers their join; reading it here does not count as
    /// a reader having seen it (see `project_activation_return`).
    pub fn activation_return(&mut self, key: &ActivationKey) -> Option<PathResult> {
        self.fact_revision(&FactKey::ReturnType(key.clone()))?;
        self.activations.project_return(&mut self.types, key, false)
    }

    pub(crate) fn project_activation_return(&mut self, key: &ActivationKey) -> Option<PathResult> {
        self.fact_revision(&FactKey::ReturnType(key.clone()))?;
        self.activations.project_return(&mut self.types, key, true)
    }

    pub(crate) fn has_activation_return(&self, key: &ActivationKey) -> bool {
        self.activations.get(key).is_some_and(|slot| slot.has_return_value())
    }

    /// The answer the callee gave for the row that covers `inputs`, and its fact,
    /// when that is narrower than the callee's whole return.
    pub(crate) fn call_return_row(&mut self, key: &ActivationKey, inputs: &[Ty]) -> Option<(FactKey, PathResult)> {
        let slot = self.activations.get(key)?;
        if slot.guarded_returns().is_empty() {
            return None;
        }
        let mut inputs = inputs.to_vec();
        self.types.address_inputs(&mut inputs);
        let rows = slot.guarded_returns();
        let covered = |guard: &[Ty]| {
            inputs.len() == guard.len()
                && inputs
                    .iter()
                    .zip(guard)
                    .all(|(input, guard)| self.types.is_subtype(input, guard))
        };
        let (guard, answer) = rows
            .iter()
            .find(|(guard, _)| **guard == inputs)
            .or_else(|| rows.iter().find(|(guard, _)| covered(guard)))?;
        let value = answer.value_so_far()?;
        if slot.covers_whole_return(&self.types, value) {
            return None;
        }
        let fact = FactKey::ReturnForInputs(key.clone(), std::rc::Rc::clone(guard));
        self.has_fact(&fact).then_some((fact, *answer))
    }

    fn publish_return(
        &mut self,
        key: &ActivationKey,
        evidence: super::semantic::ReturnEvidence,
        clause_returns: BTreeMap<u32, PathResult>,
    ) -> Vec<(FactKey, bool)> {
        let publisher = Job::AnalyzeActivation(key.clone());
        let guards = match &evidence {
            super::semantic::ReturnEvidence::Whole(_) => &[][..],
            super::semantic::ReturnEvidence::Guarded(rows) => rows.as_slice(),
        };
        let mut forwarded = Vec::new();
        for output in self.work_graph.output_keys(&publisher) {
            let DependencyKey::Fact(fact @ FactKey::ReturnForInputs(_, inputs)) = output else {
                continue;
            };
            if guards.iter().any(|(live, _)| live == inputs) || !self.work_graph.has_dependency_consumers(output) {
                continue;
            }
            // A concluded reader cannot rerun against an absent claim. Route it
            // through the whole return before dropping the old guard key.
            let retired = self
                .activations
                .get(key)
                .is_some_and(|slot| slot.guarded_returns().iter().any(|(guard, _)| guard == inputs));
            forwarded.push((fact.clone(), retired));
        }
        let rebased = self.work_graph.rebased(&publisher);
        let whole_changed = match evidence {
            super::semantic::ReturnEvidence::Whole(whole) => self.define_activation_return(key, whole),
            super::semantic::ReturnEvidence::Guarded(rows) => {
                let changes = self
                    .activations
                    .define_guarded_returns(&mut self.types, key, rows, rebased);
                self.report_clash_folds(ClashSite::Return, key.function);
                forwarded.extend(
                    changes
                        .rows
                        .into_iter()
                        .map(|(inputs, moved)| (FactKey::ReturnForInputs(key.clone(), inputs), moved)),
                );
                changes.whole
            }
        };
        forwarded.push((FactKey::ReturnType(key.clone()), whole_changed));
        forwarded.extend(
            self.activations
                .define_clause_returns(
                    &mut self.types,
                    key,
                    if std::env::var_os("FZ_PROBE_NOCLAUSE").is_some() { BTreeMap::new() } else { clause_returns },
                    rebased,
                )
                .into_iter()
                .map(|(body, moved)| (FactKey::ClauseReturn(key.clone(), body), moved)),
        );
        forwarded
    }

    /// What each clause of `key` answered, by its body, as far as it is
    /// published.
    pub(crate) fn clause_returns(&self, key: &ActivationKey) -> Vec<(u32, PathResult)> {
        self.activations.get(key).map_or_else(Vec::new, |slot| {
            slot.clause_returns()
                .iter()
                .map(|(body, answer)| (*body, *answer))
                .collect()
        })
    }

    pub(crate) fn activation_return_evidence(&self, key: &ActivationKey) -> Option<PathResult> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.activations.get(key).and_then(ActivationSlot::return_answer)
    }

    fn conclude_activation_input_contributions(
        &mut self,
        job: &Job,
        previous_output_keys: HashSet<ActivationKey>,
        contributions: Vec<(ActivationKey, ActivationInput)>,
        rebased: bool,
        withdrawn: &HashSet<ActivationKey>,
        reset: &mut RecursiveReset,
    ) -> ContributionReplace<ActivationKey> {
        let next = self.normalize_contributions(job, contributions);
        if rebased || !withdrawn.is_empty() {
            let mut entries = previous_output_keys
                .iter()
                .filter(|key| {
                    withdrawn.contains(*key)
                        || (rebased && next.contains_key(*key) && self.activations.retained_from_prior_submission(key))
                })
                .collect::<Vec<_>>();
            // A retained restart also clears returns in a shared recurrence.
            entries.sort_by(|left, right| {
                self.activations
                    .retained_from_prior_submission(right)
                    .cmp(&self.activations.retained_from_prior_submission(left))
                    .then_with(|| left.semantic_cmp(right, &self.types))
            });
            let mut visited = HashSet::default();
            for entry in entries {
                if self.recursive_seed_narrowed(entry, job, next.get(entry)) {
                    self.reset_recursive_evidence(entry, &mut visited, reset);
                }
            }
        }
        let preserve_frontier = rebased || matches!(job, Job::AnalyzeActivation(_));
        if preserve_frontier {
            self.activation_inputs.conclude_preserving_frontier(
                &mut self.types,
                job.clone(),
                previous_output_keys,
                next,
                withdrawn,
                rebased,
            )
        } else {
            self.activation_inputs
                .conclude(&mut self.types, job.clone(), previous_output_keys, next, false)
        }
    }

    fn recursive_seed_narrowed(
        &mut self,
        entry: &ActivationKey,
        publisher: &Job,
        next: Option<&ActivationInputAlternatives>,
    ) -> bool {
        let reach = &self.static_reach;
        let in_cycle = |function: FunctionId| reach.returns_to(entry.function, function);
        let external = |job: &Job| !matches!(job, Job::AnalyzeActivation(key) if in_cycle(key.function));
        if !in_cycle(entry.function) || !external(publisher) {
            return false;
        }
        let Some(old) = self.activation_inputs.contribution(&self.types, entry, publisher) else {
            return false;
        };
        if Some(old) == next {
            return false;
        }
        let surviving = self
            .activation_inputs
            .contributors(entry)
            .filter(|(job, _)| job != publisher && external(job))
            .map(|(_, rows)| rows);
        let mut seed = ActivationInputAlternatives::join_all(&mut self.types, surviving.chain(next));
        seed.join_assign(old, &mut self.types)
    }

    /// Start the affected recurrence from its external callers again. A row
    /// echoed back around the cycle cannot witness its own continued existence.
    fn reset_recursive_evidence(
        &mut self,
        entry: &ActivationKey,
        visited: &mut HashSet<ActivationKey>,
        reset: &mut RecursiveReset,
    ) {
        let clear_returns = self.activations.retained_from_prior_submission(entry);
        let mut pending = vec![entry.clone()];
        while let Some(key) = pending.pop() {
            if !visited.insert(key.clone()) {
                continue;
            }
            let publisher = Job::AnalyzeActivation(key.clone());
            for output in self.work_graph.output_keys(&publisher) {
                let Some(FactKey::ActivationInputs(callee)) = output.fact() else {
                    continue;
                };
                if !self.reach_returns_to(callee.function, entry.function) {
                    continue;
                }
                let applied = self
                    .activation_inputs
                    .reset_contribution(&mut self.types, callee, &publisher);
                reset.refolds += u64::from(applied.refolded);
                if applied.moved {
                    reset.shifts.push(output.clone());
                }
                pending.push(callee.clone());
            }
            if clear_returns && self.activations.reset_return(&key) {
                reset.returns += 1;
                reset.shifts.extend(
                    self.work_graph
                        .output_keys(&publisher)
                        .filter(|output| {
                            matches!(
                                output.fact(),
                                Some(FactKey::ReturnForInputs(..) | FactKey::ClauseReturn(..))
                            )
                        })
                        .cloned(),
                );
                reset.shifts.push(DependencyKey::Fact(FactKey::ReturnType(key)));
            }
        }
    }

    fn extend_activation_input_contributions(
        &mut self,
        job: &Job,
        contributions: Vec<(ActivationKey, ActivationInput)>,
    ) -> ContributionReplace<ActivationKey> {
        let next = self.normalize_contributions(job, contributions);
        self.activation_inputs.extend(&mut self.types, job.clone(), next)
    }

    fn normalize_contributions(
        &mut self,
        job: &Job,
        mut contributions: Vec<(ActivationKey, ActivationInput)>,
    ) -> HashMap<ActivationKey, ActivationInputAlternatives> {
        for (activation, input) in &mut contributions {
            input.record_entry_reach(&self.types);
            self.types.address_inputs(&mut input.columns);
            self.forget_list_heads_the_key_forgot(activation, &mut input.columns);
            self.types.fold_self_nested_closures_in_inputs(&mut input.columns);
        }
        let joint = if let Job::AnalyzeActivation(caller) = job {
            let offers = contributions
                .iter()
                .filter(|(key, _)| key == caller)
                .map(|(_, row)| row);
            let fold = self.activation_inputs.get(caller).and_then(|standing| {
                if offers.clone().all(|o| o.bounded) {
                    None
                } else {
                    standing.fold_joint_step(&mut self.types, offers)
                }
            });
            self.report_clash_folds(ClashSite::Evidence, caller.function);
            fold.map(|fold| (caller, fold))
        } else {
            None
        };
        let mut next = HashMap::<ActivationKey, ActivationInputAlternatives>::default();
        for (activation, mut input) in contributions {
            if let Some((caller, (column, folded))) = joint
                && caller == &activation
            {
                if next.contains_key(caller) {
                    continue;
                }
                input.columns[column] = folded;
            } else if !input.bounded {
                self.fold_clashes_against_standing_row(&activation, &mut input);
            }
            let row = ActivationInputRow::new(input.columns, input.passed);
            let row = match input.rung {
                Some(rung) => row.on_rung(rung),
                None => row,
            };
            match next.entry(activation) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(ActivationInputAlternatives::from_row(row));
                }
                std::collections::hash_map::Entry::Occupied(mut entry) => {
                    entry.get_mut().push_row(&mut self.types, row);
                }
            }
        }
        next
    }

    /// A summarized list takes its head precision from the key. A constructed
    /// prefix carries positional evidence for a clause (such as a saved value
    /// in a frame's second cell), which the body needs even at a shared key.
    fn forget_list_heads_the_key_forgot(&mut self, activation: &ActivationKey, columns: &mut [Ty]) {
        for (slot, column) in columns.iter_mut().enumerate() {
            let forgets = match activation.slot(&self.types, slot) {
                KeySlot::Type(key) => self.types.forget_list_heads(&key) == key,
                KeySlot::Supplied => true,
            };
            if forgets {
                *column = self.types.forget_summary_heads(column);
            }
        }
    }

    /// Fold each column of a new contribution where taking it in would make
    /// the activation's joined column repeat itself. The fold is asked of the
    /// joined column grown by the contribution, because the join is what
    /// climbs: two callsites that each wrap the accumulator under their own
    /// tag fold into one recursive type only when their growth is judged
    /// together, while folding each against its own history leaves two
    /// partial recursive types that no union merges.
    fn fold_clashes_against_standing_row(&mut self, activation: &ActivationKey, input: &mut ActivationInput) {
        let Some(standing) = self.activation_inputs.get(activation) else {
            return;
        };
        for (i, (prior, column)) in standing.joined().iter().zip(&mut input.columns).enumerate() {
            if !input.literals.contains(&i)
                && let Some(folded) = self.types.clash_fold_join(*prior, *column)
            {
                *column = folded;
            }
        }
        self.report_clash_folds(ClashSite::Evidence, activation.function);
    }

    /// The targets this callsite NAMED. A callsite the walk never reached and
    /// one it reached without resolving both answer this question the same
    /// way -- no targets -- which is why lowering and demand read one
    /// accessor. Ask [`World::callsite_resolution`] when the difference is the
    /// question.
    pub fn callsite_summary(&self, key: &CallSiteKey) -> Option<&CallSiteSummary> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.callsites.resolved(key)
    }

    /// The callsite's published answer itself, unresolved state included.
    pub fn callsite_resolution(&self, key: &CallSiteKey) -> Option<&CallSiteAnswer> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.callsites.get(key)
    }

    pub(crate) fn callsite_activations(&self, key: &CallSiteKey) -> impl Iterator<Item = &ActivationKey> + use<'_> {
        self.callsite_summary(key)
            .into_iter()
            .flat_map(CallSiteSummary::activations)
    }

    pub(crate) fn executable_facts(
        &self,
        key: &ExecutableKey,
    ) -> Option<&std::rc::Rc<super::executable_facts::ExecutableFacts>> {
        self.fact_revision(&FactKey::ExecutableFacts(key.clone()))?;
        self.executable_facts.get(key)
    }

    /// Who may enter the callable, or `None` while nothing has looked.
    pub(crate) fn unseen_caller(&self, key: &CallableConstructionKey) -> Option<&UnseenCaller> {
        self.fact_revision(&FactKey::UnseenCaller(key.clone()))?;
        self.unseen_callers.get(key)
    }

    pub(crate) fn callable_construction_targets(
        &self,
        key: &CallableConstructionTargetsKey,
    ) -> Option<&[CallableConstructionTarget]> {
        self.fact_revision(&FactKey::CallableConstructionTargets(key.clone()))?;
        self.callable_construction_targets.get(key).map(Box::as_ref)
    }

    pub(crate) fn runtime_demand(&self, key: &ExecutableKey) -> Option<&std::rc::Rc<ExecutableRuntimeDemand>> {
        self.fact_revision(&FactKey::RuntimeDemand(key.clone()))?;
        self.runtime_demands.get(key)
    }

    #[cfg(test)]
    pub(crate) fn runtime_demand_facts(
        &self,
    ) -> impl Iterator<Item = (&ExecutableKey, &std::rc::Rc<ExecutableRuntimeDemand>)> {
        self.runtime_demands
            .iter()
            .filter(|(key, _)| self.fact_revision(&FactKey::RuntimeDemand((*key).clone())).is_some())
    }

    pub(crate) fn runtime_demand_inputs(&self, key: &ExecutableKey) -> Option<&[RuntimeDemand]> {
        self.fact_revision(&FactKey::RuntimeDemandInputs(key.clone()))?;
        self.runtime_demand_inputs
            .get(key)
            .map(|answer| answer.demands.as_slice())
    }

    #[cfg(debug_assertions)]
    pub(crate) fn assert_demand_groups_share_a_submission(&self) {
        self.work_graph.assert_group_members(|members| {
            let mut stamps = members.iter().filter_map(|member| match member {
                Job::DeriveRuntimeDemand(key) => self.runtime_demand_inputs.get(key).map(|answer| answer.submission),
                _ => None,
            });
            let first = stamps.next();
            stamps.all(|stamp| Some(stamp) == first)
        });
    }

    /// Restart an open runtime-demand group when one of its standing answers
    /// predates the current source submission. The scheduler owns membership;
    /// World owns the answer and contribution stores.
    pub(crate) fn restart_stale_demand_group(&mut self, member: &ExecutableKey) -> Option<DemandGroupRun> {
        let job = Job::DeriveRuntimeDemand(member.clone());
        let members = self.work_graph.open_group_members(&job)?;
        let inputs = members.iter().filter_map(|job| match job {
            Job::DeriveRuntimeDemand(key) => Some(key),
            _ => None,
        });
        let current = self.activations.current_submission();
        let mut run = DemandGroupRun {
            members: members.len(),
            ..Default::default()
        };
        if inputs.clone().any(|key| {
            self.runtime_demand_inputs
                .get(key)
                .is_some_and(|answer| answer.submission != current)
        }) {
            for key in inputs {
                if self.runtime_demand_inputs.remove(key).is_some() {
                    run.answers_cleared += 1;
                    run.shifts
                        .push(DependencyKey::Fact(FactKey::RuntimeDemandInputs(key.clone())));
                }
                if self.runtime_demands.remove(key).is_some() {
                    run.shifts
                        .push(DependencyKey::Fact(FactKey::RuntimeDemand(key.clone())));
                }
                for publisher in members.iter() {
                    if self
                        .runtime_demand_input_contributions
                        .reset_contribution(&mut self.types, key, publisher)
                        .moved
                    {
                        run.asks_reset += 1;
                        run.shifts
                            .push(DependencyKey::Fact(FactKey::RuntimeDemandInput(key.clone())));
                    }
                }
            }
        }
        Some(run)
    }

    /// Whether an ask reaches `executable` from outside its call cycle,
    /// directly or through the asks of other members of the cycle. Members
    /// that only ask each other own nothing: a cycle an edit left behind keeps
    /// asking itself, and must not keep itself alive. Every member's asks it
    /// looks at are read, so an owner arriving or leaving reruns the reader.
    pub(crate) fn runtime_demand_owned(&self, executable: &ExecutableKey, uses: &mut UseCollector) -> bool {
        let asks = &self.runtime_demand_input_contributions;
        let mut seen = HashSet::default();
        let mut pending = vec![executable];
        while let Some(asked) = pending.pop() {
            if !seen.insert(asked) {
                continue;
            }
            uses.read(FactKey::RuntimeDemandInput(asked.clone()));
            if asks.has_outside_contributor(asked) {
                return true;
            }
            pending.extend(asks.contributors(asked).filter_map(|(asker, _)| match asker {
                Job::DeriveRuntimeDemand(member) => Some(member),
                _ => None,
            }));
        }
        false
    }

    pub(crate) fn runtime_demand_input(&self, key: &ExecutableKey) -> Option<&TargetDemandContribution> {
        self.runtime_demand_input_contributions.get(key)
    }

    /// The root that runs the macro `function`. Its `__CALLER__` is the
    /// `%Macro.Env{}` the compiler builds for every call site; the quoted
    /// arguments are any term.
    pub(crate) fn macro_root(&mut self, function: FunctionId) -> RootId {
        if let Some(root) = self.macro_roots.get(&function).copied() {
            return root;
        }
        let caller = self.macro_env_ty();
        let (source, surface) = self.function_definition(function);
        let width = 1 + source.capture_params.len() + surface.arity();
        let any = self.types.any();
        let mut input = vec![any; width];
        input[0] = caller;
        let root = self.roots.define(RootEntry {
            function,
            input,
            need: ExecutableNeed::Value,
            kind: RootKind::Macro,
        });
        self.macro_roots.insert(function, root);
        root
    }

    /// The type of the env the compiler projects for a macro call: `%Macro.Env{}`
    /// with the fields `env_projection` fills. It is built from those fields,
    /// not read from the struct's schema, because the macros that define
    /// `Macro.Env` itself run before that schema exists.
    fn macro_env_ty(&mut self) -> Ty {
        let module = self.reference_module(env_projection::macro_env_module_name());
        let any = self.types.any();
        let fields = env_projection::MACRO_ENV_FIELDS.map(String::from);
        struct_value_ty(
            &self.modules,
            &mut self.types,
            module,
            &fields,
            &[any; env_projection::MACRO_ENV_FIELDS.len()],
        )
    }

    pub(crate) fn set_output(&mut self, output: Box<dyn fz_runtime::output::OutputSink>) {
        self.output = output;
    }

    pub(crate) fn output(&self) -> &dyn fz_runtime::output::OutputSink {
        self.output.as_ref()
    }

    pub(crate) fn memoized_macro_expansion(
        &self,
        function: FunctionId,
        source: &QuotedSourceRoot,
        scope: ScopeSnapshot,
        context: ExpansionContext,
        call_site: &CallSite,
        product: &Rc<BackendProgram>,
    ) -> Option<MacroExpansion> {
        let entry = self.macro_memos.get(&function)?.expansions.get(&MacroInvocationKey {
            source: source.clone(),
            scope,
            context,
            call_site: call_site.clone(),
        })?;
        let retained_product = entry.product.upgrade()?;
        Rc::ptr_eq(&retained_product, product).then(|| entry.output.clone())
    }

    pub(crate) fn memoize_macro_expansion(
        &mut self,
        function: FunctionId,
        source: QuotedSourceRoot,
        scope: ScopeSnapshot,
        context: ExpansionContext,
        call_site: CallSite,
        product: &Rc<BackendProgram>,
        output: MacroExpansion,
    ) {
        self.macro_memos.entry(function).or_default().expansions.insert(
            MacroInvocationKey {
                source,
                scope,
                context,
                call_site,
            },
            MemoizedMacroExpansion {
                product: Rc::downgrade(product),
                output,
            },
        );
    }

    /// The evaluator of `expr` as an earlier walk built it, when `function`
    /// was last evaluated for the same `expr` (its source node) with the same
    /// `bindings`, else the one `build` makes, which is remembered in its
    /// place. The evaluator carries its bindings' values in its source, so a
    /// binding that took a new value (its own expression ran again) makes a
    /// different evaluator. The macro memo keys on
    /// the invocation node, so a walk that runs again reaches the memoized run
    /// only by handing it the same node; the evaluator lives and dies with that
    /// memo (`retire_macro_memos_for_root`). An evaluator is named by its
    /// ordinal in the walk, so an item inserted before it shifts the ordinals
    /// after it: their entries are replaced and their expressions run again.
    pub(crate) fn definition_time_evaluator(
        &mut self,
        function: FunctionId,
        expr: &QuotedSourceRoot,
        bindings: &[definition_time::BodyBinding],
        build: impl FnOnce() -> definition_time::Evaluator,
    ) -> definition_time::Evaluator {
        if let Some(remembered) = self.macro_memos.get(&function).and_then(|memo| memo.evaluator.as_ref())
            && remembered.expr == *expr
            && remembered.bindings == bindings
        {
            return remembered.evaluator.clone();
        }
        let evaluator = build();
        self.macro_memos.entry(function).or_default().evaluator = Some(RememberedEvaluator {
            expr: expr.clone(),
            bindings: bindings.to_vec(),
            evaluator: evaluator.clone(),
        });
        evaluator
    }

    #[cfg(test)]
    pub(crate) fn definition_time_evaluator_count(&self) -> usize {
        self.macro_memos
            .values()
            .filter(|memo| memo.evaluator.is_some())
            .count()
    }

    pub(crate) fn retire_macro_memos_for_root(&mut self, root: RootId) {
        let function = self.root_entry(root).function;
        if self.macro_roots.get(&function) == Some(&root) {
            self.macro_memos.remove(&function);
        }
    }

    #[cfg(test)]
    pub(crate) fn macro_expansion_count(&self, function: FunctionId) -> usize {
        self.macro_memos.get(&function).map_or(0, |memo| memo.expansions.len())
    }

    /// The module already known by `name`, if any is.
    pub fn module_named(&self, name: &ModuleName) -> Option<ModuleId> {
        self.modules.named(name)
    }

    pub fn reference_module(&mut self, name: ModuleName) -> ModuleId {
        self.modules.reference(name)
    }

    /// The module `defimpl protocol, for: target` defines: the module named
    /// `Protocol.Target`, as Elixir names it.
    pub(crate) fn reference_protocol_impl_module(&mut self, protocol: ModuleId, target: ModuleId) -> ModuleId {
        let impl_name = self.protocol_impl_name(protocol, target);
        self.modules.reference(impl_name)
    }

    /// `Module.concat(protocol, target)`.
    pub(crate) fn protocol_impl_name(&self, protocol: ModuleId, target: ModuleId) -> ModuleName {
        let protocol = self.module_name(protocol).expect("named protocol");
        let target = self.module_name(target).expect("named implementation target");
        ModuleName::from_segments(protocol.segments().iter().chain(target.segments()).cloned().collect())
    }

    pub fn reference_child_module(&mut self, parent: ModuleId, local_name: &str) -> ModuleId {
        let name = self.qualified_module_name(parent, local_name);
        self.modules.reference(name)
    }

    pub fn define_module_interface(&mut self, id: ModuleId, interface: ModuleInterface) -> bool {
        self.modules.define_interface(id, interface)
    }

    pub(crate) fn merge_module_interface_expectations(
        &self,
        id: ModuleId,
        mut interface: ModuleInterface,
    ) -> ModuleInterface {
        if let Some(prior) = self.module_interface_if_present(id) {
            interface.inherit_expectations_from(prior);
        }
        interface
    }

    pub fn index_module_body(
        &mut self,
        id: ModuleId,
        owner: SourceOwner,
        parent: ModuleId,
        source: QuotedSourceRoot,
        span: Span,
        surface: super::quoted_surface::ScopeSurface,
    ) -> bool {
        if !self.keeps_definition(id, owner, span) {
            return false;
        }
        self.source_declarations.note_module(owner, id);
        self.modules.index_body(id, owner, parent, source, span, surface)
    }

    pub fn index_protocol_module(
        &mut self,
        id: ModuleId,
        owner: SourceOwner,
        parent: ModuleId,
        source: QuotedSourceRoot,
        span: Span,
        surface: super::quoted_surface::ScopeSurface,
    ) -> bool {
        if !self.keeps_definition(id, owner, span) {
            return false;
        }
        self.source_declarations.note_module(owner, id);
        self.modules.index_protocol(id, owner, parent, source, span, surface)
    }

    pub fn index_protocol_impl_module(
        &mut self,
        id: ModuleId,
        owner: SourceOwner,
        parent: ModuleId,
        source: QuotedSourceRoot,
        span: Span,
        impl_source: super::identity::ProtocolImplSource,
    ) -> bool {
        if !self.keeps_definition(id, owner, span) {
            return false;
        }
        self.source_declarations.note_module(owner, id);
        self.modules
            .index_protocol_impl(id, owner, parent, source, span, impl_source)
    }

    /// Whether the definition written at `span` is the one module `id` keeps.
    /// A module name is its atom, so a second definition of it replaces the
    /// first, as Elixir's does: the later one in source order is kept, and
    /// the compile warns where it is written.
    /// Whether a definition of `id` written at `span` in `owner` replaces the
    /// one already indexed. The later definition is kept: the one submitted
    /// later, and within one submission the one written further down. Text
    /// submitted before is the source entry it was, so a span alone does not
    /// say which definition is later; the owner, one per submission, does.
    fn keeps_definition(&mut self, id: ModuleId, owner: SourceOwner, span: Span) -> bool {
        let Some((kept_owner, kept)) = self.modules.get(id).source().map(|source| (source.owner, source.span)) else {
            return true;
        };
        if kept == span || kept.is_dummy() || span.is_dummy() {
            return true;
        }
        let name = self.module_name(id).expect("an indexed module has a name").to_string();
        self.note_warning_once(super::source_diagnostics::redefined_module_diagnostic(
            kept.max(span),
            &name,
        ));
        (owner, span) > (kept_owner, kept)
    }

    /// Scopes `id` as declared in `enclosing`: its body sees what `enclosing`
    /// imports and aliases and what is defined outside any module, but not the
    /// functions, macros, types and attributes of a module around it.
    /// `__MODULE__` names the module itself. This is the one place a module's
    /// own name enters its scope, so every position that writes a module name
    /// resolves `__MODULE__` through `resolve_module_name`.
    pub fn scope_module(&mut self, id: ModuleId, enclosing: Namespace) {
        let functions = &self.functions;
        let inherited = self.namespaces.without_definitions(enclosing, |symbol| match symbol {
            NamespaceSymbol::Function(function)
            | NamespaceSymbol::Macro(function)
            | NamespaceSymbol::Callable(function) => !functions.reference_for(*function).module.is_global(),
            NamespaceSymbol::Type(name) => !name.module.is_global(),
            NamespaceSymbol::Module(_) | NamespaceSymbol::Splice(_) => false,
        });
        let base = self.bind_namespace(inherited, ENCLOSING_MODULE, NamespaceSymbol::Module(id));
        self.modules.scope(id, base);
    }

    pub fn reference_function(
        &mut self,
        module: ModuleId,
        name: impl AsRef<str> + Into<String>,
        arity: usize,
    ) -> FunctionId {
        let id = self.functions.reference(module, self.modules.name(module), name, arity);
        self.share_callable_origin(id);
        id
    }

    /// References a callable and records what its declaration said it is, so a
    /// later reader holding the id knows whether it is a macro without waiting
    /// for the owning module's interface.
    pub fn reference_declared_callable(
        &mut self,
        module: ModuleId,
        name: impl AsRef<str> + Into<String>,
        arity: usize,
        kind: DeclaredCallableKind,
    ) -> FunctionId {
        let id = self.reference_function(module, name, arity);
        self.functions.declare_kind(id, kind);
        id
    }

    pub(crate) fn declared_callable_kind(&self, function: FunctionId) -> Option<DeclaredCallableKind> {
        self.functions.declared_kind(function)
    }

    /// Share a minted function's typed origin with the type lattice before any
    /// literal can name it. The function interner owns uniqueness, not a scan of
    /// rendered callable labels.
    fn share_callable_origin(&mut self, id: FunctionId) {
        self.types.define_callable_origin(
            ClosureTarget(id.as_u32()),
            std::sync::Arc::clone(&self.functions.reference_for(id).denotation),
        );
    }

    /// Holds a `@type` declaration's unresolved decl — parsed body plus the
    /// namespace captured at its scope — under its identity, for
    /// `DeriveTypeDef` to read. No resolution, no type-algebra. The event is
    /// the surface-tier signal that a type name became a referenceable identity.
    pub fn type_decl(&self, name: &TypeName) -> Option<&NotedTypeDecl> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.type_decls.get(name)
    }

    /// Resolves a type-position name against a captured scope to its identity,
    /// or `None` when it is not a named type (a builtin scalar, a free type
    /// variable, or an unresolvable bare name — all of which resolution, not
    /// the reference walk, decides). A dotted path resolves its module prefix
    /// and mints the provider module the way an import does; a bare name finds
    /// a `Type` binding in scope. Arity comes from the use site, so `t` and
    /// `t(a)` reference distinct identities.
    pub(crate) fn reference_type(&mut self, scope: Namespace, path: &[String], arity: usize) -> Option<TypeName> {
        match path {
            [] => None,
            [name] => self.lookup_type_name(scope, name).map(|bound| TypeName {
                module: bound.module,
                name: name.clone(),
                arity,
            }),
            [prefix @ .., leaf] => {
                let module = self.resolve_module_name(scope, &ModuleName::from_segments(prefix.to_vec()));
                Some(TypeName {
                    module,
                    name: leaf.clone(),
                    arity,
                })
            }
        }
    }

    fn lookup_type_name(&self, head: Namespace, name: &str) -> Option<TypeName> {
        match self
            .namespaces
            .lookup_matching(head, name, |symbol| matches!(symbol, NamespaceSymbol::Type(_)))
        {
            Some(NamespaceSymbol::Type(type_name)) => Some(type_name.clone()),
            _ => None,
        }
    }

    /// Records the type names a function's contract surface references — its
    /// later `TypeDefined` wait-set (fz-rh2.12.4).
    // Consumed by the contract re-seat (fz-rh2.12.4); recorded one inch ahead.
    pub(crate) fn function_type_refs(&self, function: FunctionId) -> &[TypeName] {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.type_refs.function_refs(function)
    }

    /// Records the type names a `@type` body references — the wait-set
    /// `DeriveTypeDef` resolves against before minting the symbol (fz-rh2.12.2).
    /// The type names a `@type` body references — `DeriveTypeDef`'s wait-set.
    pub(crate) fn type_def_refs(&self, name: &TypeName) -> &[TypeName] {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.type_refs.type_refs(name)
    }

    /// The cycle of `@type`s that name each other which `name` belongs to,
    /// in order, `name` included; empty when no path through the noted
    /// declarations leads from `name` back to itself. A name whose
    /// declaration is not noted yet leads nowhere: its own job, once noted,
    /// is the one that sees the whole cycle.
    pub(crate) fn type_def_cycle(&self, name: &TypeName) -> Vec<TypeName> {
        let reached = self.type_names_reached_from(name);
        if !reached.contains(name) {
            return Vec::new();
        }
        reached
            .into_iter()
            .filter(|member| member == name || self.type_names_reached_from(member).contains(name))
            .collect()
    }

    fn type_names_reached_from(&self, from: &TypeName) -> BTreeSet<TypeName> {
        let mut reached = BTreeSet::new();
        let mut pending = self.type_def_refs(from).to_vec();
        while let Some(next) = pending.pop() {
            if self.type_decl(&next).is_some() && reached.insert(next.clone()) {
                pending.extend(self.type_def_refs(&next).iter().cloned());
            }
        }
        reached
    }

    /// Records the struct modules a `@type` body's `%Mod{...}` records name
    /// — the `StructDefined` half of `DeriveTypeDef`'s wait-set, alongside
    /// `record_type_def_refs`'s `TypeDefined` half (fz-rh2.17.5.6.10).
    pub(crate) fn record_type_def_struct_refs(&mut self, name: TypeName, mut refs: Vec<ModuleId>) {
        dedup_module_ids(&mut refs);
        self.type_refs.record_type_structs(name, refs);
    }

    /// The struct modules a `@type` body references — `DeriveTypeDef`'s
    /// `StructDefined` wait-set.
    pub(crate) fn type_def_struct_refs(&self, name: &TypeName) -> &[ModuleId] {
        self.type_refs.type_struct_refs(name)
    }

    /// Records the struct modules a function's type positions (`@spec`, param
    /// annotations, extern contract) reference — the `StructDefined` wait-set
    /// the contract and entry-dispatch jobs resolve against, the function
    /// mirror of `record_type_def_struct_refs`.
    pub(crate) fn record_function_type_struct_refs(&mut self, function: FunctionId, mut refs: Vec<ModuleId>) {
        dedup_module_ids(&mut refs);
        self.type_refs.record_function_structs(function, refs);
    }

    /// The struct modules a function's type positions reference — the
    /// contract/entry-dispatch `StructDefined` wait-set.
    pub(crate) fn function_type_struct_refs(&self, function: FunctionId) -> &[ModuleId] {
        self.type_refs.function_struct_refs(function)
    }

    /// Publishes a resolved type definition under `name` and emits the
    /// callee-tier `type defined` signal. The definition and the interner ride
    /// the event as opaque refs, so handlers that want the resolved surface
    /// render it themselves at event time.
    #[cfg(test)]
    pub(crate) fn type_def(&self, name: &TypeName) -> Option<&TypeDef> {
        self.type_defs.get(name)
    }

    /// `name`'s definition instantiated at `args`, or `None` when it has not
    /// been published.
    pub(crate) fn instantiate_type_def(&mut self, name: &TypeName, args: &[Ty]) -> Option<Ty> {
        let def = self.type_defs.get(name)?;
        Some(def.instantiate(&mut self.types, args))
    }

    /// Reads `module`'s resolved `defstruct`, if `StructDefined(module)` has
    /// published one. There is no scan to fall back to: the protocol-impl-target
    /// classification and `struct_assertion_ty` read schemas through here.
    pub(crate) fn struct_def(&self, module: ModuleId) -> Option<&StructDef> {
        self.struct_defs.get(module)
    }

    /// Publishes a resolved `defstruct` under `module` and emits the
    /// callee-tier `struct_def defined` signal, mirroring `define_type_def`.
    /// This store is the single source of truth for struct schemas:
    /// `resolve.rs`'s `TypeExpr::StructRecord` path (via `struct_def_fields`),
    /// struct-literal/pattern lowering, protocol-impl-target classification,
    /// `struct_assertion_ty`, and root packaging all read it.
    /// The precise, durable reader over `defstruct`'s ordered fields:
    /// `resolve.rs`'s `TypeExpr::StructRecord` classification reads this once
    /// it needs the schema. This never has an opinion when the fact has not
    /// published yet — callers that need the answer wait on
    /// `FactKey::StructDefined(module)` first (see `jobs::types::derive_type_def`).
    pub(crate) fn struct_def_fields(&self, module: ModuleId) -> Option<&[String]> {
        self.struct_defs.get(module).map(|def| def.fields.as_slice())
    }

    /// What to say of each of `written` that `module`'s struct does not
    /// declare. Only a published struct can answer.
    pub(crate) fn undeclared_struct_fields<'a>(
        &self,
        module: ModuleId,
        written: impl Iterator<Item = &'a str>,
    ) -> Vec<String> {
        let Some(declared) = self.struct_def_fields(module) else {
            return Vec::new();
        };
        written
            .filter(|field| !declared.iter().any(|declared| declared == field))
            .map(|field| {
                let name = self.diagnosed_module_name(module);
                format!("struct `{name}` has no field `{field}`")
            })
            .collect()
    }

    /// Records that `module` was used as a struct from `requester`, even when
    /// the reference named no fields. `unresolved_struct_issue` uses this
    /// module-level obligation to report a non-struct module at the reference
    /// site rather than falling back to a generated span.
    pub(crate) fn note_struct_reference_expectation(&mut self, module: ModuleId, requester: InterfaceRequester) {
        self.struct_expectations
            .record_reference(module, StructReferenceExpectation { requester });
    }

    pub(crate) fn protocol_dispatch(&self, protocol: ModuleId) -> Option<&ProtocolDispatch> {
        self.protocol_dispatches.get(protocol)
    }

    /// Records, from already-resolved ids, that `provider` declares the
    /// `(protocol, target)` impl. Resolution of the `defimpl`'s names happens at
    /// scope time where the namespace is available; this stores only ids.
    pub(crate) fn register_protocol_impl_provider(
        &mut self,
        protocol: ModuleId,
        target: ModuleId,
        provider: ModuleId,
    ) -> bool {
        self.protocol_impl_providers
            .register(ProtocolImplKey { protocol, target }, provider)
    }

    /// Every `(target, provider)` impl recorded for a protocol. The semantic
    /// tier reads this to demand a provider's definition for a matching
    /// receiver.
    pub(crate) fn protocol_impl_providers(&self, protocol: ModuleId) -> Vec<(ModuleId, ModuleId)> {
        self.protocol_impl_providers.providers_for_protocol(protocol)
    }

    /// Records that a value can name `module`: its source is indexed, or a
    /// lowered body writes its name as a value. Returns whether that is news.
    pub(crate) fn note_nameable_module(&mut self, module: ModuleId) -> bool {
        let name = self
            .module_name(module)
            .cloned()
            .expect("a module a value can name has a name");
        self.nameable_modules.note(name, module)
    }

    /// Every module a value can name, ordered by name.
    pub(crate) fn nameable_modules(&self) -> impl Iterator<Item = ModuleId> + '_ {
        self.nameable_modules.modules()
    }

    /// Records that a raise of `kind` in `root`'s program can hand a handler
    /// `raised`, and that a value can name an exception's module: a raised
    /// exception is asked for its message through it. The facts this is news
    /// to join `changed`. A raise every handler is already handed is not kept:
    /// it would change nothing a handler reads.
    pub(crate) fn note_raisable(&mut self, root: RootId, kind: RaiseKind, raised: Raised, changed: &mut Vec<FactKey>) {
        if let Raised::Exception { module, .. } | Raised::Declared(module) = raised
            && self.note_nameable_module(module)
        {
            changed.push(FactKey::NameableModules);
        }
        if self.handler_is_handed(root, kind, raised) {
            return;
        }
        if self.raisable.entry(root).or_default().note(kind, raised) {
            changed.push(FactKey::Raisable(root));
        }
    }

    /// Whether every handler of `kind` in `root`'s program is already handed
    /// all that `raised` is. A declared exception is its declaration's shape
    /// once that has published. Until then it covers nothing, and only what
    /// covers every exception of its module covers it.
    fn handler_is_handed(&mut self, root: RootId, kind: RaiseKind, raised: Raised) -> bool {
        let Some(of_kind) = self.raisable.get(&root).map(|raisable| raisable.of(kind)) else {
            return false;
        };
        if of_kind.anything_else() {
            return true;
        }
        let shapes = of_kind.shapes().collect::<Vec<_>>();
        let (Raised::Exception { module, .. } | Raised::Declared(module)) = raised else {
            return false;
        };
        let is_noted = of_kind.declared().any(|declared| declared == module);
        let declared = self
            .struct_defs
            .get(module)
            .is_some()
            .then(|| self.declared_exception(module));
        let raised = match raised {
            Raised::Exception { shape, .. } => shape,
            _ => declared.unwrap_or_else(|| self.exception_ty(module)),
        };
        let handed = self.union_of(shapes.into_iter().chain(declared.filter(|_| is_noted)));
        self.types.is_subtype(&raised, &handed)
    }

    /// The exception modules whose declared exception a raise of `kind` can
    /// hand a handler in `root`'s program and `binds` binds, while no raise of
    /// that kind hands over any other value. A reader waits for each one's
    /// `StructDefined` before it asks `raisable_ty`.
    pub(crate) fn raisable_declarations<'a>(
        &'a self,
        root: RootId,
        kind: RaiseKind,
        binds: &'a HandlerBinds,
    ) -> impl Iterator<Item = ModuleId> + 'a {
        self.raisable
            .get(&root)
            .map(|raisable| raisable.of(kind))
            .filter(|of_kind| !of_kind.anything_else())
            .into_iter()
            .flat_map(|of_kind| of_kind.declared())
            .filter(|module| binds.binds(*module))
    }

    /// The type of what a raise of `kind` hands a handler in `root`'s
    /// program whose clauses bind `binds`: the union of every shape of
    /// exception that program can raise and of each declared exception it can
    /// raise, and `any` once some raise hands over another value. A declared
    /// exception a clause binds is its declaration's shape; one no clause
    /// binds passes the handler unread, so it is only its module's exception,
    /// which needs no definition. `None` while the program raises nothing of
    /// that kind.
    pub(crate) fn raisable_ty(&mut self, root: RootId, kind: RaiseKind, binds: &HandlerBinds) -> Option<Ty> {
        let of_kind = self.raisable.get(&root)?.of(kind);
        if of_kind.is_empty() {
            return None;
        }
        if of_kind.anything_else() {
            return Some(self.types.any());
        }
        let shapes = of_kind.shapes().collect::<Vec<_>>();
        let declared = of_kind.declared().collect::<Vec<_>>();
        let shapes = self.union_of(shapes);
        Some(declared.into_iter().fold(shapes, |so_far, module| {
            let exception = if binds.binds(module) {
                self.declared_exception(module)
            } else {
                self.exception_ty(module)
            };
            self.types.union(so_far, exception)
        }))
    }

    fn union_of(&mut self, tys: impl IntoIterator<Item = Ty>) -> Ty {
        let none = self.types.none();
        tys.into_iter().fold(none, |so_far, ty| self.types.union(so_far, ty))
    }

    /// What a value of `ty` is when raised: an exception shape for each
    /// struct alternative it lists when it is surely an exception, and
    /// otherwise anything.
    pub(crate) fn raised_by(&mut self, ty: &Ty) -> Vec<Raised> {
        let Some(listed) = self.types.listed_structs(ty) else {
            return vec![Raised::Anything];
        };
        let modules = listed
            .into_iter()
            .map(|name| self.reference_module(name))
            .collect::<Vec<_>>();
        let none = self.types.none();
        let exceptions = modules.iter().fold(none, |so_far, module| {
            let exception = self.exception_ty(*module);
            self.types.union(so_far, exception)
        });
        if !self.types.is_subtype(ty, &exceptions) {
            return vec![Raised::Anything];
        }
        modules
            .into_iter()
            .map(|module| {
                let exception = self.exception_ty(module);
                let of_module = self.types.intersect(*ty, exception);
                let shape = self.proven_exception_ty(module, &of_module);
                Raised::Exception { module, shape }
            })
            .collect()
    }

    /// An exception the runtime builds of `module` from its declaration: every
    /// declared field is present, none is typed, and the runtime adds no other
    /// key. Its reader waits for `StructDefined(module)` first.
    pub(crate) fn declared_exception(&mut self, module: ModuleId) -> Ty {
        let fields = &self
            .struct_defs
            .get(module)
            .expect("a declared exception's reader waits for its defexception")
            .fields;
        let any = self.types.any();
        let is_exception = self.types.bool_lit(true);
        let tys = fields
            .iter()
            .map(|name| if name == EXCEPTION_FIELD { is_exception } else { any })
            .collect::<Vec<_>>();
        closed_struct_value_ty(&self.modules, &mut self.types, module, fields, &tys)
    }

    /// A struct of `module` that says it is an exception, with each key
    /// `value` proves present held as `any`, and no other key when `value`
    /// holds none. A field can hold another exception, so no field's type is
    /// kept.
    fn proven_exception_ty(&mut self, module: ModuleId, value: &Ty) -> Ty {
        let any = self.types.any();
        let is_exception = self.types.bool_lit(true);
        let mut names = Vec::new();
        let mut tys = Vec::new();
        for key in self.types.map_known_keys(value) {
            let MapKey::Atom(name) = key else { continue };
            let present = self.types.map(&[(MapKey::Atom(name.clone()), any)]);
            if name == "__struct__" || !self.types.is_subtype(value, &present) {
                continue;
            }
            tys.push(if name == EXCEPTION_FIELD { is_exception } else { any });
            names.push(name);
        }
        let closed = closed_struct_value_ty(&self.modules, &mut self.types, module, &names, &tys);
        if self.types.is_subtype(value, &closed) {
            return closed;
        }
        self.struct_value_ty(module, &names, &tys)
    }

    /// A struct of `module` that says it is an exception, its other fields
    /// left open.
    fn exception_ty(&mut self, module: ModuleId) -> Ty {
        let is_exception = self.types.bool_lit(true);
        self.struct_value_ty(module, &[EXCEPTION_FIELD.to_string()], &[is_exception])
    }

    /// The qualified tag a nominal `@type` (`refines` / `opaque`) brands under.
    /// A top-level type owns no module, so its tag is its bare name; a module
    /// type is tagged `Module.Path::name`.
    pub(crate) fn qualified_type_tag(&self, name: &TypeName) -> String {
        if name.module.is_global() {
            return name.name.clone();
        }
        match self.module_name(name.module) {
            Some(path) => format!("{}::{}", path, name.name),
            _ => name.name.clone(),
        }
    }

    /// The name a source line writes for a type: `Module.Path.name`, or the
    /// bare name for a global type.
    fn dotted_type_name(&self, name: &TypeName) -> String {
        match self.module_name(name.module) {
            Some(path) if !name.module.is_global() => format!("{}.{}", path, name.name),
            _ => name.name.clone(),
        }
    }

    /// The function whose lowering minted `function`, when it is a generated
    /// lambda; its body names that owner.
    pub(crate) fn generated_owner(&self, function: FunctionId) -> Option<FunctionId> {
        self.function_source(function)?.body.generated_owner()
    }

    /// A generated lambda its owner no longer mints: the owner's lowering has
    /// concluded without defining it. Every job about it is retired.
    pub(crate) fn is_orphaned(&self, function: FunctionId) -> bool {
        let Some(owner) = self.generated_owner(function) else {
            return false;
        };
        let lowering = Job::LowerFunction(owner);
        !self.has_fact(&FactKey::FunctionDefined(function))
            && self.work_graph.has_run(&lowering)
            && !self.work_graph.blocked(&lowering)
            && !self.work_graph.is_queued(&lowering)
            && self
                .work_graph
                .is_concluded(&super::drive::DependencyKey::Fact(FactKey::LoweredBody(owner)))
    }

    pub(crate) fn clear_activation(&mut self, key: &ActivationKey) {
        self.activations.retire(key);
    }

    /// The raw source form a scope walk built for `function`, present from the
    /// moment that walk noted it.
    pub(crate) fn function_source(&self, function: FunctionId) -> Option<&FunctionSource> {
        match self.functions.get(function) {
            super::identity::FunctionState::Noted { source }
            | super::identity::FunctionState::Defined { source, .. } => Some(source),
            super::identity::FunctionState::Placeholder => None,
        }
    }

    pub(crate) fn expanded_function_source(&self, function: FunctionId) -> Option<&FunctionSource> {
        self.expanded_function_sources.get(function)
    }

    pub(crate) fn function_contract(&self, function: FunctionId) -> Option<&FunctionContract> {
        self.function_contracts.get(function)
    }

    pub(crate) fn function_contract_and_types_mut(
        &mut self,
        function: FunctionId,
    ) -> Option<(&FunctionContract, &mut Types)> {
        Some((self.function_contracts.get(function)?, &mut self.types))
    }

    pub(crate) fn function_declares_contract(&self, function: FunctionId) -> bool {
        match self.functions.get(function) {
            super::identity::FunctionState::Defined { surface, .. } => {
                surface.extern_abi.is_some() || !surface.specs.is_empty()
            }
            super::identity::FunctionState::Noted { .. } | super::identity::FunctionState::Placeholder => {
                self.function_source_declares_contract(function)
            }
        }
    }

    /// Whether the source last noted for `function` writes a `@spec` or an
    /// extern. After an edit this can differ from
    /// [`Self::function_declares_contract`], which reads the definition until
    /// the edited source is defined.
    pub(crate) fn function_source_declares_contract(&self, function: FunctionId) -> bool {
        self.function_source(function)
            .and_then(FunctionSource::declared_root)
            .is_some_and(|root| {
                let heads = self.noted_source_heads(root);
                heads.is_extern || heads.declares_spec
            })
    }

    fn noted_source_heads(&self, root: &super::source::QuotedSourceRoot) -> super::quoted_function::SourceHeads {
        let sources = self.source_map();
        let sources = sources.borrow();
        super::quoted_function::source_heads(root, &sources).expect("a noted source names its heads")
    }

    /// `function`'s body shape, correct by construction: `Unknown` before its
    /// own definition has landed, `ProtocolCallback` for a protocol's own
    /// callback signature (dispatched through concrete impls, never defined),
    /// `Extern` for a foreign declaration whose wire ABI lives on its
    /// `FunctionContract` instead of a `LoweredBody`, and `Clauses` otherwise.
    /// This is the one place that answers "extern or body" -- every caller
    /// that needs the answer, including whether to gate on the function's own
    /// definition first, goes through this and [`BodyShape::undefined_gate`]
    /// instead of reading a bare `bool` that would read `false` for "not
    /// known yet" the same as it does for "not an extern".
    pub(crate) fn function_body_shape(&self, function: FunctionId) -> BodyShape {
        if self.function_defined_revision(function).is_none() {
            if self.protocol_callback(function).is_some() {
                return BodyShape::ProtocolCallback;
            }
            return match self.functions.get(function) {
                super::identity::FunctionState::Noted { source } => {
                    if source
                        .declared_root()
                        .is_some_and(|root| self.noted_source_heads(root).is_extern)
                    {
                        BodyShape::Extern
                    } else {
                        BodyShape::Clauses
                    }
                }
                _ => BodyShape::Unknown,
            };
        }
        if self.function_surface(function).extern_abi.is_some() {
            BodyShape::Extern
        } else {
            BodyShape::Clauses
        }
    }

    /// The wire ABI `function`'s contract resolved for it, once its contract
    /// has settled. `None` for a non-extern function, and `None` before the
    /// contract is settled -- callers that need this fact gate on
    /// `FactKey::FunctionContract(function)` rather than treat `None` as
    /// "not an extern". Returned by value, like `lowered_body`, so holding it
    /// never borrows `World`.
    pub(crate) fn extern_wire(&self, function: FunctionId) -> Option<LoweredExtern> {
        self.function_contract(function)
            .and_then(|contract| contract.extern_wire.clone())
    }

    pub(crate) fn protocol_callback(&self, function: FunctionId) -> Option<ProtocolCallback> {
        self.protocol_callbacks.get(function)
    }

    pub(crate) fn protocol_impls_for(&self, protocol: ModuleId) -> Vec<(ProtocolImplKey, ProtocolImpl)> {
        let mut impls: Vec<_> = self
            .protocol_impls
            .impls_for_protocol(protocol)
            .map(|(key, protocol_impl)| (*key, protocol_impl.clone()))
            .collect();
        // `protocol_impls` is a hash map keyed by `(protocol, target)`; its
        // iteration order is a per-process `RandomState` artifact. This feeds
        // `ProtocolDispatch.arms`, a published fact compared by `PartialEq`
        // (order-sensitive `Vec` equality) to decide whether the fact
        // changed. An unsorted rebuild can reorder the same arm set between
        // revisions and look "changed" when nothing moved, and downstream
        // dispatch-arm consumers (protocol callsite resolution) would pick a
        // different first match run to run. Sorting by the target module —
        // unique per arm within one protocol — pins arm order to a stable,
        // demand-derived key instead of iteration order.
        impls.sort_by_key(|(key, _)| key.target.as_u32());
        impls
    }

    /// The one body-shape keying fact behind `FactKey::Recursive`: both
    /// answers (recursion, callable-identity consumption) publish as one
    /// value, so keying can never observe one without the other.
    pub(crate) fn define_body_keying(&mut self, function: FunctionId, keying: BodyKeying) -> bool {
        self.body_keying.define(function, keying)
    }

    /// The one input-demand fact behind `FactKey::InputDemand`: the local
    /// dispatch mask and the forwarded demand publish as one value, so keying
    /// can never observe one without the other.
    pub(crate) fn define_input_demand(&mut self, function: FunctionId, demand: InputDemand) -> bool {
        self.input_demands.define(function, demand)
    }

    /// What one function's inputs are demanded for, behind
    /// `FactKey::InputDemand`. `None` until `Job::DeriveInputDemand` has run.
    pub(crate) fn input_demand(&self, function: FunctionId) -> Option<&InputDemand> {
        self.input_demands.get(function)
    }

    /// The call graph's out-edges for one function, behind
    /// `FactKey::StaticCallees`. One body, one edge list: every reader of the
    /// graph -- the recursion answer derived from it, and transport's
    /// reachability question -- walks these instead of re-extracting edges
    /// from the bodies it can reach.
    pub(crate) fn define_static_callees(&mut self, function: FunctionId, callees: Vec<FunctionId>) -> bool {
        self.static_callees.define(function, callees)
    }

    pub(crate) fn define_static_reach(
        &mut self,
        function: FunctionId,
        reach: std::rc::Rc<BTreeSet<FunctionId>>,
    ) -> bool {
        self.static_reach.define(function, reach)
    }

    pub(crate) fn static_reach(&self, function: FunctionId) -> Option<&std::rc::Rc<BTreeSet<FunctionId>>> {
        self.static_reach.get(function)
    }

    /// Whether `callee`'s static reach comes back to `caller`: a call from
    /// `caller` to `callee` is then one the callee's call cycle passes through.
    pub(crate) fn reach_returns_to(&self, callee: FunctionId, caller: FunctionId) -> bool {
        self.static_reach.returns_to(callee, caller)
    }

    #[cfg(test)]
    pub(crate) fn static_reach_entries(&self) -> Vec<(FunctionId, std::rc::Rc<BTreeSet<FunctionId>>)> {
        self.static_reach
            .iter()
            .map(|(function, reach)| (function, std::rc::Rc::clone(reach)))
            .collect()
    }

    pub(crate) fn define_executable_reach(
        &mut self,
        executable: ReachSeed,
        reach: std::rc::Rc<ExecutableGraph>,
    ) -> bool {
        define_changed(&mut self.executable_reach, executable, reach)
    }

    pub(crate) fn executable_reach(&self, executable: &ReachSeed) -> Option<&std::rc::Rc<ExecutableGraph>> {
        self.executable_reach.get(executable)
    }

    #[cfg(test)]
    pub(crate) fn executable_reach_entries(&self) -> Vec<(ReachSeed, std::rc::Rc<ExecutableGraph>)> {
        self.executable_reach
            .iter()
            .map(|(key, reach)| (key.clone(), std::rc::Rc::clone(reach)))
            .collect()
    }

    /// Publishes the layouts of an executable's inputs; true when they differ
    /// from what was published before.
    pub(crate) fn define_transport_inputs(
        &mut self,
        executable: ExecutableKey,
        layouts: std::rc::Rc<TransportLayouts>,
    ) -> bool {
        define_changed(&mut self.transport_inputs, executable, layouts)
    }

    pub(crate) fn transport_inputs(&self, executable: &ExecutableKey) -> Option<&std::rc::Rc<TransportLayouts>> {
        self.transport_inputs.get(executable)
    }

    /// Publishes the layout of an executable's return; true when it differs
    /// from what was published before.
    pub(crate) fn define_transport_return(
        &mut self,
        executable: ExecutableKey,
        layouts: std::rc::Rc<TransportLayouts>,
    ) -> bool {
        define_changed(&mut self.transport_returns, executable, layouts)
    }

    pub(crate) fn transport_return(&self, executable: &ExecutableKey) -> Option<&std::rc::Rc<TransportLayouts>> {
        self.transport_returns.get(executable)
    }

    /// Publishes an executable's materialized body; true when it differs from what
    /// was published before.
    pub(crate) fn define_materialized(
        &mut self,
        executable: ExecutableKey,
        body: std::rc::Rc<super::MaterializedExecutable>,
    ) -> bool {
        define_changed(&mut self.materialized, executable, body)
    }

    pub(crate) fn clear_materialized(&mut self, executable: &ExecutableKey) {
        self.materialized.remove(executable);
    }

    pub(crate) fn remove_materialized_for_root(&mut self, root: RootId) {
        self.materialized.retain(|key, _| key.activation.root != root);
    }

    pub(crate) fn materialized(
        &self,
        executable: &ExecutableKey,
    ) -> Option<&std::rc::Rc<super::MaterializedExecutable>> {
        self.materialized.get(executable)
    }

    pub(crate) fn define_transport_body(
        &mut self,
        executable: ExecutableKey,
        layouts: std::rc::Rc<TransportLayouts>,
    ) -> bool {
        define_changed(&mut self.transport_bodies, executable, layouts)
    }

    pub(crate) fn transport_body(&self, executable: &ExecutableKey) -> Option<&std::rc::Rc<TransportLayouts>> {
        self.transport_bodies.get(executable)
    }

    pub(crate) fn body_keying(&self, function: FunctionId) -> Option<BodyKeying> {
        self.body_keying.get(function).copied()
    }

    /// Whether a call into `function`'s cycle has a slot the cycle supplies,
    /// by `function`'s keying answer.
    pub(crate) fn supplies_slots_from_its_cycle(&self, function: FunctionId) -> bool {
        self.body_keying(function)
            .is_some_and(|keying| !keying.cycle_supplied.is_empty())
    }

    pub(crate) fn static_callees(&self, function: FunctionId) -> &[FunctionId] {
        self.static_callees
            .get(function)
            .expect("static callees should only be read after their fact is defined")
    }

    /// The function's clause plan. Readers share the one the producer built:
    /// a plan is immutable once defined, so every reader sees the same value.
    pub(crate) fn entry_dispatch(&self, function: FunctionId) -> Rc<PatternDispatchPlan<Ty>> {
        self.entry_dispatches
            .get(function)
            .cloned()
            .expect("entry dispatch should only be read after its fact is defined")
    }

    /// The function's lowered body, once it has one.
    pub(crate) fn lowered_body_if_defined(&self, function: FunctionId) -> Option<Rc<LoweredBody>> {
        match self.bodies.get(function)? {
            super::body::BodyState::Lowered(body) => Some(body.clone()),
            super::body::BodyState::Placeholder => None,
        }
    }

    /// The function's lowered body. Readers share the one the producer built:
    /// a body is immutable once defined, so every reader sees the same value.
    pub(crate) fn lowered_body(&self, function: FunctionId) -> Rc<LoweredBody> {
        match self
            .bodies
            .get(function)
            .expect("body slots should exist before reading lowered bodies")
        {
            super::body::BodyState::Lowered(body) => body.clone(),
            super::body::BodyState::Placeholder => {
                panic!("lowered bodies should only be read after their fact is defined")
            }
        }
    }

    pub fn prelude_head(&self) -> Namespace {
        self.namespaces.prelude_head()
    }

    #[cfg(test)]
    pub(crate) fn runtime_prelude(&self) -> SourceOwner {
        self.runtime_prelude
    }

    /// Registers `text` as an additional user-surface prelude: ordinary source
    /// that is scoped in over the runtime prelude (and any earlier extra
    /// prelude) so its top-level definitions advance `prelude_head` and become
    /// visible to every later submission — without splicing text into any
    /// user source buffer, so every span keeps its true on-disk offset. The
    /// code is defined but not enqueued; it is pulled lazily when a later
    /// submission's scope waits on its `CodeScoped` fact, exactly as the
    /// runtime prelude is.
    pub(crate) fn register_scoped_prelude(&mut self, name: Option<String>, text: String) -> SourceOwner {
        let source_owner = self.code.define(name, text);
        self.extra_preludes.push(source_owner);
        source_owner
    }

    /// The preludes whose scope must be settled before `owner`'s own scope can
    /// base off `prelude_head`, in the order their bindings layer: the runtime
    /// prelude first, then each extra prelude registered before `owner` itself.
    /// `owner`'s own entry (if it is an extra prelude) is excluded so a prelude
    /// never waits on itself.
    pub(crate) fn preludes_to_await(&self, owner: SourceOwner) -> Vec<SourceOwner> {
        if self.is_runtime_prelude(owner) {
            return Vec::new();
        }
        let mut preludes = vec![self.runtime_prelude];
        for &extra in &self.extra_preludes {
            if extra == owner {
                break;
            }
            preludes.push(extra);
        }
        preludes
    }

    /// True for any code whose scope advances `prelude_head`: the runtime
    /// prelude or a registered extra prelude.
    pub(crate) fn is_prelude(&self, owner: SourceOwner) -> bool {
        self.is_runtime_prelude(owner) || self.extra_preludes.contains(&owner)
    }

    /// True only for *the* prelude source — the bootstrap code whose scope seeds
    /// `prelude_head`, the base namespace every other submission is scoped
    /// against. This is the namespace-base role, narrower than [`World::is_bootstrap`]:
    /// origin (is this bootstrap code) is not the same question as role (is this
    /// the namespace base).
    pub(crate) fn is_runtime_prelude(&self, owner: SourceOwner) -> bool {
        owner == self.runtime_prelude
    }

    /// True for compiler-owned bootstrap code: the prelude and the runtime
    /// library modules (Kernel, Enum, ...). Bootstrap code is parsed as canonical
    /// source — def-heads are definitions, not macro calls — because the macros
    /// that implement def-heads are themselves defined here. Every other
    /// submission is user surface. This is the one origin boundary that deserves
    /// special treatment.
    pub(crate) fn is_bootstrap(&self, owner: SourceOwner) -> bool {
        self.is_runtime_prelude(owner) || self.runtime_modules.values().any(|module| module.owner == owner)
    }

    pub(crate) fn is_runtime_module(&self, module: ModuleId) -> bool {
        self.runtime_modules.contains_key(&module)
    }

    #[cfg(test)]
    pub(crate) fn runtime_module_owner(&self, module: ModuleId) -> Option<SourceOwner> {
        self.runtime_modules.get(&module).map(|source| source.owner)
    }

    pub(crate) fn set_prelude_head(&mut self, head: Namespace) {
        self.namespaces.set_prelude_head(head);
    }

    pub fn bind_namespace(&mut self, head: Namespace, name: impl Into<String>, symbol: NamespaceSymbol) -> Namespace {
        self.namespaces.bind(head, name, symbol)
    }

    pub(crate) fn bind_required_module(&mut self, head: Namespace, module: ModuleId) -> Namespace {
        self.namespaces.bind_required_module(head, module)
    }

    /// The scope of code the body of `module` runs at `head`. Code outside any
    /// module runs in order, so what is defined above it exists.
    pub(crate) fn module_body_scope(&mut self, head: Namespace, module: ModuleId) -> Namespace {
        if module.is_global() {
            return head;
        }
        self.namespaces.in_body_of(head, module)
    }

    pub(crate) fn bind_quoted_alias(
        &mut self,
        head: Namespace,
        name: &str,
        expansion: crate::ast::VarCounter,
        module: ModuleId,
    ) -> Namespace {
        self.namespaces.bind_quoted_alias(head, name, expansion, module)
    }

    pub(crate) fn bind_required_macro(&mut self, head: Namespace, function: FunctionId) -> Namespace {
        self.namespaces.bind_required_macro(head, function)
    }

    pub(crate) fn lookup_namespace(&self, head: Namespace, name: &str) -> Option<NamespaceSymbol> {
        self.namespaces.lookup(head, name).cloned()
    }

    /// The value of the attribute bound as `name` in the module `head` stands in.
    pub(crate) fn lookup_attribute(&self, head: Namespace, name: &str) -> Option<QuotedSourceRoot> {
        self.namespaces.lookup_attribute(head, name).cloned()
    }

    pub(crate) fn unbind_attribute(&mut self, head: Namespace, name: &str) -> Namespace {
        self.namespaces.unbind(head, name)
    }

    /// Whether `scope` has moved past the one the definition captured, so that
    /// a name may mean there what lowering cannot read. Lowering reads no
    /// attribute: expansion has put the value where the read was.
    pub(crate) fn is_rebound(&self, scope: ScopeSnapshot) -> bool {
        !self
            .namespaces
            .differ_only_in_attributes(scope.captured(), scope.namespace())
    }

    /// Whether lowering reads the same meanings wherever a clause of `scopes`
    /// was written.
    pub(crate) fn read_as_one(&self, scopes: &super::identity::ClauseScopes) -> bool {
        scopes
            .later()
            .all(|later| self.namespaces.differ_only_in_attributes(scopes.at(0), later))
    }

    /// The named bindings in the chain from `head`, newest first.
    pub(crate) fn namespace_bindings(&self, head: Namespace) -> impl Iterator<Item = (&str, &NamespaceSymbol)> {
        self.namespaces.named(head)
    }

    /// The modules `require`d from `head`.
    pub(crate) fn required_modules(&self, head: Namespace) -> impl Iterator<Item = ModuleId> {
        self.namespaces.required_modules(head)
    }

    pub fn module_interface(&self, module: ModuleId) -> &ModuleInterface {
        self.modules
            .get(module)
            .interface()
            .expect("module interface should only be read when it exists")
    }

    /// Binds `symbol` as the callable `name/arity` that an `import` of
    /// `module` brings into `scope`.
    pub(crate) fn bind_import(
        &mut self,
        scope: Namespace,
        module: ModuleId,
        name: &str,
        arity: usize,
        symbol: NamespaceSymbol,
    ) -> Namespace {
        self.namespaces.bind_import(scope, name, symbol, module, arity)
    }

    /// `scope` with `name/arity` left out of what its import of `module`
    /// brings in.
    pub(crate) fn bind_import_exception(
        &mut self,
        scope: Namespace,
        module: ModuleId,
        name: &str,
        arity: usize,
    ) -> Namespace {
        self.namespaces.bind_import_exception(scope, module, name, arity)
    }

    /// Whether `scope` holds a live import of `module`.
    pub(crate) fn imports(&self, scope: Namespace, module: ModuleId) -> bool {
        self.namespaces.imports(scope, module)
    }

    /// `scope` with the bindings an earlier import of `module` made retired.
    pub(crate) fn replace_imports_of(&mut self, scope: Namespace, module: ModuleId) -> Namespace {
        self.namespaces.replace_imports_of(scope, module)
    }

    pub fn module_interface_if_present(&self, module: ModuleId) -> Option<&ModuleInterface> {
        self.modules.get(module).interface()
    }

    /// Whether `module`'s own body writes a declaration to check. Read from
    /// the indexed surface, so a module that writes none is never defined just
    /// to find that out.
    pub(crate) fn module_writes_declarations(&self, module: ModuleId) -> bool {
        match self.modules.get(module).source().map(|source| &source.kind) {
            Some(ModuleSourceKind::Body(surface)) => self.surface_writes_declarations(surface),
            _ => false,
        }
    }

    /// Whether `owner`'s own top level writes a declaration to check.
    pub(crate) fn code_writes_declarations(&self, owner: SourceOwner) -> bool {
        self.code_surface(owner)
            .is_some_and(|surface| self.surface_writes_declarations(surface))
    }

    /// A `@type` or `@callback`, or a function with a `@spec` or an extern
    /// signature.
    fn surface_writes_declarations(&self, surface: &super::quoted_surface::ScopeSurface) -> bool {
        surface.forms.iter().any(|form| {
            let root = match form {
                super::quoted_surface::ScopeForm::Type(_) | super::quoted_surface::ScopeForm::CallbackSpec(_) => {
                    return true;
                }
                super::quoted_surface::ScopeForm::Function(function)
                | super::quoted_surface::ScopeForm::Callback(function) => &function.source,
                super::quoted_surface::ScopeForm::MacroCall(call) => &call.source,
                _ => return false,
            };
            let sources = self.source_map();
            let sources = sources.borrow();
            super::quoted_function::source_declares_contract(root, &sources)
                .expect("an indexed surface form names its heads")
        })
    }

    pub(crate) fn module_has_source_state(&self, module: ModuleId) -> bool {
        self.modules.get(module).source().is_some()
    }

    /// Whether something can define `module`: it has source, or it is a
    /// runtime module.
    pub(crate) fn can_be_defined(&self, module: ModuleId) -> bool {
        self.module_has_source_state(module) || self.is_runtime_module(module)
    }

    /// Whether `module` is defined, in `owner`'s source, inside `scope`'s
    /// own body at any depth. The global scope contains every module its
    /// source defines.
    pub(crate) fn module_defined_within(&self, module: ModuleId, scope: ModuleId, owner: SourceOwner) -> bool {
        let Some(source) = self.modules.get(module).source() else {
            return false;
        };
        if source.owner != owner {
            return false;
        }
        let mut parent = source.parent;
        loop {
            if parent == scope {
                return true;
            }
            match self.modules.get(parent).source() {
                Some(source) => parent = source.parent,
                None => return false,
            }
        }
    }

    /// Whether `module`'s definition starts after `position`, in one source
    /// text. Positions in two texts, as of code a macro wrote, have no order.
    pub(crate) fn module_is_written_after(&self, module: ModuleId, position: Span) -> bool {
        self.modules.get(module).source().is_some_and(|source| {
            source.span.source_version == position.source_version && source.span.start > position.start
        })
    }

    /// Whether `module` is `scope` or defined inside it, in `owner`'s source:
    /// not loaded while `scope`'s body runs.
    pub(crate) fn module_is_being_defined_in(&self, module: ModuleId, scope: ModuleId, owner: SourceOwner) -> bool {
        module == scope || self.module_defined_within(module, scope, owner)
    }

    pub fn note_module_interface_expectation(&mut self, module: ModuleId, expectation: InterfaceExpectation) {
        self.modules.record_interface_expectation(module, expectation);
    }

    /// Records that `module` was referenced from `requester` without naming
    /// any one export -- a whole-module `import`/`require`, which has no
    /// `(name, arity)` to hang an [`InterfaceExpectation`] on. Mirrors
    /// `note_struct_reference_expectation`'s shape one for one: both note "a
    /// reference happened here" before the referenced thing is known to
    /// resolve, so `unresolved_module_issue` can name the real site instead
    /// of `Span::DUMMY` when the module never settles. Recorded into its own
    /// `module_reference_expectations` store, never into `ModuleInterface`
    /// itself -- `module_interface_if_present` doubles as "is this module's
    /// interface actually known," so stashing an obligation there would make
    /// an undefined module look resolved the moment someone referenced it.
    /// Records where a type name is written, so a name nothing declares is
    /// reported under it (`unresolved_type_issue`).
    pub(crate) fn note_type_reference(&mut self, name: &TypeName, span: Span) {
        self.type_refs.note_written_at(name, span);
    }

    pub(crate) fn note_module_reference_expectation(&mut self, module: ModuleId, requester: InterfaceRequester) {
        self.module_reference_expectations
            .record(module, ModuleReferenceExpectation { requester, call: None });
    }

    pub(crate) fn note_module_call_expectation(
        &mut self,
        module: ModuleId,
        requester: InterfaceRequester,
        call: ReferencingCall,
    ) {
        self.module_reference_expectations.record(
            module,
            ModuleReferenceExpectation {
                requester,
                call: Some(call),
            },
        );
    }

    pub fn reference_module_interface_callable(
        &mut self,
        module: ModuleId,
        name: String,
        arity: usize,
        kind: InterfaceCallableKind,
        requester: Option<InterfaceRequester>,
    ) -> FunctionId {
        let function = self.reference_function(module, name.clone(), arity);
        self.note_module_interface_expectation(
            module,
            InterfaceExpectation {
                name,
                arity,
                kind,
                requester,
            },
        );
        function
    }

    /// The public function `name/arity` of `module`. Once the module's
    /// interface is known, it is the function the interface exports, and a
    /// name it does not export -- a `defp` among them -- is refused here, at the
    /// site that asked. Before then it is a reference the interface is expected
    /// to answer, checked when the module is defined.
    pub(crate) fn module_public_function(
        &mut self,
        module: ModuleId,
        name: &str,
        arity: usize,
        requester: InterfaceRequester,
    ) -> Result<FunctionId, Box<Diagnostic>> {
        let expectation = InterfaceExpectation {
            name: name.to_string(),
            arity,
            kind: InterfaceCallableKind::PublicFunction,
            requester: Some(requester),
        };
        if self.module_interface_revision(module).is_some() {
            return self
                .module_interface(module)
                .callables()
                .iter()
                .find(|callable| expectation.matches_callable(callable))
                .map(|callable| callable.function)
                .ok_or_else(|| Box::new(self.unexported_diagnostic(module, &expectation)));
        }
        let function = self.reference_function(module, name.to_string(), arity);
        self.note_module_interface_expectation(module, expectation);
        Ok(function)
    }

    pub(crate) fn module_name(&self, module: ModuleId) -> Option<&ModuleName> {
        self.modules.name(module)
    }

    /// The name of a module a struct or interface diagnostic is about. Only
    /// `ModuleId::GLOBAL` has none, and no struct, struct expectation or
    /// interface expectation can name it: `defstruct` outside a module is
    /// refused before it is published.
    pub(crate) fn diagnosed_module_name(&self, module: ModuleId) -> String {
        self.module_name(module)
            .expect("a module a struct or interface diagnostic names has a name")
            .to_string()
    }

    pub fn finish_code_index(&mut self, id: SourceOwner, source: QuotedCodeSource) -> bool {
        self.code.index(id, source)
    }

    pub fn finish_code_scope(&mut self, id: SourceOwner, namespace: Namespace) -> bool {
        self.code.scope(id, namespace)
    }

    pub fn module_defined_revision(&self, module: ModuleId) -> Option<u64> {
        if !matches!(self.modules.get(module), ModuleState::Defined { .. }) {
            return None;
        }
        self.fact_revision(&FactKey::ModuleDefined(module))
    }

    pub fn module_interface_revision(&self, module: ModuleId) -> Option<u64> {
        self.fact_revision(&FactKey::ModuleInterface(module))
    }

    pub fn function_defined_revision(&self, function: FunctionId) -> Option<u64> {
        if !matches!(
            self.functions.get(function),
            super::identity::FunctionState::Defined { .. }
        ) {
            return None;
        }
        self.fact_revision(&FactKey::FunctionDefined(function))
    }

    pub(crate) fn function_contract_revision(&self, function: FunctionId) -> Option<u64> {
        self.fact_revision(&FactKey::FunctionContract(function))
    }

    pub(crate) fn function_definition(&self, function: FunctionId) -> (&Rc<FunctionSource>, &Rc<FunctionSurface>) {
        match self.functions.get(function) {
            super::identity::FunctionState::Defined { source, surface, .. } => (source, surface),
            super::identity::FunctionState::Placeholder | super::identity::FunctionState::Noted { .. } => {
                panic!("function definitions should only be read from defined functions")
            }
        }
    }

    pub(crate) fn function_surface(&self, function: FunctionId) -> &FunctionSurface {
        match self.functions.get(function) {
            super::identity::FunctionState::Defined { surface, .. } => surface,
            super::identity::FunctionState::Placeholder | super::identity::FunctionState::Noted { .. } => {
                panic!("function definitions should only be read from defined functions")
            }
        }
    }

    pub(crate) fn function_module(&self, function: FunctionId) -> ModuleId {
        self.functions.reference_for(function).module
    }

    pub(crate) fn function_ref(&self, function: FunctionId) -> &super::identity::FunctionRef {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.functions.reference_for(function)
    }

    /// The reverse reference for `function`, or `None` when it is not a known
    /// function slot. Lets a caller probe an id of uncertain provenance (a
    /// decoded closure-surface var id, a quoted callable coordinate) without
    /// panicking on an out-of-range id.
    pub(crate) fn try_function_ref(&self, function: FunctionId) -> Option<&super::identity::FunctionRef> {
        self.functions.try_reference_for(function)
    }

    pub(crate) fn function_is_provider_boundary(&self, function: FunctionId) -> bool {
        let function_ref = self.function_ref(function);
        if function_ref.module.is_global()
            || self.module_defined_revision(function_ref.module).is_some()
            || self.module_has_source_state(function_ref.module)
            || self.is_runtime_module(function_ref.module)
            || self.function_defined_revision(function).is_some()
            || self.module_interface_revision(function_ref.module).is_none()
        {
            return false;
        }
        self.module_interface(function_ref.module)
            .callables()
            .iter()
            .any(|callable| callable.function == function)
    }

    pub(crate) fn function_mfa(&self, function: FunctionId) -> Mfa {
        let function_ref = self.function_ref(function);
        let module_name = self
            .module_name(function_ref.module)
            .expect("provider-boundary functions should belong to a named module");
        Mfa::new(module_name.clone(), function_ref.name().to_string(), function_ref.arity)
    }

    #[cfg(test)]
    pub(crate) fn function_scope(&self, function: FunctionId) -> Option<ScopeSnapshot> {
        let source = match self.functions.get(function) {
            super::identity::FunctionState::Defined { source, .. }
            | super::identity::FunctionState::Noted { source } => source.as_ref(),
            super::identity::FunctionState::Placeholder => return None,
        };
        Some(ScopeSnapshot::function(
            source.owner_module,
            source.namespace(),
            function,
        ))
    }

    pub(crate) fn function_arity(&self, function: FunctionId) -> usize {
        self.functions.reference_for(function).arity
    }

    /// How many of an activation's inputs are captures: the inputs it holds
    /// beyond the arity its source was written with. A closure's captures sit
    /// in front of the surface arguments, so this is also where the surface
    /// begins.
    pub(crate) fn activation_capture_count(&self, activation: &super::identity::ActivationKey) -> usize {
        activation
            .input_len(self.types())
            .saturating_sub(self.function_arity(activation.function))
    }

    pub(crate) fn function_variadic(&self, function: FunctionId) -> bool {
        match self.functions.get(function) {
            super::identity::FunctionState::Defined { surface, .. } => surface.variadic,
            // A scope walk notes every function it defines, so the variadic
            // flag name resolution scores against is present as soon as the
            // owning scope has been walked. A placeholder is a name nothing
            // has defined yet.
            super::identity::FunctionState::Noted { source } => source.variadic,
            super::identity::FunctionState::Placeholder => false,
        }
    }

    /// The scope walk that publishes `function`'s source, named as the fact
    /// that gates it. A consumer whose source is missing waits on this scope
    /// rather than on `FunctionSource`, so it never waits behind a fact whose
    /// producer it would have to name itself. Every returned fact has a producer arm
    /// in `World::demand_fact_producer` (`CodeScoped` -> `Job::ScopeCode`,
    /// `CodeIndexed` -> `Job::IndexCode`, `ModuleDefined` -> `Job::DefineModule`),
    /// so naming the fact is enough — callers do not also need the job.
    ///
    /// For a global-module function, the home code is discovered by scanning
    /// every submitted code unit, so this returns at least one arm-covered
    /// fact whenever any candidate home is still unresolved (`Pending`); it
    /// only returns empty once every code is `Indexed` and none of them is
    /// the home — the terminal dangling case, where waiting on `FunctionSource`
    /// itself is the honest answer: no walk names this function, so nothing is
    /// there to demand until some later submission does. A
    /// single `Certain` match or `Opaque` item-macro candidate is returned
    /// ALONE (never bundled with the rest of the surface, fz-go4.53): the
    /// scheduler's AND-semantics wake would otherwise force every unrelated
    /// opaque item-macro call in the program to expand before re-checking
    /// whether the wanted name already resolved, so candidates are staged
    /// one `CodeScoped` wait at a time instead.
    /// Diagnoses two (or more) separately submitted codes that both, for
    /// real, define the same top-level `name/arity` — Elixir raises
    /// `CompileError` ("... is already defined") on the same shape,
    /// mirroring `source_publish::duplicate_struct_diagnostic`'s "diagnose
    /// the second occurrence rather than silently keep one" contract. The
    /// span is the SECOND certain home's matching form, a real requester
    /// span rather than `Span::DUMMY`, falling back to the first home's span
    /// only for the (bootstrap-only) `CompilerService` match shape that
    /// carries no form span of its own.
    /// `FunctionDefined`'s sole producer arm is `Job::DefineFunction`
    /// (`World::demand_fact_producer`); this bare wait lets the fact->producer
    /// map restart it instead of naming the job directly.
    pub(crate) fn wait_for_function_definition(&mut self, function: FunctionId) -> JobEffects {
        JobEffects::wait_on_current(FactKey::FunctionDefined(function))
    }

    /// Demands and waits on the module whose definition notes `module`'s
    /// `@type`s — the type-side mirror of `wait_for_function_definition`. Used
    /// only for non-global modules; a top-level type is noted by its code scope.
    /// `ensure_runtime_module` registers the runtime module's source (no eager
    /// enqueue) so a runtime module is minted by the pull that expands this
    /// `ModuleDefined` wait: `ModuleDefined`'s sole producer arm is
    /// `Job::DefineModule`, and `define_module` re-registers the source and
    /// waits on `CodeIndexed(source_owner)` (producer arm `Job::IndexCode`), so the
    /// whole chain reaches the minting job through `demand_fact_producer`.
    pub fn fact_revision(&self, key: &FactKey) -> Option<u64> {
        self.work_graph.facts().revision(&DependencyKey::Fact(key.clone()))
    }

    #[cfg(test)]
    pub(crate) fn job_reads(&self, job: &Job) -> HashSet<FactUse<FactKey>> {
        self.work_graph
            .reads(job)
            .cloned()
            .filter_map(super::drive::as_fact_use)
            .collect()
    }

    #[cfg(test)]
    pub(crate) fn job_waits(&self, job: &Job) -> Vec<FactUse<FactKey>> {
        self.work_graph
            .waits_for(job)
            .uses()
            .cloned()
            .filter_map(super::drive::as_fact_use)
            .collect()
    }

    #[cfg(test)]
    pub(crate) fn job_outputs(&self, job: &Job) -> Vec<FactKey> {
        self.work_graph
            .output_keys(job)
            .filter_map(|key| key.fact().cloned())
            .collect::<OrderedSet<FactKey>>()
            .into_iter()
            .collect()
    }

    pub fn has_fact(&self, key: &FactKey) -> bool {
        self.work_graph
            .facts()
            .revision(&DependencyKey::Fact(key.clone()))
            .is_some()
    }

    pub(crate) fn incoming_input_sources(&self, slot: &InputSlot) -> Option<&std::rc::Rc<[IncomingInputSource]>> {
        self.incoming_input_contributions.get(slot).map(|sources| &sources.0)
    }

    /// Everyone who gets what `executable` returns, or `None` while nothing
    /// has said who does.
    pub(crate) fn return_receivers(&self, executable: &ExecutableKey) -> Option<&std::rc::Rc<[ReturnReceiver]>> {
        self.return_receiver_contributions
            .get(executable)
            .map(|receivers| &receivers.0)
    }

    pub fn fact_is_settled(&self, key: &FactKey) -> bool {
        self.work_graph.facts().is_settled(&DependencyKey::Fact(key.clone()))
    }

    /// Present, no publisher is still deriving it, and none sits in a group
    /// that is still open: the answer a reader outside the group may take as
    /// final.
    pub fn fact_is_concluded(&self, key: &FactKey) -> bool {
        self.work_graph.is_concluded(&DependencyKey::Fact(key.clone()))
    }

    /// Terminal standing waits in the same faithful semantic order used by
    /// every live fact-wait boundary. `FactKey` deliberately has no raw `Ord`:
    /// only the owning World can interpret activation arrows through `Types`.
    pub(crate) fn unresolved_waits(&self) -> Vec<UnresolvedWait<Job, DependencyKey>> {
        self.work_graph.unresolved(&self.types)
    }

    /// The executable a root's entry runs. A root is defined once and never
    /// changes, and its inputs are ground, so keying them asks no fact: the
    /// answer cannot go stale, and a root whose inputs needed a fact would
    /// panic in `canonical_activation_key_inner` rather than answer early.
    pub(crate) fn root_entry_executable(&mut self, root: RootId) -> ExecutableKey {
        let entry = self.root_entry(root);
        ExecutableKey {
            activation: self.activation_key(root, entry.function, &entry.input),
            need: entry.need,
        }
    }

    /// The context a `quote` written in `module` gives its variables: the
    /// module's atom, and `Elixir` outside any module, as Elixir's `quote`
    /// writes them.
    pub(crate) fn quote_context(&self, module: ModuleId) -> crate::ast::AtomName {
        match self.module_name(module) {
            Some(name) => crate::ast::AtomName::from(name.atom_name().as_str()),
            None => crate::ast::AtomName::from("Elixir"),
        }
    }

    /// `__MODULE__` where `module` is the enclosing module: the atom the
    /// module is in value position, and nil outside any module.
    pub(crate) fn module_atom_value(&self, builder: &QuotedSourceBuilder, module: ModuleId) -> Stored {
        match self.module_name(module) {
            Some(name) => builder.atom(&name.atom_name()),
            None => builder.nil(),
        }
    }

    /// The facts `canonical_activation_key` reads for `function` at `inputs`:
    /// none when the inputs key as themselves, else the body-shape keying
    /// answer (`Recursive`) and the input demand that shapes the collapse and
    /// the brand erasure (`InputDemand`).
    pub(crate) fn activation_key_prerequisites(
        &mut self,
        root: RootId,
        function: FunctionId,
        inputs: &[Ty],
    ) -> Option<[FactKey; 2]> {
        self.self_keyed_activation(root, function, inputs)
            .is_none()
            .then_some([FactKey::Recursive(function), FactKey::InputDemand(function)])
    }

    /// The keying facts of a CALL to `function` with `inputs`: those of the
    /// key itself, and, when an argument carries a constructor (only such an
    /// argument can be a rung of an ascent), the callee's keying answer. Its
    /// static reach, which says whether the call is inside the callee's cycle,
    /// is read only when that answer names a slot the cycle supplies: no other
    /// call's key depends on it.
    pub(crate) fn require_call_key_facts(
        &mut self,
        root: RootId,
        function: FunctionId,
        inputs: &[Ty],
        uses: &mut UseCollector,
    ) -> bool {
        let ready = self.require_activation_key_facts(root, function, inputs, uses);
        if !self.types.any_carries_constructors(inputs) {
            return ready;
        }
        let keying = FactKey::Recursive(function);
        let reach = FactKey::StaticReach(function);
        if !self.has_fact(&keying) {
            uses.wait(keying);
            if !self.has_fact(&reach) {
                uses.wait(reach);
            }
            return false;
        }
        uses.read(keying);
        if !self.supplies_slots_from_its_cycle(function) {
            return ready;
        }
        if self.has_fact(&reach) {
            uses.read(reach);
            ready
        } else {
            uses.wait(reach);
            false
        }
    }

    /// Reads or waits on every fact the key of `function` at `inputs` reads,
    /// in ONE ask so a caller spends one block on a callee's keying
    /// prerequisites, never a ladder (fz-kdt.86; waits are AND-satisfied).
    pub(crate) fn require_activation_key_facts(
        &mut self,
        root: RootId,
        function: FunctionId,
        inputs: &[Ty],
        uses: &mut UseCollector,
    ) -> bool {
        let mut ready = true;
        for fact in self
            .activation_key_prerequisites(root, function, inputs)
            .into_iter()
            .flatten()
        {
            if self.has_fact(&fact) {
                uses.read(fact);
            } else {
                ready = false;
                uses.wait(fact);
            }
        }
        ready
    }

    pub(crate) fn lookup_callable_namespace(
        &mut self,
        head: Namespace,
        name: &str,
        arity: usize,
    ) -> Option<NamespaceSymbol> {
        self.lookup_bare_callable(head, name, arity)
            .map(|callable| callable.reached)
    }

    /// What the bare name `name/arity` reaches in the scope at `head`, and the
    /// other meaning the scope holds for it: a function of a module and an
    /// import from another module, bound under the same name and arity.
    /// `Kernel`'s own forms have no function for a binding to name, so a
    /// module's function the scope reaches is set against `Kernel`'s table
    /// when no binding is an import of it.
    ///
    /// Code a module body runs calls what the module imports: the module's own
    /// definitions do not exist yet, so one is reached only for the caller to
    /// refuse, when no import has the name.
    pub(crate) fn lookup_bare_callable(&mut self, head: Namespace, name: &str, arity: usize) -> Option<BareCallable> {
        let kernel = self.kernel_module();
        let mut exact = ExactBindings::default();
        let (best, kernel_import) = self.namespaces.lookup_best_matching(head, name, kernel, |met| {
            let (NamespaceSymbol::Function(function)
            | NamespaceSymbol::Macro(function)
            | NamespaceSymbol::Callable(function)) = met.symbol
            else {
                return None;
            };
            let exists = !self.is_yet_to_be_defined(met);
            let score = callable_match_score(self.function_arity(*function), self.function_variadic(*function), arity)?;
            if exists && score == CallableMatchScore::Exact {
                exact.note(met.symbol, met.imported_from);
            }
            Some((exists, score))
        });
        let met = best?;
        if self.is_yet_to_be_defined(met) && kernel_form_importer(kernel, name, arity, &kernel_import).is_some() {
            return None;
        }
        let (reached, imported_from) = (met.symbol.clone(), met.imported_from);
        let rival = match imported_from {
            Some(_) => exact.function.map(Rival::LocalDefinition),
            None => self.import_naming_too(&reached, &exact, || {
                kernel_form_importer(kernel, name, arity, &kernel_import)
            }),
        };
        Some(BareCallable {
            reached: self.resolve_callable_symbol(reached),
            imported_from,
            rival,
        })
    }

    /// Whether `met` binds a definition of the module whose body is running the
    /// code that looks it up.
    fn is_yet_to_be_defined(&self, met: Met) -> bool {
        match (met.symbol, met.imported_from, met.in_body_of) {
            (
                NamespaceSymbol::Function(function)
                | NamespaceSymbol::Macro(function)
                | NamespaceSymbol::Callable(function),
                None,
                Some(module),
            ) => self.function_module(*function) == module,
            _ => false,
        }
    }

    /// The module whose import names the bare name too, when `reached` is a
    /// module's own function of exactly the asked arity. `kernel_form` answers
    /// `Kernel` when the name is one of its forms the scope's import brings in,
    /// and is asked only when no binding is an import of the name.
    fn import_naming_too(
        &self,
        reached: &NamespaceSymbol,
        exact: &ExactBindings,
        kernel_form: impl FnOnce() -> Option<ModuleId>,
    ) -> Option<Rival> {
        let (NamespaceSymbol::Function(local) | NamespaceSymbol::Callable(local)) = reached else {
            return None;
        };
        if exact.function != Some(*local) {
            return None;
        }
        let module = self.function_module(*local);
        if module.is_global() {
            return None;
        }
        exact
            .imported_from_other_than(module)
            .or_else(|| kernel_form().filter(|kernel| *kernel != module))
            .map(Rival::ImportFrom)
    }

    /// `Kernel`'s identity. Its name is interned the first time it is asked
    /// for.
    fn kernel_module(&mut self) -> ModuleId {
        match self.kernel {
            Some(kernel) => kernel,
            None => {
                let kernel = self.reference_module(ModuleName::from_segments(vec!["Kernel".to_string()]));
                *self.kernel.insert(kernel)
            }
        }
    }

    /// The definition and the importer that Elixir sets against each other
    /// when `user` uses the bare name `name/arity` and reaches `callable`: the
    /// user's module defines the function itself, and an import from another
    /// module is in scope at the use. A definition a
    /// macro call produced after the walk reached `user` is in no scope
    /// `user` captured, so the module is asked for it.
    ///
    /// Elixir records such a use in `elixir_import:record/4` and refuses the
    /// definition in `ensure_no_local_conflict/3`. It records none for code a
    /// module body runs, for code outside any module, or for a module's import
    /// of its own function, and reads only the definitions of the module it
    /// closes.
    pub(crate) fn import_conflict(
        &self,
        user: BareUser,
        name: &str,
        arity: usize,
        callable: &BareCallable,
    ) -> Option<ImportConflict> {
        let module = user.module;
        if module.is_global() {
            return None;
        }
        let (local, importer) = match (&callable.reached, callable.imported_from, callable.rival) {
            (
                NamespaceSymbol::Function(local) | NamespaceSymbol::Callable(local),
                None,
                Some(Rival::ImportFrom(importer)),
            ) => (*local, importer),
            (_, Some(importer), Some(Rival::LocalDefinition(local))) => (local, importer),
            (_, Some(importer), None) => (self.function_defined_by(module, name, arity)?, importer),
            _ => return None,
        };
        let conflicts =
            self.function_module(local) == module && importer != module && !self.runs_in_a_module_body(user.function);
        conflicts.then_some(ImportConflict { local, importer })
    }

    /// Elixir's refusal of a bare use that `import_conflict` finds, at the
    /// name of the definition, or at the use when the definition's source is
    /// not noted.
    pub(crate) fn bare_use_refusal(
        &self,
        user: BareUser,
        name: &str,
        arity: usize,
        callable: &BareCallable,
        used_at: crate::source::Span,
    ) -> Option<Diagnostic> {
        let conflict = self.import_conflict(user, name, arity, callable)?;
        let name_span = self.definition_name_span(conflict.local).unwrap_or(used_at);
        let importer = self.diagnosed_module_name(conflict.importer);
        Some(super::source_diagnostics::import_conflict_diagnostic(
            name_span, &importer, name, arity,
        ))
    }

    /// Whether `function` is code a module body runs while the module is
    /// being defined, which is no function of the module.
    fn runs_in_a_module_body(&self, function: FunctionId) -> bool {
        self.function_ref(function)
            .lexical_owner()
            .source_name()
            .is_some_and(definition_time::is_evaluator_name)
    }

    /// The function `name/arity` that `module` declares with `def` or `defp`.
    fn function_defined_by(&self, module: ModuleId, name: &str, arity: usize) -> Option<FunctionId> {
        let function = self.functions.named(module, name, arity)?;
        (self.functions.declared_kind(function)? != DeclaredCallableKind::Macro).then_some(function)
    }

    /// Every binding of the callable `name` the scope at `head` holds, by
    /// arity, each arity's bindings newest first: the scope's own definitions
    /// and the modules whose `import` brought the name in. `Kernel`'s own forms
    /// have no function for a binding to name, so while the scope imports
    /// `Kernel` its table (`kernel_import_arities`) names `Kernel` as an
    /// importer of every arity the scope's import did not except and no
    /// binding already took from it.
    pub(crate) fn callable_origins(&mut self, head: Namespace, name: &str) -> BTreeMap<usize, Vec<CallableOrigin>> {
        let kernel = self.kernel_module();
        let mut origins: BTreeMap<usize, Vec<CallableOrigin>> = BTreeMap::new();
        let kernel_import = self.namespaces.bindings_of(head, name, kernel, |met| {
            if let NamespaceSymbol::Function(function)
            | NamespaceSymbol::Macro(function)
            | NamespaceSymbol::Callable(function) = met.symbol
                && !self.is_yet_to_be_defined(met)
            {
                let origin = met
                    .imported_from
                    .map_or(CallableOrigin::Local(*function), CallableOrigin::Imported);
                origins.entry(self.function_arity(*function)).or_default().push(origin);
            }
        });
        let from_kernel = CallableOrigin::Imported(kernel);
        for &arity in super::kernel_imports::kernel_import_arities(name) {
            if !kernel_import.brings_in(arity) {
                continue;
            }
            let bindings = origins.entry(arity).or_default();
            if !bindings.contains(&from_kernel) {
                bindings.push(from_kernel);
            }
        }
        origins
    }

    /// Every function and macro the scope at `head` imports under `name`, as
    /// Elixir's `elixir_dispatch:find_imports/3` lists them: `(arity, module)`
    /// pairs in ascending arity. A definition of the module itself takes
    /// nothing away: the import of its name and arity is still listed.
    pub(crate) fn imports_named(&mut self, head: Namespace, name: &str) -> Vec<(usize, ModuleId)> {
        self.callable_origins(head, name)
            .into_iter()
            .filter_map(|(arity, bindings)| {
                bindings.iter().find_map(|binding| match binding {
                    CallableOrigin::Imported(module) => Some((arity, *module)),
                    CallableOrigin::Local(_) => None,
                })
            })
            .collect()
    }

    /// Where the name of `function`'s first clause is written, when its source
    /// has been noted.
    pub(crate) fn definition_name_span(&self, function: FunctionId) -> Option<crate::source::Span> {
        let root = self.function_source(function)?.declared_root()?;
        let sources = self.source_map();
        let sources = sources.borrow();
        Some(super::quoted_surface::definition_name_span(root, &sources).expect("a noted source names its head"))
    }

    /// Whether `function`, a macro, may be called by its qualified name from
    /// `head`: a `require` named it, or `head` imports from its module. An
    /// `import` of any shape (`only:`, `except:`, neither) imports the module,
    /// as in Elixir, where importing a module requires it.
    pub(crate) fn macro_callable_remotely(&self, head: Namespace, function: FunctionId) -> bool {
        let module = self.function_module(function);
        self.namespaces.is_required_macro(head, function)
            || self.namespaces.any_symbol(head, |symbol| match symbol {
                NamespaceSymbol::Function(imported)
                | NamespaceSymbol::Macro(imported)
                | NamespaceSymbol::Callable(imported) => self.function_module(*imported) == module,
                NamespaceSymbol::Module(_) | NamespaceSymbol::Type(_) | NamespaceSymbol::Splice(_) => false,
            })
    }

    /// The module a callable name's qualifier names, or `None` when the name
    /// carries no qualifier and the surrounding namespace decides. This is
    /// the one place a qualifier is read, so no caller recovers a module from
    /// display text.
    pub(crate) fn callable_name_qualifier(
        &mut self,
        head: Namespace,
        name: &crate::ast::CallableName,
    ) -> Option<ModuleId> {
        name.module
            .as_ref()
            .map(|target| self.resolve_module_target(head, target))
    }

    /// The symbol a call's callee names here, resolved lexically.
    pub(crate) fn lookup_callee(
        &mut self,
        head: Namespace,
        callee: &crate::ast::CallableName,
        arity: usize,
    ) -> Option<NamespaceSymbol> {
        let name = callee;
        self.lookup_callable_name(head, name, arity)
    }

    pub(crate) fn lookup_callable_name(
        &mut self,
        head: Namespace,
        name: &crate::ast::CallableName,
        arity: usize,
    ) -> Option<NamespaceSymbol> {
        self.lookup_named_callable(head, name, arity)
            .map(|callable| callable.reached)
    }

    /// What a callee's name reaches here. A qualified name has one meaning,
    /// the one its module gives it.
    pub(crate) fn lookup_named_callable(
        &mut self,
        head: Namespace,
        name: &crate::ast::CallableName,
        arity: usize,
    ) -> Option<BareCallable> {
        match self.callable_name_qualifier(head, name) {
            None => self.lookup_bare_callable(head, &name.name, arity),
            Some(module) => self
                .lookup_module_callable(module, &name.name, arity)
                .map(BareCallable::with_one_meaning),
        }
    }

    pub(crate) fn lookup_module_callable(
        &mut self,
        module: ModuleId,
        name: &str,
        arity: usize,
    ) -> Option<NamespaceSymbol> {
        if self.module_interface_revision(module).is_none() {
            return Some(NamespaceSymbol::Callable(self.reference_function(
                module,
                name.to_string(),
                arity,
            )));
        }
        let mut best = None;
        for callable in self.module_interface(module).callables() {
            if callable.reference.name() != name {
                continue;
            }
            let Some(score) = callable_match_score(callable.reference.arity, callable.variadic, arity) else {
                continue;
            };
            let replace = best
                .as_ref()
                .is_none_or(|(current, _): &(CallableMatchScore, NamespaceSymbol)| score > *current);
            if replace {
                best = Some((score, callable.namespace_symbol()));
            }
        }
        best.map(|(_, symbol)| symbol)
    }

    fn resolve_callable_symbol(&mut self, symbol: NamespaceSymbol) -> NamespaceSymbol {
        let NamespaceSymbol::Callable(function) = symbol else {
            return symbol;
        };
        let module = self.function_module(function);
        let Some(_) = self.module_interface_revision(module) else {
            return NamespaceSymbol::Callable(function);
        };
        self.module_interface(module)
            .callables()
            .iter()
            .find(|callable| callable.function == function)
            .map(|callable| callable.namespace_symbol())
            .unwrap_or(NamespaceSymbol::Callable(function))
    }

    pub(crate) fn min_variadic_arity(&mut self, head: Namespace, name: &str) -> Option<usize> {
        let kernel = self.kernel_module();
        self.namespaces
            .lookup_best_matching(head, name, kernel, |met| match met.symbol {
                NamespaceSymbol::Function(function) | NamespaceSymbol::Macro(function)
                    if self.function_variadic(*function) =>
                {
                    Some(Reverse(self.function_arity(*function)))
                }
                _ => None,
            })
            .0
            .map(|met| match met.symbol {
                NamespaceSymbol::Function(function) | NamespaceSymbol::Macro(function) => {
                    self.function_arity(*function)
                }
                NamespaceSymbol::Callable(_) => {
                    unreachable!("variadic lookup should not yield unresolved callable expectations")
                }
                NamespaceSymbol::Module(_) | NamespaceSymbol::Type(_) | NamespaceSymbol::Splice(_) => {
                    unreachable!("variadic lookup should not yield modules or types")
                }
            })
    }

    pub(crate) fn min_module_variadic_arity(&self, module: ModuleId, name: &str) -> Option<usize> {
        self.module_interface_revision(module)?;
        self.module_interface(module)
            .callables()
            .iter()
            .filter(|callable| callable.reference.name() == name && callable.variadic)
            .map(|callable| callable.reference.arity)
            .min()
    }

    /// What a guard that calls `function` reaches: the reified helper, or the
    /// extern as it is. Callers embed the handle in their own plans, so one
    /// callee is one artifact however many guards name it.
    pub(crate) fn guard_callee(&self, function: FunctionId) -> GuardCallee<Ty> {
        #[cfg(test)]
        self.telemetry_query_count.set(self.telemetry_query_count.get() + 1);
        self.guard_dispatches
            .get(function)
            .cloned()
            .expect("guard dispatch should only be read after its fact is defined")
    }

    /// Whether `function`'s guard callee has been published: a reified helper's
    /// fact, or a type predicate installed from its clause specs.
    pub(crate) fn has_guard_callee(&self, function: FunctionId) -> bool {
        self.guard_dispatches.get(function).is_some()
    }

    pub fn code_source(&self, id: SourceOwner) -> Option<&QuotedCodeSource> {
        match self.code.get(id) {
            super::code::CodeState::Indexed { source, .. } | super::code::CodeState::Scoped { source, .. } => {
                Some(source)
            }
            super::code::CodeState::Reserved | super::code::CodeState::Pending { .. } => None,
        }
    }

    pub fn code_surface(&self, id: SourceOwner) -> Option<&super::quoted_surface::ScopeSurface> {
        match self.code.get(id) {
            super::code::CodeState::Indexed { source, .. } | super::code::CodeState::Scoped { source, .. } => {
                Some(&source.surface)
            }
            super::code::CodeState::Reserved | super::code::CodeState::Pending { .. } => None,
        }
    }

    pub fn module_scope(&self, module: ModuleId) -> Option<(&super::identity::ModuleSource, ScopeSnapshot)> {
        match self.modules.get(module) {
            ModuleState::Scoped { source, base, .. } => Some((source, ScopeSnapshot::module(module, *base))),
            ModuleState::Defined {
                source: Some(source),
                base,
                ..
            } => Some((source, ScopeSnapshot::module(module, *base))),
            _ => None,
        }
    }

    /// A protocol's own declared callback surface, read from its indexed
    /// `defprotocol` body -- the same forms `ScopeSession::publish_protocol` walks
    /// to build the protocol's callables. Indexing runs for a whole source
    /// submission before any of it scopes, so this answers as soon as the
    /// protocol's file has been submitted, independent of where the
    /// `defprotocol` sits relative to a `defimpl` naming it.
    ///
    /// `Unindexed` and `NotAProtocol` both used to collapse to one `None`, so
    /// a `defimpl` of a module that turns out not to be a protocol looked
    /// identical, at the call site, to a protocol whose file just hadn't
    /// indexed yet -- forever unresolved instead of a definite answer. They
    /// are two different questions with two different answers: one still
    /// might resolve to a protocol; the other never will, no matter how long
    /// it waits.
    pub(crate) fn protocol_callback_surface(&self, protocol: ModuleId) -> ProtocolCallbackSurface<'_> {
        let Some(source) = self.modules.get(protocol).source() else {
            return ProtocolCallbackSurface::Unindexed;
        };
        match &source.kind {
            ModuleSourceKind::Protocol(surface) => ProtocolCallbackSurface::Declared(surface),
            ModuleSourceKind::Body(_) | ModuleSourceKind::ProtocolImpl(_) => ProtocolCallbackSurface::NotAProtocol,
        }
    }

    pub fn module_indexed_parent(&self, module: ModuleId) -> Option<(SourceOwner, ModuleId)> {
        match self.modules.get(module) {
            ModuleState::Indexed { source, .. } => Some((source.owner, source.parent)),
            _ => None,
        }
    }

    /// The scope an indexed module is defined in: its file's top level, or
    /// the module that encloses it. `None` once the module has a scope of its
    /// own, and before anything has indexed it.
    pub(crate) fn module_enclosing_scope_fact(&self, module: ModuleId) -> Option<FactKey> {
        let (source_owner, parent_module) = self.module_indexed_parent(module)?;
        Some(if parent_module.is_global() {
            FactKey::CodeScoped(source_owner)
        } else {
            FactKey::ModuleDefined(parent_module)
        })
    }

    pub(crate) fn module_named_parent(&mut self, module: ModuleId) -> Option<ModuleId> {
        let segments = self.module_name(module)?.segments();
        if segments.len() == 1 {
            return None;
        }
        let parent = ModuleName::from_segments(segments[..segments.len() - 1].to_vec());
        Some(self.reference_module(parent))
    }

    fn self_keyed_activation(
        &mut self,
        root: RootId,
        function: FunctionId,
        inputs: &[Ty],
    ) -> Option<super::identity::ActivationKey> {
        let key = super::identity::ActivationKey::from_inputs(root, function, inputs, &mut self.types);
        self.key_probes_as_itself(&key).then_some(key)
    }

    fn key_probes_as_itself(&mut self, key: &super::identity::ActivationKey) -> bool {
        (0..key.input_len(&self.types)).all(|slot| match key.slot(&self.types, slot) {
            KeySlot::Type(input) => self.types.probe_keys_as_itself(&input, slot),
            KeySlot::Supplied => unreachable!("a key is probed before it takes its seat"),
        })
    }

    pub(crate) fn canonical_activation_key(
        &mut self,
        root: RootId,
        function: FunctionId,
        inputs: &[Ty],
    ) -> super::identity::ActivationKey {
        let key = super::identity::ActivationKey::from_inputs(root, function, inputs, &mut self.types);
        if self.key_probes_as_itself(&key) {
            return key;
        }
        self.canonical_activation_key_inner(function, key)
    }

    fn canonical_activation_key_inner(
        &mut self,
        function: FunctionId,
        key: super::identity::ActivationKey,
    ) -> super::identity::ActivationKey {
        let demand = self
            .input_demands
            .get(function)
            .expect("activation keying should wait for input demand facts before activation");
        let keying = self
            .body_keying(function)
            .expect("activation keying should wait for recursive facts before activation");
        // The key's arrow is the PRECISE evidence: the whole input vector is
        // addressed in one pass, so two distinct inference vars `[Ty27,Ty28]`
        // address to distinct `[a0,a1]` and never collapse to the phantom `[a0,a0]`.
        // Key != evidence is intentional: the dispatch key erases what no use can
        // tell apart (see `Types::activation_key_arrow`), and the precise arrow
        // stays in `ActivationInputs`.
        let arrow = self.types.activation_key_arrow(
            key.arrow,
            keying.recursive,
            &KeyDemand {
                local: &demand.local_dispatch,
                forwarded: &demand.forwarded_dispatch,
                returned: &demand.returned,
                consumes_callable_identity: keying.consumes_callable_identity,
            },
        );
        self.note_widened_literals(function, key.arrow, arrow);
        super::identity::ActivationKey { arrow, ..key }
    }

    /// Records each slot whose key dropped a literal its evidence held.
    fn note_widened_literals(&mut self, function: FunctionId, evidence: Ty, key: Ty) {
        let (Some(before), Some(after)) = (
            self.types.descr_pure_arrow_args(&evidence),
            self.types.descr_pure_arrow_args(&key),
        ) else {
            return;
        };
        for (slot, (before, after)) in before.into_iter().zip(after).enumerate() {
            if self.types.widen_literals(&before) == before || self.types.widen_literals(&after) != after {
                continue;
            }
            let widening = LiteralWidening {
                function,
                slot,
                before,
                after,
            };
            if self.widened_literal_slots.insert(widening) {
                self.unreported_literal_slots.push(widening);
            }
        }
    }

    /// Move the folds `Types` noted into the report queue, naming the site
    /// and function they fired for.
    fn report_clash_folds(&mut self, site: ClashSite, function: FunctionId) {
        let folds = self.types.take_clash_folds();
        self.unreported_clash_folds
            .extend(folds.into_iter().map(|fold| ClashReport { site, function, fold }));
    }

    pub(crate) fn take_clash_folds(&mut self) -> Vec<ClashReport> {
        std::mem::take(&mut self.unreported_clash_folds)
    }

    pub(crate) fn take_refused_withdrawals(&mut self) -> Vec<RefusedWithdrawal> {
        self.row_withdrawals.take_refused()
    }

    pub(crate) fn take_literal_widenings(&mut self) -> Vec<LiteralWidening> {
        std::mem::take(&mut self.unreported_literal_slots)
    }

    pub(crate) fn closure_ty(&mut self, function: FunctionId, captures: Vec<Ty>) -> Ty {
        let arity = self.functions.reference_for(function).arity;
        self.types
            .closure_lit(ClosureTarget(function.as_u32()), captures, arity)
    }

    fn qualified_module_name(&self, parent: ModuleId, local_name: &str) -> ModuleName {
        if parent.is_global() {
            ModuleName::from_segments(vec![local_name.to_string()])
        } else {
            let parent_name = self
                .modules
                .name(parent)
                .expect("named parent module should have a reverse lookup");
            parent_name.child(local_name)
        }
    }

    /// The `Ty` a `defimpl P, for: Target` module contributes to protocol
    /// dispatch, from a typed classification of `Target` rather than
    /// last-segment string matching: a struct backed by `StructDefined`
    /// (`reads` records the fact so incremental re-derivation can depend on
    /// it), one of the compiler's built-in ground value families, or a bare
    /// nominal target that is neither.
    pub(crate) fn module_impl_target_ty(&mut self, module: ModuleId, reads: &mut Vec<FactKey>) -> Ty {
        self.module_impl_target_ty_with(module, reads)
    }

    pub(crate) fn struct_value_ty(&mut self, module: ModuleId, field_names: &[String], field_tys: &[Ty]) -> Ty {
        struct_value_ty(&self.modules, &mut self.types, module, field_names, field_tys)
    }

    /// The type of the struct a literal `%Module{..}` builds: every declared
    /// field, in the schema's order, and no other key.
    pub(crate) fn struct_literal_ty(&mut self, module: ModuleId, field_names: &[String], field_tys: &[Ty]) -> Ty {
        closed_struct_value_ty(&self.modules, &mut self.types, module, field_names, field_tys)
    }

    /// The type of `%Module{..}` written with `written` field types: the
    /// fields it writes, in the schema's order. A written type holds other
    /// keys and may lack a declared field it does not write: a value is
    /// proven to be of it by a `%Module{}` pattern, and the pattern tests
    /// only `__struct__` and the fields it names. A module with no published
    /// schema keeps the written order.
    pub(crate) fn struct_record_ty(&mut self, module: ModuleId, written: Vec<(String, Ty)>) -> Ty {
        let Some(schema) = self.struct_defs.get(module) else {
            let (names, tys): (Vec<String>, Vec<Ty>) = written.into_iter().unzip();
            return struct_value_ty(&self.modules, &mut self.types, module, &names, &tys);
        };
        let mut by_name: HashMap<String, Ty> = written.into_iter().collect();
        let (names, tys): (Vec<String>, Vec<Ty>) = schema
            .fields
            .iter()
            .filter_map(|name| Some((name.clone(), by_name.remove(name)?)))
            .unzip();
        struct_value_ty(&self.modules, &mut self.types, module, &names, &tys)
    }

    /// The type a pattern `%Module{..}` tests before its fields: `__struct__`
    /// is the module. Each field the pattern writes is a question of its own,
    /// so a map that lost a field still passes this one.
    pub(crate) fn struct_pattern_ty(&mut self, module: ModuleId) -> Ty {
        struct_value_ty(&self.modules, &mut self.types, module, &[], &[])
    }

    /// The module a written name means in scope `head`. This is the one
    /// answer for every position a module name is written in: a value, a
    /// struct, a call's qualifier, a capture, a type's prefix. As in Elixir,
    /// the first segment is looked up in scope and the rest are walked from
    /// what it binds; a first segment nothing binds means the name is the
    /// root module spelled that way. A path written from `Elixir` asks the
    /// scope nothing.
    pub(crate) fn resolve_module_name(&mut self, head: Namespace, path: &ModuleName) -> ModuleId {
        match self.bound_module_path(head, path) {
            Some(module) => module,
            None => self.reference_module(path.clone()),
        }
    }

    /// The atom a module alias is in value position: the full name of the
    /// module it resolves to, under the `Elixir` root (`B` after
    /// `alias Foo.Bar, as: B` is `Elixir.Foo.Bar`).
    pub(crate) fn module_alias_atom(&mut self, head: Namespace, alias: &crate::ast::ModuleTarget) -> String {
        let module = self.resolve_module_target(head, alias);
        self.module_name(module)
            .expect("a resolved module name is a named module")
            .atom_name()
    }

    pub(crate) fn resolve_module_target(&mut self, head: Namespace, target: &crate::ast::ModuleTarget) -> ModuleId {
        match self.bound_module_target(head, target) {
            Some(module) => module,
            None => self.reference_module(target.name().clone()),
        }
    }

    /// The module scope `head` gives `target`, or `None` when nothing there
    /// does, and the name is the root module spelled that way.
    fn bound_module_target(&mut self, head: Namespace, target: &crate::ast::ModuleTarget) -> Option<ModuleId> {
        use crate::ast::ModuleTarget;
        match target {
            ModuleTarget::Unresolved(name) => self.bound_module_path(head, name),
            ModuleTarget::Exact(module) => Some(self.reference_module(module.clone())),
            ModuleTarget::Quoted { name, expansion } => {
                let (first, rest) = name.segments().split_first()?;
                let module = self.namespaces.quoted_alias(head, first, expansion.as_ref()?)?;
                Some(self.descendant_module(module, rest))
            }
        }
    }

    /// What `quote` records about a module name: the module scope `head` gives
    /// it, or `None` when the name is that module's full name already.
    pub(crate) fn module_a_quote_means(
        &mut self,
        head: Namespace,
        target: &crate::ast::ModuleTarget,
    ) -> Option<ModuleName> {
        let module = self.bound_module_target(head, target)?;
        let meant = self.module_name(module)?;
        let outright = matches!(target, crate::ast::ModuleTarget::Exact(_));
        (outright || meant != target.name()).then(|| meant.clone())
    }

    /// The module `path` names through a binding of its first segment, or from
    /// `Elixir` whatever the scope holds, or `None` when nothing in scope binds
    /// that segment.
    fn bound_module_path(&mut self, head: Namespace, path: &ModuleName) -> Option<ModuleId> {
        if let Some(module) = path.written_from_root() {
            return Some(self.reference_module(module));
        }
        let (first, rest) = path.segments().split_first()?;
        let module = match self.namespaces.lookup(head, first) {
            Some(NamespaceSymbol::Module(module)) => *module,
            _ => return None,
        };
        Some(self.descendant_module(module, rest))
    }

    fn descendant_module(&mut self, module: ModuleId, path: &[String]) -> ModuleId {
        path.iter()
            .fold(module, |module, segment| self.reference_child_module(module, segment))
    }

    fn module_impl_target_ty_with(&mut self, module: ModuleId, reads: &mut Vec<FactKey>) -> Ty {
        let name = self
            .module_name(module)
            .expect("impl target modules should have reverse names")
            .clone();
        match self.classify_impl_target(module, &name, reads) {
            ImplTargetKind::Struct => {
                let field_names = self
                    .struct_def(module)
                    .expect("classify_impl_target proved this module has a StructDef")
                    .fields
                    .clone();
                let any = self.types.any();
                let field_tys = vec![any; field_names.len()];
                self.struct_value_ty(module, &field_names, &field_tys)
            }
            ImplTargetKind::Builtin(family) => builtin_value_family_ty(&mut self.types, family),
            ImplTargetKind::Nominal => self.types.nominal_protocol_target(name),
        }
    }

    /// Classifies a protocol impl target module by fact, not by string: a
    /// struct wins whenever `StructDefined(module)` has published one,
    /// otherwise the name is checked against the compiler's built-in ground
    /// value families (`List`/`Integer`/`Float`/`Atom`/`BitString`/`Map` — these
    /// publish no `StructDefined`, so the name literally *is* their identity),
    /// and anything left over is a bare nominal target (e.g.
    /// `defimpl P, for: String`, where `String` names no struct and no ground
    /// family).
    ///
    /// The subscription on `StructDefined(module)` is registered
    /// UNCONDITIONALLY — before the struct-first branch, covering every return
    /// path — because the classification DEPENDS on whether the struct is
    /// defined: a target forward-referenced before its `defstruct` settles
    /// reads `struct_def(module) == None` this round and falls through to
    /// Builtin/Nominal, and only the recorded read wakes this job to
    /// reclassify it to Struct once `StructDefined(module)` publishes (the
    /// scheduler invariant: a producer subscribes to every fact its conclusion
    /// read, including ones absent at read time). This is the same discipline
    /// `resolve_protocol_call` uses for `ProtocolImplProviders`. It stays a
    /// `reads` subscription rather than a hard `waits` block, so a bare
    /// builtin/nominal name that never publishes `StructDefined` classifies
    /// immediately and does not stall.
    fn classify_impl_target(
        &mut self,
        module: ModuleId,
        name: &ModuleName,
        reads: &mut Vec<FactKey>,
    ) -> ImplTargetKind {
        reads.push(FactKey::StructDefined(module));
        if self.struct_def(module).is_some() {
            return ImplTargetKind::Struct;
        }
        match BuiltinValueFamily::from_name(name) {
            Some(family) => ImplTargetKind::Builtin(family),
            None => ImplTargetKind::Nominal,
        }
    }

    fn unresolved_issues(
        &self,
        waits: &[UnresolvedWait<Job, FactKey>],
        cycle: Option<&DefinitionCycle>,
    ) -> Vec<UnresolvedIssue> {
        let frontier = waits
            .iter()
            .map(|wait| wait.fact.clone().into_fact())
            .collect::<HashSet<_>>();
        let mut issues = Vec::from_iter(cycle.map(|cycle| self.definition_cycle_issue(cycle)));
        for wait in waits {
            let fact = wait.fact.fact();
            // A job parked on several facts stays parked until all of them
            // are answered, so its standing waits include the answered ones.
            if self.has_fact(fact) {
                continue;
            }
            if cycle.is_some_and(|cycle| self.stalled_by(cycle, fact)) {
                continue;
            }
            if let Some(issue) = self.unresolved_issue(&frontier, fact) {
                issues.push(issue);
            }
        }
        // `UnresolvedIssueKey`'s derived `Ord` ranks by variant declaration
        // order first (module, struct, function, export, type), then by
        // each variant's own identity -- the same rank the old hand-written
        // tuple gave the first four kinds.
        issues.sort_by(|left, right| left.key.cmp(&right.key));
        issues.dedup_by_key(|issue| issue.key.clone());
        // A stall the source explains is the whole story: the compiler's own
        // waits downstream of it are its consequence, not a second fault.
        if issues
            .iter()
            .any(|issue| !matches!(issue.key, UnresolvedIssueKey::Internal(_)))
        {
            issues.retain(|issue| !matches!(issue.key, UnresolvedIssueKey::Internal(_)));
        }
        self.drop_undefined_prefixes(&mut issues);
        issues
    }

    /// `A.B` is looked for inside `A`, so a name nothing defines stalls on its
    /// prefix as well. The source wrote `A.B`: the prefix it never wrote is
    /// not a second fault.
    fn drop_undefined_prefixes(&self, issues: &mut Vec<UnresolvedIssue>) {
        let undefined: Vec<&[String]> = issues
            .iter()
            .filter_map(|issue| match issue.key {
                UnresolvedIssueKey::Module(module) => self.module_name(module).map(ModuleName::segments),
                _ => None,
            })
            .collect();
        issues.retain(|issue| match issue.key {
            UnresolvedIssueKey::Module(module) if issue.diagnostic.primary.span.is_dummy() => {
                !self.module_name(module).is_some_and(|prefix| {
                    let prefix = prefix.segments();
                    undefined
                        .iter()
                        .any(|name| name.len() > prefix.len() && name.starts_with(prefix))
                })
            }
            _ => true,
        });
    }

    /// A wait whose producer is stalled only because a module's definition
    /// waits on itself is that loop's consequence, not a fault of its own.
    fn stalled_by(&self, cycle: &DefinitionCycle, fact: &FactKey) -> bool {
        self.fact_producer(fact)
            .is_some_and(|producer| cycle.stalled_by_it.contains(&producer))
    }

    /// Elixir's words for code that runs while a module is being defined and
    /// calls into it: the function it calls is undefined, because it is not
    /// available yet.
    fn definition_cycle_issue(&self, cycle: &DefinitionCycle) -> UnresolvedIssue {
        let module_name = self
            .module_name(cycle.module)
            .expect("a module being defined has a name")
            .to_string();
        let diagnostic = match self.call_into_the_definition(cycle) {
            Some((name, arity, span)) => Diagnostic::error(
                codes::RESOLVE_UNKNOWN_FUNCTION,
                format!("function `{module_name}.{name}/{arity}` is undefined (function not available)"),
                span,
            ),
            None => Diagnostic::error(
                codes::RESOLVE_UNKNOWN_MODULE,
                format!("module `{module_name}` is not available: it is still being defined"),
                Span::DUMMY,
            ),
        };
        let named_macro = self
            .macro_being_expanded(&cycle.exit)
            .filter(|function| !definition_time::is_evaluator_name(self.function_ref(*function).name()));
        let diagnostic = match named_macro {
            Some(function) => {
                diagnostic.with_note(format!("expanding macro: `{}`", self.function_ref(function).label()))
            }
            None => diagnostic,
        };
        UnresolvedIssue {
            key: UnresolvedIssueKey::DefinitionCycle(cycle.module),
            diagnostic,
        }
    }

    /// The call that enters the module's definition: the one the waiting job
    /// recorded, as written, when it began to wait on the module, or else the
    /// function its body calls that the module has yet to define, at the
    /// caller's own definition.
    fn call_into_the_definition(&self, cycle: &DefinitionCycle) -> Option<(String, usize, Span)> {
        let caller = match &cycle.entry {
            Job::ExpandFunctionSource(function) => *function,
            Job::AnalyzeActivation(activation) => activation.function,
            _ => return None,
        };
        self.module_reference_expectations
            .expectations(cycle.module)
            .iter()
            .find_map(|expectation| {
                let call = expectation.call.as_ref().filter(|call| call.caller == caller)?;
                Some((call.name.clone(), call.arity, expectation.requester.span))
            })
            .or_else(|| self.undefined_callee_in(cycle.module, caller))
    }

    fn undefined_callee_in(&self, module: ModuleId, caller: FunctionId) -> Option<(String, usize, Span)> {
        let (callee, _) = super::jobs::callees_awaiting_their_module(self, caller)
            .into_iter()
            .find(|(_, awaited)| *awaited == module)?;
        let callee = self.function_ref(callee);
        let source_map = self.source_map();
        let span = first_clause_span(self.function_source(caller)?.declared_root()?, &source_map.borrow())?;
        Some((callee.name().to_string(), callee.arity, span))
    }

    /// The macro the module's definition is waiting to run. An expansion
    /// waits on a function's definition only to run that function as a macro,
    /// and on a macro root's product for its compiled program.
    fn macro_being_expanded(&self, exit: &DependencyKey) -> Option<FunctionId> {
        match exit {
            DependencyKey::Fact(FactKey::FunctionDefined(function)) => Some(*function),
            DependencyKey::Product(address) => match address.scope {
                ProductScope::Root(root) => {
                    let entry = self.roots.get(root);
                    (entry.kind == RootKind::Macro).then_some(entry.function)
                }
                ProductScope::Program => None,
            },
            DependencyKey::Fact(_) => None,
        }
    }

    fn unresolved_issue(&self, frontier: &HashSet<FactKey>, fact: &FactKey) -> Option<UnresolvedIssue> {
        if self.source_defines_what_is_awaited(fact) {
            return Some(Self::unresolved_internal_issue(fact));
        }
        match fact {
            FactKey::ModuleIndexed(module) => Some(self.unresolved_module_issue(*module)),
            FactKey::StructDefined(module) => self.unresolved_struct_issue(*module),
            FactKey::FunctionSource(function) => self.unresolved_function_issue(frontier, *function),
            FactKey::ExpandedFunctionSource(function) => self.unresolved_function_issue(frontier, *function),
            FactKey::FunctionDefined(function) => self.unresolved_function_issue(frontier, *function),
            FactKey::TypeDefined(name) => self.unresolved_type_issue(name),
            FactKey::ModuleDefined(module) | FactKey::ModuleInterface(module) => {
                Some(self.unresolved_module_issue(*module))
            }
            FactKey::CodeIndexed(_)
            | FactKey::CodeScoped(_)
            | FactKey::DeclarationsChecked(_)
            | FactKey::ProtocolDispatch(_)
            | FactKey::ProtocolImplProviders(_)
            | FactKey::NameableModules
            | FactKey::Raisable(_)
            | FactKey::FunctionContract(_)
            | FactKey::LoweredBody(_)
            | FactKey::GuardDispatch(_)
            | FactKey::EntryDispatch(_)
            | FactKey::StaticCallees(_)
            | FactKey::Recursive(_)
            | FactKey::StaticReach(_)
            | FactKey::ExecutableReach(..)
            | FactKey::InputDemand(_)
            | FactKey::RootEntry(_)
            | FactKey::Activation(_)
            | FactKey::ActivationInputs(_)
            | FactKey::ActivationAnalyzed(_)
            | FactKey::ReturnType(_)
            | FactKey::ReturnForInputs(..)
            | FactKey::ClauseReturn(..)
            | FactKey::Executable(_)
            | FactKey::ExecutableFacts(_)
            | FactKey::CallableConstructionTargets(_)
            | FactKey::UnseenCaller(_)
            | FactKey::RuntimeDemandInput(_)
            | FactKey::RuntimeDemand(_)
            | FactKey::RuntimeDemandInputs(_)
            | FactKey::TransportInputs(_)
            | FactKey::TransportReturn(_)
            | FactKey::TransportBody(_)
            | FactKey::IncomingInputSlot(_)
            | FactKey::MaterializedExecutable(_)
            | FactKey::ReturnReceivers(_) => Some(Self::unresolved_internal_issue(fact)),
        }
    }

    /// Whether `fact` is about a module or a function the source defines. Such
    /// a thing is not missing: it did not finish, because something it needs
    /// did not, and that other thing is the fault. `main` calling a module
    /// nothing defines is not "`main/0` is not defined".
    fn source_defines_what_is_awaited(&self, fact: &FactKey) -> bool {
        match fact {
            FactKey::ModuleIndexed(module) | FactKey::ModuleDefined(module) | FactKey::ModuleInterface(module) => {
                self.module_has_source_state(*module)
            }
            FactKey::FunctionSource(function)
            | FactKey::ExpandedFunctionSource(function)
            | FactKey::FunctionDefined(function) => self.function_source(*function).is_some(),
            _ => false,
        }
    }

    /// A wait no source line can leave unmet: the compiler's own derivation
    /// stalled, so the stall is reported as the compiler's fault. It speaks
    /// only when no wait the source can explain is in the frontier.
    fn unresolved_internal_issue(fact: &FactKey) -> UnresolvedIssue {
        let kind = fact.kind_label();
        UnresolvedIssue {
            key: UnresolvedIssueKey::Internal(kind),
            diagnostic: Diagnostic::error(
                codes::INTERNAL_UNRESOLVED_WAIT,
                format!("the compiler stopped while waiting on {kind}, which no source line can leave unmet"),
                Span::DUMMY,
            ),
        }
    }

    /// A `StructDefined(module)` wait that survives to the terminal frontier
    /// means the drive drained without that fact publishing — so `%module{}`
    /// named something that never produces a `defstruct`. If the module is
    /// still wholly unresolved, the fault is that it is not defined, reported
    /// where it was used as a struct; if it settled (a plain
    /// `defmodule`, a builtin/runtime module) but carries no `defstruct`, then
    /// `%module{}` is a real user error — reported at the referencing span the
    /// obligation carries, turning what would otherwise be a silent stall into
    /// a terminating diagnostic.
    fn unresolved_struct_issue(&self, module: ModuleId) -> Option<UnresolvedIssue> {
        if self.module_defined_revision(module).is_none() && !self.is_runtime_module(module) {
            return Some(self.unresolved_module_issue(module));
        }
        let span = self
            .struct_expectations
            .reference_expectations(module)
            .first()
            .map(|expectation| expectation.requester.span)
            .unwrap_or(Span::DUMMY);
        let module_name = self.diagnosed_module_name(module);
        Some(UnresolvedIssue {
            key: UnresolvedIssueKey::Struct(module),
            diagnostic: Diagnostic::error(
                codes::RESOLVE_NOT_A_STRUCT,
                format!("module `{}` is not a struct", module_name),
                span,
            ),
        })
    }

    /// The span comes from the first bare `import`/`require` that named
    /// `module` before it resolved (`note_module_reference_expectation`),
    /// or else from the first place that used it as a struct, or else from
    /// the first call lowering resolved into it: the same
    /// `.first()`-of-recorded-obligations discipline `unresolved_struct_issue`
    /// uses for `struct_expectations`. A module that stalled without ever
    /// picking up such a reference (e.g. a named root submitted by an
    /// external caller, not a source reference) has none recorded, and falls
    /// back to `Span::DUMMY` -- there genuinely is no reference site to name.
    fn unresolved_module_issue(&self, module: ModuleId) -> UnresolvedIssue {
        let imported = self.module_reference_expectations.expectations(module).first();
        let used_as_struct = self.struct_expectations.reference_expectations(module).first();
        let called = self.module_interface_if_present(module).and_then(|interface| {
            interface
                .expectations()
                .iter()
                .find_map(|expectation| expectation.requester.as_ref())
        });
        let span = imported
            .map(|expectation| expectation.requester.span)
            .or(used_as_struct.map(|expectation| expectation.requester.span))
            .or(called.map(|requester| requester.span))
            .unwrap_or(Span::DUMMY);
        UnresolvedIssue {
            key: UnresolvedIssueKey::Module(module),
            diagnostic: Diagnostic::error(
                codes::RESOLVE_UNKNOWN_MODULE,
                format!(
                    "module `{}` is not defined",
                    self.module_name(module)
                        .expect("referenced modules should have reverse names")
                ),
                span,
            ),
        }
    }

    fn unresolved_function_issue(&self, frontier: &HashSet<FactKey>, function: FunctionId) -> Option<UnresolvedIssue> {
        let function_ref = self.function_ref(function);
        if function_ref.module.is_global() {
            // No `Span::DUMMY` fallback to fix here: a global-module function
            // that never resolves reaches this arm exclusively through
            // `submit_root` naming an entry point by string (the compiler's
            // external front door, not a source reference) -- every in-source
            // call to a name `lookup_callable_namespace` cannot find fails
            // immediately at lowering time with its own real span
            // (`World::unbound_runtime_function`), never reaching the stall
            // detector at all. There is no reference site to name here.
            return Some(UnresolvedIssue {
                key: UnresolvedIssueKey::Function(function),
                diagnostic: Diagnostic::error(
                    codes::RESOLVE_UNKNOWN_FUNCTION,
                    format!(
                        "function `{}/{}` is not defined",
                        self.function_the_program_wrote(function_ref),
                        function_ref.arity
                    ),
                    Span::DUMMY,
                ),
            });
        }

        if self.module_defined_revision(function_ref.module).is_none()
            && !self.module_has_source_state(function_ref.module)
            && !self.is_runtime_module(function_ref.module)
            && self.module_interface_revision(function_ref.module).is_none()
        {
            return Some(self.unresolved_module_issue(function_ref.module));
        }

        if frontier.contains(&FactKey::ModuleIndexed(function_ref.module))
            || self.module_defined_revision(function_ref.module).is_none()
        {
            return None;
        }

        let module_name = self
            .module_name(function_ref.module)
            .expect("referenced function modules should have reverse names");
        // A qualified call is checked against a defined module's interface
        // where it is lowered, and one lowered earlier is checked when the
        // module is defined, so a function still unresolved here was named
        // by no call: there is no site to point at.
        let span = Span::DUMMY;
        Some(UnresolvedIssue {
            key: UnresolvedIssueKey::Export(function),
            diagnostic: Diagnostic::error(
                codes::RESOLVE_UNKNOWN_IMPORT,
                format!(
                    "module `{}` does not export `{}/{}`",
                    module_name,
                    function_ref.name(),
                    function_ref.arity
                ),
                span,
            ),
        })
    }

    /// A `TypeDefined` wait on a name that no `@type` ever declared is a
    /// reference to a type that does not exist: nothing can publish the fact,
    /// so the terminal frontier is where the reference is refused, under the
    /// name, worded the way an unknown local type name is. When the module the
    /// name looks in was never defined, that is the fault, and it is the one
    /// reported, at the same name.
    ///
    /// A `TypeDefined` wait on a declared name -- some other type further down
    /// its reference chain never resolving -- is not diagnosed here; `None`
    /// lets it fall through the way an unrecognized fact kind already does.
    fn unresolved_type_issue(&self, name: &TypeName) -> Option<UnresolvedIssue> {
        if self.type_decl(name).is_some() {
            return None;
        }
        if self.module_defined_revision(name.module).is_none() && !self.is_runtime_module(name.module) {
            return Some(self.unresolved_module_issue(name.module));
        }
        Some(UnresolvedIssue {
            key: UnresolvedIssueKey::Type(name.clone()),
            diagnostic: Diagnostic::error(
                codes::RESOLVE_TYPE_ALIAS,
                format!("unknown type name `{}`", self.dotted_type_name(name)),
                self.type_refs.first_written_at(name).unwrap_or(Span::DUMMY),
            ),
        })
    }
}

/// Stores `value` under `key`; true when it differs from what was there.
fn define_changed<K: Eq + std::hash::Hash, V: PartialEq>(map: &mut HashMap<K, V>, key: K, value: V) -> bool {
    if map.get(&key) == Some(&value) {
        return false;
    }
    map.insert(key, value);
    true
}

/// The seated keys whose `Activation` claim a rebased conclusion drops while
/// this publisher still feeds their inputs. A rebased conclusion re-derives
/// every claim, so a claim it omits is refuted (`preserved_analysis_claims`),
/// and the publisher's evidence for a seated key leaves with the claim:
/// evidence with no claim behind it would keep the key standing for a caller
/// that no longer calls it.
///
/// An unseated key keeps its evidence. While `ActivationInputs` has no
/// publisher, `World::seed_activation_producer` offers an unseated key to
/// `SeedActivation`, which would claim it again from the key's arrow and undo
/// the caller's withdrawal. A seated key is never offered to the seed.
fn claims_a_rebase_drops(
    previous_output_keys: &OrderedSet<FactKey>,
    outputs: &[FactKey],
    fed: &HashSet<ActivationKey>,
    rebased: bool,
) -> Vec<ActivationKey> {
    if !rebased {
        return Vec::new();
    }
    previous_output_keys
        .iter()
        .filter_map(|fact| match fact {
            FactKey::Activation(key) if key.seat.is_some() && fed.contains(key) && !outputs.contains(fact) => {
                Some(key.clone())
            }
            _ => None,
        })
        .collect()
}

/// The claims a NON-rebased `AnalyzeActivation` conclusion keeps standing
/// even though it did not re-emit them (fz-kdt.63).
///
/// `analyze_activation` claims a callee's `Activation` only from evidence that
/// has arrived: a callsite whose target evidence is still climbing resolves to
/// nothing and names no callee. That absence is bottom, not a proof the call
/// is gone — the same reading `conclude_activation_input_contributions` already
/// gives `ActivationInputs`. Re-listing the standing claims keeps them
/// published at their own revisions, so nothing moves and nobody rebases.
///
/// Withdrawal is not lost, it is scoped: a REBASED conclusion re-derives every
/// claim from the shifted ground, so what it omits is genuinely refuted and
/// the ordinary replacement retracts it. `Activation` is claimed by every
/// caller reaching it, and each caller's claim is withdrawn only by that
/// caller's own rebase — preserving one publisher's standing claim never
/// re-publishes another's. A callee the publisher knows it no longer feeds
/// (`JobEffects::withdrawn_activations`) is filtered from the conclusion's
/// outputs by the caller of this function, not kept here.
fn preserved_analysis_claims(job: &Job, previous_output_keys: &OrderedSet<FactKey>) -> Vec<FactKey> {
    if !matches!(job, Job::AnalyzeActivation(_)) {
        return Vec::new();
    }
    previous_output_keys
        .iter()
        .filter(|fact| matches!(fact, FactKey::Activation(_)))
        .cloned()
        .collect()
}

/// The demand a concluded run sends to its callees, split by what each send
/// stands on.
struct RuntimeDemandSends {
    /// Sends that name no reads: they stand on everything the run read, which
    /// is what the run's own answer does, so they are facts of that answer.
    on_the_run: Vec<FactKey>,
    on_the_run_changed: Vec<FactKey>,
    /// Sends that name the reads they stand on: answers of their own, so a
    /// caller's demand on a callee need not rest on that callee's reply and an
    /// acyclic program's demand settles as it is published instead of waiting
    /// for the drain to break a read cycle.
    apart: Vec<fz_engine::DerivationEffects<super::drive::Derivation, DependencyKey>>,
}

/// Publishes one job's links. A concluded run replaces the links it published
/// before, named by `previous`; a waiting run has no `previous` and only adds.
fn publish_links<K, V>(
    store: &mut ContributionMap<K, Job, V>,
    types: &mut Types,
    job: &Job,
    previous: Option<HashSet<K>>,
    links: HashMap<K, V>,
) -> ContributionReplace<K>
where
    K: Clone + Eq + std::hash::Hash + SemanticOrd<Types>,
    V: super::semantic::JoinContribution<Ctx = Types>,
{
    match previous {
        Some(previous) => store.conclude_exact(types, job.clone(), previous, links),
        None => store.extend(types, job.clone(), links),
    }
}

/// The asks made of each executable's runtime demand, grouped by call cycle:
/// a cycle's demand is owned only by an ask from outside the cycle.
pub(crate) fn runtime_demand_asks() -> RuntimeDemandInputMap<Job> {
    RuntimeDemandInputMap::grouped(asks_from_inside)
}

/// Whether `asker` asks `asked` from inside `asked`'s call cycle.
fn asks_from_inside(asked: &ExecutableKey, asker: &Job) -> bool {
    matches!(asker, Job::DeriveRuntimeDemand(from) if from.activation.cycle_entry() == asked.activation.cycle_entry())
}

fn split_runtime_demand_sends(
    job: &Job,
    mut send_reads: HashMap<ExecutableKey, Vec<FactUse<FactKey>>>,
    sends: impl IntoIterator<Item = ExecutableKey>,
    sends_changed: &HashSet<ExecutableKey>,
) -> RuntimeDemandSends {
    let mut split = RuntimeDemandSends {
        on_the_run: Vec::new(),
        on_the_run_changed: Vec::new(),
        apart: Vec::new(),
    };
    for callee in sends {
        let fact = FactKey::RuntimeDemandInput(callee.clone());
        let changed = sends_changed.contains(&callee);
        let Some(reads) = send_reads.remove(&callee) else {
            if changed {
                split.on_the_run_changed.push(fact.clone());
            }
            split.on_the_run.push(fact);
            continue;
        };
        split.apart.push(fz_engine::DerivationEffects {
            publisher: super::drive::Derivation::of(job.clone(), super::drive::DerivationKey::Executable(callee)),
            reads: reads.into_iter().map(fact_dependency).collect(),
            outputs: vec![DependencyKey::Fact(fact.clone())],
            changed: changed.then_some(DependencyKey::Fact(fact)).into_iter().collect(),
        });
    }
    split
}

/// Drop repeats, keep the order the job emitted them in.
///
/// A job may name the same fact twice; the fact table refuses duplicates, so
/// they are dropped here. What must NOT be dropped is the order: a job's
/// emission order becomes the order its dependents wake, which becomes the
/// order fresh types reach the interner. Deduping through a `HashSet` scrambled
/// every job's outputs at the one place they all funnel through, which is how
/// two compiles of the same input published different raw `Ty` numbering
/// (fz-f98.19).
pub(super) fn dedupe_job_facts(mut facts: Vec<FactKey>) -> Vec<FactKey> {
    if facts.len() < 2 {
        return facts;
    }
    let mut keep = first_occurrences(&facts).into_iter();
    facts.retain(|_| keep.next().unwrap_or(false));
    facts
}

fn first_occurrences(facts: &[FactKey]) -> Vec<bool> {
    let mut seen = HashSet::with_capacity_and_hasher(facts.len(), Default::default());
    facts.iter().map(|fact| seen.insert(fact)).collect()
}

/// `kernel`, when `name/arity` is one of `Kernel`'s own forms, which no binding
/// names, and the scope's import of `Kernel` brings it in.
fn kernel_form_importer(kernel: ModuleId, name: &str, arity: usize, kernel_import: &ImportOf) -> Option<ModuleId> {
    let is_kernel_form = super::kernel_imports::kernel_import_arities(name).contains(&arity);
    (is_kernel_form && kernel_import.brings_in(arity)).then_some(kernel)
}

/// The newest bindings of exactly the asked arity that one walk of a scope
/// met: a function no import brought in, and up to two importing modules.
#[derive(Default)]
struct ExactBindings {
    function: Option<FunctionId>,
    importers: [Option<ModuleId>; 2],
}

impl ExactBindings {
    fn note(&mut self, symbol: &NamespaceSymbol, imported_from: Option<ModuleId>) {
        match (symbol, imported_from) {
            (NamespaceSymbol::Function(function) | NamespaceSymbol::Callable(function), None) => {
                self.function.get_or_insert(*function);
            }
            (_, Some(importer)) if self.importers[0].is_none() => self.importers[0] = Some(importer),
            (_, Some(importer)) if self.importers[0] != Some(importer) => {
                self.importers[1].get_or_insert(importer);
            }
            _ => {}
        }
    }

    /// The newest importer that is not `module`: a module's import of its own
    /// function is that function.
    fn imported_from_other_than(&self, module: ModuleId) -> Option<ModuleId> {
        self.importers
            .into_iter()
            .flatten()
            .find(|importer| *importer != module)
    }
}

/// The function whose code uses a bare name, and the module that code
/// belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BareUser {
    pub(crate) module: ModuleId,
    pub(crate) function: FunctionId,
}

/// A module's own function and the module whose import names it too.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ImportConflict {
    pub(crate) local: FunctionId,
    pub(crate) importer: ModuleId,
}

fn callable_match_score(fixed_arity: usize, variadic: bool, actual_arity: usize) -> Option<CallableMatchScore> {
    if fixed_arity == actual_arity {
        return Some(CallableMatchScore::Exact);
    }
    if variadic && fixed_arity <= actual_arity {
        return Some(CallableMatchScore::VariadicPrefix(fixed_arity));
    }
    None
}

/// How definitively a code's surface, still `Indexed` (not yet scoped), could
/// turn out to publish a wanted global function. Declaration order IS rank
/// order (derived `Ord`): `None < Opaque < Certain`, so `.max()` over a
/// code's forms picks the most definitive verdict any single form gives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum FunctionSurfaceMatch {
    /// This code's surface rules the function out entirely.
    None,
    /// An unexpanded item-macro call whose head is not reserved: its
    /// expansion is unknown until it runs, so it is only a MAYBE home.
    Opaque,
    /// A plain `def`/`defp`/`defmacro`/`defmodule`/`defprotocol`/`defimpl` head
    /// names the wanted name+arity statically: scoping this code is
    /// guaranteed to publish the function (or the reference is to a form
    /// scoping cannot change its mind about).
    Certain,
}

fn code_surface_function_match(
    source: &QuotedCodeSource,
    function_ref: &FunctionRef,
    sources: &SourceMap,
) -> Result<FunctionSurfaceMatch, QuotedSourceError> {
    let mut best = FunctionSurfaceMatch::None;
    for form in &source.surface.forms {
        let score = match form {
            ScopeForm::Function(function)
                if function_ref.is_named(&function.name) && function.arity == function_ref.arity =>
            {
                FunctionSurfaceMatch::Certain
            }
            ScopeForm::Function(_) => FunctionSurfaceMatch::None,
            ScopeForm::CompilerService(service) => {
                if source_definition_matches_function(&service.source, function_ref, sources)? {
                    FunctionSurfaceMatch::Certain
                } else {
                    FunctionSurfaceMatch::None
                }
            }
            ScopeForm::MacroCall(macro_call) => item_macro_call_match(&macro_call.source, function_ref, sources)?,
            // A fragment whose head spells out its name is that function's
            // home or not; one whose name computes could define any.
            ScopeForm::Fragment(fragment) => match &fragment.head {
                Some(head) if function_ref.is_named(&head.name) && head.arity == function_ref.arity => {
                    FunctionSurfaceMatch::Certain
                }
                Some(_) => FunctionSurfaceMatch::None,
                None => FunctionSurfaceMatch::Opaque,
            },
            // Top-level expressions become the file's `main/0`, which only
            // scoping the code can publish.
            ScopeForm::Statement(_) | ScopeForm::Bare(_)
                if function_ref.is_named("main") && function_ref.arity == 0 =>
            {
                FunctionSurfaceMatch::Opaque
            }
            ScopeForm::Statement(_)
            | ScopeForm::Bare(_)
            | ScopeForm::Alias(_)
            | ScopeForm::Import(_)
            | ScopeForm::Require(_)
            | ScopeForm::Callback(_)
            | ScopeForm::Module(_)
            | ScopeForm::Protocol(_)
            | ScopeForm::ProtocolImpl(_)
            | ScopeForm::Struct(_)
            | ScopeForm::Overridable(_)
            | ScopeForm::Type(_)
            | ScopeForm::CallbackSpec(_)
            | ScopeForm::Attribute(_) => FunctionSurfaceMatch::None,
        };
        // `Certain` beats `Opaque` beats `None`: one certain form is enough to
        // call the whole code a certain home even if it also contains
        // unrelated opaque macro calls.
        best = best.max(score);
    }
    Ok(best)
}

/// The span of `function_ref`'s matching `def`/`defp`/`defmacro` form in
/// `source`'s top-level surface, when it has one — a plain `ScopeForm::Function`
/// always carries a real source span (`quoted_surface::FunctionForm::span`);
/// the `CompilerService` match shape (bootstrap-only) does not carry a form
/// span of its own, so it returns `None` rather than `Span::DUMMY` here, and
/// the caller falls back to another candidate's span instead.
fn function_form_span(source: &QuotedCodeSource, function_ref: &FunctionRef) -> Option<Span> {
    source.surface.forms.iter().find_map(|form| match form {
        ScopeForm::Function(function)
            if function_ref.is_named(&function.name) && function.arity == function_ref.arity =>
        {
            Some(function.span)
        }
        _ => None,
    })
}

fn source_definition_matches_function(
    source: &QuotedSourceRoot,
    function_ref: &FunctionRef,
    sources: &SourceMap,
) -> Result<bool, QuotedSourceError> {
    Ok(matches!(
        reserved_source_definition(source, sources)?,
        Some(ReservedSourceDefinition::Function { name, arity, .. })
            if function_ref.is_named(&name) && arity == function_ref.arity
    ))
}

/// How definitively an unexpanded item-level macro call could turn out to be
/// the home of `function_ref`. A reserved head (`def`/`defp`/`defmacro`/
/// `defmodule`/`defprotocol`/`defimpl`) names its target statically, so a
/// definite mismatch rules the call out for good (same rule as
/// `source_definition_matches_function`) and a match is `Certain`. Any other
/// head is a call to a user-defined `defmacro`: its expansion is unknown
/// until it actually runs, so the call is only an `Opaque` candidate home for
/// every still-unresolved global name. Treating it as a non-match here would
/// strand a macro-produced root or callee name behind the terminal
/// `FunctionSource` wait `demand_function_scope` falls back to, since nothing
/// would ever demand the `ScopeCode` that expands the macro and publishes the
/// name it produces.
fn item_macro_call_match(
    source: &QuotedSourceRoot,
    function_ref: &FunctionRef,
    sources: &SourceMap,
) -> Result<FunctionSurfaceMatch, QuotedSourceError> {
    Ok(match reserved_source_definition(source, sources)? {
        Some(ReservedSourceDefinition::Function { name, arity, .. }) => {
            if function_ref.is_named(&name) && arity == function_ref.arity {
                FunctionSurfaceMatch::Certain
            } else {
                FunctionSurfaceMatch::None
            }
        }
        Some(_) => FunctionSurfaceMatch::None,
        None => FunctionSurfaceMatch::Opaque,
    })
}

/// A consumer's references are a set: the same type named twice (e.g. by both a
/// spec and a parameter annotation) is one dependency. Order is preserved.
fn dedup_type_names(refs: &mut Vec<TypeName>) {
    let mut seen = HashSet::default();
    refs.retain(|name| seen.insert(name.clone()));
}

/// The struct-ref sibling of `dedup_type_names`: the same struct module named
/// twice in one `@type` body (e.g. two fields of the same struct type) is one
/// wait, not two.
fn dedup_module_ids(refs: &mut Vec<ModuleId>) {
    let mut seen = HashSet::default();
    refs.retain(|module| seen.insert(*module));
}

/// The typed shape a `defimpl P, for: Target` module classifies as. See
/// `World::classify_impl_target` for how this is derived — the point of
/// having this type is that dispatch resolution matches on a closed enum
/// instead of re-deriving the same three cases from a module name string.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ImplTargetKind {
    /// `StructDefined(module)` published a schema: the dispatch target is
    /// one tagged-record leaf carrying both nominal identity and fields.
    Struct,
    /// One of the compiler's built-in ground value families. These carry no
    /// module facts at all — the name is their entire identity.
    Builtin(BuiltinValueFamily),
    /// Neither of the above: a bare module name used only as a protocol
    /// target tag (e.g. `defimpl P, for: String`), projected to an opaque
    /// nominal type.
    Nominal,
}

/// The compiler's built-in ground value families: primitive value shapes a
/// protocol can dispatch on by name alone, because they publish no
/// `StructDefined`.
///
/// Several of these names now ALSO name a runtime-library module -- `Atom`,
/// `Integer`, `Float` and `List` all carry `to_string`, `reduce` and friends.
/// That is fine, because classification turns on `StructDefined` rather than
/// on whether a module of the name exists. It does mean a user `defstruct`
/// with one of these names wins the classification and takes the family's
/// dispatch with it (fz-5xp.43).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuiltinValueFamily {
    List,
    Integer,
    Float,
    Atom,
    BitString,
    Map,
}

impl BuiltinValueFamily {
    fn from_name(module_name: &ModuleName) -> Option<Self> {
        let [name] = module_name.segments() else {
            return None;
        };
        match name.as_str() {
            "List" => Some(Self::List),
            "Integer" => Some(Self::Integer),
            "Float" => Some(Self::Float),
            "Atom" => Some(Self::Atom),
            "BitString" => Some(Self::BitString),
            "Map" => Some(Self::Map),
            _ => None,
        }
    }
}

fn builtin_value_family_ty(t: &mut Types, family: BuiltinValueFamily) -> Ty {
    match family {
        BuiltinValueFamily::List => t.any_list(),
        BuiltinValueFamily::Integer => t.int(),
        BuiltinValueFamily::Float => t.float(),
        BuiltinValueFamily::Atom => t.atom(),
        BuiltinValueFamily::BitString => t.bitstring(),
        BuiltinValueFamily::Map => t.plain_map(),
    }
}

impl World {
    fn register_code(&mut self, name: Option<String>, text: String) -> SourceOwner {
        self.code.define(name, text)
    }

    pub fn submit_code(&mut self, name: Option<String>, text: String) -> SourceOwner {
        let source_owner = self.register_code(name, text);
        self.activations.begin_submission(source_owner);
        self.work_graph
            .enqueue(Job::IndexCode(source_owner), WorkStartReason::Ignition);
        if !self.roots.is_empty() {
            self.work_graph
                .enqueue(Job::ScopeCode(source_owner), WorkStartReason::Ignition);
        }
        self.submissions.push(source_owner);
        source_owner
    }

    pub fn submit_root(
        &mut self,
        module_name: Option<String>,
        name: String,
        arity: usize,
        need: ExecutableNeed,
    ) -> RootId {
        let module = module_name
            .as_deref()
            .map(|name| self.reference_module(ModuleName::parse_dotted(name).expect("submitted root module path")))
            .unwrap_or(ModuleId::GLOBAL);
        let function = self.reference_function(module, name, arity);
        let any = self.types.any();
        let root_id = self.roots.define(RootEntry {
            function,
            input: vec![any; arity],
            need,
            kind: RootKind::Runtime,
        });
        // `SeedRoot` takes the same gate-checked demand path as every other
        // job: a submitted root's very first spark is a demand for
        // `RootEntry`, not a direct enqueue, so a root submitted before its
        // function is even indexed redirects to the job that actually has
        // work to do (`Job::missing_gates`) instead of running once just to
        // discover that. If that redirect parks `SeedRoot` on a still-unmet
        // gate, the gate's own landing wakes it the ordinary way.
        self.demand_fact_producer(&FactKey::RootEntry(root_id), WorkStartReason::Ignition);
        root_id
    }

    fn take_unresolved_diagnostics(
        &mut self,
        waits: &[UnresolvedWait<Job, FactKey>],
        cycle: Option<&DefinitionCycle>,
    ) -> Vec<Diagnostic> {
        let issues = self.unresolved_issues(waits, cycle);
        let next = issues.iter().map(|issue| issue.key.clone()).collect::<HashSet<_>>();
        let diagnostics = issues
            .into_iter()
            .filter(|issue| !self.reported_unresolved.contains(&issue.key))
            .map(|issue| issue.diagnostic)
            .collect();
        self.reported_unresolved = next;
        diagnostics
    }

    /// Records one drain step for the execution context to emit. A step that
    /// moved no fact and started no job is not news and is dropped here.
    pub(crate) fn note_quiescence_step(&mut self, step: fz_engine::AppliedStep<Job, DependencyKey>) {
        if !step.changed.is_empty() || !step.wakes.is_empty() {
            self.quiescence_steps.push(step);
        }
    }

    pub(crate) fn take_quiescence_steps(&mut self) -> Vec<fz_engine::AppliedStep<Job, DependencyKey>> {
        std::mem::take(&mut self.quiescence_steps)
    }

    pub(crate) fn display_type(&self, ty: &Ty) -> String {
        self.types.display(ty)
    }

    fn take_reported_warnings(
        &mut self,
        scope: Option<ProductScope>,
        program: Option<&super::backend_program::BackendProgram>,
    ) -> Vec<Diagnostic> {
        let mut warnings = std::mem::take(&mut self.warning_diagnostics);
        if !self.map_warnings.is_empty() {
            self.collect_map_warnings(scope, program, &mut warnings);
        }
        warnings.sort_by(|left, right| {
            let left_span = left.primary.span;
            let right_span = right.primary.span;
            left_span
                .source_version
                .as_u32()
                .cmp(&right_span.source_version.as_u32())
                .then(left_span.start.cmp(&right_span.start))
                .then(left_span.end.cmp(&right_span.end))
                .then(left.code.0.cmp(right.code.0))
                .then(left.message.cmp(&right.message))
        });
        warnings.dedup_by(|a, b| a.primary.span == b.primary.span && a.code == b.code && a.message == b.message);
        warnings
    }

    pub fn define_activation_analysis(&mut self, key: &ActivationKey, analysis: ActivationAnalysis) -> bool {
        self.activations.define_analysis(key, analysis)
    }

    fn define_activation_return(&mut self, key: &ActivationKey, evidence: PathResult) -> bool {
        let rebased = self.work_graph.rebased(&Job::AnalyzeActivation(key.clone()));
        let changed = self.activations.define_return(&mut self.types, key, evidence, rebased);
        self.report_clash_folds(ClashSite::Return, key.function);
        changed
    }

    pub fn define_callsite_summary(&mut self, key: CallSiteKey, mut resolution: CallSiteAnswer) -> bool {
        if let CallSiteAnswer::Resolved(summary) = &mut resolution {
            for target in &mut summary.targets {
                self.types.address_inputs(&mut target.surface_inputs);
            }
        }
        self.callsites.define(&mut self.types, key, resolution)
    }

    pub(crate) fn define_executable_facts(
        &mut self,
        key: ExecutableKey,
        facts: std::rc::Rc<super::executable_facts::ExecutableFacts>,
    ) -> bool {
        define_changed(&mut self.executable_facts, key, facts)
    }

    /// Records whether an unseen caller may enter a callable; whether the
    /// answer changed.
    pub(crate) fn define_unseen_caller(&mut self, key: CallableConstructionKey, answer: UnseenCaller) -> bool {
        define_changed(&mut self.unseen_callers, key, answer)
    }

    pub(crate) fn define_callable_construction_targets(
        &mut self,
        key: CallableConstructionTargetsKey,
        targets: Box<[CallableConstructionTarget]>,
    ) -> bool {
        define_changed(&mut self.callable_construction_targets, key, targets)
    }

    /// Records an executable's runtime demand; whether it changed.
    pub(crate) fn define_runtime_demand(
        &mut self,
        key: ExecutableKey,
        demand: std::rc::Rc<ExecutableRuntimeDemand>,
    ) -> bool {
        define_changed(&mut self.runtime_demands, key, demand)
    }

    /// Records a concluded answer to how much of each input an executable
    /// needs, replacing the one standing; whether it changed.
    /// Concludes that `key` asks nothing of any of its inputs: what a demand
    /// nothing claims any more knows. `Some` with the fact when that answer
    /// differs from the one standing.
    fn answer_that_nothing_is_asked(&mut self, key: &ExecutableKey) -> Option<FactKey> {
        let nothing = vec![RuntimeDemand::ignore(); key.input_len(&self.types)];
        self.conclude_runtime_demand_inputs(key.clone(), nothing)
            .then(|| FactKey::RuntimeDemandInputs(key.clone()))
    }

    pub(crate) fn conclude_runtime_demand_inputs(&mut self, key: ExecutableKey, inputs: Vec<RuntimeDemand>) -> bool {
        let answer = StampedRuntimeDemandInputs {
            demands: inputs,
            submission: self.activations.current_submission(),
        };
        match self.runtime_demand_inputs.get_mut(&key) {
            Some(previous) => {
                let changed = previous.demands != answer.demands;
                *previous = answer;
                changed
            }
            None => {
                self.runtime_demand_inputs.insert(key, answer);
                true
            }
        }
    }

    /// Joins a waiting run's answer into the one standing; whether it changed.
    /// A run still waiting on a callee derives its answer without that
    /// callee's, so it can add to what the standing answer says but never
    /// take anything back: only a concluded answer replaces another.
    pub(crate) fn extend_runtime_demand_inputs(&mut self, key: ExecutableKey, inputs: Vec<RuntimeDemand>) -> bool {
        let joined = match self.runtime_demand_inputs(&key) {
            Some(standing) => {
                assert_eq!(
                    standing.len(),
                    inputs.len(),
                    "{key:?} answers for one fixed set of inputs"
                );
                standing
                    .iter()
                    .zip(&inputs)
                    .map(|(standing, next)| standing.join(next))
                    .collect()
            }
            None => inputs,
        };
        self.conclude_runtime_demand_inputs(key, joined)
    }

    pub(crate) fn run_macro_on_source_with(
        &mut self,
        program: &BackendProgram,
        source: &QuotedSourceRoot,
        caller: Stored,
        args: &[Stored],
        run: impl FnOnce(
            &mut Types,
            &TransportStore,
            &BackendProgram,
            fz_runtime::process::Process,
            Vec<RuntimeValue>,
        ) -> (fz_runtime::process::Process, Result<RuntimeValue, String>),
    ) -> Result<QuotedSourceRoot, String> {
        let mut semantic_values = Vec::with_capacity(1 + args.len());
        semantic_values.push(RuntimeValue::from_stored(caller, "a macro's caller")?);
        for &arg in args {
            semantic_values.push(RuntimeValue::from_stored(arg, "a macro's argument")?);
        }
        let runtime_args =
            crate::ir_interp::encode_macro_entry_inputs(program, &self.types, &self.transport, &semantic_values)?;
        // A macro's result is quoted code, and a literal (a number, an atom,
        // a string, or a 2-tuple) is quoted code in its own right, the same
        // as a call node. Read it as the word and kind it spells while the
        // process that owns the source heap is still on loan, and root the
        // subtree on that pair.
        let root = source.lend_process(|process| {
            let (mut process, value) = run(&mut self.types, &self.transport, program, process, runtime_args);
            let stored = value.and_then(|value| value.stored(&mut process as *mut _));
            (process, stored)
        })?;
        Ok(source.subroot(root))
    }

    pub fn define_module(&mut self, id: ModuleId, base: Namespace, interface: ModuleInterface) -> bool {
        assert!(
            matches!(
                self.modules.get(id),
                ModuleState::Scoped { .. } | ModuleState::Defined { .. }
            ),
            "modules should be scoped before definition"
        );
        self.modules.define(id, base, interface)
    }

    fn module_interface_diagnostic(&self, id: ModuleId, interface: &ModuleInterface) -> Option<Diagnostic> {
        let expectation = interface.expectations().iter().find(|expectation| {
            !interface
                .callables()
                .iter()
                .any(|callable| expectation.matches_callable(callable))
        })?;
        Some(self.unexported_diagnostic(id, expectation))
    }

    /// `module` does not export what `expectation` asked of it, reported at the
    /// site that asked.
    fn unexported_diagnostic(&self, id: ModuleId, expectation: &InterfaceExpectation) -> Diagnostic {
        let module_name = self.diagnosed_module_name(id);
        let message = match expectation.kind {
            InterfaceCallableKind::Macro => format!(
                "module `{}` does not export macro `{}/{}`",
                module_name, expectation.name, expectation.arity
            ),
            InterfaceCallableKind::PublicFunction | InterfaceCallableKind::Callable => format!(
                "module `{}` does not export `{}/{}`",
                module_name, expectation.name, expectation.arity
            ),
        };
        Diagnostic::error(
            codes::RESOLVE_UNKNOWN_IMPORT,
            message,
            expectation
                .requester
                .as_ref()
                .map(|requester| requester.span)
                .unwrap_or(Span::DUMMY),
        )
    }

    pub fn note_type_decl(&mut self, name: &TypeName, decl: NotedTypeDecl) -> bool {
        self.type_decls.note(name.clone(), decl)
    }

    pub(crate) fn record_function_type_refs(&mut self, function: &FunctionId, mut refs: Vec<TypeName>) -> bool {
        dedup_type_names(&mut refs);
        self.type_refs.record_function(*function, refs)
    }

    pub(crate) fn record_type_def_refs(&mut self, name: &TypeName, mut refs: Vec<TypeName>) -> bool {
        dedup_type_names(&mut refs);
        self.type_refs.record_type(name, refs)
    }

    pub(crate) fn define_type_def(&mut self, name: &TypeName, def: TypeDef) -> bool {
        self.type_defs.define(name.clone(), def)
    }

    pub(crate) fn define_struct_def(&mut self, module: ModuleId, def: StructDef) -> bool {
        self.struct_defs.define(module, def)
    }

    pub(crate) fn define_protocol_dispatch(&mut self, protocol: ModuleId, dispatch: ProtocolDispatch) -> bool {
        self.protocol_dispatches.define(protocol, dispatch)
    }

    pub(crate) fn refresh_protocol_dispatch(&mut self, protocol: ModuleId) -> bool {
        let dispatch = ProtocolDispatch {
            arms: self
                .protocol_impls_for(protocol)
                .into_iter()
                .map(|(key, protocol_impl)| ProtocolDispatchArm {
                    target: key.target,
                    callbacks: protocol_impl.callbacks,
                })
                .collect(),
        };
        self.define_protocol_dispatch(protocol, dispatch)
    }
}

impl World {
    pub(crate) fn define_function(
        &mut self,
        id: FunctionId,
        source: FunctionSource,
        expanded_source: FunctionSource,
        surface: FunctionSurface,
    ) -> bool {
        self.functions.define(id, source, expanded_source, surface)
    }

    pub(crate) fn note_function_source(&mut self, function: FunctionId, source: FunctionSource) -> bool {
        self.source_declarations.note_function(source.owner, function);
        self.functions.note(function, source)
    }

    pub(crate) fn define_callbacks(&mut self, owner: SourceOwner, module: ModuleId, callbacks: Vec<NotedCallback>) {
        self.source_declarations.define_callbacks(owner, module, callbacks);
    }

    pub(crate) fn declared_callbacks(&self, owner: SourceOwner) -> impl Iterator<Item = &NotedCallback> {
        self.source_declarations.callbacks(owner)
    }

    pub(crate) fn note_declared_type(&mut self, owner: SourceOwner, name: &TypeName) {
        self.source_declarations.note_type(owner, name);
    }

    /// The facts a program built from this world stands on besides its own
    /// code: every submitted source's declarations checked. A declaration
    /// that cannot be checked is a fault in the source even when nothing the
    /// program runs depends on it.
    pub(crate) fn submissions_checked(&self) -> Vec<FactKey> {
        self.submissions
            .iter()
            .map(|owner| FactKey::DeclarationsChecked(*owner))
            .collect()
    }

    /// What `owner`'s source declares so far; see [`SourceDeclarationMap`].
    pub(crate) fn source_declarations(&self, owner: SourceOwner) -> Option<&SourceDeclarations> {
        self.source_declarations.get(owner)
    }

    pub(crate) fn note_expanded_function_source(&mut self, function: FunctionId, source: FunctionSource) -> bool {
        self.expanded_function_sources.define(function, source)
    }

    pub(crate) fn define_function_contract(&mut self, function: FunctionId, contract: FunctionContract) -> bool {
        self.function_contracts.define(function, contract)
    }

    pub(crate) fn define_protocol_callback(&mut self, function: &FunctionId, protocol: &ModuleId) {
        self.protocol_callbacks
            .define(*function, ProtocolCallback { protocol: *protocol });
    }

    pub(crate) fn define_protocol_impl(
        &mut self,
        protocol: &ModuleId,
        target: &ModuleId,
        callbacks: HashMap<FunctionId, ProtocolCallbackImpl>,
    ) {
        self.protocol_impls.define(
            ProtocolImplKey {
                protocol: *protocol,
                target: *target,
            },
            ProtocolImpl { callbacks },
        );
    }

    pub(crate) fn define_generated_function(
        &mut self,
        owner: FunctionId,
        occurrence: crate::ast::LambdaOccurrence,
        namespace: Namespace,
        capture_params: Vec<crate::ast::Var>,
        surface: FunctionSurface,
    ) -> (FunctionId, bool) {
        let (owner_source, _) = self.function_definition(owner);
        let fn_source = FunctionSource {
            owner: owner_source.owner,
            owner_module: owner_source.owner_module,
            scopes: namespace.into(),
            capture_params,
            variadic: surface.variadic,
            type_predicate: None,
            body: FunctionBody::Generated { owner },
        };
        let owner_module = self.functions.reference_for(owner).module;
        let id = self
            .functions
            .reference_generated(owner, owner_module, occurrence, surface.arity());
        self.share_callable_origin(id);
        let changed = self.functions.define(id, fn_source.clone(), fn_source, surface);
        (id, changed)
    }

    pub(crate) fn define_lowered_body(&mut self, function: FunctionId, body: LoweredBody) -> bool {
        self.bodies.define(function, body)
    }

    pub(crate) fn define_guard_dispatch(&mut self, function: FunctionId, dispatch: GuardCallee<Ty>) -> bool {
        self.guard_dispatches.define(function, dispatch)
    }

    pub(crate) fn define_entry_dispatch(&mut self, function: FunctionId, plan: Rc<PatternDispatchPlan<Ty>>) -> bool {
        self.entry_dispatches.define(function, plan)
    }

    pub(crate) fn ensure_runtime_module(&mut self, module: ModuleId) -> Option<SourceOwner> {
        self.ensure_runtime_module_registration(module)
            .map(|registration| registration.owner)
    }

    fn ensure_runtime_module_registration(&mut self, module: ModuleId) -> Option<RuntimeModuleRegistration> {
        let slot = self.runtime_modules.get(&module)?;
        if self.code.version(slot.owner).is_some() {
            return Some(RuntimeModuleRegistration {
                owner: slot.owner,
                inserted: false,
            });
        }
        let owner = slot.owner;
        self.code.materialize(
            owner,
            Some(format!("runtime:{}.fz", slot.name)),
            slot.source.to_string(),
        );
        Some(RuntimeModuleRegistration { owner, inserted: true })
    }

    fn wait_for_type_decl_registration(&mut self, module: ModuleId) -> (JobEffects, Option<RuntimeModuleRegistration>) {
        let registration = self.ensure_runtime_module_registration(module);
        (
            JobEffects::needing_current(self, FactKey::ModuleDefined(module)),
            registration,
        )
    }

    /// The name the program would have written for `function`: its entry exists
    /// when `main/0` does, so a missing entry is a missing `main/0`.
    fn function_the_program_wrote(&self, function: &FunctionRef) -> String {
        if function.is_named(super::source_publish::PROGRAM_ENTRY) && function.arity == 0 {
            return "main".to_string();
        }
        function.display_name()
    }

    /// Whether `function` is the program's entry, `__entry__/0`.
    pub(crate) fn is_program_entry(&self, function: FunctionId) -> bool {
        let reference = self.function_ref(function);
        reference.is_named(super::source_publish::PROGRAM_ENTRY) && reference.arity == 0
    }

    /// The function whose defining file also defines `function`: a program's
    /// entry is published by the file that has `main/0`, and every other
    /// function by the file that writes it.
    fn function_whose_home_defines(&mut self, function: FunctionId) -> FunctionId {
        let reference = self.function_ref(function);
        if reference.is_named(super::source_publish::PROGRAM_ENTRY) && reference.arity == 0 {
            return self.reference_function(ModuleId::GLOBAL, "main", 0);
        }
        function
    }

    pub(crate) fn demand_function_scope(&mut self, function: FunctionId) -> Result<Vec<FactKey>, Box<Diagnostic>> {
        let module = self.function_module(function);
        if module.is_global() {
            let defined_with = self.function_whose_home_defines(function);
            let function_ref = self.function_ref(defined_with).clone();
            let mut certain_homes = Vec::new();
            let mut opaque_candidates = Vec::new();
            let mut pending = Vec::new();
            for source_owner in self.code.ids() {
                match self.code.get(source_owner) {
                    // A pending owner whose own `IndexCode` already ran and
                    // failed will never reach `Indexed`: `CodeIndexed` is a
                    // fact that will never move again, the same reason an
                    // already-settled name is excluded elsewhere, so it is
                    // left out of the wait instead of stalling every other
                    // function behind one file that will never index.
                    CodeState::Pending { .. } => {
                        if !self.work_graph.has_run(&Job::IndexCode(source_owner)) {
                            pending.push(FactKey::CodeIndexed(source_owner));
                        }
                    }
                    CodeState::Reserved => {}
                    CodeState::Indexed { source, .. } => {
                        match code_surface_function_match(source, &function_ref, &self.code.source_map().borrow())
                            .map_err(|error| {
                                Box::new(surface_read_diagnostic("function-home discovery failed", &error))
                            })? {
                            FunctionSurfaceMatch::Certain => certain_homes.push(source_owner),
                            FunctionSurfaceMatch::Opaque => opaque_candidates.push(source_owner),
                            FunctionSurfaceMatch::None => {}
                        }
                    }
                    CodeState::Scoped { .. } => {}
                }
            }
            if certain_homes.len() > 1 {
                return Err(Box::new(
                    self.duplicate_function_diagnostic(&function_ref, &certain_homes),
                ));
            }
            if let Some(source_owner) = certain_homes.into_iter().next() {
                return Ok(vec![FactKey::CodeScoped(source_owner)]);
            }
            if let Some(source_owner) = opaque_candidates.into_iter().next() {
                return Ok(vec![FactKey::CodeScoped(source_owner)]);
            }
            return Ok(pending);
        }
        if self.module_has_source_state(module) || self.ensure_runtime_module(module).is_some() {
            return Ok(vec![FactKey::ModuleDefined(module)]);
        }
        // The module itself is not known yet -- a function requested in it
        // before any submitted code names it (`submit_root` ahead of
        // `submit_code`, the macro-root pattern). `ModuleIndexed` is the same
        // fact `DefineModule`'s own fallback waits on (`wait_for_module_indexed`)
        // when its module scope is not yet present: whichever submission
        // later indexes this module publishes it as a changed revision, which
        // wakes this wait the ordinary way. Naming it, rather than giving up
        // with no scope fact at all, is what lets a need recorded before its
        // module exists still start that module's own definition once it does.
        Ok(vec![FactKey::ModuleIndexed(module)])
    }

    fn duplicate_function_diagnostic(&self, function_ref: &FunctionRef, certain_homes: &[SourceOwner]) -> Diagnostic {
        let span = certain_homes
            .iter()
            .skip(1)
            .find_map(|source_owner| match self.code.get(*source_owner) {
                CodeState::Indexed { source, .. } => function_form_span(source, function_ref),
                _ => None,
            })
            .or_else(|| {
                certain_homes
                    .iter()
                    .find_map(|source_owner| match self.code.get(*source_owner) {
                        CodeState::Indexed { source, .. } => function_form_span(source, function_ref),
                        _ => None,
                    })
            })
            .unwrap_or(Span::DUMMY);
        Diagnostic::error(
            codes::RESOLVE_DUPLICATE_FUNCTION,
            format!(
                "`{}/{}` is already defined",
                function_ref.display_name(),
                function_ref.arity
            ),
            span,
        )
    }
}

impl<T: Telemetry> ExecutionContext<'_, T> {
    pub(crate) fn emit_world_key<K: Any>(&self, name: &'static [&'static str], key: &K) {
        self.telemetry.raw_event2(name, &*self.world, key);
    }

    pub(crate) fn emit_job_retired(&self, retirement: &JobRetirement) {
        self.telemetry
            .raw_event2(&["fz", "compiler2", "job", "retired"], &*self.world, retirement);
    }

    fn emit_generated_function_defined(&self, function: &FunctionId, owner: &FunctionId) {
        self.telemetry.raw_event3(
            &["fz", "compiler2", "function", "defined"],
            &*self.world,
            function,
            owner,
        );
    }

    pub fn submit_code(&mut self, name: Option<String>, text: String) -> SourceOwner {
        let source_owner = self.world.submit_code(name, text);
        emit_code_submitted(self.telemetry, self.world, &source_owner);
        source_owner
    }

    pub fn submit_root(
        &mut self,
        module_name: Option<String>,
        name: String,
        arity: usize,
        need: ExecutableNeed,
    ) -> RootId {
        let root_id = self.world.submit_root(module_name, name, arity, need);
        self.emit_world_key(&["fz", "compiler2", "root", "submitted"], &root_id);
        root_id
    }

    pub(crate) fn emit_unresolved_diagnostics(
        &mut self,
        waits: &[UnresolvedWait<Job, FactKey>],
        cycle: Option<&DefinitionCycle>,
    ) {
        let diagnostics = self.world.take_unresolved_diagnostics(waits, cycle);
        if !diagnostics.is_empty() {
            emit_through(self.telemetry, &diagnostics);
        }
    }

    /// The one path both compiler2 drives use to answer "the drive stalled;
    /// say why": every currently-unresolved wait, narrowed to the ones that
    /// name a fact, reported through whichever specific issue each one
    /// names (an unknown module, an unbound function, a self-referential
    /// type). Returns the unnarrowed snapshot so a caller building its own
    /// outcome (the push drive's `DriveOutcome::Unresolved`) does not need
    /// to call `unresolved_waits` a second time.
    pub(crate) fn report_unresolved_waits(&mut self) -> Vec<UnresolvedWait<Job, DependencyKey>> {
        self.report_unresolved_waits_with(|_| Vec::new())
    }

    pub(crate) fn report_unresolved_waits_with(
        &mut self,
        product_waits: impl Fn(&ProductScope) -> Vec<FactUse<FactKey>>,
    ) -> Vec<UnresolvedWait<Job, DependencyKey>> {
        let waits = self.world.unresolved_waits();
        let fact_waits = waits
            .iter()
            .filter_map(|wait| {
                super::drive::as_fact_use(wait.fact.clone()).map(|fact| UnresolvedWait {
                    fact,
                    jobs: wait.jobs.clone(),
                })
            })
            .collect::<Vec<_>>();
        let producer = |fact: &FactKey| self.world.fact_producer(fact);
        let (work_graph, types) = (&self.world.work_graph, self.world.types());
        let graph = match self.product_sessions.as_deref() {
            Some(sessions) => WaitForGraph::new(&waits, work_graph, sessions, producer, product_waits),
            None => WaitForGraph::new(
                &waits,
                work_graph,
                &fz_engine::NoExternalDependencyStates,
                producer,
                product_waits,
            ),
        };
        let cycle = graph.definition_cycle(types);
        self.emit_unresolved_diagnostics(&fact_waits, cycle.as_ref());
        waits
    }

    pub(crate) fn emit_warning_once(&mut self, diagnostic: Diagnostic) {
        if diagnostic.severity != Severity::Warning {
            emit_through(self.telemetry, std::slice::from_ref(&diagnostic));
            return;
        }
        self.world.note_warning_once(diagnostic);
    }

    /// Reports the refusals standing now that the agenda has drained, and
    /// names the job that holds the first: the compile fails on it.
    pub(crate) fn report_standing_refusals(&mut self, scope: Option<ProductScope>) -> Option<Job> {
        let (job, refusals) = self.world.standing_refusals(scope.and_then(|scope| match scope {
            ProductScope::Root(root) => Some(root),
            ProductScope::Program => None,
        }))?;
        emit_through(self.telemetry, &refusals);
        Some(job)
    }

    pub(crate) fn flush_reported_warnings(
        &mut self,
        scope: Option<ProductScope>,
        program: Option<&super::backend_program::BackendProgram>,
    ) {
        let diagnostics = self.world.take_reported_warnings(scope, program);
        if !diagnostics.is_empty() {
            emit_through(self.telemetry, &diagnostics);
        }
    }

    pub fn define_activation_analysis(&mut self, key: &ActivationKey, analysis: ActivationAnalysis) -> bool {
        // value_types are already in the activation's addressed frame: params bind
        // to the addressed key inputs (`analyze_activation`), so a value at param i
        // carries address a{i}. No re-canonicalization — the old per-type encounter
        // pass (alpha_normalize_vars) re-numbered them into a frame that DIVERGED
        // from the key (fz-hwn.27.8); addressing at the binder is the canonical form.
        let changed = self.world.define_activation_analysis(key, analysis);
        let name = &["fz", "compiler2", "activation_analysis", "defined"];
        if changed && self.telemetry.is_raw_event_enabled(name) {
            self.world.activations.project_return(&mut self.world.types, key, false);
            self.emit_world_key(name, key);
        }
        changed
    }

    pub(crate) fn publish_activation_return(
        &mut self,
        key: &ActivationKey,
        evidence: super::semantic::ReturnEvidence,
        clause_returns: BTreeMap<u32, PathResult>,
    ) -> Vec<(FactKey, bool)> {
        let facts = self.world.publish_return(key, evidence, clause_returns);
        let name = &["fz", "compiler2", "return_type", "defined"];
        if facts
            .iter()
            .any(|(key, changed)| matches!(key, FactKey::ReturnType(_)) && *changed)
            && self.telemetry.is_raw_event_enabled(name)
        {
            self.world.activations.project_return(&mut self.world.types, key, false);
            self.emit_world_key(name, key);
        }
        facts
    }

    #[cfg(test)]
    pub fn define_activation_return(&mut self, key: &ActivationKey, evidence: PathResult) -> bool {
        self.publish_activation_return(key, super::semantic::ReturnEvidence::Whole(evidence), BTreeMap::new())
            .into_iter()
            .any(|(fact, changed)| matches!(fact, FactKey::ReturnType(_)) && changed)
    }

    pub fn define_callsite_summary(&mut self, key: CallSiteKey, resolution: CallSiteAnswer) -> bool {
        let changed = self.world.define_callsite_summary(key.clone(), resolution);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "callsite", "defined"], &key);
        }
        changed
    }

    /// Runs a macro over `source` with `answers` to the questions it asked
    /// the last time. A run that asked a question it has no answer for is
    /// discarded, with what it printed.
    pub(crate) fn run_macro_on_source(
        &mut self,
        program: &BackendProgram,
        source: &QuotedSourceRoot,
        caller: Stored,
        args: &[Stored],
        answers: &[ExpansionAnswer],
    ) -> Result<MacroRun, String> {
        let output = MacroRunOutput::answering(answers);
        let run = self.world.run_macro_on_source_with(
            program,
            source,
            caller,
            args,
            |types, transport, program, process, args| {
                crate::ir_interp::run_backend_entry_on_process(
                    types,
                    transport,
                    self.telemetry,
                    &output,
                    program,
                    process,
                    args,
                )
            },
        );
        if let Some(request) = output.asked() {
            return Ok(MacroRun::Asked(request));
        }
        output.print(self.world.output());
        Ok(MacroRun::Finished {
            root: run?,
            warnings: output.into_warnings(),
        })
    }

    pub fn define_module(&mut self, id: ModuleId, base: Namespace, interface: ModuleInterface) -> bool {
        let changed = self.world.define_module(id, base, interface);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "module", "defined"], &id);
        }
        changed
    }

    pub(crate) fn validate_module_interface_expectations(
        &self,
        id: ModuleId,
        interface: &ModuleInterface,
    ) -> Result<(), FatalError> {
        if let Some(diagnostic) = self.world.module_interface_diagnostic(id, interface) {
            return Err(emit_job_diagnostic(self.telemetry, diagnostic));
        }
        Ok(())
    }

    pub fn note_type_decl(&mut self, name: &TypeName, decl: NotedTypeDecl) {
        if self.world.note_type_decl(name, decl) {
            self.emit_world_key(&["fz", "compiler2", "type", "noted"], name);
        }
    }

    pub(crate) fn record_function_type_refs(&mut self, function: &FunctionId, refs: Vec<TypeName>) {
        if self.world.record_function_type_refs(function, refs) {
            self.emit_world_key(
                &["fz", "compiler2", "type", "references", "function", "recorded"],
                function,
            );
        }
    }

    pub(crate) fn record_type_def_refs(&mut self, name: &TypeName, refs: Vec<TypeName>) {
        if self.world.record_type_def_refs(name, refs) {
            self.emit_world_key(&["fz", "compiler2", "type", "references", "type", "recorded"], name);
        }
    }

    pub(crate) fn define_type_def(&mut self, name: &TypeName, def: TypeDef) -> bool {
        let changed = self.world.define_type_def(name, def);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "type", "defined"], name);
        }
        changed
    }

    pub(crate) fn define_struct_def(&mut self, module: ModuleId, def: StructDef) -> bool {
        let changed = self.world.define_struct_def(module, def);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "struct_def", "defined"], &module);
        }
        changed
    }

    pub(crate) fn refresh_protocol_dispatch(&mut self, protocol: ModuleId) -> bool {
        let changed = self.world.refresh_protocol_dispatch(protocol);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "protocol_dispatch", "defined"], &protocol);
        }
        changed
    }

    pub(crate) fn define_function(
        &mut self,
        id: FunctionId,
        source: FunctionSource,
        expanded_source: FunctionSource,
        surface: FunctionSurface,
    ) -> bool {
        let changed = self.world.define_function(id, source, expanded_source, surface);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "function", "defined"], &id);
        }
        changed
    }

    pub(crate) fn note_function_source(&mut self, function: FunctionId, source: FunctionSource) -> bool {
        let changed = self.world.note_function_source(function, source);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "function", "source", "noted"], &function);
        }
        changed
    }

    pub(crate) fn note_expanded_function_source(&mut self, function: FunctionId, source: FunctionSource) -> bool {
        let changed = self.world.note_expanded_function_source(function, source);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "function", "source", "expanded"], &function);
        }
        changed
    }

    pub(crate) fn define_function_contract(&mut self, function: FunctionId, contract: FunctionContract) -> bool {
        let changed = self.world.define_function_contract(function, contract);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "function_contract", "defined"], &function);
        }
        changed
    }

    pub(crate) fn define_protocol_callback(&mut self, function: &FunctionId, protocol: &ModuleId) {
        self.world.define_protocol_callback(function, protocol);
        self.telemetry.raw_event3(
            &["fz", "compiler2", "protocol_callback", "defined"],
            &*self.world,
            function,
            protocol,
        );
    }

    pub(crate) fn define_protocol_impl(
        &mut self,
        protocol: &ModuleId,
        target: &ModuleId,
        callbacks: HashMap<FunctionId, ProtocolCallbackImpl>,
    ) {
        self.world.define_protocol_impl(protocol, target, callbacks);
        self.telemetry.raw_event3(
            &["fz", "compiler2", "protocol_impl", "defined"],
            &*self.world,
            protocol,
            target,
        );
    }

    pub(crate) fn define_generated_function(
        &mut self,
        owner: FunctionId,
        occurrence: crate::ast::LambdaOccurrence,
        namespace: Namespace,
        capture_params: Vec<crate::ast::Var>,
        surface: FunctionSurface,
    ) -> (FunctionId, bool) {
        let (id, changed) = self
            .world
            .define_generated_function(owner, occurrence, namespace, capture_params, surface);
        if changed {
            self.emit_generated_function_defined(&id, &owner);
        }
        (id, changed)
    }

    pub(crate) fn define_lowered_body(&mut self, function: FunctionId, body: LoweredBody) -> bool {
        let changed = self.world.define_lowered_body(function, body);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "lowered_body", "defined"], &function);
        }
        changed
    }

    pub(crate) fn define_guard_dispatch(&mut self, function: FunctionId, dispatch: GuardCallee<Ty>) -> bool {
        let changed = self.world.define_guard_dispatch(function, dispatch);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "guard_dispatch", "defined"], &function);
        }
        changed
    }

    pub(crate) fn define_entry_dispatch(&mut self, function: FunctionId, plan: Rc<PatternDispatchPlan<Ty>>) -> bool {
        let changed = self.world.define_entry_dispatch(function, plan);
        if changed {
            self.emit_world_key(&["fz", "compiler2", "entry_dispatch", "defined"], &function);
        }
        changed
    }

    pub(crate) fn demand_function_scope(&mut self, function: FunctionId) -> Result<Vec<FactKey>, FatalError> {
        self.world
            .demand_function_scope(function)
            .map_err(|diagnostic| emit_job_diagnostic(self.telemetry, *diagnostic))
    }

    pub(crate) fn wait_for_type_decl(&mut self, module: ModuleId) -> JobEffects {
        let (effects, registration) = self.world.wait_for_type_decl_registration(module);
        if let Some(registration) = registration {
            self.emit_runtime_module_registration(&registration);
        }
        effects
    }

    pub(crate) fn ensure_runtime_module(&mut self, module: ModuleId) -> Option<SourceOwner> {
        let registration = self.world.ensure_runtime_module_registration(module)?;
        self.emit_runtime_module_registration(&registration);
        Some(registration.owner)
    }

    /// The escalation `Job::DefineModule` uses when a module has no source
    /// yet: wait on whatever fact would bring one. A module nested inside
    /// another waits on that parent's scope; a runtime module registers its
    /// source, if this is the first reference to it, and waits on its own
    /// indexing; a dotted name with a scoped prefix waits on that prefix.
    /// Nothing left to try waits directly on the module's own indexing,
    /// which never resolves for a name nothing anywhere defines, settling
    /// that wait into the ordinary "module is not defined" diagnostic
    /// instead of stalling forever.
    pub(crate) fn wait_for_module_indexed(&mut self, module: ModuleId) -> JobEffects {
        if let Some(enclosing_scope) = self.world.module_enclosing_scope_fact(module) {
            return JobEffects::wait_on_current(enclosing_scope);
        }
        if let Some(source_owner) = self.ensure_runtime_module(module) {
            return JobEffects::wait_on_current(FactKey::CodeIndexed(source_owner));
        }
        if let Some(parent_module) = self.world.module_named_parent(module) {
            return JobEffects::needing_current(self.world, FactKey::ModuleDefined(parent_module));
        }
        JobEffects::wait_on_current(FactKey::ModuleIndexed(module))
    }

    fn emit_runtime_module_registration(&self, registration: &RuntimeModuleRegistration) {
        if registration.inserted {
            self.telemetry.raw_event2(
                &["fz", "compiler2", "code", "submitted"],
                &*self.world,
                &registration.owner,
            );
        }
    }
}

fn emit_code_submitted(tel: &impl Telemetry, world: &World, code: &SourceOwner) {
    tel.raw_event2(&["fz", "compiler2", "code", "submitted"], world, code);
}

fn struct_value_ty(
    modules: &ModuleMap,
    types: &mut Types,
    module: ModuleId,
    field_names: &[String],
    field_tys: &[Ty],
) -> Ty {
    let (name, fields) = struct_fields(modules, module, field_names, field_tys);
    types.struct_map(&name, &fields)
}

/// The struct of `module` holding exactly `field_names` and `__struct__`.
fn closed_struct_value_ty(
    modules: &ModuleMap,
    types: &mut Types,
    module: ModuleId,
    field_names: &[String],
    field_tys: &[Ty],
) -> Ty {
    let (name, fields) = struct_fields(modules, module, field_names, field_tys);
    types.closed_struct_map(&name, &fields)
}

fn struct_fields(
    modules: &ModuleMap,
    module: ModuleId,
    field_names: &[String],
    field_tys: &[Ty],
) -> (ModuleName, Vec<(MapKey, Ty)>) {
    debug_assert_eq!(
        field_names.len(),
        field_tys.len(),
        "struct type fields must be ordered against their schema"
    );
    let module_name = modules
        .name(module)
        .unwrap_or_else(|| panic!("named struct module {} should have a reverse lookup", module.as_u32()))
        .clone();
    let map_fields = field_names
        .iter()
        .zip(field_tys.iter().copied())
        .map(|(name, ty)| (MapKey::Atom(name.clone()), ty))
        .collect::<Vec<_>>();
    (module_name, map_fields)
}

/// A withdrawal the guard refused: `publisher`'s row for `callee` was withdrawn
/// once and added back, so it stands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RefusedWithdrawal {
    pub(crate) publisher: Job,
    pub(crate) callee: ActivationKey,
}

/// The guard on withdrawing a publisher's activation-input rows.
///
/// A callsite's target set is replaced, not joined, so it can name a callee,
/// drop it and name it again as its evidence moves. A (publisher, callee) pair
/// is therefore withdrawn at most once for good: once a withdrawn row comes
/// back, the pair is reinstated and every later withdrawal of it is refused.
/// After that the pair behaves as the cumulative rule alone says, so the
/// fixpoint's termination argument for cumulative rows covers it.
#[derive(Default)]
struct RowWithdrawals {
    withdrawn: HashSet<(Job, ActivationKey)>,
    reinstated: HashSet<(Job, ActivationKey)>,
    refused: Vec<RefusedWithdrawal>,
}

impl RowWithdrawals {
    /// A row added for a pair that was withdrawn reinstates the pair.
    fn reinstate_added(&mut self, publisher: &Job, contributions: &[(ActivationKey, ActivationInput)]) {
        for (callee, _) in contributions {
            let pair = (publisher.clone(), callee.clone());
            if self.withdrawn.remove(&pair) {
                self.reinstated.insert(pair);
            }
        }
    }

    /// The callees whose rows `publisher` withdraws now, out of the ones its
    /// conclusion proposes and its rows stand for.
    fn permitted(
        &mut self,
        publisher: &Job,
        proposed: Vec<ActivationKey>,
        standing: &HashSet<ActivationKey>,
    ) -> HashSet<ActivationKey> {
        let mut permitted = HashSet::default();
        for callee in proposed.into_iter().filter(|callee| standing.contains(callee)) {
            let pair = (publisher.clone(), callee);
            if self.reinstated.contains(&pair) {
                self.refused.push(RefusedWithdrawal {
                    publisher: pair.0,
                    callee: pair.1,
                });
            } else {
                self.withdrawn.insert(pair.clone());
                permitted.insert(pair.1);
            }
        }
        permitted
    }

    fn take_refused(&mut self) -> Vec<RefusedWithdrawal> {
        std::mem::take(&mut self.refused)
    }
}
