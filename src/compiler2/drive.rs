//! Work loop and shared work vocabulary.
//!
//! This module owns the scheduler-facing shapes: job ids, fact ids, job
//! effects, and the drive loop. Concrete job implementations live under
//! `compiler2::jobs`.

use crate::diag::Diagnostic;
use crate::diag::driver::emit_through;
use crate::fast_hash::HashSet;
use std::rc::Rc;
use std::time::Duration;

use crate::telemetry::{RawSpanStop0, RawSpanTelemetry, TelemetryExt};

use super::code::SourceOwner;
use super::identity::{ActivationKey, ExecutableKey, FunctionId, ModuleId, RootId, TypeName};
use super::pull::{ProductKey, ProductScope};
use super::reach::ReachSeed;
use super::semantic::{CallableConstructionKey, CallableConstructionTargetsKey};
use super::types::{Ty, Types};
use super::work_start::{JobStartCause, WorkStartReason};
use super::world::World;
use fz_engine::SemanticOrd;
use fz_engine::{Answerer, DriveOutcome, FatalError, OrderedSet, ParkCause, PartnerJoins, Scheduler, StandingWaits};
use fz_engine::{ClaimShape, FactUse, Publisher};

pub(crate) struct ExecutionContext<'a, T: crate::telemetry::Telemetry> {
    pub(crate) world: &'a mut World,
    pub(crate) telemetry: &'a T,
    pub(crate) product_sessions: Option<&'a mut super::pull::ProductSessions>,
}

impl<'a, T: crate::telemetry::Telemetry> ExecutionContext<'a, T> {
    pub(crate) fn new(world: &'a mut World, telemetry: &'a T) -> Self {
        Self::with_optional_product_sessions(world, telemetry, None)
    }

    pub(crate) fn with_product_sessions(
        world: &'a mut World,
        telemetry: &'a T,
        product_sessions: &'a mut super::pull::ProductSessions,
    ) -> Self {
        Self::with_optional_product_sessions(world, telemetry, Some(product_sessions))
    }

    pub(crate) fn with_optional_product_sessions(
        world: &'a mut World,
        telemetry: &'a T,
        product_sessions: Option<&'a mut super::pull::ProductSessions>,
    ) -> Self {
        Self {
            world,
            telemetry,
            product_sessions,
        }
    }

    pub(crate) fn complete_job(&mut self, job: Job, effects: JobEffects) -> super::JobCompletion {
        let completion = self.apply_completion(job, effects);
        self.emit_job_completion(&completion);
        self.emit_literal_widenings();
        self.emit_clash_folds();
        self.emit_refused_withdrawals();
        completion
    }

    fn apply_completion(&mut self, job: Job, effects: JobEffects) -> super::JobCompletion {
        let previous_products = self
            .world
            .work_graph
            .dependency_uses(&job)
            .filter_map(|usage| match usage.fact() {
                DependencyKey::Product(address) => Some(address.clone()),
                _ => None,
            })
            .collect::<crate::fast_hash::HashSet<_>>();
        let Some(sessions) = self.product_sessions.as_deref_mut() else {
            assert!(
                effects.product_reads.is_empty() && effects.product_waits.is_empty(),
                "product consumers require retained sessions"
            );
            return self.world.complete_job(job, effects);
        };
        for address in effects.product_reads.iter().chain(&effects.product_waits) {
            sessions.observe(address);
        }
        let completion = self.world.complete_job_with_external(job, effects, sessions);
        for address in previous_products {
            if !self
                .world
                .work_graph
                .has_dependency_consumers(&DependencyKey::Product(address.clone()))
            {
                sessions.unobserve(&address);
            }
        }
        self.publish_dependency_movements(&completion.step.movements);
        completion
    }

    pub(crate) fn publish_dependency_movements(&mut self, movements: &[fz_engine::FactMovement<DependencyKey>]) {
        let Some(sessions) = self.product_sessions.as_deref_mut() else {
            return;
        };
        let mut pending = movements
            .iter()
            .filter_map(|movement| {
                movement.key.fact().map(|key| fz_engine::FactMovement {
                    key: key.clone(),
                    state: movement.state,
                })
            })
            .collect::<Vec<_>>();
        while !pending.is_empty() {
            let changes = sessions.publish(self.telemetry, self.world.types(), &pending);
            if changes.is_empty() {
                break;
            }
            let (graph, types) = self.world.work_graph_and_types();
            let step = graph.apply_external_changes_ordered(changes, sessions, types);
            self.telemetry
                .raw_event1(&["fz", "compiler2", "work_graph", "dependencies_moved"], &step);
            pending = step
                .movements
                .into_iter()
                .filter_map(|movement| {
                    movement.key.into_fact().map(|key| fz_engine::FactMovement {
                        key,
                        state: movement.state,
                    })
                })
                .collect();
        }
    }

    /// Releases `root`'s materialized bodies and withdraws their producers, so
    /// a later demand derives each body afresh.
    pub(crate) fn retire_materializations(&mut self, root: RootId) {
        let sessions = self
            .product_sessions
            .as_deref()
            .expect("root retirement requires retained sessions");
        self.world.remove_materialized_for_root(root);
        let (graph, types) = self.world.work_graph_and_types();
        let movements = graph.retire_jobs(
            |job| matches!(job, Job::DeriveMaterializedExecutable(key) if key.activation.root == root),
            sessions,
            types,
        );
        self.publish_dependency_movements(&movements);
    }

    pub(crate) fn apply_product_changes(&mut self, changes: Vec<fz_engine::FactChange<DependencyKey>>) {
        if changes.is_empty() {
            return;
        }
        let sessions = self
            .product_sessions
            .as_deref()
            .expect("product movement requires retained sessions");
        let (graph, types) = self.world.work_graph_and_types();
        let step = graph.apply_external_changes_ordered(changes, sessions, types);
        self.telemetry
            .raw_event1(&["fz", "compiler2", "work_graph", "dependencies_moved"], &step);
        self.publish_dependency_movements(&step.movements);
    }

    /// Report each clash fold the fixpoint made: a type that repeated itself
    /// was folded to `any` at the slot where it grew. `site` says whether an
    /// evidence row or a return folded, `kind` whether the type came back to
    /// its ancestor (`cycle`) or the ancestor only shares its shape
    /// (`replace`), and `path` is the slot path from the folded type's root.
    fn emit_clash_folds(&mut self) {
        for report in self.world.take_clash_folds() {
            self.telemetry.dispatch(
                &["fz", "compiler2", "type", "clash_folded"],
                &crate::measurements! {
                    ancestor_depth: report.fold.ancestor_depth as u64,
                    path_len: report.fold.path.len() as u64,
                },
                &crate::metadata! {
                    site: report.site.label(),
                    kind: report.fold.kind.label(),
                    path: report.fold.path_label(),
                    function_id: u64::from(report.function.as_u32()),
                },
            );
        }
    }

    /// Report each withdrawal the guard refused: a publisher's row for a callee
    /// that was withdrawn once and added back stands from then on. A refusal
    /// is the compiler's admission that a callsite's targets moved back and
    /// forth, so the same pair is reported each time it is proposed again.
    fn emit_refused_withdrawals(&mut self) {
        for refused in self.world.take_refused_withdrawals() {
            self.telemetry.raw_event3(
                &["fz", "compiler2", "activation_inputs", "withdrawal_refused"],
                &*self.world,
                &refused.publisher,
                &refused.callee,
            );
        }
    }

    /// Report each slot whose activation key named a kind where its evidence
    /// named a literal: the key erased an identity no use of the slot can tell
    /// apart, so the callers that differ only in that literal share one
    /// activation. `before` and `after` are display forms for a reader; the
    /// function and slot say where.
    fn emit_literal_widenings(&mut self) {
        for widening in self.world.take_literal_widenings() {
            let before = self.world.display_type(&widening.before);
            let after = self.world.display_type(&widening.after);
            self.telemetry.dispatch(
                &["fz", "compiler2", "activation_key", "literal_widened"],
                &crate::measurements! { slot: widening.slot as u64 },
                &crate::metadata! {
                    function_id: u64::from(widening.function.as_u32()),
                    before: before,
                    after: after,
                },
            );
        }
    }

    fn emit_job_completion(&self, completion: &super::world::JobCompletion) {
        if !completion.activation_input_changed.is_empty() {
            self.telemetry.raw_event2(
                &["fz", "compiler2", "activation_inputs", "defined"],
                &*self.world,
                completion,
            );
        }
        self.telemetry
            .raw_event2(&["fz", "compiler2", "work_graph", "applied"], &*self.world, completion);
    }
}

/// The part of an executable's transport layout that a job publishes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TransportLayoutPart {
    Inputs,
    Return,
    Body,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Job {
    IndexCode(SourceOwner),
    ScopeCode(SourceOwner),
    CheckDeclarations(SourceOwner),
    CheckSubmissions,
    DefineModule(ModuleId),
    DefineModuleInterface(ModuleId),
    ExpandFunctionSource(FunctionId),
    DefineFunction(FunctionId),
    DeriveTypeDef(TypeName),
    DeriveFunctionContract(FunctionId),
    LowerFunction(FunctionId),
    ReifyGuardDispatch(FunctionId),
    PlanEntryDispatch(FunctionId),
    DeriveStaticCallees(FunctionId),
    DeriveRecursive(FunctionId),
    DeriveStaticReach(FunctionId),
    DeriveExecutableReach(ReachSeed),
    DeriveInputDemand(FunctionId),
    SeedRoot(RootId),
    SeedActivation(ActivationKey),
    AnalyzeActivation(ActivationKey),
    DeriveExecutableFacts(ExecutableKey),
    DeriveCallableConstructionTargets(CallableConstructionTargetsKey),
    DeriveUnseenCaller(CallableConstructionKey),
    DeriveRuntimeDemand(ExecutableKey),
    DeriveTransportLayout(ExecutableKey, TransportLayoutPart),
    DeriveMaterializedExecutable(ExecutableKey),
}

impl SemanticOrd<Types> for Job {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        job_order_rank(self)
            .cmp(&job_order_rank(other))
            .then_with(|| match (self, other) {
                (Job::IndexCode(left), Job::IndexCode(right)) => left.cmp(right),
                (Job::ScopeCode(left), Job::ScopeCode(right)) => left.cmp(right),
                (Job::CheckDeclarations(left), Job::CheckDeclarations(right)) => left.cmp(right),
                (Job::DefineModule(left), Job::DefineModule(right)) => left.cmp(right),
                (Job::DefineModuleInterface(left), Job::DefineModuleInterface(right)) => left.cmp(right),
                (Job::ExpandFunctionSource(left), Job::ExpandFunctionSource(right)) => left.cmp(right),
                (Job::DefineFunction(left), Job::DefineFunction(right)) => left.cmp(right),
                (Job::DeriveTypeDef(left), Job::DeriveTypeDef(right)) => left.cmp(right),
                (Job::DeriveFunctionContract(left), Job::DeriveFunctionContract(right)) => left.cmp(right),
                (Job::DeriveInputDemand(left), Job::DeriveInputDemand(right)) => left.cmp(right),
                (Job::LowerFunction(left), Job::LowerFunction(right)) => left.cmp(right),
                (Job::ReifyGuardDispatch(left), Job::ReifyGuardDispatch(right)) => left.cmp(right),
                (Job::PlanEntryDispatch(left), Job::PlanEntryDispatch(right)) => left.cmp(right),
                (Job::DeriveStaticCallees(left), Job::DeriveStaticCallees(right)) => left.cmp(right),
                (Job::DeriveRecursive(left), Job::DeriveRecursive(right)) => left.cmp(right),
                (Job::DeriveStaticReach(left), Job::DeriveStaticReach(right)) => left.cmp(right),
                (Job::DeriveExecutableReach(left), Job::DeriveExecutableReach(right)) => {
                    left.semantic_cmp(right, types)
                }
                (Job::SeedRoot(left), Job::SeedRoot(right)) => left.cmp(right),
                (Job::SeedActivation(left), Job::SeedActivation(right))
                | (Job::AnalyzeActivation(left), Job::AnalyzeActivation(right)) => left.semantic_cmp(right, types),
                (Job::DeriveExecutableFacts(left), Job::DeriveExecutableFacts(right))
                | (Job::DeriveRuntimeDemand(left), Job::DeriveRuntimeDemand(right))
                | (Job::DeriveMaterializedExecutable(left), Job::DeriveMaterializedExecutable(right)) => {
                    left.semantic_cmp(right, types)
                }
                (Job::DeriveTransportLayout(left, left_part), Job::DeriveTransportLayout(right, right_part)) => {
                    left_part.cmp(right_part).then_with(|| left.semantic_cmp(right, types))
                }
                (Job::DeriveUnseenCaller(left), Job::DeriveUnseenCaller(right)) => left.semantic_cmp(right, types),
                (Job::DeriveCallableConstructionTargets(left), Job::DeriveCallableConstructionTargets(right)) => {
                    left.semantic_cmp(right, types)
                }
                _ => std::cmp::Ordering::Equal,
            })
    }
}

fn job_order_rank(job: &Job) -> u8 {
    match job {
        Job::AnalyzeActivation(_) => 0,
        Job::DefineFunction(_) => 3,
        Job::DefineModule(_) => 4,
        Job::DefineModuleInterface(_) => 5,
        Job::DeriveRecursive(_) => 6,
        Job::DeriveExecutableFacts(_) => 7,
        Job::DeriveFunctionContract(_) => 8,
        Job::DeriveInputDemand(_) => 9,
        Job::DeriveStaticCallees(_) => 10,
        Job::DeriveTypeDef(_) => 11,
        Job::ExpandFunctionSource(_) => 12,
        Job::IndexCode(_) => 13,
        Job::LowerFunction(_) => 14,
        Job::PlanEntryDispatch(_) => 15,
        Job::ReifyGuardDispatch(_) => 17,
        Job::ScopeCode(_) => 18,
        Job::SeedActivation(_) => 19,
        Job::SeedRoot(_) => 20,
        Job::DeriveCallableConstructionTargets(_) => 21,
        Job::DeriveRuntimeDemand(_) => 22,
        Job::DeriveStaticReach(_) => 23,
        Job::DeriveExecutableReach(..) => 24,
        Job::CheckDeclarations(_) => 25,
        Job::DeriveTransportLayout(..) => 26,
        Job::DeriveUnseenCaller(_) => 27,
        Job::DeriveMaterializedExecutable(_) => 28,
        Job::CheckSubmissions => 29,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FactKey {
    CodeIndexed(SourceOwner),
    CodeScoped(SourceOwner),
    /// Every declaration a submitted source writes has been checked, whether
    /// or not anything reaches it.
    DeclarationsChecked(SourceOwner),
    /// `DeclarationsChecked` holds of every source that has been submitted and
    /// not replaced.
    SubmissionsChecked,
    ModuleIndexed(ModuleId),
    ModuleDefined(ModuleId),
    ModuleInterface(ModuleId),
    FunctionSource(FunctionId),
    ExpandedFunctionSource(FunctionId),
    TypeDefined(TypeName),
    StructDefined(ModuleId),
    ProtocolDispatch(ModuleId),
    ProtocolImplProviders(ModuleId),
    /// The modules a value can name: every module whose source is indexed
    /// and every module a lowered body names as a value. A call on an atom
    /// that lists no module chooses among these.
    NameableModules,
    /// What a root's program can raise, for each kind of raise: the raises
    /// of every activation of that root. A `try` handler is analysed against
    /// the raises of its own root, since a raise reaches only the handlers of
    /// the program that makes it.
    Raisable(RootId),
    FunctionDefined(FunctionId),
    FunctionContract(FunctionId),
    LoweredBody(FunctionId),
    GuardDispatch(FunctionId),
    EntryDispatch(FunctionId),
    StaticCallees(FunctionId),
    Recursive(FunctionId),
    /// Every function a function reaches over one or more static call edges.
    StaticReach(FunctionId),
    /// Every executable an executable reaches over one or more call edges of
    /// the chain.
    ExecutableReach(ReachSeed),
    InputDemand(FunctionId),
    RootEntry(RootId),
    Activation(ActivationKey),
    ActivationInputs(ActivationKey),
    ActivationAnalyzed(ActivationKey),
    ReturnType(ActivationKey),
    ReturnForInputs(ActivationKey, Rc<[Ty]>),
    Executable(ExecutableKey),
    ExecutableFacts(ExecutableKey),
    CallableConstructionTargets(CallableConstructionTargetsKey),
    /// Whether a caller the compiler cannot see may enter the callable.
    UnseenCaller(CallableConstructionKey),
    RuntimeDemandInput(ExecutableKey),
    RuntimeDemand(ExecutableKey),
    RuntimeDemandInputs(ExecutableKey),
    /// The layouts of an executable's inputs. With its return, every position
    /// another executable can read.
    TransportInputs(ExecutableKey),
    /// The layout of an executable's return.
    TransportReturn(ExecutableKey),
    /// The layouts of every other position an executable owns, which nothing
    /// outside it reads.
    TransportBody(ExecutableKey),
    MaterializedExecutable(ExecutableKey),
    IncomingInputSlot(super::incoming_inputs::InputSlot),
    /// Everyone who gets what an executable returns.
    ReturnReceivers(ExecutableKey),
}

impl SemanticOrd<Types> for FactKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        fact_diagnostic_rank(self)
            .cmp(&fact_diagnostic_rank(other))
            .then_with(|| self.cmp_same_variant(other, types))
    }
}

impl FactKey {
    /// A plain-English name for this fact's kind, for the rare fallback
    /// text that names a wait `World::unresolved_issue` did not turn into a
    /// diagnostic. Never the fact's own `Debug` form: that dumps internal
    /// ids (`ExecutableKey { .. }`, `ModuleId(3)`) that name nothing any
    /// source line wrote.
    pub(crate) fn kind_label(&self) -> &'static str {
        match self {
            FactKey::CodeIndexed(_) => "a source unit's index",
            FactKey::CodeScoped(_) => "a source unit's scope",
            FactKey::DeclarationsChecked(_) => "a source unit's declarations",
            FactKey::SubmissionsChecked => "every source unit's declarations",
            FactKey::ModuleIndexed(_) => "a module's index",
            FactKey::ModuleDefined(_) => "a module definition",
            FactKey::ModuleInterface(_) => "a module's interface",
            FactKey::FunctionSource(_) => "a function's source",
            FactKey::ExpandedFunctionSource(_) => "a function's expanded source",
            FactKey::TypeDefined(_) => "a type definition",
            FactKey::StructDefined(_) => "a struct definition",
            FactKey::ProtocolDispatch(_) => "a protocol's dispatch",
            FactKey::ProtocolImplProviders(_) => "a protocol's implementation providers",
            FactKey::NameableModules => "the modules a value can name",
            FactKey::Raisable(_) => "what a program can raise",
            FactKey::FunctionDefined(_) => "a function definition",
            FactKey::FunctionContract(_) => "a function's contract",
            FactKey::LoweredBody(_) => "a function's lowered body",
            FactKey::GuardDispatch(_) => "a function's guard dispatch",
            FactKey::EntryDispatch(_) => "a function's entry dispatch",
            FactKey::StaticCallees(_) => "a function's static callees",
            FactKey::Recursive(_) => "a function's recursion analysis",
            FactKey::StaticReach(_) => "a function's static reach",
            FactKey::ExecutableReach(..) => "an executable's reach",
            FactKey::InputDemand(_) => "a function's input demand",
            FactKey::RootEntry(_) => "a root's entry point",
            FactKey::Activation(_) => "a call's activation",
            FactKey::ActivationInputs(_) => "a call's activation inputs",
            FactKey::ActivationAnalyzed(_) => "a call's activation analysis",
            FactKey::ReturnType(_) | FactKey::ReturnForInputs(..) => "a call's return type",
            FactKey::Executable(_) => "an executable",
            FactKey::ExecutableFacts(_) => "an executable's facts",
            FactKey::CallableConstructionTargets(_) => "a callable's construction target",
            FactKey::UnseenCaller(_) => "whether an unseen caller may enter a callable",
            FactKey::RuntimeDemandInput(_) => "an executable's runtime-demand input",
            FactKey::RuntimeDemand(_) => "an executable's runtime demand",
            FactKey::RuntimeDemandInputs(_) => "an executable's runtime-demand inputs",
            FactKey::TransportInputs(_) => "an executable's input layouts",
            FactKey::TransportReturn(_) => "an executable's return layout",
            FactKey::TransportBody(_) => "an executable's transport body",
            FactKey::MaterializedExecutable(_) => "an executable's materialized body",
            FactKey::IncomingInputSlot(_) => "an incoming input slot",
            FactKey::ReturnReceivers(_) => "who receives an executable's return",
        }
    }

    fn cmp_same_variant(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        match (self, other) {
            (FactKey::CodeIndexed(left), FactKey::CodeIndexed(right))
            | (FactKey::CodeScoped(left), FactKey::CodeScoped(right))
            | (FactKey::DeclarationsChecked(left), FactKey::DeclarationsChecked(right)) => left.cmp(right),
            (FactKey::ModuleIndexed(left), FactKey::ModuleIndexed(right))
            | (FactKey::ModuleDefined(left), FactKey::ModuleDefined(right))
            | (FactKey::ModuleInterface(left), FactKey::ModuleInterface(right))
            | (FactKey::StructDefined(left), FactKey::StructDefined(right))
            | (FactKey::ProtocolDispatch(left), FactKey::ProtocolDispatch(right))
            | (FactKey::ProtocolImplProviders(left), FactKey::ProtocolImplProviders(right)) => left.cmp(right),
            (FactKey::FunctionSource(left), FactKey::FunctionSource(right))
            | (FactKey::ExpandedFunctionSource(left), FactKey::ExpandedFunctionSource(right))
            | (FactKey::FunctionDefined(left), FactKey::FunctionDefined(right))
            | (FactKey::FunctionContract(left), FactKey::FunctionContract(right))
            | (FactKey::LoweredBody(left), FactKey::LoweredBody(right))
            | (FactKey::GuardDispatch(left), FactKey::GuardDispatch(right))
            | (FactKey::EntryDispatch(left), FactKey::EntryDispatch(right))
            | (FactKey::StaticCallees(left), FactKey::StaticCallees(right))
            | (FactKey::InputDemand(left), FactKey::InputDemand(right))
            | (FactKey::StaticReach(left), FactKey::StaticReach(right))
            | (FactKey::Recursive(left), FactKey::Recursive(right)) => left.cmp(right),
            (FactKey::TypeDefined(left), FactKey::TypeDefined(right)) => left.cmp(right),
            (FactKey::IncomingInputSlot(left), FactKey::IncomingInputSlot(right)) => left.semantic_cmp(right, types),
            (FactKey::RootEntry(left), FactKey::RootEntry(right)) => left.cmp(right),
            (FactKey::Activation(left), FactKey::Activation(right))
            | (FactKey::ActivationInputs(left), FactKey::ActivationInputs(right))
            | (FactKey::ActivationAnalyzed(left), FactKey::ActivationAnalyzed(right))
            | (FactKey::ReturnType(left), FactKey::ReturnType(right)) => left.semantic_cmp(right, types),
            (FactKey::ReturnForInputs(left, a), FactKey::ReturnForInputs(right, b)) => left
                .semantic_cmp(right, types)
                .then_with(|| types.cmp_activation_tys(a, b)),
            (FactKey::UnseenCaller(left), FactKey::UnseenCaller(right)) => left.semantic_cmp(right, types),
            (FactKey::CallableConstructionTargets(left), FactKey::CallableConstructionTargets(right)) => {
                left.semantic_cmp(right, types)
            }
            (FactKey::ExecutableReach(left), FactKey::ExecutableReach(right)) => left.semantic_cmp(right, types),
            (FactKey::Executable(left), FactKey::Executable(right))
            | (FactKey::ExecutableFacts(left), FactKey::ExecutableFacts(right))
            | (FactKey::RuntimeDemandInput(left), FactKey::RuntimeDemandInput(right))
            | (FactKey::RuntimeDemand(left), FactKey::RuntimeDemand(right))
            | (FactKey::RuntimeDemandInputs(left), FactKey::RuntimeDemandInputs(right))
            | (FactKey::TransportInputs(left), FactKey::TransportInputs(right))
            | (FactKey::TransportReturn(left), FactKey::TransportReturn(right))
            | (FactKey::TransportBody(left), FactKey::TransportBody(right))
            | (FactKey::MaterializedExecutable(left), FactKey::MaterializedExecutable(right))
            | (FactKey::ReturnReceivers(left), FactKey::ReturnReceivers(right)) => left.semantic_cmp(right, types),
            _ => std::cmp::Ordering::Equal,
        }
    }
}

fn fact_diagnostic_rank(fact: &FactKey) -> u8 {
    match fact {
        FactKey::Activation(_) => 0,
        FactKey::ActivationAnalyzed(_) => 1,
        FactKey::ActivationInputs(_) => 2,
        FactKey::CallableConstructionTargets(_) => 36,
        FactKey::DeclarationsChecked(_) => 4,
        FactKey::SubmissionsChecked => 5,
        FactKey::CodeIndexed(_) => 7,
        FactKey::CodeScoped(_) => 8,
        FactKey::EntryDispatch(_) => 9,
        FactKey::Executable(_) => 10,
        FactKey::ExecutableFacts(_) => 11,
        FactKey::ExpandedFunctionSource(_) => 12,
        FactKey::FunctionContract(_) => 13,
        FactKey::FunctionDefined(_) => 14,
        FactKey::FunctionSource(_) => 15,
        FactKey::GuardDispatch(_) => 17,
        FactKey::InputDemand(_) => 18,
        FactKey::LoweredBody(_) => 19,
        FactKey::ModuleDefined(_) => 21,
        FactKey::ModuleIndexed(_) => 22,
        FactKey::ModuleInterface(_) => 23,
        FactKey::ProtocolDispatch(_) => 24,
        FactKey::ProtocolImplProviders(_) => 25,
        FactKey::Recursive(_) => 26,
        FactKey::ReturnType(_) => 27,
        FactKey::RootEntry(_) => 28,
        FactKey::StaticCallees(_) => 29,
        FactKey::StructDefined(_) => 30,
        FactKey::TypeDefined(_) => 31,
        FactKey::RuntimeDemand(_) => 32,
        FactKey::RuntimeDemandInput(_) => 33,
        FactKey::RuntimeDemandInputs(_) => 34,
        FactKey::IncomingInputSlot(_) => 37,
        FactKey::NameableModules => 38,
        FactKey::Raisable(_) => 39,
        FactKey::StaticReach(_) => 40,
        FactKey::ExecutableReach(..) => 41,
        FactKey::TransportInputs(_) => 42,
        FactKey::TransportReturn(_) => 43,
        FactKey::TransportBody(_) => 44,
        FactKey::ReturnForInputs(..) => 45,
        FactKey::ReturnReceivers(_) => 46,
        FactKey::UnseenCaller(_) => 47,
        FactKey::MaterializedExecutable(_) => 48,
    }
}

impl ClaimShape for FactKey {
    /// The fixpoint-evidence facts whose stores maintain a monotone join: an
    /// activation's return ascends by union (`ActivationMap::define_return`), and
    /// its body-input evidence ascends by the cross-publisher widen
    /// (`ActivationInputMap`). Every other fact's content overwrites.
    fn is_cumulative(&self) -> bool {
        matches!(
            self,
            FactKey::ReturnType(_)
                | FactKey::ReturnForInputs(..)
                | FactKey::ActivationInputs(_)
                | FactKey::RuntimeDemandInput(_)
                | FactKey::IncomingInputSlot(_)
                | FactKey::ReturnReceivers(_)
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProductAddress {
    pub(crate) scope: ProductScope,
    pub(crate) key: ProductKey,
}

impl ProductAddress {
    /// The address a reader asks for: a key's scope is a property of what it
    /// depends on, decided by `ProductKey::scope`, never supplied
    /// independently by a caller.
    pub(crate) fn of(key: ProductKey, asking: RootId) -> Self {
        let scope = key.scope(asking);
        Self { scope, key }
    }

    /// The address of an entry a session already holds. The session's scope
    /// must be the one the key's own scope names.
    pub(crate) fn in_session(scope: ProductScope, key: ProductKey) -> Self {
        assert_eq!(
            key.is_program_scoped(),
            scope == ProductScope::Program,
            "{key:?} does not live in the {scope} session"
        );
        Self { scope, key }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DependencyKey {
    Fact(FactKey),
    Product(ProductAddress),
}

impl DependencyKey {
    pub(crate) fn fact(&self) -> Option<&FactKey> {
        match self {
            Self::Fact(fact) => Some(fact),
            Self::Product(_) => None,
        }
    }

    pub(crate) fn into_fact(self) -> Option<FactKey> {
        match self {
            Self::Fact(fact) => Some(fact),
            Self::Product(_) => None,
        }
    }
}

impl fz_engine::ClaimShape for DependencyKey {
    fn is_cumulative(&self) -> bool {
        self.fact().is_some_and(fz_engine::ClaimShape::is_cumulative)
    }
}

impl SemanticOrd<Types> for DependencyKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Fact(left), Self::Fact(right)) => left.semantic_cmp(right, types),
            (Self::Product(left), Self::Product(right)) => left
                .scope
                .cmp(&right.scope)
                .then_with(|| left.key.semantic_cmp(&right.key, types)),
            (Self::Fact(_), Self::Product(_)) => std::cmp::Ordering::Less,
            (Self::Product(_), Self::Fact(_)) => std::cmp::Ordering::Greater,
        }
    }
}

/// How a reader may use an answer right now: read a partner's answer as it
/// stands, read a concluded answer, or wait for the answer to conclude.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum AnswerUse {
    Partner(FactUse<FactKey>),
    Concluded(FactUse<FactKey>),
    Wait(FactUse<FactKey>),
}

/// One reader's accumulated use of the facts it consults while it runs:
/// every answer available to read, every answer it must still wait for, and
/// every job whose answer is one fixpoint with its own. All three are the
/// run's: a walk that is given up gives up its collector and leaves nothing.
#[derive(Debug)]
pub(crate) struct UseCollector {
    reader: Job,
    partners: PartnerJoins<Job>,
    reads: Vec<FactUse<FactKey>>,
    waits: HashSet<FactUse<FactKey>>,
}

impl UseCollector {
    pub(crate) fn new(reader: Job) -> Self {
        Self {
            reader,
            partners: PartnerJoins::default(),
            reads: Vec::new(),
            waits: HashSet::default(),
        }
    }

    pub(crate) fn read(&mut self, fact: FactKey) {
        self.reads.push(FactUse::current(fact));
    }

    pub(crate) fn wait(&mut self, fact: FactKey) {
        self.waits.insert(FactUse::current(fact));
    }

    /// Classifies `fact` through [`World::answer_use`] without recording a
    /// read or a wait.
    pub(crate) fn classify(&mut self, world: &World, fact: FactKey) -> AnswerUse {
        world.answer_use(&self.reader, fact, &mut self.partners)
    }

    /// Records a read exactly as classified.
    pub(crate) fn record_read(&mut self, read: FactUse<FactKey>) {
        self.reads.push(read);
    }

    /// Records a wait exactly as classified.
    pub(crate) fn record_wait(&mut self, wait: FactUse<FactKey>) {
        self.waits.insert(wait);
    }

    pub(crate) fn answer(&mut self, world: &World, fact: FactKey) -> AnswerUse {
        let answer = self.classify(world, fact);
        match &answer {
            AnswerUse::Partner(read) | AnswerUse::Concluded(read) => self.record_read(read.clone()),
            AnswerUse::Wait(wait) => self.record_wait(wait.clone()),
        }
        answer
    }

    /// Ends the run: the partners it found join its group, and its reads and
    /// waits are the job's.
    pub(crate) fn into_reads_waits(self, world: &World) -> (Vec<FactUse<FactKey>>, HashSet<FactUse<FactKey>>) {
        world.work_graph.join_partners(self.partners);
        (self.reads, self.waits)
    }

    /// Whether this run has registered any wait yet. Lets a job assert, at
    /// the moment it mints a value standing in for an awaited answer, that
    /// the wait which will wake it is already here.
    pub(crate) fn has_waits(&self) -> bool {
        !self.waits.is_empty()
    }
}

pub(crate) fn fact_dependency(fact: FactUse<FactKey>) -> FactUse<DependencyKey> {
    match fact {
        FactUse::Current(fact) => FactUse::current(DependencyKey::Fact(fact)),
        FactUse::Concluded(fact) => FactUse::concluded(DependencyKey::Fact(fact)),
        FactUse::Settled(fact) => FactUse::settled(DependencyKey::Fact(fact)),
    }
}

pub(crate) fn as_fact_use(usage: FactUse<DependencyKey>) -> Option<FactUse<FactKey>> {
    match usage {
        FactUse::Current(DependencyKey::Fact(fact)) => Some(FactUse::current(fact)),
        FactUse::Concluded(DependencyKey::Fact(fact)) => Some(FactUse::concluded(fact)),
        FactUse::Settled(DependencyKey::Fact(fact)) => Some(FactUse::settled(fact)),
        _ => None,
    }
}

/// Which answer of a job a claim belongs to. A job that answers one question
/// per run publishes every fact under `Job`. A job that answers several --
/// a scope walk gives one answer per function it reaches, an analysis one per
/// activation it contributes to -- names the key of each answer, and each
/// stands on exactly the reads that produced it.
///
/// The key is the question, never the position: a walk that stops earlier one
/// run and later the next must still name the same answers, or a re-run could
/// not replace what it re-derived nor retract what it no longer reaches.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub enum DerivationKey {
    /// The job's own answer -- the one its standing waits leave deriving.
    #[default]
    Job,
    Module(ModuleId),
    /// The `defstruct` of the module.
    Struct(ModuleId),
    Function(FunctionId),
    Activation(ActivationKey),
    Executable(ExecutableKey),
}

/// One answer a job gave. Reads, claims, cleanliness and finality are all
/// per answer; the agenda, standing waits and wakes are per job.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Derivation {
    pub job: Job,
    pub key: DerivationKey,
}

impl Derivation {
    pub(crate) fn of(job: Job, key: DerivationKey) -> Self {
        Self { job, key }
    }
}

impl Publisher for Derivation {
    type Run = Job;
    type Reason = WorkStartReason;

    fn run(&self) -> &Job {
        &self.job
    }

    fn of_run(job: &Job) -> Self {
        Self {
            job: job.clone(),
            key: DerivationKey::Job,
        }
    }
}

impl SemanticOrd<Types> for Derivation {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        self.job
            .semantic_cmp(&other.job, types)
            .then_with(|| self.key.semantic_cmp(&other.key, types))
    }
}

impl SemanticOrd<Types> for DerivationKey {
    fn semantic_cmp(&self, other: &Self, types: &Types) -> std::cmp::Ordering {
        derivation_key_rank(self)
            .cmp(&derivation_key_rank(other))
            .then_with(|| match (self, other) {
                (DerivationKey::Module(left), DerivationKey::Module(right))
                | (DerivationKey::Struct(left), DerivationKey::Struct(right)) => left.cmp(right),
                (DerivationKey::Function(left), DerivationKey::Function(right)) => left.cmp(right),
                (DerivationKey::Activation(left), DerivationKey::Activation(right)) => left.semantic_cmp(right, types),
                (DerivationKey::Executable(left), DerivationKey::Executable(right)) => left.semantic_cmp(right, types),
                _ => std::cmp::Ordering::Equal,
            })
    }
}

fn derivation_key_rank(key: &DerivationKey) -> u8 {
    match key {
        DerivationKey::Job => 0,
        DerivationKey::Module(_) => 1,
        DerivationKey::Struct(_) => 2,
        DerivationKey::Function(_) => 3,
        DerivationKey::Activation(_) => 4,
        DerivationKey::Executable(_) => 5,
    }
}

pub type WorkGraph = Scheduler<Derivation, DependencyKey>;

/// One answer a job reached before its own conclusion: the facts it owns and
/// the ground it stood on when it reached them. Each is published as its own
/// derivation, so a run that blocks later cannot unsettle what it already
/// decided, and a reader of one answer never inherits the reads of another.
#[derive(Debug, Clone, Default)]
pub(crate) struct JobDerivation {
    pub(crate) key: DerivationKey,
    pub(crate) reads: Vec<FactUse<FactKey>>,
    pub(crate) product_reads: Vec<ProductAddress>,
    pub(crate) outputs: Vec<FactKey>,
    pub(crate) changed: Vec<FactKey>,
}

/// One job run: the answers it reached, and its own dependencies, owned facts
/// and contributions.
#[derive(Debug, Clone, Default)]
pub(crate) struct JobEffects {
    /// Non-cumulative facts retracted while restarting a stale demand group.
    pub(crate) ground_shifts: Vec<DependencyKey>,
    /// Actual RuntimeDemand body walks; prerequisite-only returns perform none.
    pub(crate) runtime_demand_evaluations: u64,
    /// The answers this run reached on the way to its own conclusion.
    pub(crate) derivations: Vec<JobDerivation>,
    pub(crate) reads: Vec<FactUse<FactKey>>,
    pub(crate) waits: Vec<FactUse<FactKey>>,
    pub(crate) product_reads: Vec<ProductAddress>,
    pub(crate) product_waits: Vec<ProductAddress>,
    pub(crate) outputs: Vec<FactKey>,
    pub(crate) changed: Vec<FactKey>,
    pub(crate) activation_input_contributions: Vec<(ActivationKey, super::semantic::ActivationInput)>,
    /// Callees this publisher's rows are stale for: a resolved callsite now
    /// names another activation, or nothing calls the publisher any more.
    pub(crate) withdrawn_activations: Vec<ActivationKey>,
    /// The job's ground is gone, so it concluded without running its body:
    /// not a derivation, and no read was served to it.
    pub(crate) retired: bool,
    pub(crate) runtime_demand_input_contributions: Vec<(ExecutableKey, super::semantic::TargetDemandContribution)>,
    pub(crate) incoming_input_contributions:
        crate::fast_hash::HashMap<super::incoming_inputs::InputSlot, super::incoming_inputs::IncomingInputSources>,
    pub(crate) return_receiver_contributions:
        crate::fast_hash::HashMap<ExecutableKey, super::incoming_inputs::ReturnReceivers>,
    /// What the demand sent to each callee stands on, when that is less than
    /// everything the run read.
    pub(crate) send_reads: crate::fast_hash::HashMap<ExecutableKey, Vec<FactUse<FactKey>>>,
}

impl JobEffects {
    pub(crate) fn wait_on_current(fact: FactKey) -> Self {
        Self {
            waits: vec![FactUse::current(fact)],
            ..Self::default()
        }
    }

    /// A run that stops for want of `fact`: a fact that is absent is waited
    /// on; one already present will never move into view again, so waiting on
    /// it could not be woken, and the run reads it instead, so a later change
    /// to it re-runs the job.
    pub(crate) fn needing_current(world: &World, fact: FactKey) -> Self {
        if world.has_fact(&fact) {
            Self {
                reads: current_uses([fact]),
                ..Self::default()
            }
        } else {
            Self::wait_on_current(fact)
        }
    }

    /// Adds to what a run read the `facts` it began from. A run that stops to
    /// wait stands on them too: an edit to the text that named the wait runs
    /// the job again, even when the wait is never met.
    pub(crate) fn standing_on(mut self, facts: impl IntoIterator<Item = FactKey>) -> Self {
        self.reads.extend(current_uses(facts));
        self
    }
}

/// A job that cannot go on reports why and fails: the diagnostic reaches
/// the user through telemetry, and the `FatalError` stops the drive.
pub(crate) fn emit_job_diagnostic(tel: &impl crate::telemetry::Telemetry, diagnostic: Diagnostic) -> FatalError {
    emit_through(tel, std::slice::from_ref(&diagnostic));
    FatalError
}

pub(crate) fn current_uses<F>(facts: impl IntoIterator<Item = F>) -> Vec<FactUse<F>> {
    facts.into_iter().map(FactUse::current).collect()
}

/// What a job waits for before it may refuse a program for what `reads` told
/// it. An edit moves one fact at a time, so until each is settled the job may
/// be holding the text of one edition against the definitions of another.
/// Empty once the refusal stands.
pub(crate) fn unsettled_grounds(world: &World, reads: &[FactKey]) -> Vec<FactUse<FactKey>> {
    settled_uses(reads.iter().filter(|fact| !world.fact_is_settled(fact)).cloned())
}

/// Refuses the program with `diagnostic`, once what the job read is settled.
pub(crate) fn refuse_when_settled(
    world: &World,
    tel: &impl crate::telemetry::Telemetry,
    reads: Vec<FactKey>,
    diagnostic: Diagnostic,
) -> Result<JobEffects, FatalError> {
    let waits = unsettled_grounds(world, &reads);
    if waits.is_empty() {
        return Err(emit_job_diagnostic(tel, diagnostic));
    }
    Ok(JobEffects {
        reads: current_uses(reads),
        waits,
        ..JobEffects::default()
    })
}

pub(crate) fn settled_uses<F>(facts: impl IntoIterator<Item = F>) -> Vec<FactUse<F>> {
    facts.into_iter().map(FactUse::settled).collect()
}

impl World {
    /// A need starts its producer the moment it is recorded. `complete_job`
    /// is the one call site: once a run's outputs are applied, this demands
    /// each fact it still waits on, and the first analysis of every
    /// activation it published that has never run. Both lists are expanded
    /// in semantic order, never insertion order.
    ///
    /// Demanding here, inside the completion of one known job, is what keeps
    /// start order a pure function of history rather than of an unordered
    /// set's iteration: every demand happens in the semantic order of that
    /// one job's own waits and activations, the agenda is FIFO, so start
    /// order is a pure function of completion order, which is itself a pure
    /// function of the previous starts. No step ever consults a set whose
    /// iteration order is unspecified.
    pub(crate) fn demand_recorded_needs(&mut self, job: &Job, activations: Vec<ActivationKey>) {
        let mut waits: Vec<FactKey> = self
            .work_graph
            .waits_for(job)
            .uses()
            .filter_map(|wait| wait.fact().fact().cloned())
            .collect();
        waits.sort_by(|left, right| left.semantic_cmp(right, self.types()));
        waits.dedup();
        for fact in waits {
            self.demand_fact_producer(&fact, WorkStartReason::BlockedWaiterExpansion);
        }
        let mut activations = activations;
        activations.sort_by(|left, right| left.semantic_cmp(right, self.types()));
        activations.dedup();
        for key in activations {
            if !self.work_graph.has_run(&Job::AnalyzeActivation(key.clone())) {
                self.demand_fact_producer(&FactKey::ActivationAnalyzed(key), WorkStartReason::ActivationPublished);
            }
        }
    }

    /// Parks a never-run job on its own missing gates instead of starting
    /// it: the job waits on each gate at the readiness `Job::missing_gates`
    /// named, and each gate's producer is demanded in the same breath, so
    /// the gate's own landing wakes this job the ordinary way. Returns how
    /// many producers were actually demanded.
    fn park_on_gates(&mut self, job: Job, gates: &[FactUse<FactKey>]) -> u64 {
        let uses = gates.iter().cloned().map(fact_dependency);
        let waits = self.standing_waits(uses);
        self.park_without_running(job, waits);
        gates
            .iter()
            .map(|gate| self.demand_fact_producer(gate.fact(), WorkStartReason::GateExpansion))
            .sum()
    }

    /// Expands a demanded fact to its single producer and demands that
    /// producer when a run could say something new.
    ///
    /// This map is the one legitimate mechanism for work to start absent a
    /// wake (northstar: pull-based): the wait names the fact, the fact names
    /// its producer, and the producer runs because something waits on its
    /// output — never because another job commanded it. `demand_recorded_needs`
    /// (a job's waits and published activations, at completion),
    /// `park_on_gates` (a never-run job's missing gates, at the moment it is
    /// popped), and the product pull's own fact-wait loop all consult it, each
    /// at the moment its own need is recorded — there is no drain-time sweep
    /// left that consults it on a timer.
    ///
    /// Facts whose producers publish them only as a co-output of a broader
    /// job's conclusion (`ModuleIndexed`, `StructDefined`, `ProtocolDispatch`,
    /// `ProtocolImplProviders`, `NameableModules`, `Raisable`, `Executable`) have no arm: their demand rides
    /// the mapped facts that gate the job that co-produces them. Every fact
    /// with a single sole-producing job gets an arm here, even when that job
    /// is also the blocked branch of a `wait_on_current(fact)` bare wait elsewhere —
    /// naming the producer once, in this map, is what keeps every such wait a
    /// pull instead of a job pushing another job by name.
    /// Returns how many producers were actually demanded. `reason` is the
    /// work-start attribution for the demanded producer job -- it names
    /// which standing-demand expansion drove this call (see
    /// `WorkStartReason`), not the fact->producer mapping itself, since the
    /// mapping is shared by every caller of this function.
    pub(crate) fn demand_fact_producer(&mut self, fact: &FactKey, reason: WorkStartReason) -> u64 {
        match fact {
            // A function's source is published by the scope walk that defines
            // it, and which walk that is depends on where the function lives.
            // `demand_function_scope` names the scope facts that gate it, and
            // each of those has its own arm in `fact_producer`, so expanding
            // them is how this fact reaches its producer. A function no
            // submitted code names yet has no scope fact: nothing is demanded,
            // and the wait is discharged when some later walk publishes the
            // source. A corpus with two homes for one name is diagnosed by the
            // job that needs the source, not by this map, which carries no
            // telemetry.
            FactKey::FunctionSource(function) => {
                let scopes = self.demand_function_scope(*function).unwrap_or_default();
                scopes
                    .iter()
                    .map(|scope| self.demand_fact_producer(scope, reason))
                    .sum()
            }
            // An activation's analysis needs the activation to exist, so its
            // seed is demanded along with it.
            FactKey::ActivationAnalyzed(activation)
            | FactKey::ReturnType(activation)
            | FactKey::ReturnForInputs(activation, _) => {
                let activation = activation.clone();
                let mut pokes = 0;
                if let Some(seed) = self.seed_activation_producer(&activation) {
                    pokes += self.demand_producer_if_needed(seed, fact, reason) as u64;
                }
                pokes + self.demand_producer_if_needed(Job::AnalyzeActivation(activation), fact, reason) as u64
            }
            _ => self
                .fact_producer(fact)
                .map(|job| self.demand_producer_if_needed(job, fact, reason) as u64)
                .unwrap_or(0),
        }
    }

    /// `uses` as standing waits: each names who answers it, resolved now, so
    /// the engine can answer which job waits on which, and which waits nothing
    /// will answer, without asking the world again. A product is answered by
    /// the pull driver, outside the jobs; a fact with no single producer has
    /// no answerer.
    pub(crate) fn standing_waits(
        &self,
        uses: impl IntoIterator<Item = FactUse<DependencyKey>>,
    ) -> StandingWaits<DependencyKey, Job> {
        uses.into_iter()
            .map(|usage| {
                let answerer = match usage.fact() {
                    DependencyKey::Product(_) => Answerer::External,
                    DependencyKey::Fact(fact) => self.fact_producer(fact).map_or(Answerer::Nobody, Answerer::Job),
                };
                (usage, answerer)
            })
            .collect()
    }

    /// How `reader` may use the answer `fact` gives. A partner's answer, one
    /// whose producer is waiting on `reader` (the engine forms a group of the
    /// two and the jobs between them), is one fixpoint with the reader's own
    /// and is read however unfinished. Any other answer is read only once it
    /// has concluded for this reader (`Scheduler::is_concluded_for`), and
    /// waited for until then. The reader's own answer counts as a partner
    /// too: a self-recursive job's first run has registered no wait yet to
    /// find.
    pub(crate) fn answer_use(&self, reader: &Job, fact: FactKey, joins: &mut PartnerJoins<Job>) -> AnswerUse {
        let key = DependencyKey::Fact(fact.clone());
        let partner = self
            .fact_producer(&fact)
            .is_some_and(|producer| self.work_graph.partnership(&producer, reader, joins));
        if partner {
            AnswerUse::Partner(FactUse::current(fact))
        } else if self.work_graph.is_concluded_for(reader, &key) {
            AnswerUse::Concluded(FactUse::concluded(fact))
        } else {
            AnswerUse::Wait(FactUse::concluded(fact))
        }
    }

    /// The next queued job worth running, with the cause that queued it. This
    /// is the one door: a job missing a gate is parked on it instead of run
    /// (`Job::missing_gates`), and a job whose last run read a concluded
    /// answer that is now being derived again would find it missing, as would
    /// one whose standing wait no longer holds for it
    /// (`Scheduler::unheld_waits`), so it waits without running too. Each park is
    /// reported as a `fz.compiler2.job.reparked` event naming its cause: a job
    /// missing both a read and a standing wait is parked as `Read`.
    pub(crate) fn pop_runnable(&mut self, tel: &impl crate::telemetry::Telemetry) -> Option<(Job, JobStartCause)> {
        while let Some((job, cause)) = self.work_graph.pop() {
            if super::jobs::has_lost_its_ground(self, &job) {
                self.work_graph.record_run_start(&cause);
                return Some((job, cause));
            }
            let gates = job.missing_gates(self);
            if !gates.is_empty() {
                self.record_reparked(tel, &job, &cause, ParkCause::Gate);
                self.park_on_gates(job, &gates);
                continue;
            }
            // The drain already established that the old dependencies cannot
            // resolve. Only the new run can tell which ones still apply.
            if matches!(cause, JobStartCause::DeadWait(_)) {
                self.work_graph.record_run_start(&cause);
                return Some((job, cause));
            }
            let mut joins = PartnerJoins::default();
            let missing_reads = self.concluded_reads_missing(&job, &mut joins);
            let mut missing = self.unheld_waits_to_park_on(&job, &mut joins);
            self.work_graph.join_partners(joins);
            if missing_reads.is_empty() && missing.is_empty() {
                self.work_graph.record_run_start(&cause);
                return Some((job, cause));
            }
            let park = if missing_reads.is_empty() {
                ParkCause::StandingWait
            } else {
                ParkCause::Read
            };
            self.record_reparked(tel, &job, &cause, park);
            missing.extend(missing_reads);
            let waits = self.standing_waits(missing);
            self.park_without_running(job, waits);
        }
        None
    }

    fn record_reparked(
        &mut self,
        tel: &impl crate::telemetry::Telemetry,
        job: &Job,
        cause: &JobStartCause,
        park: ParkCause,
    ) {
        self.work_graph.record_reparked(cause, park);
        tel.raw_event3(&["fz", "compiler2", "job", "reparked"], job, cause, &park);
    }

    /// The concluded answers `job`'s last run read that are being derived
    /// again, which it would find missing.
    fn concluded_reads_missing(&self, job: &Job, joins: &mut PartnerJoins<Job>) -> OrderedSet<FactUse<DependencyKey>> {
        self.work_graph
            .reads(job)
            .filter_map(|use_| match use_ {
                FactUse::Concluded(DependencyKey::Fact(fact)) => Some(fact.clone()),
                _ => None,
            })
            .filter(|fact| !self.is_retired_without(job, fact))
            .filter_map(|fact| match self.answer_use(job, fact, joins) {
                AnswerUse::Wait(wait) => Some(fact_dependency(wait)),
                AnswerUse::Partner(_) | AnswerUse::Concluded(_) => None,
            })
            .collect()
    }

    /// The standing waits of `job` that do not hold for it: a job woken on one
    /// of several waits must not run while another is still unanswered, or it
    /// would immediately re-park on the one it was never actually given.
    fn unheld_waits_to_park_on(&self, job: &Job, joins: &mut PartnerJoins<Job>) -> OrderedSet<FactUse<DependencyKey>> {
        self.work_graph.unheld_waits(job, joins).into_iter().cloned().collect()
    }

    /// Whether the job that answers `fact` retired without it, an answer that
    /// has reached `reader`: the read stands on a known absence.
    fn is_retired_without(&self, reader: &Job, fact: &FactKey) -> bool {
        self.fact_producer(fact).is_some_and(|producer| {
            self.work_graph
                .retired_without_for(&producer, &DependencyKey::Fact(fact.clone()), reader)
        })
    }

    /// The job that publishes `fact`, when one job does.
    ///
    /// A generated function is defined by its owner's lowering, which mints
    /// the lambda together with its surface; its source is never expanded.
    ///
    /// Facts whose producers publish them only as a co-output of a broader
    /// job's conclusion (`ModuleIndexed`, `StructDefined`, `ProtocolDispatch`,
    /// `ProtocolImplProviders`, `NameableModules`, `Raisable`, `Executable`) have no arm: their demand rides
    /// the mapped facts that gate the job that co-produces them. A function's
    /// source has no single producer either; `demand_fact_producer` expands it
    /// through its scope facts.
    pub(crate) fn fact_producer(&self, fact: &FactKey) -> Option<Job> {
        match fact {
            FactKey::RootEntry(root) => Some(Job::SeedRoot(*root)),
            FactKey::FunctionDefined(function) => Some(match self.generated_owner(*function) {
                Some(owner) => Job::LowerFunction(owner),
                None => Job::DefineFunction(*function),
            }),
            FactKey::ModuleDefined(module) => Some(Job::DefineModule(*module)),
            // `StructDefined` publishes as `DefineModule`'s co-output
            // (`source_publish::publish_struct_def`), exactly like
            // `ModuleDefined` above — the first real waiter on this fact
            // (fz-rh2.17.5.6.10's `DeriveTypeDef` struct wait-loop) needs the
            // same producer mapping or it would stall forever with no wake
            // source.
            FactKey::StructDefined(module) => Some(Job::DefineModule(*module)),
            FactKey::TypeDefined(name) => Some(Job::DeriveTypeDef(name.clone())),
            FactKey::FunctionContract(function) => Some(Job::DeriveFunctionContract(*function)),
            FactKey::CodeIndexed(code) => Some(Job::IndexCode(*code)),
            FactKey::GuardDispatch(function) => Some(Job::ReifyGuardDispatch(*function)),
            FactKey::LoweredBody(function) => Some(Job::LowerFunction(*function)),
            FactKey::CodeScoped(code) => Some(Job::ScopeCode(*code)),
            FactKey::DeclarationsChecked(code) => Some(Job::CheckDeclarations(*code)),
            FactKey::SubmissionsChecked => Some(Job::CheckSubmissions),
            FactKey::ModuleInterface(module) => {
                let module = *module;
                Some(
                    if self.module_has_source_state(module) || self.is_runtime_module(module) {
                        Job::DefineModule(module)
                    } else {
                        Job::DefineModuleInterface(module)
                    },
                )
            }
            FactKey::StaticCallees(function) => Some(Job::DeriveStaticCallees(*function)),
            FactKey::Recursive(function) => Some(Job::DeriveRecursive(*function)),
            FactKey::StaticReach(function) => Some(Job::DeriveStaticReach(*function)),
            FactKey::ExecutableReach(seed) => Some(Job::DeriveExecutableReach(seed.clone())),
            FactKey::TransportInputs(executable) => Some(Job::DeriveTransportLayout(
                executable.clone(),
                TransportLayoutPart::Inputs,
            )),
            FactKey::TransportReturn(executable) => Some(Job::DeriveTransportLayout(
                executable.clone(),
                TransportLayoutPart::Return,
            )),
            FactKey::TransportBody(executable) => Some(Job::DeriveTransportLayout(
                executable.clone(),
                TransportLayoutPart::Body,
            )),
            FactKey::MaterializedExecutable(executable) => Some(Job::DeriveMaterializedExecutable(executable.clone())),
            FactKey::InputDemand(function) => Some(Job::DeriveInputDemand(*function)),
            FactKey::EntryDispatch(function) => Some(Job::PlanEntryDispatch(*function)),
            FactKey::ExpandedFunctionSource(function) => match self.generated_owner(*function) {
                Some(_) => None,
                None => Some(Job::ExpandFunctionSource(*function)),
            },
            FactKey::Activation(activation) | FactKey::ActivationInputs(activation) => {
                self.seed_activation_producer(activation)
            }
            FactKey::ActivationAnalyzed(activation)
            | FactKey::ReturnType(activation)
            | FactKey::ReturnForInputs(activation, _) => Some(Job::AnalyzeActivation(activation.clone())),
            FactKey::ExecutableFacts(executable) => Some(Job::DeriveExecutableFacts(executable.clone())),
            FactKey::CallableConstructionTargets(key) => Some(Job::DeriveCallableConstructionTargets(key.clone())),
            FactKey::UnseenCaller(key) => Some(Job::DeriveUnseenCaller(key.clone())),
            FactKey::RuntimeDemand(executable)
            | FactKey::RuntimeDemandInputs(executable)
            | FactKey::ReturnReceivers(executable) => Some(Job::DeriveRuntimeDemand(executable.clone())),
            FactKey::IncomingInputSlot(slot) => Some(Job::DeriveRuntimeDemand(slot.executable.clone())),
            _ => None,
        }
    }

    /// `Job::SeedActivation` as this activation's existence producer, or `None`
    /// when the activation is not its to mint (fz-kdt.69.1).
    ///
    /// Seeding reconstructs an activation's inputs from the key's own arrow
    /// (`jobs::root::seed_activation`). That is the truth only for a key the
    /// runtime-demand frontier minted from a callable surface no analysis ever
    /// walked. `SeedRoot` owns root entries, and callers own the keys they
    /// discover. Once
    /// `ActivationInputs(activation)` has a publisher, those inputs are that
    /// publisher's evidence -- a caller's call edge -- and re-minting them from
    /// the arrow would both fabricate the caller's contribution and undo the
    /// caller's own withdrawal of the key, so no retraction could ever stick.
    ///
    /// A seated key is a caller's discovery by construction: only a call
    /// between members of a cycle seats a key, and its arrow cannot state the
    /// slots its cycle supplies. The seed is never its producer.
    fn seed_activation_producer(&self, activation: &ActivationKey) -> Option<Job> {
        self.awaits_its_seed(activation)
            .then(|| Job::SeedActivation(activation.clone()))
    }

    /// Whether nothing claims `activation` or supplies its inputs, and its key
    /// states them all: whoever needs it needs its seed.
    pub(crate) fn awaits_its_seed(&self, activation: &ActivationKey) -> bool {
        activation.seat.is_none() && !self.has_fact(&FactKey::ActivationInputs(activation.clone()))
    }

    fn demand_producer_if_needed(&mut self, job: Job, target_fact: &FactKey, reason: WorkStartReason) -> bool {
        if self.work_graph.has_failed(&job) {
            // It runs again once the drive has nothing else to do that could
            // change what it fails on (`retry_failed`).
            return false;
        }
        if !self.work_graph.has_run(&job) {
            // Never run: only a demand can start it. A missing gate
            // redirects that demand to the gate's own producer instead
            // (`park_on_gates`), a different job than `job`, so it is
            // tallied under `GateExpansion` rather than this call's reason.
            let gates = job.missing_gates(self);
            if !gates.is_empty() {
                return self.park_on_gates(job, &gates) > 0;
            }
            self.work_graph.enqueue(job, reason);
            return true;
        }
        if self.work_graph.blocked(&job) {
            // Its standing waits wake it the ordinary way once they land.
            return false;
        }
        if self.work_graph.rebased(&job) {
            // Ground shifted since its last conclusion: its claims are
            // unsettled whether or not it names `target_fact`, so it must
            // re-run to re-derive them.
            self.work_graph.enqueue(job, reason);
            return true;
        }
        if self
            .work_graph
            .output_keys(&job)
            .any(|key| matches!(key, DependencyKey::Fact(fact) if fact == target_fact))
        {
            // The producer claims the fact and its ground stands: a
            // re-run would republish byte-identically.
            return false;
        }
        // A producer that ran, concluded, and did not claim `target_fact`
        // holds a live subscription on every fact its conclusion read —
        // including ones absent at read time, since every producer reads
        // (rather than conditionally reads) the facts its conclusion
        // depends on. It re-runs through the graph's own wake the moment
        // `target_fact` appears; re-demanding it here would only repeat a
        // byte-identical run.
        false
    }

    /// Answers, at a drain, the exact settled questions something is actually
    /// asking: `facts`.
    ///
    /// Transitive finality is maintained by counting, and counting can never
    /// finalize a cycle — `Scheduler::settle_quiescent` carries the proof. At
    /// a drain the agenda decides instead: a fact is certified only when no
    /// publisher in its transitive read ground is dirty and no external
    /// product beneath it is unsettled. The walk that proves this visits
    /// every unquiet fact in that ground and certifies all of them, since the
    /// same argument proved each one final. This is demand-driven, not a
    /// sweep — the walk starts only from `facts` and follows what they
    /// actually read — and the step it produces is stashed for the execution
    /// context to emit, so the wake it causes always has a movement on the
    /// public stream to name.
    pub(crate) fn settle_quiescent_with_sessions(
        &mut self,
        facts: &[FactKey],
        sessions: Option<&super::pull::ProductSessions>,
    ) {
        let (work_graph, types) = self.work_graph_and_types();
        let keys = facts.iter().cloned().map(DependencyKey::Fact).collect::<Vec<_>>();
        let step = match sessions {
            Some(sessions) => work_graph.settle_quiescent_ordered_with_external(&keys, sessions, types),
            None => work_graph.settle_quiescent_ordered(&keys, types),
        };
        self.note_quiescence_step(step);
    }

    /// Starts the jobs that stand on a dead wait now that the work is done
    /// (`Scheduler::start_dead_waiters_ordered_with_external`), and stashes the
    /// step, which carries the wakes, for the execution context to emit.
    pub(crate) fn start_dead_waiters(&mut self, sessions: Option<&super::pull::ProductSessions>) {
        let (work_graph, types) = self.work_graph_and_types();
        let step = match sessions {
            Some(sessions) => work_graph.start_dead_waiters_ordered_with_external(sessions, types),
            None => work_graph.start_dead_waiters_ordered(types),
        };
        self.note_quiescence_step(step);
    }

    /// Queues again the failed jobs `asked` stands on, or every one of them
    /// for a drive that asks nothing in particular.
    pub(crate) fn retry_failed(&mut self, every: bool, asked: Vec<FactKey>) -> usize {
        if every {
            return self.work_graph.retry_every_failed();
        }
        let asked = asked
            .into_iter()
            .map(|fact| {
                let producer = self.fact_producer(&fact);
                (DependencyKey::Fact(fact), producer)
            })
            .collect::<Vec<_>>();
        self.work_graph.retry_failed_beneath(asked)
    }

    /// A silent drain leaves no blocked job with every wait met.
    pub(crate) fn assert_drain_aftermath(&self, sessions: Option<&super::pull::ProductSessions>) {
        #[cfg(debug_assertions)]
        self.assert_demand_groups_share_a_submission();
        self.work_graph.assert_no_blocked_job_stands_on_an_unstarted_producer();
        match sessions {
            Some(sessions) => self.work_graph.assert_no_ready_job_is_asleep(sessions),
            None => self
                .work_graph
                .assert_no_ready_job_is_asleep(&fz_engine::NoExternalDependencyStates),
        }
    }

    /// The blocked waiters' own settled questions. The waiter index is a
    /// `HashMap`, so its iteration order is a per-process `RandomState`
    /// artifact; the drain is already a barrier holding the full candidate
    /// list, and ordering it by the keys' own `Ord` (pure data, no rendering)
    /// pins the arbitration order deterministically.
    pub(crate) fn settle_quiescent_waits(&mut self, sessions: Option<&super::pull::ProductSessions>) {
        let mut facts = self
            .work_graph
            .waited_settled_facts()
            .into_iter()
            .filter_map(|key| key.fact().cloned())
            .collect::<Vec<_>>();
        facts.sort_by(|left, right| left.semantic_cmp(right, self.types()));
        self.settle_quiescent_with_sessions(&facts, sessions);
    }
}

impl<T: RawSpanTelemetry> ExecutionContext<'_, T> {
    /// Drive the submitted work to quiescence without requesting a root artifact.
    pub(crate) fn drive_standalone(
        world: &mut World,
        telemetry: &T,
        sessions: &mut super::pull::ProductSessions,
        timeout: Option<Duration>,
    ) -> DriveOutcome<Job, DependencyKey> {
        super::product_drive::drive_agenda(
            &mut ExecutionContext::with_product_sessions(world, telemetry, sessions),
            timeout,
        )
    }

    pub(super) fn settle_waits(&mut self, questions: &[FactKey]) -> bool {
        self.world.settle_quiescent_waits(self.product_sessions.as_deref());
        self.world
            .settle_quiescent_with_sessions(questions, self.product_sessions.as_deref());
        let mut steps = flush_quiescence(self.world, self.telemetry);
        if steps.is_empty() {
            self.world.start_dead_waiters(self.product_sessions.as_deref());
            steps = flush_quiescence(self.world, self.telemetry);
        }
        for step in &steps {
            self.publish_dependency_movements(&step.movements);
        }
        if steps.is_empty() {
            self.world.assert_drain_aftermath(self.product_sessions.as_deref());
            return false;
        }
        true
    }

    /// Runs queued jobs until the work graph has no ready work.
    ///
    /// Each job gets one telemetry span whose start owns job identity and whose
    /// payload-free stop records elapsed time. The separate
    /// `work_graph.applied` event that `complete_job` emits owns the raw
    /// `World` and `JobCompletion` causal payload. A fatal job records the
    /// span's exception lifecycle, closes the drive span as fatal, and stops
    /// the loop.
    #[cfg(test)]
    pub fn drive(&mut self) -> DriveOutcome<Job, DependencyKey> {
        if self.product_sessions.is_none() {
            let mut sessions = super::pull::ProductSessions::default();
            return Self::drive_standalone(self.world, self.telemetry, &mut sessions, None);
        }
        super::product_drive::drive_agenda(self, None)
    }
}

/// Emits every drain-arbiter step `World` stashed, and hands them back.
///
/// A readiness movement that satisfies a waiter is the one wake with no job
/// completion behind it, so it gets its own public event — without it a woken
/// waiter's next evaluation would name no moved input (fz-kdt.34.6).
pub(super) fn flush_quiescence<T: RawSpanTelemetry>(
    world: &mut World,
    tel: &T,
) -> Vec<fz_engine::AppliedStep<Job, DependencyKey>> {
    let steps = world.take_quiescence_steps();
    for step in &steps {
        tel.raw_event1(&["fz", "compiler2", "work_graph", "quiesced"], step);
    }
    steps
}

pub(super) fn start_job_span<'a, T: RawSpanTelemetry>(
    tel: &'a T,
    job: &Job,
    cause: &JobStartCause,
) -> <T as RawSpanTelemetry>::Span2_0<'a, Job, JobStartCause> {
    tel.raw_span2_0::<Job, JobStartCause>(&["fz", "compiler2", "job"], job, cause)
}

pub(super) fn stop_job_span(span: impl RawSpanStop0) {
    span.stop0();
}
