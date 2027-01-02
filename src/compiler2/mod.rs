mod artifact;
mod backend_program;
mod bad_arguments;
mod body;
pub(crate) use body::{OutcomeEdge, outcome_argument_subjects};
pub(crate) mod call_arms;
pub(crate) mod callsite_dispatch;
mod callsite_needs;
mod canon;
mod cli;
mod code;
mod compiler;
mod contract;
#[cfg(test)]
mod corrected_error_test;
mod definition_cycle;
mod definition_time;
#[cfg(test)]
mod definition_time_test;
mod derived_view;
pub(crate) mod dispatch;
mod dispatch_reachability;
mod drive;
mod dump;
mod entry_walk;
mod env_projection;
mod executable_facts;
mod frontdoor;
mod id_map;
pub use id_map::{EntryMap, IdMap, ValueMap};
mod identity;
pub(crate) mod incoming_inputs;
mod into_body;
#[cfg(test)]
mod into_body_test;
mod jobs;
mod kernel_imports;
mod key_read;
mod keying;
mod param_set;
pub use param_set::ParamSet;
mod macro_run;
mod map_base;
mod module_interface;
mod namespace;
mod native_body_frame;
pub(crate) mod native_codegen;
mod product_drive;
mod protocol;
mod pruned_body;
pub use pruned_body::PrunedBody;
pub(crate) mod pull;
mod quote_imports;
mod quoted_concat_pattern;
mod quoted_expander;
mod quoted_function;
mod quoted_surface;
mod reach;
mod region_proof;
mod resolve;
mod runtime;
mod scope;
mod scope_directives;
mod semantic;
mod shared_order;
mod source;
mod source_diagnostics;
mod source_publish;
mod source_sugar;
mod structdef;
pub(crate) mod target;
mod token_payload;
pub mod transport;
#[cfg(test)]
mod transport_relation_incremental_test;
mod type_equations;
mod type_expr;
mod typedef;
use fz_types as types;
mod value_flow;
mod value_set;
mod value_sources;
pub use value_set::ValueSet;
mod work_start;
mod world;

pub(crate) use artifact::NativeEntryAbi;
pub use artifact::{
    AbiReadyCallEdge, AbiReadyExecutable, AbiValueRepr, BackendBody, BackendCallArg, BackendClause,
    BackendConstructionMemberAdapter, BackendConstructionWrapper, BackendEntry, BackendEntryCapture,
    BackendEntryOrigin, BackendExecutable, BackendOpen, BackendProgram, BackendReceive, BackendReturnLayout,
    BackendSemanticInputLayout, BackendStep, BackendTail, BackendValueLayout, CallEdge, CallTarget, ClosureCallEdge,
    DirectCallEdge, DispatchCallArm, DispatchCallEdge, ExecutableDispatch, MaterializedCallEdge,
    MaterializedExecutable,
};
pub(crate) use artifact::{NativeBody, NativeProgram};
pub use body::{
    BodyState, CallSiteId, CaptureOwner, ControlDestination, ControlDispatch, ControlEntryId, ControlEntryOrigin,
    DispatchBindings, EntryCapture, LoweredBitField, LoweredBitFieldSpec, LoweredBitSize, LoweredBody, LoweredBodyMap,
    LoweredClause, LoweredEntry, LoweredExtern, LoweredReceive, LoweredStep, LoweredTail, ReceiveAfter, ValueId,
};
pub(crate) use canon::function_label;
pub use cli::run as run_cli;
pub use code::{CodeMap, CodeState, QuotedCodeSource, SourceOwner};
pub(crate) use compiler::BackendRequestEvent;
pub use compiler::{CodeSubmission, Compiler2, RootSubmission, RunFailure};
pub use contract::{FunctionContract, FunctionContractMap};
pub(crate) use drive::JobEffects;
#[cfg(test)]
mod env_projection_test;
#[cfg(test)]
mod macro_product_test;
pub use drive::{DependencyKey, FactKey, Job, ProductAddress, TransportLayoutPart, WorkGraph};
pub use frontdoor::{FrontDoorError, parse_quoted_program};
pub use identity::{
    ActivationKey, CycleSeat, ExecutableKey, ExecutableNeed, FunctionBody, FunctionId, FunctionMap, FunctionRef,
    FunctionSource, FunctionState, KeySlot, ModuleId, ModuleMap, ModuleSource, ModuleSourceKind, ModuleState,
    NotedTypeDecl, RootEntry, RootId, RootKind, RootMap, TypeName,
};
pub use jobs::WalkOutcome;
pub(crate) use keying::InputDemand;
pub use module_interface::{
    InterfaceCallableKind, InterfaceExpectation, InterfaceRequester, ModuleInterface, ModuleInterfaceCallable,
    ReadyOrPending,
};
pub use namespace::{BindingId, Namespace, NamespaceStore, NamespaceSymbol};
pub(crate) use product_drive::{DriveCpu, FailedUnsettled};
pub(crate) use pull::{ProductKey, ProductScope, PullSession};
pub use reach::{CallChain, ReachSeed};
pub use scope::ScopeSnapshot;
pub use semantic::{
    ActivationAnalysis, ActivationMap, ActivationSlot, CallSiteAnswer, CallSiteKey, CallSiteMap, CallSiteSummary,
    CallTargetSummary, CallableDemand, CallableFlowFact, CallableSurface, ContributionMap, ContributionReplace,
    EntryReachability, ExecutableRuntimeDemand, NoReturnWhy, PathResult, RuntimeDemand, SelectedCallee, ShapeDemand,
    UndefinedFunction, UnknownWhy,
};
pub(crate) use semantic::{CallableConstructionKey, CallableConstructionTargetsKey};
pub use source::{
    Horizon, QuotedAstNode, QuotedSourceBuilder, QuotedSourceCursor, QuotedSourceError, QuotedSourceHeap,
    QuotedSourceKey, QuotedSourceMetadata, QuotedSourceRoot,
};
pub(crate) use type_equations::ActivationEquations;
pub(crate) use types::TyCanon;
pub use types::{
    BuiltinOpaque, CallableClause, CallableValueKind, ClosureLitInfo, ClosureTarget, LaneVariant, MapKey, Sigma, Ty,
    TypeVarId, Types,
};
pub use work_start::{JobStartCause, WorkLedger, WorkStartReason, WorkStartTally};
pub use world::World;
pub(crate) use world::{JobCompletion, JobRetirement, RetirementGround};

#[cfg(test)]
#[path = "../../crates/fz-types/tests/support/allocation_probe.rs"]
pub(crate) mod allocation_probe;
#[cfg(test)]
mod artifact_test;
#[cfg(test)]
mod binary_key_literal_test;
#[cfg(test)]
mod bitstring_pattern_narrowing_test;
#[cfg(test)]
mod case_tuple_narrowing_test;
#[cfg(test)]
mod closure_denotation_test;
#[cfg(test)]
mod code_test;
#[cfg(test)]
mod compiler2_test;
#[cfg(test)]
mod contract_test;
#[cfg(test)]
mod drive_harness;
#[cfg(test)]
mod drive_harness_test;
#[cfg(test)]
mod drive_test;
#[cfg(test)]
mod elixir_surface_fixtures_test;
#[cfg(test)]
mod equality_narrowing_test;
#[cfg(test)]
mod extern_entry_dispatch_test;
#[cfg(test)]
mod failed_match_narrowing_test;
#[cfg(test)]
mod fixture_contract_harness_test;
#[cfg(test)]
mod fixture_facts;
#[cfg(test)]
mod frontdoor_test;
#[cfg(test)]
mod gated_job_starts_test;
#[cfg(test)]
mod group_conclusion_test;
#[cfg(test)]
mod guard_equality_narrowing_test;
#[cfg(test)]
mod guard_integer_set_test;
#[cfg(test)]
mod guard_membership_test;
#[cfg(test)]
mod guard_type_fold_test;
#[cfg(test)]
mod guard_union_narrowing_test;
#[cfg(test)]
mod input_demand_answers_test;
#[cfg(test)]
mod kernel_imports_test;
#[cfg(test)]
mod list_reuse_test;
#[cfg(test)]
mod map_entry_types_test;
#[cfg(test)]
mod map_key_decision_test;
#[cfg(test)]
mod map_key_literal_test;
#[cfg(test)]
mod map_literal_type_test;
#[cfg(test)]
mod map_value_lookup_test;
#[cfg(test)]
mod namespace_test;
#[cfg(test)]
mod native_inventory_test;
#[cfg(test)]
mod quoted_function_test;
#[cfg(test)]
mod quoted_surface_test;
#[cfg(test)]
mod resolve_test;
#[cfg(test)]
mod runtime_demand_answers_test;
#[cfg(test)]
mod scope_test;
#[cfg(test)]
mod semantic_analysis_test;
#[cfg(test)]
mod source_test;
#[cfg(test)]
mod struct_type_test;
#[cfg(test)]
mod telemetry_dump_test;
#[cfg(test)]
mod transport_contract_test;
#[cfg(test)]
mod transport_test;
#[cfg(test)]
mod type_equations_test;
#[cfg(test)]
mod type_expr_test;
#[cfg(test)]
mod work_start_reason_test;
#[cfg(test)]
mod world_test;

#[cfg(test)]
mod type_world_test;
