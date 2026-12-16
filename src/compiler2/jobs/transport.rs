use crate::fast_hash::HashMap;
use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::super::artifact::{AbiValueRepr, ClosureCallEdge};
use super::super::body::{CallSiteId, ControlDestination, ControlEntryId, LoweredBody, LoweredTail, ValueId};
use super::super::drive::FactKey;
use super::super::executable_facts::{ExecutableFacts, LocalCallableProducer, TransportOrigin as TransportSource};
use super::super::identity::{ActivationKey, ExecutableKey, ExecutableNeed, FunctionId, KeySlot, RootId};
use super::super::incoming_inputs::InputSlot;
use super::super::pull::{
    ProductKey, ProductReadContext, ProductValue, PullOutcome, PullWait, TransportCarrier, TransportLayout,
};
use super::super::semantic::{
    CallSiteSummary, CallTargetSummary, CallableDemand, CallableFlowFact, CallableSurface, CallableTarget,
    ExecutableRuntimeDemand, RuntimeDemand, SelectedCallee, ShapeDemand, TUPLE_LANE_BUDGET,
};
use super::super::transport::{
    BoundaryDescr, BoundaryFacts, BoundaryId, CallableConstructionCapture, CallableConstructionFact,
    CallableConstructionMember, CallableConstructionOwner, CallableDescr, CallableDirectEdge, CallableFacts,
    CallableId, ExecutableSymbol, ShapeDescr, ShapeId, TransportPosition,
};
use super::super::types::{LaneUnion, LaneVariant, Ty, Types};
use super::super::world::World;
use super::transport_layouts::{ExecutableLayouts, fact_layouts, layout_fact};
use crate::fz_ir::CalleeCheck;
use fz_engine::FactUse;
use fz_engine::SemanticOrd;

#[derive(Debug, Clone, PartialEq, Eq)]
struct CallableFactsDraft {
    resolutions: Vec<ExecutableSymbol>,
    direct_surfaces: Vec<Box<[ShapeId]>>,
    direct_edges: Vec<CallableDirectEdge>,
    boundary_ids: Vec<BoundaryId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct BoundaryFactsDraft {
    publications: Vec<TransportPosition>,
    resolutions: Vec<ExecutableSymbol>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct TransportFactsBuilder {
    callables: HashMap<CallableId, CallableFactsDraft>,
    boundaries: HashMap<BoundaryId, BoundaryFactsDraft>,
}

impl TransportFactsBuilder {
    fn merge_owner(&mut self, owner: &CallableConstructionOwner) {
        for (callable, facts) in &owner.callable_facts {
            self.record_callable(
                *callable,
                &facts.resolutions,
                &facts.direct_surfaces,
                &facts.direct_edges,
                &facts.boundary_ids,
            );
        }
        for (boundary, facts) in &owner.boundary_facts {
            for publication in facts.publications.iter().cloned() {
                self.record_boundary(*boundary, publication);
            }
            self.record_boundary_resolutions(*boundary, &facts.resolutions);
        }
    }

    fn record_callable(
        &mut self,
        callable: CallableId,
        resolutions: &[ExecutableSymbol],
        direct_surfaces: &[Box<[ShapeId]>],
        direct_edges: &[CallableDirectEdge],
        boundary_ids: &[BoundaryId],
    ) {
        let entry = self.callables.entry(callable).or_insert_with(|| CallableFactsDraft {
            resolutions: Vec::new(),
            direct_surfaces: Vec::new(),
            direct_edges: Vec::new(),
            boundary_ids: Vec::new(),
        });
        extend_unique(&mut entry.resolutions, resolutions);
        extend_unique(&mut entry.direct_surfaces, direct_surfaces);
        extend_unique(&mut entry.direct_edges, direct_edges);
        extend_unique(&mut entry.boundary_ids, boundary_ids);
    }

    fn record_boundary(&mut self, boundary: BoundaryId, publication: TransportPosition) {
        let entry = self.boundaries.entry(boundary).or_insert_with(|| BoundaryFactsDraft {
            publications: Vec::new(),
            resolutions: Vec::new(),
        });
        if !entry.publications.contains(&publication) {
            entry.publications.push(publication);
        }
    }

    fn record_boundary_resolutions<'a>(
        &mut self,
        boundary: BoundaryId,
        resolutions: impl IntoIterator<Item = &'a ExecutableSymbol>,
    ) {
        let entry = self.boundaries.entry(boundary).or_insert_with(|| BoundaryFactsDraft {
            publications: Vec::new(),
            resolutions: Vec::new(),
        });
        extend_unique(&mut entry.resolutions, resolutions);
    }

    /// Fold another fact set into this one. The fact builder is an additive,
    /// idempotent monoid -- every `record_*` only ever unions entries in -- so
    /// committing a speculatively-explored subtree is `self ∪ delta`, never a
    /// structural overwrite. This is what replaces the old "snapshot the whole
    /// builder, then `*facts = staged` or drop it" rollback: a dead branch is
    /// discarded by simply not merging its delta. Taken by reference so a cached
    /// delta can be re-merged on every memo hit without being consumed.
    fn merge(&mut self, other: &TransportFactsBuilder) {
        for (callable, draft) in &other.callables {
            self.record_callable(
                *callable,
                &draft.resolutions,
                &draft.direct_surfaces,
                &draft.direct_edges,
                &draft.boundary_ids,
            );
        }
        for (boundary, draft) in &other.boundaries {
            for publication in &draft.publications {
                self.record_boundary(*boundary, publication.clone());
            }
            self.record_boundary_resolutions(*boundary, &draft.resolutions);
        }
    }

    fn finish(self, types: &Types) -> (HashMap<CallableId, CallableFacts>, HashMap<BoundaryId, BoundaryFacts>) {
        let callables = self
            .callables
            .into_iter()
            .map(|(id, mut draft)| {
                draft.resolutions.sort_by(|left, right| left.semantic_cmp(right, types));
                draft.direct_surfaces.sort_by(|left, right| {
                    left.iter()
                        .map(|shape| shape.as_u32())
                        .cmp(right.iter().map(|shape| shape.as_u32()))
                });
                draft
                    .direct_edges
                    .sort_by(|left, right| compare_callable_direct_edges(left, right, types));
                draft.boundary_ids.sort_by_key(|boundary| boundary.as_u32());
                (
                    id,
                    CallableFacts {
                        resolutions: draft.resolutions.into_boxed_slice(),
                        direct_surfaces: draft.direct_surfaces.into_boxed_slice(),
                        direct_edges: draft.direct_edges.into_boxed_slice(),
                        boundary_ids: draft.boundary_ids.into_boxed_slice(),
                    },
                )
            })
            .collect();
        let boundaries = self
            .boundaries
            .into_iter()
            .map(|(id, mut draft)| {
                draft
                    .publications
                    .sort_by(|left, right| left.semantic_cmp(right, types));
                draft.resolutions.sort_by(|left, right| left.semantic_cmp(right, types));
                (
                    id,
                    BoundaryFacts {
                        publications: draft.publications.into_boxed_slice(),
                        resolutions: draft.resolutions.into_boxed_slice(),
                    },
                )
            })
            .collect();
        (callables, boundaries)
    }
}

pub(crate) fn produce_callable_construction_product(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    context: &mut ProductReadContext<'_>,
    position: &TransportPosition,
) -> PullOutcome {
    let executable = executable_key_for_transport_position(
        context.session().root().expect("transport products are root-scoped"),
        position,
    );
    let facts = context.read_executable_facts(world, &executable);
    let runtime = context.read_runtime_demand_fact(world, &executable);
    let mut waits = Vec::new();
    if facts.is_none() {
        waits.push(PullWait::Fact(FactUse::settled(FactKey::ExecutableFacts(
            executable.clone(),
        ))));
    }
    if runtime.is_none() {
        waits.push(PullWait::Fact(FactUse::settled(FactKey::RuntimeDemand(
            executable.clone(),
        ))));
    }
    if !waits.is_empty() {
        return PullOutcome::Waiting(waits);
    }
    let facts = facts.expect("executable-facts wait should have been satisfied");
    let runtime = runtime.expect("runtime-demand wait should have been satisfied");
    let Some((value, producer, flow)) = local_callable_construction(&facts, &runtime, position) else {
        return produce_generic_callable_owner(world, tel, context, &executable, facts.as_ref(), &runtime, position);
    };
    match produce_local_callable_construction(world, context, &executable, facts.as_ref(), value, producer, flow) {
        Ok(answer) => PullOutcome::Produced(ProductValue::CallableConstruction(Rc::new(answer))),
        Err(wait) => PullOutcome::Waiting(vec![wait]),
    }
}

/// The settled layout at `position`, read from the fact that holds it.
fn settled_position_layout(
    world: &World,
    executable: &ExecutableKey,
    position: &TransportPosition,
) -> Option<TransportLayout> {
    let fact = layout_fact(executable, position);
    fact_layouts(world, &fact)?.layout_at(position)
}

/// The layout at `position`, which `executable` owns, or the wait for the fact
/// that holds it.
fn read_position_layout(
    world: &World,
    context: &mut ProductReadContext<'_>,
    executable: &ExecutableKey,
    position: &TransportPosition,
) -> Result<TransportLayout, PullWait> {
    let fact = FactUse::settled(layout_fact(executable, position));
    if !context.read_fact(world, fact.clone()) {
        return Err(PullWait::Fact(fact));
    }
    Ok(fact_layouts(world, fact.fact())
        .and_then(|layouts| layouts.layout_at(position))
        .unwrap_or_else(|| panic!("the transport fact of {executable:?} publishes {position:?}")))
}

pub(crate) fn local_callable_construction<'a>(
    facts: &'a ExecutableFacts,
    runtime: &'a ExecutableRuntimeDemand,
    position: &TransportPosition,
) -> Option<(ValueId, &'a LocalCallableProducer, &'a CallableFlowFact)> {
    let TransportPosition::Value { value, .. } = position else {
        return None;
    };
    let TransportSource::CallableValue(producer) = facts.value_origin(*value)? else {
        return None;
    };
    Some((*value, producer, runtime.callable_flows.get(value)?))
}

fn produce_generic_callable_owner(
    world: &mut World,
    tel: &impl crate::telemetry::Telemetry,
    context: &mut ProductReadContext<'_>,
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
    runtime: &ExecutableRuntimeDemand,
    position: &TransportPosition,
) -> PullOutcome {
    let mut waits = Vec::new();
    if let TransportPosition::ExecutableInput { semantic_index, .. } = position
        && runtime
            .input_demands
            .get(*semantic_index)
            .is_some_and(demand_contains_callable)
    {
        let fact = FactUse::settled(FactKey::IncomingInputSlot(InputSlot {
            executable: executable.clone(),
            semantic_index: *semantic_index,
        }));
        if !context.read_fact(world, fact.clone()) {
            waits.push(PullWait::Fact(fact));
        }
    }
    let layout = match read_position_layout(world, context, executable, position) {
        Ok(layout) => Some(layout),
        Err(wait) => {
            waits.push(wait);
            None
        }
    };
    if !waits.is_empty() {
        return PullOutcome::Waiting(waits);
    }
    let layout = layout.expect("layout wait must be satisfied");
    if matches!(world.shape(layout.structural), ShapeDescr::Nothing) {
        return PullOutcome::Produced(ProductValue::CallableConstruction(Rc::new(CallableConstructionOwner {
            layout,
            construction: None,
            callable_facts: HashMap::default(),
            boundary_facts: HashMap::default(),
        })));
    }
    if let Some(fact) = generic_owner_ty_fact(executable, position) {
        let fact = FactUse::settled(fact);
        if !context.read_fact(world, fact.clone()) {
            return PullOutcome::wait_on_fact(fact);
        }
    }
    let (ty, demand) = owner_ty_and_demand(world, executable, facts, runtime, position);
    let mut source_positions = Vec::new();
    if demand_contains_callable(&demand) {
        match position {
            TransportPosition::ExecutableInput { semantic_index, .. } => {
                let slot = InputSlot {
                    executable: executable.clone(),
                    semantic_index: *semantic_index,
                };
                let sources = world
                    .incoming_input_sources(&slot)
                    .expect("settled input slot has an authoritative answer");
                source_positions.extend(sources.iter().map(|source| TransportPosition::Value {
                    executable: ExecutableSymbol::new(&source.producer),
                    value: source.value,
                }));
            }
            TransportPosition::Value { value, .. } => {
                if let Some(origin) = facts.value_origin(*value)
                    && !append_origin_children(executable, position.executable(), facts, origin, &mut source_positions)
                {
                    source_positions.clear();
                }
            }
            TransportPosition::ExecutableReturn { .. } => {
                for origin in facts.return_origins() {
                    if !append_origin_children(executable, position.executable(), facts, origin, &mut source_positions)
                    {
                        source_positions.clear();
                        break;
                    }
                }
            }
            TransportPosition::CallArg {
                callsite,
                semantic_index,
                ..
            } => {
                if let Some(arg) = facts
                    .body()
                    .call_args(*callsite)
                    .and_then(|args| args.get(*semantic_index))
                {
                    source_positions.push(TransportPosition::Value {
                        executable: position.executable().clone(),
                        value: arg.value,
                    });
                }
            }
            TransportPosition::ReturnPayload { callsite, .. } => {
                if facts.callsite_return_origin(*callsite).is_none_or(|origin| {
                    !append_origin_children(executable, position.executable(), facts, &origin, &mut source_positions)
                }) {
                    source_positions.clear();
                }
            }
            TransportPosition::EntryCapture {
                entry, capture_index, ..
            } => {
                let LoweredBody::Clauses { entries, .. } = facts.body();
                if let Some(capture) = entries
                    .get(entry.as_u32() as usize)
                    .and_then(|entry| entry.captures.get(*capture_index))
                {
                    source_positions.push(TransportPosition::Value {
                        executable: position.executable().clone(),
                        value: *capture,
                    });
                }
            }
            TransportPosition::ResumePayload { entry, .. } => {
                if !append_origin_children(
                    executable,
                    position.executable(),
                    facts,
                    resume_payload_origin(facts, *entry),
                    &mut source_positions,
                ) {
                    source_positions.clear();
                }
            }
        }
    }
    let mut builder = TransportFactsBuilder::default();
    record_generic_owner_facts(world, &mut builder, layout.structural, ty, &demand, position);
    let current = ProductKey::CallableConstruction(position.clone());
    for source in &source_positions {
        let key = ProductKey::CallableConstruction(source.clone());
        let members = match context.read_recursive_product(tel, &key, &current, world.types()) {
            super::super::pull::RecursiveProductRead::Ready(ProductValue::CallableConstruction(owner)) => {
                builder.merge_owner(owner);
                continue;
            }
            super::super::pull::RecursiveProductRead::Ready(value) => {
                panic!("callable construction produced unexpected value {value:?}")
            }
            super::super::pull::RecursiveProductRead::Waiting => return PullOutcome::wait_on_product(key),
            super::super::pull::RecursiveProductRead::Group(members) => members,
        };
        let mut evidence = TransportFactsBuilder::default();
        evidence.merge(&builder);
        for owner in context.recursive_group_callable_owners(&current, &members, world.types()) {
            evidence.merge_owner(&owner);
        }
        let values = members
            .iter()
            .map(|member| project_group_member_owner(world, context, &evidence, member))
            .collect();
        let value = context.stage_recursive_group(&current, &members, values);
        return PullOutcome::Produced(value);
    }
    PullOutcome::Produced(ProductValue::CallableConstruction(Rc::new(project_owner_answer(
        world, &builder, layout, ty, &demand, position,
    ))))
}

/// One recursive-group member's own answer: the evidence the cycle forces the
/// members to share, projected through THIS member's layout, analyzed type and
/// demand. Sharing the evidence is what the knot is for; sharing the projection
/// is not -- each member publishes only the facts its own position can carry,
/// so which member's job resolves the group cannot change what any of them say.
fn project_group_member_owner(
    world: &mut World,
    context: &ProductReadContext<'_>,
    evidence: &TransportFactsBuilder,
    member: &ProductKey,
) -> ProductValue {
    let ProductKey::CallableConstruction(position) = member else {
        unreachable!("a callable-construction group holds only callable-construction members")
    };
    let executable = executable_key_for_transport_position(
        context.session().root().expect("transport products are root-scoped"),
        position,
    );
    let layout = settled_position_layout(world, &executable, position)
        .expect("callable owner group member must have a settled transport layout");
    let facts = world
        .executable_facts(&executable)
        .cloned()
        .expect("callable owner group member must have settled executable facts");
    let runtime = world
        .runtime_demand(&executable)
        .cloned()
        .expect("callable owner group member must have a settled runtime demand");
    let (ty, demand) = owner_ty_and_demand(world, &executable, &facts, &runtime, position);
    ProductValue::CallableConstruction(Rc::new(project_owner_answer(
        world, evidence, layout, ty, &demand, position,
    )))
}

/// The answer one position publishes: its evidence projected through the
/// position's OWN layout, analyzed type and demand. Cycle or no cycle, the same
/// derivation -- an owner says only what its own position can carry.
/// Source and destination descriptors may differ: exact target evidence follows
/// typed activation demand, not equality of their physical callable layouts.
fn project_owner_answer(
    world: &mut World,
    evidence: &TransportFactsBuilder,
    layout: TransportLayout,
    ty: Ty,
    demand: &RuntimeDemand,
    position: &TransportPosition,
) -> CallableConstructionOwner {
    let projected = project_generic_owner_facts(world, evidence, layout.structural, ty, demand, position);
    let (callable_facts, boundary_facts) = projected.finish(world.types());
    CallableConstructionOwner {
        layout,
        construction: None,
        callable_facts,
        boundary_facts,
    }
}

/// The settled fact a generic callable-owner position reads its analyzed type
/// out of, if any. The owner's own job settles it here; a group member's job
/// already settled its own, so the group resolution reads members' types
/// without re-subscribing.
fn generic_owner_ty_fact(executable: &ExecutableKey, position: &TransportPosition) -> Option<FactKey> {
    match position {
        TransportPosition::ExecutableInput { .. } => Some(FactKey::ActivationInputs(executable.activation.clone())),
        TransportPosition::ExecutableReturn { .. } | TransportPosition::ReturnPayload { .. } => {
            Some(FactKey::ReturnType(executable.activation.clone()))
        }
        TransportPosition::Value { .. }
        | TransportPosition::CallArg { .. }
        | TransportPosition::EntryCapture { .. }
        | TransportPosition::ResumePayload { .. } => None,
    }
}

/// The column type of an executable's input, read from the joined input
/// evidence when it exists and from the activation key otherwise. The input
/// an executable takes beyond its activation's is a destination. `None` where
/// neither has a type: no rows yet, and a slot the key's cycle supplies.
pub(super) fn joined_input_ty(world: &mut World, executable: &ExecutableKey, index: usize) -> Option<Ty> {
    if index >= executable.activation.input_len(world.types()) && executable.need.extra_inputs() > 0 {
        return Some(world.types_mut().destination());
    }
    match world.activation_inputs_joined(&executable.activation) {
        Some(joined) => joined.get(index).copied(),
        None => match executable.activation.slot(world.types(), index) {
            KeySlot::Type(ty) => Some(ty),
            KeySlot::Supplied => None,
        },
    }
}

/// The analyzed type a position's layout is derived for, or `None` when the
/// position has none to speak of: a return whose activation has no return type
/// yet, an entry capture the entry does not have. Layout derivation and the
/// callable-construction owners read the type from here, so a position's owner
/// is described by the same type its layout was derived from.
pub(super) fn position_ty(
    world: &mut World,
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
    position: &TransportPosition,
) -> Option<Ty> {
    let value_ty = |world: &mut World, value: &ValueId| {
        facts
            .analysis()
            .value_types
            .get(value)
            .copied()
            .unwrap_or_else(|| world.types_mut().any())
    };
    match position {
        TransportPosition::ExecutableInput { semantic_index, .. } => {
            joined_input_ty(world, executable, *semantic_index)
        }
        TransportPosition::Value { value, .. } => Some(value_ty(world, value)),
        TransportPosition::CallArg {
            callsite,
            semantic_index,
            ..
        } => {
            let arg = facts
                .body()
                .call_args(*callsite)
                .and_then(|args| args.get(*semantic_index));
            Some(match arg {
                Some(arg) => value_ty(world, &arg.value),
                None => world.types_mut().any(),
            })
        }
        // The payload is the CALLSITE RESULT's contract. A tail-positioned
        // call's result IS the caller's return, so those alias (the guarded arm below); a delivered
        // result has its own value, whose type and demand are the contract --
        // a discarded result carries no demand and publishes no lanes, the
        // same zero its callee-side boundary derives, unless the call crosses
        // the boxed apply seam, whose recipe always makes room for the one
        // word the wrapper hands back. Deriving the delivered case from the
        // caller's OWN return instead compiled the two halves of one calling
        // convention against different lane counts.
        TransportPosition::ExecutableReturn { .. } => world.project_activation_return(&executable.activation),
        TransportPosition::ReturnPayload { .. } if position_aliases_caller_return(facts, position) => {
            world.project_activation_return(&executable.activation)
        }
        TransportPosition::ReturnPayload { callsite, .. } => {
            let (value, _) = callsite_result(facts.body(), *callsite)?;
            Some(value_ty(world, &value))
        }
        TransportPosition::EntryCapture {
            entry, capture_index, ..
        } => {
            let capture = entry_capture_value(facts, *entry, *capture_index)?;
            Some(entry_capture_ty(executable, facts, capture))
        }
        TransportPosition::ResumePayload { entry, .. } => {
            Some(resume_payload_ty(world.types(), executable, facts, *entry))
        }
    }
}

/// What the executable's runtime demand asks of the layout at `position`.
///
/// The demand maps are sparse: a value, argument or capture nobody reads has no
/// entry, which is the ignore demand (a tuple demand drops its trailing ignored
/// fields the same way). Only an input's demand is dense, one per input, and
/// the position names an input of its own executable.
pub(super) fn position_demand<'a>(
    facts: &ExecutableFacts,
    runtime: &'a ExecutableRuntimeDemand,
    position: &TransportPosition,
) -> Cow<'a, RuntimeDemand> {
    let found = match position {
        TransportPosition::ExecutableInput { semantic_index, .. } => Some(
            runtime
                .input_demands
                .get(*semantic_index)
                .expect("an input position names an input of its executable"),
        ),
        TransportPosition::ExecutableReturn { .. } => Some(&runtime.return_demand),
        TransportPosition::Value { value, .. } => runtime.value_demands.get(value),
        TransportPosition::CallArg {
            callsite,
            semantic_index,
            ..
        } => runtime
            .call_arg_demands
            .get(callsite)
            .and_then(|demands| demands.get(*semantic_index))
            .or_else(|| {
                let arg = facts.body().call_args(*callsite)?.get(*semantic_index)?;
                runtime.value_demands.get(&arg.value)
            }),
        TransportPosition::ReturnPayload { callsite, .. } => match callsite_result(facts.body(), *callsite) {
            Some((value, false)) => runtime.value_demands.get(&value),
            _ => Some(&runtime.return_demand),
        },
        TransportPosition::EntryCapture {
            entry, capture_index, ..
        } => runtime
            .entry_capture_demands
            .get(entry)
            .and_then(|demands| demands.get(*capture_index)),
        TransportPosition::ResumePayload { entry, .. } => {
            runtime.value_demands.get(&resume_payload_value(facts, *entry))
        }
    };
    found.map(Cow::Borrowed).unwrap_or_default()
}

/// The type and demand a callable-construction owner's facts are projected
/// through: the ones the position's own layout was derived from.
fn owner_ty_and_demand<'a>(
    world: &mut World,
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
    runtime: &'a ExecutableRuntimeDemand,
    position: &TransportPosition,
) -> (Ty, Cow<'a, RuntimeDemand>) {
    let ty = position_ty(world, executable, facts, position)
        .expect("a position with no type has the bottom layout, which returns before an owner is derived");
    (ty, position_demand(facts, runtime, position))
}

fn demand_contains_callable(demand: &RuntimeDemand) -> bool {
    demand.is_callable()
        || match &demand.shape {
            ShapeDemand::TupleFields(fields) => fields.iter().any(demand_contains_callable),
            ShapeDemand::Ignore | ShapeDemand::Whole | ShapeDemand::Matched | ShapeDemand::Projected(_) => false,
        }
}

fn project_generic_owner_facts(
    world: &mut World,
    source: &TransportFactsBuilder,
    shape: ShapeId,
    ty: Ty,
    demand: &RuntimeDemand,
    publication: &TransportPosition,
) -> TransportFactsBuilder {
    let mut projected = TransportFactsBuilder::default();
    project_generic_owner_node(world, source, &mut projected, shape, ty, demand, publication);
    projected
}

fn project_generic_owner_node(
    world: &mut World,
    source: &TransportFactsBuilder,
    projected: &mut TransportFactsBuilder,
    shape: ShapeId,
    ty: Ty,
    demand: &RuntimeDemand,
    publication: &TransportPosition,
) {
    match world.shape(shape) {
        &ShapeDescr::Callable(callable) => {
            record_generic_owner_facts(world, projected, shape, ty, demand, publication);
            if let Some(draft) = projected.callables.get_mut(&callable) {
                extend_unique(
                    &mut draft.resolutions,
                    exact_demand_resolution_symbols(source, demand, None),
                );
            }
            if world.callable(callable).function.is_some()
                && demand.callable.is_first_class()
                && let Some(owner) = source.callables.get(&callable)
            {
                let draft = projected
                    .callables
                    .get_mut(&callable)
                    .expect("the position published its callable");
                extend_unique(&mut draft.boundary_ids, &owner.boundary_ids);
                for boundary in &owner.boundary_ids {
                    if let Some(facts) = source.boundaries.get(boundary) {
                        projected.record_boundary_resolutions(*boundary, &facts.resolutions);
                    }
                    projected.record_boundary(*boundary, publication.clone());
                }
            }
            for (index, surface) in demand.callable.surface_refs().into_iter().enumerate() {
                let Some(&boundary) = projected
                    .callables
                    .get(&callable)
                    .and_then(|draft| draft.boundary_ids.get(index))
                else {
                    break;
                };
                projected.record_boundary_resolutions(
                    boundary,
                    exact_demand_resolution_symbols(source, demand, Some(surface)),
                );
            }
        }
        ShapeDescr::Tuple(fields) | ShapeDescr::Union { fields, .. } => {
            let arity = fields.len();
            let ShapeDemand::TupleFields(field_demands) = &demand.shape else {
                return;
            };
            let field_tys = laned_field_tys(world, ty).unwrap_or_else(|| vec![world.types_mut().any(); arity]);
            for (index, (field_ty, field_demand)) in field_tys.into_iter().zip(field_demands).enumerate() {
                let field = tuple_field(world, shape, index);
                project_generic_owner_node(
                    world,
                    source,
                    projected,
                    field.structural,
                    field_ty,
                    field_demand,
                    publication,
                );
            }
        }
        ShapeDescr::Nothing | ShapeDescr::Lane(_) | ShapeDescr::Cursor { .. } => {}
    }
}

fn exact_demand_resolution_symbols<'a>(
    source: &'a TransportFactsBuilder,
    demand: &RuntimeDemand,
    surface: Option<&CallableSurface>,
) -> Vec<&'a ExecutableSymbol> {
    let mut resolutions = Vec::new();
    for target in demand
        .callable
        .targets
        .iter()
        .filter(|target| surface.is_none_or(|surface| target.surface == *surface))
    {
        for resolution in source
            .callables
            .values()
            .flat_map(|draft| draft.resolutions.iter())
            .filter(|resolution| {
                resolution.activation.function == target.activation.function
                    && resolution.activation.arrow == target.activation.arrow
                    && resolution.activation.seat == target.activation.seat
            })
        {
            if !resolutions.contains(&resolution) {
                resolutions.push(resolution);
            }
        }
    }
    resolutions
}

fn record_generic_owner_facts(
    world: &mut World,
    facts: &mut TransportFactsBuilder,
    shape: ShapeId,
    ty: Ty,
    demand: &RuntimeDemand,
    publication: &TransportPosition,
) {
    match world.shape(shape) {
        &ShapeDescr::Callable(callable) => {
            let surfaces = &demand.callable.surfaces();
            let surface_layouts = surface_layouts(world, surfaces);
            let surface_shapes = surface_shapes_from_layouts(&surface_layouts);
            let boundary_ids = if demand.callable.is_first_class() && !surfaces.is_empty() {
                publish_boundaries_for_callable(
                    world,
                    facts,
                    callable,
                    surfaces,
                    &surface_layouts,
                    ty,
                    &vec![Vec::new(); surfaces.len()],
                    Some(publication.clone()),
                )
                .into_values()
                .collect()
            } else {
                Vec::new()
            };
            facts.record_callable(callable, &[], &surface_shapes, &[], &boundary_ids);
        }
        ShapeDescr::Tuple(fields) | ShapeDescr::Union { fields, .. } => {
            let arity = fields.len();
            let ShapeDemand::TupleFields(field_demands) = &demand.shape else {
                return;
            };
            let field_tys = laned_field_tys(world, ty).unwrap_or_else(|| vec![world.types_mut().any(); arity]);
            for (index, (field_ty, field_demand)) in field_tys.into_iter().zip(field_demands).enumerate() {
                let field = tuple_field(world, shape, index);
                record_generic_owner_facts(world, facts, field.structural, field_ty, field_demand, publication);
            }
        }
        ShapeDescr::Nothing | ShapeDescr::Lane(_) | ShapeDescr::Cursor { .. } => {}
    }
}

/// Whether this layout carries its value as ONE public word: a pointer, and
/// nothing structural beside it.
///
/// An explicit `ValueRef` carrier is that word by definition. So is a bare
/// structural lane holding a callable, because a callable has no raw form --
/// its single lane IS the closure pointer. Either way the caller holds a
/// pointer it cannot take apart, so a callable arriving this way is called
/// through the apply seam.
///
/// A callable that travels DECOMPOSED is not a public word however wide it is:
/// a direct callable whose one capture happens to be boxed still hands the
/// caller that capture, not a closure pointer. So the question is asked of the
/// carrier and of a bare lane, and the lane's form comes from the ABI's own
/// rule.
///
/// The `&mut` is that rule's: `AbiValueRepr::for_ty` interns the atom type to
/// ask whether a lane is one. Interning it once at world construction would
/// let both take `&World`, but it would also move every type minted after it,
/// which is a large change of ids for a smaller change of signature.
fn layout_is_one_public_word(world: &mut World, layout: TransportLayout) -> bool {
    if layout.carrier.is_value_ref() {
        return true;
    }
    let ShapeDescr::Lane(lane) = world.shape(layout.structural) else {
        return false;
    };
    let ty = world.lane(*lane).ty;
    AbiValueRepr::for_ty(world, ty) == AbiValueRepr::ValueRef
}

/// Whether a caller holding `callee` can invoke `target` directly, rather than
/// through the boxed apply seam: it must be able to supply every capture input
/// the target declares.
///
/// The caller supplies captures out of the lanes it holds. A public word holds
/// none -- only the seam opens it. An uncarried callable naming the target
/// holds one layout per capture that target declares, so counting them answers
/// whether the caller can fill every one. Three places build a descriptor that
/// names a function, and each keeps that one-to-one:
///
/// - `direct_callable_descr` reads the target's own
///   `TransportPosition::ExecutableInput` capture positions, in order;
/// - `produce_local_callable_construction` reads the producing lambda's own
///   capture value positions, and a lambda's captures are exactly its
///   activation's capture inputs, in the same order;
/// - `combine_callable_requirements` keeps the function of the descriptor it
///   combines into and refuses two whose capture-layout lengths differ, so
///   combining moves neither.
///
/// The layouts themselves are not compared here. The target's capture input
/// positions are another executable's transport products, and the artifact
/// layer that mints the edge holds only its own; reading them would make the
/// question a product read at a layer that does none.
///
/// A callable naming a DIFFERENT function carries another function's
/// environment and is never direct to this target. Any other uncarried value
/// holds no captures, which is all a target that declares none asks for.
///
/// This is the single authority. `closure_call_form` mints the recorded call
/// form from it, the closure-call return claim grounds on it, and the native
/// and interpreter lowerings emit the captures that one answer promised.
fn callee_supplies_target_captures(world: &mut World, callee: TransportLayout, target: &ActivationKey) -> bool {
    if layout_is_one_public_word(world, callee) {
        return false;
    }
    let held = match world.shape(callee.structural) {
        ShapeDescr::Callable(callable) => {
            let descr = world.callable(*callable);
            match descr.function {
                Some(function) if function != target.function => return false,
                _ => descr.capture_layouts.len(),
            }
        }
        ShapeDescr::Nothing
        | ShapeDescr::Lane(_)
        | ShapeDescr::Tuple(_)
        | ShapeDescr::Union { .. }
        | ShapeDescr::Cursor { .. } => 0,
    };
    held == world.activation_capture_count(target)
}

/// Which of the three call forms this closure callsite has, from the callee's
/// positioned layout and what the callsite summary names.
///
/// This is the whole decision, made once. A caller that can supply the one
/// target's captures calls it directly; a caller holding one public word calls
/// through the boxed apply seam; a callee that is neither -- no captures to
/// hand over and no word to call through -- reaches nothing, and only a
/// callsite that names nothing either can be in that state.
///
/// A callsite that DOES name a target while its callee carries neither form is
/// two authorities contradicting each other about one value: the summary says
/// a function with captures, transport says a value that holds none. No source
/// program produces that, so it stops the compiler here rather than picking
/// half of one convention.
///
/// The transport recipe for a closure-call result asks the same question
/// through `callee_supplies_target_captures` instead of reading this answer,
/// because it runs first: the recipe produces the callee's return layout, and
/// the edge this mints is made from the layouts the recipe settled.
///
/// A callsite that names one owned target can still take the seam, when the
/// callee's layout is one public word that does not carry the target's
/// captures. The demand pass does not mark that call opaque, so the call asks
/// for no first-class demand; the closure's wrapper comes from the demand of
/// whatever put the closure in a public word, which is an escape.
pub(super) fn closure_call_form(
    world: &mut World,
    callee_layout: TransportLayout,
    summary: Option<&CallSiteSummary>,
    need: ExecutableNeed,
    check: CalleeCheck,
) -> ClosureCallForm {
    // A callee that may be a function other than the target is no direct call
    // of the target, however the summary names it: the value decides.
    let direct = summary
        .filter(|_| !check.can_fail())
        .and_then(CallSiteSummary::single_owned_target)
        .filter(|(_, activation)| callee_supplies_target_captures(world, callee_layout, activation));
    if let Some((target, activation)) = direct {
        let (target, activation) = (target.clone(), activation.clone());
        let capture_count = world.activation_capture_count(&activation);
        return ClosureCallForm::Direct {
            edge: ClosureCallEdge::Direct {
                target: ExecutableKey { activation, need },
                capture_count,
            },
            target: Box::new(target),
        };
    }
    if layout_is_one_public_word(world, callee_layout) {
        return ClosureCallForm::Seam { check };
    }
    match summary {
        Some(summary) => panic!(
            "closure callee layout {callee_layout:?} carries neither the captures of the {} target(s) its callsite names nor one public word",
            summary.targets.len()
        ),
        None => ClosureCallForm::Dead,
    }
}

/// What `closure_call_form` decided, with what lowering needs to act on it.
///
/// Only the `ClosureCallEdge` travels on to the emitted tail. A direct call is
/// also lowered against the callsite summary row it was decided from, so the
/// answer carries that row rather than leaving the caller to look it up again.
pub(super) enum ClosureCallForm {
    Direct {
        edge: ClosureCallEdge,
        target: Box<CallTargetSummary>,
    },
    Seam {
        check: CalleeCheck,
    },
    Dead,
}

#[derive(Clone)]
pub(super) enum TransportRecipe {
    Terminal,
    PublicCallableReturn,
    /// A closure-call result: grounded to the singleton target's return fact
    /// when the caller can call that target directly, public boxed when the
    /// call has to go through the construction wrapper.
    ClosureCallReturn {
        callee: TransportPosition,
        grounded: Option<Box<DirectClosureTarget>>,
    },
    Alias(TransportPosition),
    /// A recursion edge cut at construction: a child whose transport layout can
    /// never be read here, because reading it would close a cycle in the
    /// position graph. It is the one recipe node with no product behind it.
    CutEdge,
    /// A value that travels as one reference to itself, whatever its readers ask.
    WholeValue,
    Alternatives(Vec<Self>),
    Tuple(Vec<Self>),
    Projection {
        source: Box<Self>,
        kind: crate::dispatch_matrix::ProjectionKind,
    },
}

/// The one target a closure callsite could call directly, and the recipe its
/// result would then alias.
#[derive(Clone)]
pub(super) struct DirectClosureTarget {
    pub(super) target: ActivationKey,
    pub(super) return_recipe: TransportRecipe,
}

pub(super) enum RecipeLayout {
    Exact(TransportLayout),
    /// A subtree holding a cut edge has no form of its own: nothing here
    /// observed the cut child, so nothing here may claim its shape. What it
    /// carries instead is the evidence gathered beside the cut -- the layouts
    /// of the alternatives that WERE readable -- for the owning position to
    /// settle on in `cut_transport_layout`.
    Cut(Vec<TransportLayout>),
    /// A child the evaluation needed could not yet be read. Every wait it
    /// found is already recorded, so the owner waits on all of them at once
    /// and runs again when they settle.
    Waiting,
}

pub(super) fn evaluate_transport_recipe(
    world: &mut World,
    layouts: &mut ExecutableLayouts<'_>,
    recipe: &TransportRecipe,
    ty: Ty,
    demand: &RuntimeDemand,
    position: &TransportPosition,
) -> RecipeLayout {
    match recipe {
        TransportRecipe::Terminal => {
            joined_transport_layout(world, Some(CallableReads { layouts, position }), ty, demand, &[])
        }
        TransportRecipe::PublicCallableReturn => RecipeLayout::Exact(public_callable_return_layout(world, ty, demand)),
        TransportRecipe::ClosureCallReturn { callee, grounded } => {
            // One authority: `closure_call_form` mints a direct edge only when
            // the caller can supply the target's captures, and the claim
            // grounds on exactly that condition. It asks
            // `callee_supplies_target_captures` here rather than reading the
            // recorded form, because this runs first: the edge is minted from
            // the layout this recipe settles.
            let Some(callee_layout) = layouts.read(world, callee) else {
                return RecipeLayout::Waiting;
            };
            match grounded {
                Some(grounded) if callee_supplies_target_captures(world, callee_layout, &grounded.target) => {
                    evaluate_transport_recipe(world, layouts, &grounded.return_recipe, ty, demand, position)
                }
                _ => evaluate_transport_recipe(
                    world,
                    layouts,
                    &TransportRecipe::PublicCallableReturn,
                    ty,
                    demand,
                    position,
                ),
            }
        }
        TransportRecipe::CutEdge => RecipeLayout::Cut(Vec::new()),
        TransportRecipe::WholeValue => RecipeLayout::Exact(whole_value_layout(world, ty)),
        TransportRecipe::Alias(child) => match layouts.read(world, child) {
            Some(layout) => RecipeLayout::Exact(layout),
            None => RecipeLayout::Waiting,
        },
        TransportRecipe::Alternatives(recipes) => {
            let mut found = Vec::new();
            let mut waiting = false;
            let mut cut = false;
            for recipe in recipes {
                match evaluate_transport_recipe(world, layouts, recipe, ty, demand, position) {
                    RecipeLayout::Exact(layout) => found.push(layout),
                    RecipeLayout::Cut(evidence) => {
                        cut = true;
                        found.extend(evidence);
                    }
                    RecipeLayout::Waiting => waiting = true,
                }
            }
            if waiting {
                RecipeLayout::Waiting
            } else if cut {
                RecipeLayout::Cut(found)
            } else {
                joined_transport_layout(world, Some(CallableReads { layouts, position }), ty, demand, &found)
            }
        }
        TransportRecipe::Tuple(fields) => {
            // The demand says which items the tuple carries, and each carried
            // item's own layout says how. An item the demand ignores has no
            // lane here even when another reader gives the item itself one,
            // so the construction reads exactly the items runtime demand
            // keeps live for it.
            let asked = demand.of_tuple_items(fields.len());
            let mut found = Vec::with_capacity(fields.len());
            let mut waiting = false;
            for (index, field) in fields.iter().enumerate() {
                if asked.as_ref().is_some_and(|asked| asked[index].is_ignore()) {
                    found.push(TransportLayout::structural(world.intern_shape(ShapeDescr::Nothing)));
                    continue;
                }
                match evaluate_transport_recipe(world, layouts, field, ty, demand, position) {
                    RecipeLayout::Exact(layout) => found.push(layout),
                    RecipeLayout::Waiting => waiting = true,
                    // The first cut ends the walk: fields beyond it are never
                    // read, and unready fields before it are still waited on,
                    // so the cut is reached only once they are ready.
                    cut @ RecipeLayout::Cut(_) => {
                        if !waiting {
                            return cut;
                        }
                        return RecipeLayout::Waiting;
                    }
                }
            }
            if waiting {
                RecipeLayout::Waiting
            } else if tuple_travels_whole(world, ty, demand) {
                RecipeLayout::Exact(TransportLayout::structural(value_lane_shape(world, ty)))
            } else {
                RecipeLayout::Exact(tuple_layout(world, &found))
            }
        }
        TransportRecipe::Projection { source, kind } => {
            let crate::dispatch_matrix::ProjectionKind::TupleField(index) = kind else {
                // A list cell, a map or a struct holds each value as one word.
                // A reader that wants the value whole takes that word; laying
                // it out as its fields would take it apart only for the reader
                // to build it again.
                if read_whole_from_its_cell(demand) {
                    return RecipeLayout::Exact(TransportLayout::structural(value_lane_shape(world, ty)));
                }
                return RecipeLayout::Exact(derived_transport_layout(world, ty, demand, &[]));
            };
            match evaluate_transport_recipe(world, layouts, source, ty, demand, position) {
                RecipeLayout::Exact(layout) => match world.shape(layout.structural) {
                    ShapeDescr::Tuple(fields) | ShapeDescr::Union { fields, .. } => {
                        if let Some(field) = fields.get(*index as usize).copied() {
                            RecipeLayout::Exact(TransportLayout {
                                structural: field.structural,
                                carrier: if layout.carrier.is_value_ref() {
                                    TransportCarrier::ValueRef(world.intern_value_lane(ty))
                                } else {
                                    field.carrier
                                },
                            })
                        } else {
                            RecipeLayout::Exact(derived_transport_layout(world, ty, demand, &[]))
                        }
                    }
                    ShapeDescr::Nothing | ShapeDescr::Lane(_) | ShapeDescr::Callable(_) | ShapeDescr::Cursor { .. } => {
                        RecipeLayout::Exact(derived_transport_layout(world, ty, demand, &[]))
                    }
                },
                other => other,
            }
        }
    }
}

fn tuple_field(world: &World, tuple: ShapeId, index: usize) -> TransportLayout {
    world.field_layouts(tuple).expect("a tuple shape has fields")[index]
}

fn tuple_layout(world: &mut World, fields: &[TransportLayout]) -> TransportLayout {
    TransportLayout {
        structural: world.intern_shape(ShapeDescr::Tuple(fields.to_vec().into_boxed_slice())),
        carrier: TransportCarrier::Absent,
    }
}

/// The physical callable layout covering this position's settled target
/// requirements, when they describe one source function. A transport layout is pure physics, so the
/// question is never "how many targets" but "how many LAYOUTS": several
/// activations of one function — specializations reached at different argument
/// types — may retain different parts of the same capture environment. Their
/// compatible requirements combine slot by slot. Which activation a callsite reaches is decided
/// there, from the argument types it holds (fz-kdt.132), so that choice never
/// has to travel with the value. A capture one activation wants as a word
/// and another as its parts travels as the word (`combine_capture_requirements`).
///
/// `None` means no single layout covers the set — the position falls back to
/// the generic joined layout, which boxes whenever anything needs the identity.
fn exact_direct_callable_layout(
    world: &mut World,
    layouts: &mut ExecutableLayouts<'_>,
    ty: Ty,
    demand: &RuntimeDemand,
    position: &TransportPosition,
) -> Option<RecipeLayout> {
    let targets = &demand.callable.targets;
    if demand.callable.is_first_class() || targets.is_empty() {
        return None;
    }
    let mut settled: Option<CallableDescr> = None;
    for target in targets {
        match direct_callable_descr(world, layouts, ty, demand, position, target) {
            DirectCallableDescr::Descr(descr) => {
                settled = Some(match &settled {
                    Some(first) => combine_callable_requirements(world, first, &descr)?,
                    None => descr,
                });
            }
            // A cut or a not-yet-readable capture answers for the whole
            // position: the Cut LAYOUT is target-independent (built from
            // position/ty/demand alone); a Waiting KEY is that target's own
            // capture position, but waiting on any unread key converges, so
            // which target raised it is behaviorally moot. Where a position
            // could hold BOTH a cycle and a disagreement, BTreeSet order
            // deterministically reaches one first; Cut(ValueRef) is the
            // safer of the two answers.
            DirectCallableDescr::Position(layout) => return Some(layout),
            DirectCallableDescr::Unavailable => return None,
        }
    }
    let callable = world.intern_callable(settled?);
    Some(RecipeLayout::Exact(TransportLayout {
        structural: world.intern_shape(ShapeDescr::Callable(callable)),
        carrier: TransportCarrier::Absent,
    }))
}

/// What one target contributes to [`exact_direct_callable_layout`].
enum DirectCallableDescr {
    /// The callable layout this target names.
    Descr(CallableDescr),
    /// An answer for the whole position, reached before any layout could be
    /// named: a capture cycle's cut, or a capture layout not yet readable.
    Position(RecipeLayout),
    /// This target names no exact layout at all.
    Unavailable,
}

fn combine_callable_requirements(
    world: &mut World,
    left: &CallableDescr,
    right: &CallableDescr,
) -> Option<CallableDescr> {
    if left.function.is_none()
        || left.function != right.function
        || left.arity != right.arity
        || left.capture_layouts.len() != right.capture_layouts.len()
    {
        return None;
    }
    let capture_layouts = left
        .capture_layouts
        .iter()
        .copied()
        .zip(right.capture_layouts.iter().copied())
        .map(|(left, right)| combine_capture_requirements(world, left, right))
        .collect::<Option<Box<_>>>()?;
    Some(CallableDescr {
        function: left.function,
        arity: left.arity,
        capture_layouts,
    })
}

/// The one layout that serves two activations' requirements of a capture.
///
/// Requirements that differ part by part combine part by part. Where they do
/// not, and exactly one of them is a single word, the word serves both: a call
/// into the activation that wants the parts opens the word into them, while
/// parts cannot be made into a word without the construction that builds it.
fn combine_capture_requirements(
    world: &mut World,
    left: TransportLayout,
    right: TransportLayout,
) -> Option<TransportLayout> {
    combine_capture_parts(world, left, right).or(match (left.carrier.is_value_ref(), right.carrier.is_value_ref()) {
        (true, false) => Some(left),
        (false, true) => Some(right),
        (true, true) | (false, false) => None,
    })
}

fn combine_capture_parts(world: &mut World, left: TransportLayout, right: TransportLayout) -> Option<TransportLayout> {
    if left == right {
        return Some(left);
    }
    let absent = |layout: TransportLayout| {
        world.shape(layout.structural).is_semantically_absent() && layout.carrier == TransportCarrier::Absent
    };
    if absent(left) {
        return Some(right);
    }
    if absent(right) {
        return Some(left);
    }
    let carrier = match (left.carrier, right.carrier) {
        (TransportCarrier::Absent, carrier) | (carrier, TransportCarrier::Absent) => carrier,
        (left, right) if left == right => left,
        _ => return None,
    };
    let structural = if left.structural == right.structural {
        left.structural
    } else {
        match (world.shape(left.structural), world.shape(right.structural)) {
            (ShapeDescr::Tuple(left_fields), ShapeDescr::Tuple(right_fields))
                if left_fields.len() == right_fields.len() =>
            {
                let arity = left_fields.len();
                let fields = (0..arity)
                    .map(|index| {
                        let left = tuple_field(world, left.structural, index);
                        let right = tuple_field(world, right.structural, index);
                        combine_capture_requirements(world, left, right)
                    })
                    .collect::<Option<Box<_>>>()?;
                world.intern_shape(ShapeDescr::Tuple(fields))
            }
            (&ShapeDescr::Callable(left), &ShapeDescr::Callable(right)) => {
                let left = world.callable(left).clone();
                let right = world.callable(right).clone();
                let combined = combine_callable_requirements(world, &left, &right)?;
                let callable = world.intern_callable(combined);
                world.intern_shape(ShapeDescr::Callable(callable))
            }
            _ => return None,
        }
    };
    Some(TransportLayout { structural, carrier })
}

fn direct_callable_descr(
    world: &mut World,
    layouts: &mut ExecutableLayouts<'_>,
    ty: Ty,
    demand: &RuntimeDemand,
    position: &TransportPosition,
    target: &CallableTarget,
) -> DirectCallableDescr {
    let Some(captures) = target_capture_positions(target) else {
        return DirectCallableDescr::Unavailable;
    };
    let mut capture_layouts = Vec::with_capacity(captures.len());
    let mut waiting = false;
    for capture in captures {
        if &capture == position {
            // This position IS one of the captures it would have to read: a
            // closure standing among its own capture surface. Nothing can be
            // known about the surface from inside it, so the value travels as
            // a generic boxed callable, the one shape both ends can name
            // without it. A longer capture chain cannot close a cycle -- a
            // closure's captures exist before the closure does, so none of
            // them can reach back to it.
            let mut layout = derived_transport_layout(world, ty, demand, &[]);
            layout.carrier = TransportCarrier::ValueRef(world.intern_value_lane(ty));
            if !waiting {
                return DirectCallableDescr::Position(RecipeLayout::Cut(vec![layout]));
            }
            break;
        }
        match layouts.read(world, &capture) {
            Some(layout) => capture_layouts.push(layout),
            None => waiting = true,
        }
    }
    if waiting {
        return DirectCallableDescr::Position(RecipeLayout::Waiting);
    }
    DirectCallableDescr::Descr(CallableDescr {
        function: Some(target.activation.function),
        arity: world
            .function_ref(target.activation.function)
            .arity
            .try_into()
            .expect("source arity fits its descriptor"),
        capture_layouts: capture_layouts.into_boxed_slice(),
    })
}

/// The capture inputs of `target`, in order: the leading inputs of its
/// activation that its surface does not name. `None` when the activation has
/// fewer inputs than the surface.
fn target_capture_positions(target: &CallableTarget) -> Option<impl ExactSizeIterator<Item = TransportPosition>> {
    let capture_count = target
        .activation_inputs
        .len()
        .checked_sub(target.surface.inputs.len())?;
    let executable = ExecutableSymbol::new(&ExecutableKey {
        activation: target.activation.clone(),
        need: target.need,
    });
    Some(
        (0..capture_count).map(move |semantic_index| TransportPosition::ExecutableInput {
            executable: executable.clone(),
            semantic_index,
        }),
    )
}

/// Every capture input a layout derived for `demand` may read: those of the
/// targets a callable demand names, at each depth `layout_from_demand` walks.
/// A superset of what one derivation reads, which stops at the first target
/// that answers for the whole position.
pub(super) fn demanded_capture_positions(demand: &RuntimeDemand, out: &mut Vec<TransportPosition>) {
    if demand.is_callable() {
        if !demand.callable.is_first_class() {
            let targets = demand.callable.targets.iter();
            out.extend(targets.filter_map(target_capture_positions).flatten());
        }
    } else if let ShapeDemand::TupleFields(fields) = &demand.shape {
        fields.iter().for_each(|field| demanded_capture_positions(field, out));
    }
}

/// The executable a closure callsite could ground its return against:
/// `CallSiteSummary::single_owned_target` paired with the need this callsite
/// asks of it. Whether the grounding APPLIES is decided at recipe evaluation by
/// `callee_supplies_target_captures` — the same predicate `closure_call_form`
/// mints a direct edge from — so claim and call share one authority. The claim
/// asks the predicate itself rather than reading the recorded form, because it
/// runs first: the form is minted from the layout this claim settles.
fn singleton_closure_call_target(
    facts: &ExecutableFacts,
    callsite: &CallSiteId,
) -> Option<(ActivationKey, ExecutableNeed)> {
    let (_, activation) = facts.callsites().get(callsite)?.single_owned_target()?;
    let need = facts
        .callsite_needs()
        .get(callsite)
        .copied()
        .unwrap_or(ExecutableNeed::Value);
    Some((activation.clone(), need))
}

pub(super) fn origin_transport_recipe(
    symbol: &ExecutableSymbol,
    facts: &ExecutableFacts,
    origin: &TransportSource,
) -> TransportRecipe {
    match origin {
        TransportSource::ExecutableInput(semantic_index) => {
            TransportRecipe::Alias(TransportPosition::ExecutableInput {
                executable: symbol.clone(),
                semantic_index: *semantic_index,
            })
        }
        TransportSource::LocalValue(value) => TransportRecipe::Alias(TransportPosition::Value {
            executable: symbol.clone(),
            value: *value,
        }),
        TransportSource::CallsiteReturn(callsite) => {
            let Some(summary) = facts.callsites().get(callsite) else {
                return TransportRecipe::Terminal;
            };
            let need = facts
                .callsite_needs()
                .get(callsite)
                .copied()
                .unwrap_or(ExecutableNeed::Value);
            TransportRecipe::Alternatives(
                summary
                    .targets
                    .iter()
                    .map(|target| match (&target.callee, &target.activation) {
                        (SelectedCallee::Function(_), Some(activation)) => {
                            TransportRecipe::Alias(TransportPosition::ExecutableReturn {
                                executable: ExecutableSymbol::new(&ExecutableKey {
                                    activation: activation.clone(),
                                    need,
                                }),
                            })
                        }
                        (SelectedCallee::ProviderBoundary(_) | SelectedCallee::Undefined(_), _) | (_, None) => {
                            TransportRecipe::Terminal
                        }
                    })
                    .collect(),
            )
        }
        TransportSource::ClosureCallReturn { callsite, callee } => {
            // A closure-call result refines the settled singleton target
            // forward (fz-9i4.4.5): when the caller can supply that target's
            // captures, `closure_call_form` mints a direct edge to it, so the
            // result aliases that executable's own return fact — caller and
            // callee read one shape and agree by construction. A callee that has to go through the construction
            // wrapper returns the public boxed contract instead, and the claim
            // stays public with it. The gate is deferred to recipe evaluation
            // because the callee's own layout is itself a transport product.
            TransportRecipe::ClosureCallReturn {
                callee: TransportPosition::Value {
                    executable: symbol.clone(),
                    value: *callee,
                },
                grounded: singleton_closure_call_target(facts, callsite).map(|(activation, need)| {
                    let recipe = TransportRecipe::Alias(TransportPosition::ExecutableReturn {
                        executable: ExecutableSymbol::new(&ExecutableKey {
                            activation: activation.clone(),
                            need,
                        }),
                    });
                    Box::new(DirectClosureTarget {
                        target: activation,
                        return_recipe: recipe,
                    })
                }),
            }
        }
        TransportSource::OpenConstructor(_) => TransportRecipe::WholeValue,
        TransportSource::Join(origins) => TransportRecipe::Alternatives(
            origins
                .iter()
                .map(|origin| origin_transport_recipe(symbol, facts, origin))
                .collect(),
        ),
        TransportSource::TupleValue(values) => TransportRecipe::Tuple(
            values
                .iter()
                .map(|value| {
                    TransportRecipe::Alias(TransportPosition::Value {
                        executable: symbol.clone(),
                        value: *value,
                    })
                })
                .collect(),
        ),
        TransportSource::Projection { source, kind } => TransportRecipe::Projection {
            source: Box::new(TransportRecipe::Alias(TransportPosition::Value {
                executable: symbol.clone(),
                value: *source,
            })),
            kind: kind.clone(),
        },
        TransportSource::OutcomeSubject { owner, subject } => {
            let (source, path) = facts.body().dispatch_subject_origin(*owner, *subject);
            let super::super::body::SubjectOriginRoot::Value(source) = source else {
                return TransportRecipe::Terminal;
            };
            path.into_iter().fold(
                TransportRecipe::Alias(TransportPosition::Value {
                    executable: symbol.clone(),
                    value: source,
                }),
                |source, kind| TransportRecipe::Projection {
                    source: Box::new(source),
                    kind: kind.clone(),
                },
            )
        }
        TransportSource::CallableValue(_) => TransportRecipe::Terminal,
    }
}

/// A callable value's arity, read off its own type. Every clause of one
/// callable value takes the same argument count, so the first clause answers
/// for all of them; a type too broad to carry clauses (`any`) reports 0.
fn callable_ty_arity(world: &mut World, ty: Ty) -> u16 {
    world
        .types_mut()
        .callable_clauses(&ty)
        .and_then(|clauses| clauses.first().map(|clause| clause.args.len() as u16))
        .unwrap_or(0)
}

/// The analyzed type of each capture a callable built here closes over.
pub(super) fn callable_capture_tys(
    world: &mut World,
    facts: &ExecutableFacts,
    producer: &LocalCallableProducer,
) -> Vec<Ty> {
    producer
        .captures
        .iter()
        .map(|capture| {
            facts
                .analysis()
                .value_types
                .get(capture)
                .copied()
                .unwrap_or_else(|| world.types_mut().any())
        })
        .collect()
}

/// What each capture is asked to be, joined over every resolution the callable
/// can reach. Every resolution is asked even when one cannot be read, so a
/// caller records all of its waits at once; `None` when any could not be.
pub(super) fn callable_capture_demands(
    flow: &CallableFlowFact,
    capture_count: usize,
    mut read_demand: impl FnMut(&ExecutableKey) -> Option<Rc<ExecutableRuntimeDemand>>,
) -> Option<Vec<RuntimeDemand>> {
    let mut capture_demands = vec![RuntimeDemand::ignore(); capture_count];
    let mut complete = true;
    for resolution in &flow.resolutions {
        let Some(resolution_demand) = read_demand(resolution) else {
            complete = false;
            continue;
        };
        assert!(resolution_demand.input_demands.len() >= capture_count);
        for (capture, input) in capture_demands
            .iter_mut()
            .zip(resolution_demand.input_demands.iter().take(capture_count))
        {
            capture.join_assign(input);
        }
    }
    complete.then_some(capture_demands)
}

/// The callable a closure value is, from the layouts its captures were laid out
/// in: a capture another resolution takes as a first-class callable travels in
/// the `ValueRef` carrier.
pub(super) fn assemble_local_callable(
    world: &mut World,
    producer: &LocalCallableProducer,
    callable_ty: Ty,
    capture_tys: &[Ty],
    capture_demands: &[RuntimeDemand],
    capture_layouts: Vec<TransportLayout>,
    demand: &RuntimeDemand,
) -> TransportLayout {
    let capture_layouts = capture_layouts
        .into_iter()
        .enumerate()
        .map(|(index, mut layout)| {
            if capture_demands[index].callable.is_first_class() && !layout.carrier.is_value_ref() {
                layout.carrier = TransportCarrier::ValueRef(world.intern_value_lane(capture_tys[index]));
            }
            layout
        })
        .collect::<Vec<_>>();
    let arity = callable_ty_arity(world, callable_ty);
    let callable = world.intern_callable(CallableDescr {
        function: Some(producer.function),
        arity,
        capture_layouts: capture_layouts.into_boxed_slice(),
    });
    TransportLayout {
        structural: world.intern_shape(ShapeDescr::Callable(callable)),
        carrier: if demand.callable.is_first_class() {
            TransportCarrier::ValueRef(world.intern_value_lane(callable_ty))
        } else {
            TransportCarrier::Absent
        },
    }
}

/// The owner of a callable built in `executable`: the callable its position's
/// layout names, with the facts that callable publishes. The layout is the one
/// the executable's body derived, captures and all.
fn produce_local_callable_construction(
    world: &mut World,
    context: &mut ProductReadContext<'_>,
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
    value: ValueId,
    producer: &LocalCallableProducer,
    flow: &CallableFlowFact,
) -> Result<CallableConstructionOwner, PullWait> {
    assert_eq!(flow.function, producer.function);
    assert_eq!(flow.captures, producer.captures);
    let symbol = ExecutableSymbol::new(executable);
    let producer_position = TransportPosition::Value {
        executable: symbol,
        value,
    };
    let layout = read_position_layout(world, context, executable, &producer_position)?;
    let ShapeDescr::Callable(callable) = *world.shape(layout.structural) else {
        unreachable!("a callable built here has a callable layout: {producer_position:?}");
    };
    let callable_ty = facts
        .analysis()
        .value_types
        .get(&value)
        .copied()
        .unwrap_or_else(|| world.types_mut().any());
    let capture_tys = callable_capture_tys(world, facts, producer);
    let capture_layouts = world.callable(callable).capture_layouts.to_vec();
    let mut builder = TransportFactsBuilder::default();
    let direct_surfaces = surface_shapes(world, &flow.direct_surfaces);
    let direct_edges = callable_direct_edges(world, &flow.direct_edges);
    let boundary_surfaces = &flow.first_class_surfaces;
    let boundary_layouts = surface_layouts(world, boundary_surfaces);
    let boundary_resolutions = boundary_resolution_symbols_for_flow_surfaces(flow, boundary_surfaces);
    let boundaries_by_surface = publish_boundaries_for_callable(
        world,
        &mut builder,
        callable,
        boundary_surfaces,
        &boundary_layouts,
        callable_ty,
        &boundary_resolutions,
        Some(producer_position.clone()),
    );
    builder.record_callable(
        callable,
        &flow.resolutions.iter().map(ExecutableSymbol::new).collect::<Vec<_>>(),
        &direct_surfaces,
        &direct_edges,
        &boundaries_by_surface.values().copied().collect::<Vec<_>>(),
    );
    let construction = if flow.first_class_edges.is_empty() {
        None
    } else {
        let mut construction_edges = callable_direct_edges(world, &flow.first_class_edges)
            .into_iter()
            .map(Some)
            .collect::<Vec<_>>();
        // ONE ROUTING RULE, MEMBER SELECTION INCLUDED (fz-kdt.179). The
        // selection names which edges are destinations at all and the order
        // the wrapper tests them in; the member list below is built by walking
        // exactly that, which is how the fz-kdt.108 weld -- selection row `i`
        // is member `i` -- is re-derived from the seated order instead of
        // inherited from the edge list's typed activation content order.
        let selection =
            super::super::callsite_dispatch::construction_member_selection(world.types_mut(), &flow.first_class_edges)
                .expect("settled callable flow edges should produce a dispatch plan");
        Some(CallableConstructionFact {
            callable,
            producer: producer_position,
            captures: producer
                .captures
                .iter()
                .copied()
                .zip(capture_layouts)
                .zip(capture_tys)
                .map(|((value, layout), ty)| CallableConstructionCapture {
                    source: TransportPosition::Value {
                        executable: ExecutableSymbol::new(executable),
                        value,
                    },
                    layout,
                    ty,
                })
                .collect(),
            members: selection
                .members
                .iter()
                .map(|member| {
                    let source = &flow.first_class_edges[*member];
                    let edge = construction_edges[*member]
                        .take()
                        .expect("a member selection names each edge at most once");
                    CallableConstructionMember {
                        boundary: *boundaries_by_surface
                            .get(&source.surface)
                            .expect("every construction edge surface should have a published boundary"),
                        surface_inputs: edge.surface_inputs,
                        surface_arg_shapes: edge.surface_arg_shapes,
                        resolution: edge.resolution,
                        capture_semantic_inputs: edge.capture_semantic_inputs,
                        surface_semantic_inputs: edge.surface_semantic_inputs,
                    }
                })
                .collect(),
            selection: selection.plan,
        })
    };
    let (callable_facts, boundary_facts) = builder.finish(world.types());
    Ok(CallableConstructionOwner {
        layout,
        construction,
        callable_facts,
        boundary_facts,
    })
}

/// The callsite's result value and whether the call sits in tail position
/// (`ControlDestination::Return`), where the result aliases the caller's
/// return. `None` when the callsite id names no call tail in this body.
pub(super) fn callsite_result(body: &LoweredBody, callsite: CallSiteId) -> Option<(ValueId, bool)> {
    match body.callsite_tail(callsite)? {
        LoweredTail::DirectCall { value, dest, .. } | LoweredTail::ClosureCall { value, dest, .. } => {
            Some((*value, matches!(dest, ControlDestination::Return)))
        }
        _ => None,
    }
}

/// Whether the position's type is the caller's own return type: its return,
/// and the payload of a call that is the caller's return. A delivered call's
/// payload and a resume payload carry the type of the one value delivered, so a
/// caller that never returns still has them.
pub(super) fn position_aliases_caller_return(facts: &ExecutableFacts, position: &TransportPosition) -> bool {
    match position {
        TransportPosition::ExecutableReturn { .. } => true,
        TransportPosition::ReturnPayload { callsite, .. } => {
            !matches!(callsite_result(facts.body(), *callsite), Some((_, false)))
        }
        _ => false,
    }
}

pub(super) fn resume_payload_value(facts: &ExecutableFacts, entry: ControlEntryId) -> ValueId {
    let LoweredBody::Clauses { entries, .. } = facts.body();
    entries
        .get(entry.as_u32() as usize)
        .and_then(|entry| match entry.origin {
            super::super::body::ControlEntryOrigin::DeliveredResume { value } => Some(value),
            _ => None,
        })
        .expect("a resume payload position must name a delivered-resume entry -- an extern executable owns none")
}

/// The value an entry-capture position names, if the entry has that capture.
pub(super) fn entry_capture_value(
    facts: &ExecutableFacts,
    entry: ControlEntryId,
    capture_index: usize,
) -> Option<ValueId> {
    let LoweredBody::Clauses { entries, .. } = facts.body();
    entries
        .get(entry.as_u32() as usize)
        .and_then(|entry| entry.captures.get(capture_index))
        .copied()
}

/// The analyzed type of an entry capture — an invariant, not a lookup with a
/// fallback.
///
/// This used to default a missing type to `any`, the same silent lie
/// fz-f98.17 removed from the semantic layer: a capture whose type the analysis
/// never produced is a hole, and `any` turns it into a wrong answer that the
/// cumulative join can never retract. The default is provably dead — the whole
/// lib suite and the fixture matrix run without reaching it — so it says so out
/// loud instead (fz-f98.18). Its sibling `resume_payload_ty` below is the same
/// shape for the same reason.
pub(super) fn entry_capture_ty(executable: &ExecutableKey, facts: &ExecutableFacts, capture: ValueId) -> Ty {
    facts.analysis().value_types.get(&capture).copied().unwrap_or_else(|| {
        panic!("an entry capture must have an analyzed type: {capture:?} in executable {executable:?}")
    })
}

/// Where a delivered resume's payload comes from: the one source that
/// delivers there, or the join of every call and local value that does.
pub(super) fn resume_payload_origin(facts: &ExecutableFacts, entry: ControlEntryId) -> &TransportSource {
    let value = resume_payload_value(facts, entry);
    facts
        .value_origin(value)
        .unwrap_or_else(|| panic!("a reachable delivered resume's payload {value:?} has a delivered origin"))
}

pub(super) fn resume_payload_ty(
    types: &Types,
    executable: &ExecutableKey,
    facts: &ExecutableFacts,
    entry: ControlEntryId,
) -> Ty {
    let value = resume_payload_value(facts, entry);
    facts.analysis().value_types.get(&value).copied().unwrap_or_else(|| {
        // fz-hwn.27.5 — name the predicate at the failure site, as native
        // lowering does. An executable whose activation inputs are a value
        // template is not a runtime specialization: no call can supply a bare
        // variable, so a call THROUGH such a slot is dead and its delivered
        // value never exists.
        //
        // The cure is not pruning the activation — that was tried at three
        // boundaries and falsified; value-template activations are legitimate
        // semantic facts and some of them do materialize. The cure is upstream
        // in the semantics: `callee_has_no_inhabitants` makes the call dead and
        // gives it the empty type, so the value has a type and this arm never
        // fires (fz-f98.18). Defaulting to `any` here is the defect fz-f98.17
        // removed.
        if executable
            .activation
            .type_inputs(types)
            .is_some_and(|inputs| types.key_is_value_template(inputs))
        {
            panic!(
                "transport invariant failed: resume payload value {:?} in executable {:?} has no \
                 analyzed type because the activation is a value template — a value-template \
                 activation reached transport and cannot be materialized (fz-hwn.23; predicate \
                 key_is_value_template)",
                value, executable,
            )
        }
        panic!("a resume payload value must have an analyzed type: {value:?} in executable {executable:?}")
    })
}

/// Whether a position is a one-word boundary: the host (or foreign code) on
/// the far side reads exactly one machine word there, so a composite value
/// crossing it travels as a single boxed reference instead of unboxed lanes.
///
/// Two boundaries are one word wide:
/// - an extern slot, parameter or return, that takes a whole value (`any` or
///   `stored_value`) holding a tuple or callable, and an extern's
///   return holding a binary that a caller only takes apart;
/// - the return of the root's entry executable when the host asks for its
///   value, because the driver hands that one word to the halt continuation.
///
/// Scalars are already one word and stay unboxed at both.
pub(super) fn position_requires_value_ref(
    world: &mut World,
    executable: &ExecutableKey,
    extern_wire: Option<&super::super::body::LoweredExtern>,
    position: &TransportPosition,
    layout: TransportLayout,
) -> bool {
    let is_tuple = matches!(world.shape(layout.structural), ShapeDescr::Tuple(_));
    let is_cursor = matches!(world.shape(layout.structural), ShapeDescr::Cursor { .. });
    let composite = is_tuple || matches!(world.shape(layout.structural), ShapeDescr::Callable(_));
    match position {
        TransportPosition::ExecutableInput { semantic_index, .. } => extern_wire
            .and_then(|signature| signature.params.get(*semantic_index))
            .is_some_and(|param| param.takes_a_whole_value() && composite),
        TransportPosition::ExecutableReturn { .. } => {
            extern_wire.is_some_and(|signature| {
                (signature
                    .ret
                    .scalar_ty()
                    .is_some_and(crate::fz_ir::ExternTy::takes_a_whole_value)
                    && composite)
                    || is_cursor
            }) || (is_tuple && is_root_value_entry(world, executable))
        }
        _ => false,
    }
}

fn is_root_value_entry(world: &mut World, executable: &ExecutableKey) -> bool {
    executable.need == ExecutableNeed::Value && *executable == world.root_entry_executable(executable.activation.root)
}

/// What a call through the boxed apply seam hands back: one public value typed
/// `any`, so one stored word and kind whatever the callee returns, however the
/// caller uses it. The construction wrapper behind the seam
/// serves every caller and cannot know that this one discards the result, so
/// a discarded result still arrives and the caller makes room for it.
fn public_callable_return_layout(world: &mut World, ty: Ty, demand: &RuntimeDemand) -> TransportLayout {
    let layout = derived_transport_layout(world, ty, demand, &[]);
    let layout = if matches!(world.shape(layout.structural), ShapeDescr::Nothing) {
        derived_transport_layout(world, ty, &RuntimeDemand::whole(), &[])
    } else {
        layout
    };
    let mut layout = with_value_ref_carrier(world, ty, layout);
    if layout.carrier.is_value_ref() {
        let any = world.types_mut().any();
        layout.carrier = TransportCarrier::ValueRef(world.intern_value_lane(any));
    }
    layout
}

pub(super) fn with_value_ref_carrier(world: &mut World, ty: Ty, mut layout: TransportLayout) -> TransportLayout {
    if matches!(world.shape(layout.structural), ShapeDescr::Nothing) {
        return layout;
    }
    if !layout_carries(world, layout, ty) {
        layout = derived_transport_layout(world, ty, &RuntimeDemand::whole(), &[]);
    }
    layout.carrier = TransportCarrier::ValueRef(world.intern_value_lane(ty));
    layout
}

/// The form a position settles on when a cut left its evidence incomplete.
///
/// The arms that WERE readable still decide, exactly as they do without a cut
/// -- but only while their agreed form still carries the whole value. The
/// unread arm delivers values of the position's own type too, and a form that
/// only fits the arms it saw can be narrower than that type, leaving those
/// values no room to travel. The type-and-demand form is the fallback: the one
/// contract both ends of the cut derive from facts alone.
pub(super) fn cut_transport_layout(
    world: &mut World,
    ty: Ty,
    demand: &RuntimeDemand,
    evidence: &[TransportLayout],
) -> TransportLayout {
    if !evidence.is_empty() {
        let layout = derived_transport_layout(world, ty, demand, evidence);
        if layout_carries(world, layout, ty) {
            return layout;
        }
    }
    contract_transport_layout(world, ty, demand)
}

/// The form a position's own type and demand describe -- the ONE contract
/// derived from facts alone, with nothing read.
///
/// It is what both ends of an unreadable edge can name without reading each
/// other, so it is what a cut settles on, and it is what every return on a
/// recursion cycle publishes. Two positions that share a type and a demand
/// reach the same form here by construction, which is the whole point: a
/// calling convention has more than one view of it, and they must agree.
pub(super) fn contract_transport_layout(world: &mut World, ty: Ty, demand: &RuntimeDemand) -> TransportLayout {
    derived_transport_layout(world, ty, demand, &[])
}

/// Whether every value of `ty` has somewhere to travel in `shape`. A callable
/// shape answers for its whole type by construction -- its identity is the
/// clause set, not a lane -- so it always carries.
fn shape_carries(world: &mut World, shape: ShapeId, ty: Ty) -> bool {
    match world.shape(shape) {
        ShapeDescr::Nothing => world.types().is_empty(&ty),
        &ShapeDescr::Lane(lane) => {
            let lane_ty = world.lane(lane).ty;
            world.types().is_subtype(&ty, &lane_ty)
        }
        ShapeDescr::Tuple(fields) => {
            let arity = fields.len();
            world.types().exact_tuple_arity(&ty) == Some(arity)
                && tuple_field_tys(world, ty, arity)
                    .into_iter()
                    .enumerate()
                    .all(|(index, field_ty)| {
                        let field = tuple_field(world, shape, index);
                        layout_carries(world, field, field_ty)
                    })
        }
        ShapeDescr::Union { .. } => union_shape_carries(world, shape, ty),
        ShapeDescr::Callable(_) => true,
        &ShapeDescr::Cursor { source, .. } => {
            let source_ty = world.lane(source).ty;
            world.types().is_subtype(&ty, &source_ty)
        }
    }
}

/// Whether a union shape has a lane and a member for every value of `ty`: a
/// sub-union, one member tuple, or bare atoms.
fn union_shape_carries(world: &mut World, shape: ShapeId, ty: Ty) -> bool {
    let Some(members) = lane_members(world, ty) else {
        return false;
    };
    let held = world.union_variants(shape).expect("a union shape has variants");
    members.variants.iter().all(|member| held.contains(member))
        && members.fields.len() <= world.shape(shape).lane_fields().map_or(0, <[_]>::len)
        && members.fields.iter().enumerate().all(|(index, &lane_ty)| {
            let field = tuple_field(world, shape, index);
            layout_carries(world, field, lane_ty)
        })
}

/// The members a type is made of when it travels in a union's lanes, and the
/// type it puts in each lane: a union of tagged tuples and bare atoms, one
/// tagged tuple, or bare atoms.
fn lane_members(world: &mut World, ty: Ty) -> Option<Rc<LaneUnion>> {
    if let Some(union) = world.types_mut().lane_union(&ty) {
        return Some(union);
    }
    if let Some(arity) = world.types().exact_tuple_arity(&ty) {
        let lanes = tuple_field_tys(world, ty, arity);
        let tags = world.types().atom_literals(lanes.first()?);
        let [tag] = tags.as_slice() else {
            return None;
        };
        return Some(Rc::new(LaneUnion {
            variants: Rc::new([LaneVariant {
                tag: tag.clone(),
                arity,
            }]),
            fields: lanes.into(),
        }));
    }
    let atoms = world.types().atom_literals(&ty);
    let only_atoms = !atoms.is_empty() && {
        let mut union = world.types_mut().none();
        for atom in &atoms {
            let lit = world.types_mut().atom_lit(atom);
            union = world.types_mut().union(union, lit);
        }
        world.types().is_subtype(&ty, &union)
    };
    only_atoms.then(|| {
        Rc::new(LaneUnion {
            variants: atoms.into_iter().map(|tag| LaneVariant { tag, arity: 0 }).collect(),
            fields: Box::new([ty]),
        })
    })
}

fn layout_carries(world: &mut World, layout: TransportLayout, ty: Ty) -> bool {
    match layout.carrier {
        TransportCarrier::Absent => shape_carries(world, layout.structural, ty),
        TransportCarrier::ValueRef(lane) => {
            let lane_ty = world.lane(lane).ty;
            world.types().is_subtype(&ty, &lane_ty)
        }
    }
}

/// Whether a return edge from `owner` to `callee` on a cycle is the one cut:
/// the edge whose callee does not rise in the typed-origin order. Two copies
/// of one function compare equal, so both directions between them are cut.
pub(super) fn return_edge_is_cut(types: &Types, callee: FunctionId, owner: FunctionId) -> bool {
    types.cmp_function(callee.into(), owner.into()).is_le()
}

pub(super) fn bottom_transport_layout(world: &mut World) -> TransportLayout {
    TransportLayout::structural(world.intern_shape(ShapeDescr::Nothing))
}

fn append_origin_children(
    executable: &ExecutableKey,
    symbol: &ExecutableSymbol,
    facts: &ExecutableFacts,
    origin: &TransportSource,
    children: &mut Vec<TransportPosition>,
) -> bool {
    match origin {
        TransportSource::ExecutableInput(semantic_index) => children.push(TransportPosition::ExecutableInput {
            executable: symbol.clone(),
            semantic_index: *semantic_index,
        }),
        TransportSource::LocalValue(value) => children.push(TransportPosition::Value {
            executable: symbol.clone(),
            value: *value,
        }),
        TransportSource::CallsiteReturn(callsite) => {
            let Some(summary) = facts.callsites().get(callsite) else {
                return false;
            };
            let need = facts
                .callsite_needs()
                .get(callsite)
                .copied()
                .unwrap_or(ExecutableNeed::Value);
            for target in &summary.targets {
                match (&target.callee, &target.activation) {
                    (SelectedCallee::Undefined(_), _) => {}
                    (SelectedCallee::ProviderBoundary(_), _) | (_, None) => return false,
                    (SelectedCallee::Function(_), Some(activation)) => {
                        children.push(TransportPosition::ExecutableReturn {
                            executable: ExecutableSymbol::new(&ExecutableKey {
                                activation: activation.clone(),
                                need,
                            }),
                        });
                    }
                }
            }
        }
        TransportSource::ClosureCallReturn { callsite, callee } => {
            // The claim depends on the callee value's carrier and, when a
            // singleton target exists, on that target's return fact — so
            // replacement or withdrawal of either product re-settles this
            // position.
            children.push(TransportPosition::Value {
                executable: symbol.clone(),
                value: *callee,
            });
            if let Some((activation, need)) = singleton_closure_call_target(facts, callsite) {
                children.push(TransportPosition::ExecutableReturn {
                    executable: ExecutableSymbol::new(&ExecutableKey { activation, need }),
                });
            }
        }
        TransportSource::Join(origins) => {
            for origin in origins {
                if !append_origin_children(executable, symbol, facts, origin, children) {
                    return false;
                }
            }
        }
        TransportSource::TupleValue(values) => children.extend(values.iter().map(|value| TransportPosition::Value {
            executable: symbol.clone(),
            value: *value,
        })),
        TransportSource::Projection { source, .. } => children.push(TransportPosition::Value {
            executable: symbol.clone(),
            value: *source,
        }),
        TransportSource::OutcomeSubject { owner, subject } => {
            let (source, _) = facts.body().dispatch_subject_origin(*owner, *subject);
            let super::super::body::SubjectOriginRoot::Value(source) = source else {
                return false;
            };
            children.push(TransportPosition::Value {
                executable: symbol.clone(),
                value: source,
            });
        }
        TransportSource::OpenConstructor(_) => {}
        TransportSource::CallableValue(_) => return false,
    }
    let _ = executable;
    true
}

/// What a position needs to name a callable demand's EXACT direct layout: the
/// position itself -- a closure standing among its own captures cannot read
/// them -- and a way to read the target's capture positions.
///
/// A derivation with nothing to read still answers; it answers with the generic
/// boxed callable, the one shape both ends of an unread edge can name.
pub(super) struct CallableReads<'a, 'l> {
    layouts: &'a mut ExecutableLayouts<'l>,
    position: &'a TransportPosition,
}

impl<'l> CallableReads<'_, 'l> {
    fn reborrow(&mut self) -> CallableReads<'_, 'l> {
        CallableReads {
            layouts: self.layouts,
            position: self.position,
        }
    }
}

fn reborrow_reads<'r, 'l>(reads: &'r mut Option<CallableReads<'_, 'l>>) -> Option<CallableReads<'r, 'l>> {
    reads.as_mut().map(CallableReads::reborrow)
}

/// The layout a type and demand describe with nothing read.
///
/// Naming a callable's exact direct layout means reading its target's capture
/// positions, so a derivation with no reads settles every callable on the
/// generic callable, carried as a `ValueRef` -- and, having nothing to wait on
/// and no capture cycle to cut, it always answers exactly.
///
/// Only the reads make an interrupted answer possible, so a return type that
/// could not express one would have to be chosen by the presence of the reads:
/// that means a second return type threaded through the whole recursion, for
/// one call site. The claim is cheaper stated here than paid for there.
pub(super) fn derived_transport_layout(
    world: &mut World,
    ty: Ty,
    demand: &RuntimeDemand,
    layouts: &[TransportLayout],
) -> TransportLayout {
    match joined_transport_layout(world, None, ty, demand, layouts) {
        RecipeLayout::Exact(layout) => layout,
        RecipeLayout::Cut(_) | RecipeLayout::Waiting => {
            unreachable!("a derivation that reads nothing has nothing to wait on and no capture cycle to cut")
        }
    }
}

fn joined_transport_layout(
    world: &mut World,
    mut reads: Option<CallableReads<'_, '_>>,
    ty: Ty,
    demand: &RuntimeDemand,
    layouts: &[TransportLayout],
) -> RecipeLayout {
    if let [first, rest @ ..] = layouts
        && rest.iter().all(|layout| layout == first)
    {
        return RecipeLayout::Exact(*first);
    }
    let generic = match layout_from_demand(world, reborrow_reads(&mut reads), ty, demand) {
        RecipeLayout::Exact(layout) => layout,
        interrupted => return interrupted,
    };
    if layouts.is_empty() {
        return RecipeLayout::Exact(generic);
    }
    let structural = match joined_tuple_structural(world, reborrow_reads(&mut reads), ty, demand, layouts) {
        Ok(Some(structural)) => structural,
        Ok(None) => generic.structural,
        Err(interrupted) => return interrupted,
    };
    let carrier = layouts.iter().any(|layout| layout.carrier.is_value_ref()) || generic.carrier.is_value_ref();
    RecipeLayout::Exact(TransportLayout {
        structural,
        carrier: if carrier {
            TransportCarrier::ValueRef(world.intern_value_lane(ty))
        } else {
            TransportCarrier::Absent
        },
    })
}

/// `Ok(None)` means these alternatives are not a tuple join at all -- the
/// position falls back to the layout its own demand describes.
fn joined_tuple_structural(
    world: &mut World,
    mut reads: Option<CallableReads<'_, '_>>,
    ty: Ty,
    demand: &RuntimeDemand,
    layouts: &[TransportLayout],
) -> Result<Option<ShapeId>, RecipeLayout> {
    let Some(field_tys) = decomposed_field_tys(world, ty, demand) else {
        return Ok(None);
    };
    if world.types_mut().lane_union(&ty).is_some() {
        return Ok(None);
    }
    let arity = field_tys.len();
    let all_tuples = layouts
        .iter()
        .all(|layout| world.tuple_arity(layout.structural) == Some(arity));
    let (true, Some(field_demands)) = (all_tuples, demand.shape.field_prefix(arity)) else {
        return Ok(None);
    };
    let mut fields = Vec::with_capacity(arity);
    let mut column = Vec::with_capacity(layouts.len());
    for (index, (field_ty, field_demand)) in field_tys.into_iter().zip(field_demands).enumerate() {
        column.clear();
        column.extend(
            layouts
                .iter()
                .map(|layout| tuple_field(world, layout.structural, index)),
        );
        match joined_transport_layout(world, reborrow_reads(&mut reads), field_ty, &field_demand, &column) {
            RecipeLayout::Exact(layout) => fields.push(layout),
            interrupted => return Err(interrupted),
        }
    }
    Ok(Some(world.intern_shape(ShapeDescr::Tuple(fields.into_boxed_slice()))))
}

pub(super) fn executable_key_for_transport_position(root: RootId, position: &TransportPosition) -> ExecutableKey {
    let symbol = position.executable();
    ExecutableKey {
        activation: ActivationKey {
            root,
            function: symbol.activation.function,
            arrow: symbol.activation.arrow,
            seat: symbol.activation.seat,
        },
        need: symbol.need,
    }
}

/// A direct edge orders by the SURFACE it is reached through, then by the
/// resolution it names — both canonically (fz-kdt.101), so the edge list a
/// construction wrapper publishes is a function of what the edges say.
fn compare_callable_direct_edges(left: &CallableDirectEdge, right: &CallableDirectEdge, types: &Types) -> Ordering {
    types
        .cmp_activation_tys(&left.surface_inputs, &right.surface_inputs)
        .then_with(|| left.resolution.semantic_cmp(&right.resolution, types))
}

fn extend_unique<'a, T: PartialEq + Clone + 'a>(target: &mut Vec<T>, values: impl IntoIterator<Item = &'a T>) {
    for value in values {
        if !target.contains(value) {
            target.push(value.clone());
        }
    }
}

fn surface_shapes(world: &mut World, surfaces: &BTreeSet<CallableSurface>) -> Vec<Box<[ShapeId]>> {
    surface_shapes_from_layouts(&surface_layouts(world, surfaces))
}

fn surface_shapes_from_layouts(layouts: &[Box<[TransportLayout]>]) -> Vec<Box<[ShapeId]>> {
    layouts
        .iter()
        .map(|layouts| layouts.iter().map(|layout| layout.structural).collect())
        .collect()
}

fn surface_layouts(world: &mut World, surfaces: &BTreeSet<CallableSurface>) -> Vec<Box<[TransportLayout]>> {
    // One shape row per surface, in the SAME order the surfaces are walked:
    // `publish_boundaries_for_callable` zips this result positionally with the
    // same `surfaces` set, so a boundary's `surface_arg_layouts` must be the
    // layouts of the surface it is published for. Sorting the rows here by
    // `ShapeId` (a mint-order index, the agenda's) broke that correspondence,
    // handing a surface the shapes of whichever surface happened to intern a
    // lower shape id -- a schedule-dependent boundary content, visible as the
    // members/boundary desync fz-kdt.108 closes.
    surfaces
        .iter()
        .map(|surface| {
            surface
                .inputs
                .iter()
                .copied()
                .map(|ty| {
                    let demand = boundary_runtime_demand(world, ty);
                    derived_transport_layout(world, ty, &demand, &[])
                })
                .collect::<Vec<_>>()
                .into_boxed_slice()
        })
        .collect()
}

fn callable_direct_edges(
    world: &mut World,
    edges: &[super::super::semantic::CallableFlowEdge],
) -> Vec<CallableDirectEdge> {
    edges
        .iter()
        .map(|edge| CallableDirectEdge {
            surface_inputs: edge.surface.inputs.clone().into_boxed_slice(),
            surface_arg_shapes: surface_shape(world, &edge.surface),
            resolution: ExecutableSymbol::new(&edge.resolution),
            capture_semantic_inputs: edge.capture_semantic_inputs.clone(),
            surface_semantic_inputs: edge.surface_semantic_inputs.clone(),
        })
        .collect()
}

fn surface_shape(world: &mut World, surface: &CallableSurface) -> Box<[ShapeId]> {
    surface
        .inputs
        .iter()
        .copied()
        .map(|ty| {
            let demand = boundary_runtime_demand(world, ty);
            derived_transport_layout(world, ty, &demand, &[]).structural
        })
        .collect::<Vec<_>>()
        .into_boxed_slice()
}

/// The layout one type and demand describe, walked recursively. A tuple field
/// is derived exactly as the whole value would be, from the field's own type
/// and its own demand.
fn layout_from_demand(
    world: &mut World,
    mut reads: Option<CallableReads<'_, '_>>,
    ty: Ty,
    demand: &RuntimeDemand,
) -> RecipeLayout {
    if demand.is_ignore() || world.types().is_empty(&ty) {
        return RecipeLayout::Exact(TransportLayout::structural(world.intern_shape(ShapeDescr::Nothing)));
    }
    if demand.is_callable() {
        return callable_layout_from_demand(world, reads, ty, demand);
    }
    if demand.shape == ShapeDemand::Matched && world.types().is_bitstring(&ty) {
        return RecipeLayout::Exact(TransportLayout::structural(world.intern_cursor_shape(ty)));
    }
    let (field_tys, field_demands) = match &demand.shape {
        ShapeDemand::Ignore => {
            return RecipeLayout::Exact(TransportLayout::structural(world.intern_shape(ShapeDescr::Nothing)));
        }
        ShapeDemand::Whole | ShapeDemand::Matched | ShapeDemand::Projected(_) | ShapeDemand::TupleFields(_) => {
            let Some(field_tys) = decomposed_field_tys(world, ty, demand) else {
                return RecipeLayout::Exact(TransportLayout::structural(value_lane_shape(world, ty)));
            };
            let Some(field_demands) = demand.shape.field_prefix(field_tys.len()) else {
                return RecipeLayout::Exact(TransportLayout::structural(value_lane_shape(world, ty)));
            };
            (field_tys, field_demands)
        }
    };
    let union = world.types_mut().lane_union(&ty);
    let mut field_demands = field_demands;
    if union.is_some()
        && let Some(tag) = field_demands.first_mut()
        && tag.is_ignore()
    {
        // The tag says which member a value is, so it travels whenever any
        // lane does.
        *tag = RuntimeDemand::whole();
    }
    let mut items = Vec::with_capacity(field_demands.len());
    for (field_ty, field_demand) in field_tys.into_iter().zip(&field_demands) {
        match layout_from_demand(world, reborrow_reads(&mut reads), field_ty, field_demand) {
            RecipeLayout::Exact(layout) => items.push(layout),
            interrupted => return interrupted,
        }
    }
    let items = items.into_boxed_slice();
    let shape = match union {
        Some(union) => ShapeDescr::Union {
            fields: items,
            variants: Rc::clone(&union.variants),
        },
        None => ShapeDescr::Tuple(items),
    };
    RecipeLayout::Exact(TransportLayout::structural(world.intern_shape(shape)))
}

/// The layout a CALLABLE demand produces, at every depth.
///
/// A demand that names its targets, and can read their capture positions, gets
/// the exact direct layout: the target's own identity beside the capture lanes
/// the caller will have to supply. Everything else gets the generic callable,
/// which names no function and carries no captures. Nothing static can stand in
/// for such a value, so it always travels in the `ValueRef` carrier and is
/// called through the apply seam: its layout is a function of the type alone,
/// and the two ends of a recursion edge, each asking with its own demand,
/// agree by construction.
fn callable_layout_from_demand(
    world: &mut World,
    reads: Option<CallableReads<'_, '_>>,
    ty: Ty,
    demand: &RuntimeDemand,
) -> RecipeLayout {
    if let Some(reads) = reads
        && let Some(exact) = exact_direct_callable_layout(world, reads.layouts, ty, demand, reads.position)
    {
        return exact;
    }
    let callable = world.intern_callable(CallableDescr {
        function: None,
        // A generic callable names no function, so it has no arity of its own;
        // it is never minted into a closure value.
        arity: 0,
        capture_layouts: Box::default(),
    });
    RecipeLayout::Exact(TransportLayout {
        structural: world.intern_shape(ShapeDescr::Callable(callable)),
        carrier: TransportCarrier::ValueRef(world.intern_value_lane(ty)),
    })
}

fn publish_boundaries_for_callable(
    world: &mut World,
    facts: &mut TransportFactsBuilder,
    callable: CallableId,
    surfaces: &BTreeSet<CallableSurface>,
    surface_layouts: &[Box<[TransportLayout]>],
    published_value_ty: Ty,
    resolution_symbols: &[Vec<ExecutableSymbol>],
    publication: Option<TransportPosition>,
) -> BTreeMap<CallableSurface, BoundaryId> {
    assert_eq!(
        surfaces.len(),
        surface_layouts.len(),
        "boundary surface layouts must align with published surfaces"
    );
    assert_eq!(
        surfaces.len(),
        resolution_symbols.len(),
        "boundary resolution symbols must align with published surfaces"
    );
    let mut boundaries_by_surface = BTreeMap::new();
    for ((surface, arg_layouts), resolutions) in surfaces
        .iter()
        .zip(surface_layouts.iter())
        .zip(resolution_symbols.iter())
    {
        let published_value_lane = world.intern_value_lane(published_value_ty);
        let boundary = world.intern_boundary(BoundaryDescr {
            callable,
            surface_arg_layouts: arg_layouts.clone(),
            published_value_lane,
        });
        if let Some(position) = publication.clone() {
            facts.record_boundary(boundary, position);
        }
        facts.record_boundary_resolutions(boundary, resolutions);
        boundaries_by_surface.insert(surface.clone(), boundary);
    }
    boundaries_by_surface
}

fn boundary_resolution_symbols_for_flow_surfaces(
    flow: &CallableFlowFact,
    surfaces: &BTreeSet<CallableSurface>,
) -> Vec<Vec<ExecutableSymbol>> {
    surfaces
        .iter()
        .map(|surface| {
            flow.first_class_edges
                .iter()
                .filter(|edge| &edge.surface == surface)
                .map(|edge| ExecutableSymbol::new(&edge.resolution))
                .collect::<Vec<_>>()
        })
        .collect()
}

/// The field types of a value that travels field by field under `demand`, or
/// `None` for one that travels as a single value lane.
///
/// This is the one answer to how a tuple travels. A demand that names fields
/// is already inside the lane budget, so the value travels as those fields. A
/// demand for the whole value decomposes an exact tuple type only while its
/// fields fit the budget; a wider tuple is built once and travels by
/// reference, as a value of an inexact tuple type does.
fn decomposed_field_tys(world: &mut World, ty: Ty, demand: &RuntimeDemand) -> Option<Vec<Ty>> {
    let Some(fields) = exact_tuple_field_tys(world, ty) else {
        return lane_union_field_tys(world, ty, demand);
    };
    if (demand.shape.travels_whole() || demand.shape == ShapeDemand::Matched)
        && !demand.is_callable()
        && !fits_lane_budget(world, &fields)
    {
        return None;
    }
    Some(fields)
}

/// The lane types of a union of tagged tuples and bare atoms that `demand`
/// only reads field by field. A union asked for whole travels as one reference,
/// because building it back from lanes would have to pick the member to build.
fn lane_union_field_tys(world: &mut World, ty: Ty, demand: &RuntimeDemand) -> Option<Vec<Ty>> {
    if !matches!(demand.shape, ShapeDemand::TupleFields(_)) || demand.is_callable() {
        return None;
    }
    let fields = world.types_mut().lane_union(&ty)?.fields.to_vec();
    fits_lane_budget(world, &fields).then_some(fields)
}

/// The field types of a value that travels as lanes whatever the demand: an
/// exact tuple's, or a lane union's.
fn laned_field_tys(world: &mut World, ty: Ty) -> Option<Vec<Ty>> {
    exact_tuple_field_tys(world, ty).or_else(|| world.types_mut().lane_union(&ty).map(|union| union.fields.to_vec()))
}

/// Whether `demand` asks for a value as it stands, without reading into it or
/// calling it.
fn read_whole_from_its_cell(demand: &RuntimeDemand) -> bool {
    demand.shape.travels_whole() && !demand.is_callable()
}

/// Whether a value of type `ty` is an exact tuple that `demand` asks to travel
/// as one value lane.
fn tuple_travels_whole(world: &mut World, ty: Ty, demand: &RuntimeDemand) -> bool {
    world.types().exact_tuple_arity(&ty).is_some() && decomposed_field_tys(world, ty, demand).is_none()
}

/// Whether whole values of these field types travel together inside the lane
/// budget.
fn fits_lane_budget(world: &mut World, fields: &[Ty]) -> bool {
    let mut lanes = 0;
    for field in fields {
        lanes += whole_value_lanes(world, *field);
        if lanes > TUPLE_LANE_BUDGET {
            return false;
        }
    }
    true
}

/// The lanes a whole value of type `ty` travels in: its fields' lanes for an
/// exact tuple inside the budget, one for anything else.
///
/// Memoized per type: a tuple type that shares its fields is counted once per
/// distinct field type, not once per path to it.
fn whole_value_lanes(world: &mut World, ty: Ty) -> usize {
    if let Some(lanes) = world.whole_value_lane_counts.get(&ty).copied() {
        return lanes;
    }
    let lanes = count_whole_value_lanes(world, ty);
    world.whole_value_lane_counts.insert(ty, lanes);
    lanes
}

fn count_whole_value_lanes(world: &mut World, ty: Ty) -> usize {
    let Some(fields) = exact_tuple_field_tys(world, ty) else {
        return 1;
    };
    let mut lanes = 0;
    for field in fields {
        lanes += whole_value_lanes(world, field);
        if lanes > TUPLE_LANE_BUDGET {
            return 1;
        }
    }
    lanes
}

fn exact_tuple_field_tys(world: &mut World, ty: Ty) -> Option<Vec<Ty>> {
    let arity = world.types().exact_tuple_arity(&ty)?;
    Some(tuple_field_tys(world, ty, arity))
}

/// The layout of a value that arrives whole, in one lane, whatever its readers
/// ask of it. A decision builds the value it hands an arm and the runtime
/// builds the ones it hands a receive outcome or a handler, so the entry's
/// parameter is that one lane.
pub(super) fn whole_value_layout(world: &mut World, ty: Ty) -> TransportLayout {
    TransportLayout::structural(value_lane_shape(world, ty))
}

fn value_lane_shape(world: &mut World, ty: Ty) -> ShapeId {
    let lane = world.intern_value_lane(ty);
    world.intern_shape(ShapeDescr::Lane(lane))
}

fn tuple_field_tys(world: &mut World, ty: Ty, arity: usize) -> Vec<Ty> {
    let any = world.types_mut().any();
    let mut fields = world.types_mut().tuple_projections(&ty, arity);
    if fields.len() < arity {
        fields.resize(arity, any);
    } else if fields.len() > arity {
        fields.truncate(arity);
    }
    fields
}

fn boundary_runtime_demand(world: &mut World, ty: Ty) -> RuntimeDemand {
    let Some(clauses) = world.types_mut().callable_clauses(&ty) else {
        if let Some(fields) = exact_tuple_field_tys(world, ty) {
            return RuntimeDemand::tuple_fields(
                fields
                    .into_iter()
                    .map(|field_ty| boundary_runtime_demand(world, field_ty))
                    .collect(),
            );
        }
        return RuntimeDemand::whole();
    };
    RuntimeDemand::callable(CallableDemand {
        unnamed: clauses
            .into_iter()
            .map(|clause| CallableSurface::new(clause.args, world.types_mut()))
            .collect::<BTreeSet<_>>(),
        targets: BTreeSet::new(),
        opaque: false,
        escape: true,
    })
}

#[cfg(test)]
#[path = "transport_test.rs"]
mod transport_test;
