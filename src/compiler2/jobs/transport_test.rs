//! The closure-call form is one answer with three states, so each state is
//! reachable from a callee layout and a callsite summary alone.

use super::super::transport::{ClosureCallForm, closure_call_form};
use crate::compiler2::artifact::ClosureCallEdge;
use crate::compiler2::drive_harness::{Drive, Settled};
use crate::compiler2::dump::DumpStage;
use crate::compiler2::identity::{ExecutableNeed, ModuleId, RootId};
use crate::compiler2::pull::TransportLayout;
use crate::compiler2::semantic::{CallSiteSummary, CallTargetSummary, SelectedCallee};
use crate::compiler2::transport::{
    CallableDescr, LaneDescr, ShapeDescr, TransportCarrier, TransportClass, TransportPosition,
};
use crate::compiler2::{ActivationKey, FunctionId, Ty, World};
use crate::fz_ir::CalleeCheck;

/// A target that takes `captures` values beyond the arity its source was
/// written with, and a callsite summary naming exactly that target.
fn one_target(world: &mut World, name: &str, surface_arity: usize, captures: usize) -> (FunctionId, CallSiteSummary) {
    let int = world.types_mut().int();
    let function = world.reference_function(ModuleId::GLOBAL, name, surface_arity);
    let inputs = vec![int; surface_arity + captures];
    let activation = ActivationKey::from_inputs(RootId::for_test(1), function, &inputs, world.types_mut());
    assert_eq!(world.activation_capture_count(&activation), captures);
    let summary = CallSiteSummary {
        last_resort: None,
        targets: vec![CallTargetSummary {
            selector: None,
            narrowed: false,
            callee: SelectedCallee::Function(function),
            surface_inputs: vec![int; surface_arity],
            activation: Some(activation),
            activation_inputs: None,
            extern_params: None,
            extern_projects: None,
            return_ty: Some(int),
        }],
        return_ty: Some(int),
    };
    (function, summary)
}

/// A callable carrier naming `function` and holding `captures` capture lanes.
fn callable_layout(world: &mut World, function: Option<FunctionId>, captures: usize) -> TransportLayout {
    let int = world.types_mut().int();
    let lane = world.intern_lane(LaneDescr {
        ty: int,
        class: TransportClass::Value,
    });
    let capture = TransportLayout::structural(world.intern_shape(ShapeDescr::Lane(lane)));
    let callable = world.intern_callable(CallableDescr {
        function,
        arity: 0,
        capture_layouts: vec![capture; captures].into_boxed_slice(),
    });
    TransportLayout::structural(world.intern_shape(ShapeDescr::Callable(callable)))
}

fn lane_layout(world: &mut World, ty: Ty) -> TransportLayout {
    let lane = world.intern_lane(LaneDescr {
        ty,
        class: TransportClass::Value,
    });
    TransportLayout::structural(world.intern_shape(ShapeDescr::Lane(lane)))
}

/// The caller holds the target's captures, so it calls the target directly and
/// hands it those captures as ordinary arguments.
#[test]
fn a_callable_holding_the_targets_captures_calls_it_directly() {
    let mut world = World::new();
    let (function, summary) = one_target(&mut world, "adds", 1, 1);
    let callee = callable_layout(&mut world, Some(function), 1);

    let form = closure_call_form(
        &mut world,
        callee,
        Some(&summary),
        ExecutableNeed::Value,
        CalleeCheck::Proven,
    );

    let ClosureCallForm::Direct {
        edge: ClosureCallEdge::Direct { target, capture_count },
        target: row,
    } = form
    else {
        panic!("a callable carrying the target's one capture should call it directly");
    };
    assert_eq!(target.activation.function, function);
    assert_eq!(capture_count, 1);
    assert!(
        matches!(row.callee, SelectedCallee::Function(named) if named == function),
        "the answer carries the summary row it was decided from, so lowering asks nothing twice"
    );
}

/// A target that declares no captures asks the caller for nothing, so a
/// capture-free callable still calls it directly.
#[test]
fn a_capture_free_target_is_called_directly_with_no_captures() {
    let mut world = World::new();
    let (function, summary) = one_target(&mut world, "plain", 1, 0);
    let callee = callable_layout(&mut world, Some(function), 0);

    let form = closure_call_form(
        &mut world,
        callee,
        Some(&summary),
        ExecutableNeed::Value,
        CalleeCheck::Proven,
    );

    assert!(
        matches!(
            form,
            ClosureCallForm::Direct {
                edge: ClosureCallEdge::Direct { capture_count: 0, .. },
                ..
            }
        ),
        "a target declaring no captures is still a direct call"
    );
}

/// A value travelling in the boxed carrier is one word the caller cannot take
/// apart, so the call goes through the apply seam however well the callsite
/// knows its target.
#[test]
fn a_value_ref_carrier_calls_through_the_seam_even_with_one_named_target() {
    let mut world = World::new();
    let (function, summary) = one_target(&mut world, "adds", 1, 1);
    let lane = {
        let int = world.types_mut().int();
        world.intern_lane(LaneDescr {
            ty: int,
            class: TransportClass::Value,
        })
    };
    let mut callee = callable_layout(&mut world, Some(function), 1);
    callee.carrier = TransportCarrier::ValueRef(lane);

    let form = closure_call_form(
        &mut world,
        callee,
        Some(&summary),
        ExecutableNeed::Value,
        CalleeCheck::Proven,
    );

    assert!(matches!(form, ClosureCallForm::Seam { .. }));
}

/// A bare lane holding a fun is the same word by another spelling: a callable
/// has no raw representation, so its lane IS the closure pointer.
#[test]
fn a_bare_fun_lane_calls_through_the_seam() {
    let mut world = World::new();
    let fun = {
        let int = world.types_mut().int();
        world.types_mut().arrow(&[int], int)
    };
    let callee = lane_layout(&mut world, fun);

    let form = closure_call_form(&mut world, callee, None, ExecutableNeed::Value, CalleeCheck::Proven);

    assert!(matches!(form, ClosureCallForm::Seam { .. }));
}

/// No word to call through and no evidence that anything could be called: the
/// call never happens, and the form says so rather than inventing a target.
#[test]
fn a_callee_with_neither_a_word_nor_evidence_is_a_dead_call() {
    let mut world = World::new();
    let nothing = world.intern_shape(ShapeDescr::Nothing);

    let form = closure_call_form(
        &mut world,
        TransportLayout::structural(nothing),
        None,
        ExecutableNeed::Value,
        CalleeCheck::Proven,
    );

    assert!(matches!(form, ClosureCallForm::Dead));
}

/// The callsite summary names a target that declares a capture, and transport
/// delivered a callee carrying neither that capture nor a word the seam could
/// open. Two authorities have contradicted each other about one value, which
/// is a compiler defect and stops as one.
///
/// The expected text is pinned because the calculator reads interned ids out
/// of the world, and a malformed one would panic somewhere else entirely.
#[test]
#[should_panic(expected = "carries neither the captures of the 1 target(s) its callsite names")]
fn a_callee_supplying_neither_captures_nor_a_word_is_a_contradiction() {
    let mut world = World::new();
    let (_function, summary) = one_target(&mut world, "needs_capture", 1, 1);
    let callee = callable_layout(&mut world, None, 0);

    let _ = closure_call_form(
        &mut world,
        callee,
        Some(&summary),
        ExecutableNeed::Value,
        CalleeCheck::Proven,
    );
}

#[cfg(test)]
mod tests {
    use super::super::*;

    #[test]
    fn same_source_capture_requirements_retain_concrete_zero_lane_children() {
        let mut world = World::new();
        let module = super::super::super::super::identity::ModuleId::GLOBAL;
        let function = world.reference_function(module, "holder", 0);
        let captured = world.reference_function(module, "captured", 0);
        let nothing = TransportLayout::structural(world.intern_shape(ShapeDescr::Nothing));
        let captured = world.intern_callable(CallableDescr {
            function: Some(captured),
            arity: 0,
            capture_layouts: Box::default(),
        });
        let captured = TransportLayout::structural(world.intern_shape(ShapeDescr::Callable(captured)));
        let left = CallableDescr {
            function: Some(function),
            arity: 0,
            capture_layouts: Box::new([tuple_layout(&mut world, &[nothing, captured])]),
        };
        let right = CallableDescr {
            capture_layouts: Box::new([tuple_layout(&mut world, &[captured, nothing])]),
            ..left.clone()
        };
        let expected = CallableDescr {
            capture_layouts: Box::new([tuple_layout(&mut world, &[captured, captured])]),
            ..left.clone()
        };
        for (left, right) in [(&left, &right), (&right, &left)] {
            let combined = combine_callable_requirements(&mut world, left, right)
                .expect("one activation's unused slot does not erase another activation's concrete child");
            assert_eq!(combined, expected);
            assert!(world.layout_physical_lanes(combined.capture_layouts[0]).is_empty());
        }
    }

    #[test]
    fn incompatible_capture_requirements_do_not_invent_a_source_payload() {
        let mut world = World::new();
        let function = world.reference_function(super::super::super::super::identity::ModuleId::GLOBAL, "capturing", 0);
        let int = world.types_mut().int();
        let float = world.types_mut().float();
        let left = CallableDescr {
            function: Some(function),
            arity: 0,
            capture_layouts: Box::new([TransportLayout::structural(value_lane_shape(&mut world, int))]),
        };
        let right = CallableDescr {
            capture_layouts: Box::new([TransportLayout::structural(value_lane_shape(&mut world, float))]),
            ..left.clone()
        };
        assert!(
            combine_callable_requirements(&mut world, &left, &right).is_none(),
            "target requirements alone do not prove that the source retained a whole boxed payload"
        );
    }

    #[test]
    fn exact_callable_owner_keeps_typed_target_evidence_from_a_generic_source() {
        let mut world = World::new();
        let function = world.reference_function(super::super::super::super::identity::ModuleId::GLOBAL, "target", 0);
        let ty = world
            .types_mut()
            .fn_ref_lit(crate::types::ClosureTarget(function.as_u32()), 0);
        let activation = super::super::super::super::ActivationKey::from_inputs(
            super::super::super::super::RootId::for_test(0),
            function,
            &[],
            world.types_mut(),
        );
        let executable = ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::Value,
        };
        let resolution = ExecutableSymbol::new(&executable);
        let surface = CallableSurface::new(Vec::new(), world.types_mut());
        let demand = RuntimeDemand::callable(CallableDemand {
            unnamed: BTreeSet::from([surface.clone()]),
            targets: BTreeSet::from([CallableTarget {
                surface,
                activation,
                activation_inputs: Vec::new(),
                need: ExecutableNeed::Value,
            }]),
            opaque: false,
            escape: false,
        });
        let generic = world.intern_callable(CallableDescr {
            function: None,
            arity: 0,
            capture_layouts: Box::default(),
        });
        let exact = world.intern_callable(CallableDescr {
            function: Some(function),
            arity: 0,
            capture_layouts: Box::default(),
        });
        let layout = TransportLayout::structural(world.intern_shape(ShapeDescr::Callable(exact)));
        let position = TransportPosition::Value {
            executable: resolution.clone(),
            value: ValueId::from_u32(0),
        };
        let mut source = TransportFactsBuilder::default();
        source.record_callable(generic, std::slice::from_ref(&resolution), &[], &[], &[]);

        let owner = project_owner_answer(&mut world, &source, layout, ty, &demand, &position);

        assert_eq!(
            owner.layout, layout,
            "projection preserves the consumer's exact zero-lane layout"
        );
        assert_eq!(
            owner.callable_facts.len(),
            1,
            "the owner publishes only its own callable descriptor"
        );
        assert_eq!(
            owner.callable_facts[&exact].resolutions.as_ref(),
            &[resolution],
            "typed target evidence survives a generic-to-exact representation change"
        );
        assert!(owner.construction.is_none());
        assert!(
            owner.boundary_facts.is_empty(),
            "a direct-only consumer creates no runtime boundary"
        );
    }

    #[test]
    fn tuple_carrier_comes_from_the_composite_demand_not_its_child_lanes() {
        let mut world = World::new();
        let atom = world.types_mut().atom();
        let any = world.types_mut().any();
        let nothing = world.intern_shape(ShapeDescr::Nothing);
        let atom_lane = value_lane_shape(&mut world, atom);
        let any_lane_id = world.intern_value_lane(any);
        let any_lane = world.intern_shape(ShapeDescr::Lane(any_lane_id));
        let child = TransportLayout {
            structural: any_lane,
            carrier: TransportCarrier::ValueRef(any_lane_id),
        };
        let partial_layout = tuple_layout(&mut world, &[TransportLayout::structural(nothing), child]);
        assert_eq!(partial_layout.carrier, TransportCarrier::Absent);
        let ShapeDescr::Tuple(fields) = world.shape(partial_layout.structural) else {
            panic!("the partial composite should retain its tuple field positions")
        };
        assert_eq!(fields.as_ref(), &[TransportLayout::structural(nothing), child]);

        let complete_fields = [TransportLayout::structural(atom_lane), child];
        let whole = tuple_layout(&mut world, &complete_fields);
        assert_eq!(whole.carrier, TransportCarrier::Absent);
        assert_eq!(
            world.shape(whole.structural),
            &ShapeDescr::Tuple(Box::new([TransportLayout::structural(atom_lane), child,]))
        );

        assert!(
            !tuple_layout(&mut world, &complete_fields).carrier.is_value_ref(),
            "tuple composition never manufactures the composite carrier",
        );
    }

    #[test]
    fn tuple_child_carrier_lane_must_cover_its_field_type() {
        let mut world = World::new();
        let atom = world.types_mut().atom();
        let int = world.types_mut().int();
        let any = world.types_mut().any();
        let tuple_ty = world.types_mut().tuple(&[atom]);
        let nothing = world.intern_shape(ShapeDescr::Nothing);
        let int_lane = world.intern_value_lane(int);
        let any_lane = world.intern_value_lane(any);
        let mismatched = world.intern_shape(ShapeDescr::Tuple(Box::new([TransportLayout {
            structural: nothing,
            carrier: TransportCarrier::ValueRef(int_lane),
        }])));
        let covering = world.intern_shape(ShapeDescr::Tuple(Box::new([TransportLayout {
            structural: nothing,
            carrier: TransportCarrier::ValueRef(any_lane),
        }])));

        assert!(!shape_carries(&mut world, mismatched, tuple_ty));
        assert!(shape_carries(&mut world, covering, tuple_ty));
    }

    #[test]
    fn same_arity_tuple_join_keeps_a_child_carrier_local() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let tuple_ty = world.types_mut().tuple(&[int]);
        let lane = world.intern_value_lane(int);
        let scalar = world.intern_shape(ShapeDescr::Lane(lane));
        let structural_child = TransportLayout::structural(scalar);
        let carried_child = TransportLayout {
            structural: scalar,
            carrier: TransportCarrier::ValueRef(lane),
        };
        let structural_tuple = tuple_layout(&mut world, &[structural_child]);
        let carried_tuple = tuple_layout(&mut world, &[carried_child]);
        let joined = derived_transport_layout(
            &mut world,
            tuple_ty,
            &RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole()]),
            &[structural_tuple, carried_tuple],
        );

        assert_eq!(joined.carrier, TransportCarrier::Absent);
        let ShapeDescr::Tuple(fields) = world.shape(joined.structural) else {
            panic!("same-arity tuple alternatives should join field by field")
        };
        assert_eq!(fields.as_ref(), &[carried_child]);
    }

    #[test]
    fn generic_tuple_layout_retains_a_nested_first_class_carrier() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let callable_ty = world.types_mut().fn_ref_lit(crate::types::ClosureTarget(7), 1);
        let tuple_ty = world.types_mut().tuple(&[int, callable_ty]);
        let demand = RuntimeDemand::tuple_fields(vec![
            RuntimeDemand::whole(),
            RuntimeDemand::callable(CallableDemand::escaped()),
        ]);
        let layout = derived_transport_layout(&mut world, tuple_ty, &demand, &[]);

        assert_eq!(layout.carrier, TransportCarrier::Absent);
        let ShapeDescr::Tuple(fields) = world.shape(layout.structural) else {
            panic!("the exact tuple demand should produce a recursive tuple layout")
        };
        assert!(fields[1].carrier.is_value_ref());
        assert!(matches!(world.shape(fields[1].structural), ShapeDescr::Callable(_)));
    }

    #[test]
    fn generic_whole_exact_tuple_stays_complete_and_decomposed() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let tuple_ty = world.types_mut().tuple(&[int, int]);
        let layout = derived_transport_layout(&mut world, tuple_ty, &RuntimeDemand::whole(), &[]);

        assert_eq!(layout.carrier, TransportCarrier::Absent);
        let ShapeDescr::Tuple(fields) = world.shape(layout.structural) else {
            panic!("Whole over an exact tuple must retain complete field layouts")
        };
        assert_eq!(fields.len(), 2);
        assert!(fields.iter().all(|field| field.carrier == TransportCarrier::Absent));
        assert!(
            fields
                .iter()
                .all(|field| matches!(world.shape(field.structural), ShapeDescr::Lane(_)))
        );
    }

    /// The whole-value layout of a tuple type: `Some(n)` when it travels as
    /// `n` field layouts, `None` when it travels as one value lane.
    fn whole_tuple_field_count(world: &mut World, ty: Ty) -> Option<usize> {
        let layout = derived_transport_layout(world, ty, &RuntimeDemand::whole(), &[]);
        match world.shape(layout.structural) {
            ShapeDescr::Tuple(fields) => Some(fields.len()),
            ShapeDescr::Lane(_) => None,
            other => panic!("a whole tuple travels as fields or as one lane, not {other:?}"),
        }
    }

    /// A tuple travels field by field only while its fields fit the lane
    /// budget. One field more and the tuple is built once and handed over as a
    /// reference, so a function that takes it has one parameter for it, not
    /// one per field.
    #[test]
    fn a_whole_tuple_past_the_lane_budget_travels_as_one_value_lane() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let at_budget = world.types_mut().tuple(&[int; TUPLE_LANE_BUDGET]);
        let past_budget = world.types_mut().tuple(&[int; TUPLE_LANE_BUDGET + 1]);

        assert_eq!(whole_tuple_field_count(&mut world, at_budget), Some(TUPLE_LANE_BUDGET));
        assert_eq!(whole_tuple_field_count(&mut world, past_budget), None);
    }

    /// The budget counts the lanes of nested tuples. A pair is two lanes
    /// wherever it sits, so a tuple of pairs fits only while the pairs' lanes
    /// do. A nested tuple that is itself past the budget is one lane to the
    /// tuple that holds it.
    #[test]
    fn the_lane_budget_counts_the_lanes_of_nested_tuples() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let pair = world.types_mut().tuple(&[int, int]);
        let pairs_at_budget = world.types_mut().tuple(&[pair; TUPLE_LANE_BUDGET / 2]);
        let pairs_past_budget = world.types_mut().tuple(&[pair; TUPLE_LANE_BUDGET / 2 + 1]);
        let wide = world.types_mut().tuple(&[int; TUPLE_LANE_BUDGET + 1]);
        let holds_a_wide_tuple = world.types_mut().tuple(&[wide, int]);

        assert_eq!(
            whole_tuple_field_count(&mut world, pairs_at_budget),
            Some(TUPLE_LANE_BUDGET / 2)
        );
        assert_eq!(whole_tuple_field_count(&mut world, pairs_past_budget), None);
        assert_eq!(
            whole_tuple_field_count(&mut world, holds_a_wide_tuple),
            Some(2),
            "the wide field is one lane, so the pair around it still travels as fields"
        );
    }

    /// A tuple that shares its fields is a few type handles and a tree of
    /// leaves. How many lanes a whole value travels in is a question about each
    /// handle once, so a doubling tuple is counted in time linear in its depth.
    #[test]
    fn counting_the_lanes_of_a_doubling_tuple_visits_each_shared_field_once() {
        const DEPTH: usize = 20;
        let mut world = World::new();
        let int = world.types_mut().int();
        let tower = (0..DEPTH).fold(int, |inner, _| world.types_mut().tuple(&[inner, inner]));

        let before = world.types().descr_reads();
        let lanes = whole_value_lanes(&mut world, tower);
        let reads = world.types().descr_reads() - before;

        assert_eq!(lanes, 1, "a tuple past the budget travels as one lane");
        assert!(reads <= 8 * DEPTH, "{reads} descriptor reads for a tower of {DEPTH}");
    }

    /// A consumer that reads two fields of a wide tuple asks for two lanes,
    /// and the tuple travels as those two fields however many it has.
    #[test]
    fn a_wide_tuple_read_by_a_few_fields_travels_as_those_fields() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let wide = world.types_mut().tuple(&[int; TUPLE_LANE_BUDGET * 4]);
        let demand = RuntimeDemand::tuple_fields(vec![
            RuntimeDemand::whole(),
            RuntimeDemand::ignore(),
            RuntimeDemand::whole(),
        ]);

        let layout = derived_transport_layout(&mut world, wide, &demand, &[]);

        let ShapeDescr::Tuple(fields) = world.shape(layout.structural).clone() else {
            panic!("a field reading inside the budget keeps the tuple decomposed")
        };
        let lanes = fields
            .iter()
            .filter(|field| matches!(world.shape(field.structural), ShapeDescr::Lane(_)))
            .count();
        assert_eq!(lanes, 2, "only the two fields that were read travel");
    }

    #[test]
    fn generic_partial_exact_tuple_fills_omitted_trailing_fields_with_nothing() {
        let mut world = World::new();
        let atom = world.types_mut().atom();
        let int = world.types_mut().int();
        let tuple_ty = world.types_mut().tuple(&[atom, atom, int, atom]);
        let demand = RuntimeDemand::tuple_fields(vec![
            RuntimeDemand::ignore(),
            RuntimeDemand::ignore(),
            RuntimeDemand::whole(),
        ]);
        let layout = derived_transport_layout(&mut world, tuple_ty, &demand, &[]);

        assert_eq!(layout.carrier, TransportCarrier::Absent);
        let ShapeDescr::Tuple(fields) = world.shape(layout.structural) else {
            panic!("a tuple demand prefix must retain the exact tuple's positions")
        };
        assert_eq!(fields.len(), 4);
        assert!(matches!(world.shape(fields[0].structural), ShapeDescr::Nothing));
        assert!(matches!(world.shape(fields[1].structural), ShapeDescr::Nothing));
        assert!(matches!(world.shape(fields[2].structural), ShapeDescr::Lane(_)));
        assert!(matches!(world.shape(fields[3].structural), ShapeDescr::Nothing));

        // A demand vector longer than the tuple it is read against describes a
        // DIFFERENT tuple -- one clause of a value spanning arities read
        // further than this one has fields. The surplus names no field here and
        // is dropped; the fields that do exist keep their own lanes rather than
        // boxing the whole value over a position it never had.
        let overlong = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole(); 5]);
        let layout = derived_transport_layout(&mut world, tuple_ty, &overlong, &[]);

        assert_eq!(layout.carrier, TransportCarrier::Absent);
        let ShapeDescr::Tuple(fields) = world.shape(layout.structural) else {
            panic!("a surplus field demand must not box the positions the tuple does have")
        };
        assert_eq!(fields.len(), 4);
        assert!(
            fields
                .iter()
                .all(|field| matches!(world.shape(field.structural), ShapeDescr::Lane(_)))
        );
    }

    #[test]
    fn equal_layout_join_returns_without_minting_a_generic_alternative() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let nothing = world.intern_shape(ShapeDescr::Nothing);
        let exact = TransportLayout::structural(nothing);
        let before = (world.shape_count(), world.lane_count());

        let joined = derived_transport_layout(&mut world, int, &RuntimeDemand::whole(), &[exact, exact]);

        assert_eq!(joined, exact);
        assert_eq!(
            (world.shape_count(), world.lane_count()),
            before,
            "an exact concordant join must not construct an unused generic layout",
        );
    }
}

/// Every position of the settled program whose layout is a callable naming no
/// function, with the carrier that position settled on.
fn generic_callable_carriers(settled: &Settled) -> Vec<(TransportPosition, TransportCarrier)> {
    let world = settled.world();
    settled
        .backend_program()
        .executables()
        .iter()
        .flat_map(|executable| executable.abi.transport.position_layouts.iter())
        .filter_map(|(position, layout)| match world.shape(layout.structural) {
            ShapeDescr::Callable(callable) if world.callable(*callable).function.is_none() => {
                Some((position.clone(), layout.carrier))
            }
            _ => None,
        })
        .collect()
}

/// A callable that names no function has nothing static to stand in for the
/// value, so it is carried wherever it appears: the two ends of a recursion
/// edge, which each derive their layout from their own demand, cannot disagree
/// on whether it travels.
#[test]
fn a_callable_naming_no_function_is_carried_at_every_position_it_appears() {
    for fixture in [1126, 1127] {
        let settled = Drive::fixture(fixture).dump_stage(DumpStage::Backend);
        let carriers = generic_callable_carriers(&settled);

        assert!(
            carriers
                .iter()
                .any(|(position, _)| matches!(position, TransportPosition::ExecutableReturn { .. })),
            "fixture {fixture} returns a callable that names no function"
        );
        let uncarried: Vec<_> = carriers
            .iter()
            .filter(|(_, carrier)| !matches!(carrier, TransportCarrier::ValueRef(_)))
            .collect();
        assert!(
            uncarried.is_empty(),
            "fixture {fixture} leaves generic callables uncarried: {uncarried:?}"
        );
    }
}

/// A tuple return whose three fields are calls to three not-yet-settled
/// functions stands on all three interfaces, and its job does not start until
/// they have settled: the reaches its cuts ask and the interfaces they clear
/// are gates, so the interface is derived in one run that stops for nothing.
#[test]
fn a_recipe_with_three_unready_children_starts_once_all_three_have_settled() {
    use crate::compiler2::world::{JobCompletion, World};
    use crate::compiler2::{CodeSubmission, Compiler2, FactKey, Job, RootSubmission};
    use crate::telemetry::ConfiguredTelemetry;

    let tel = ConfiguredTelemetry::new();
    let runs = std::rc::Rc::new(std::cell::RefCell::new(Vec::<(Job, Vec<FactKey>, Vec<FactKey>)>::new()));
    let observed = std::rc::Rc::clone(&runs);
    tel.attach_raw_event2::<World, JobCompletion, _>(
        &["fz", "compiler2", "work_graph", "applied"],
        move |_, _, _, world, completion| {
            let blocked = completion
                .step
                .blocked
                .iter()
                .filter_map(|use_| use_.fact().fact().cloned())
                .collect();
            let reads = world
                .job_reads(&completion.job)
                .iter()
                .map(|read| read.fact().clone())
                .collect();
            observed.borrow_mut().push((completion.job.clone(), blocked, reads));
        },
    );
    let mut compiler = Compiler2::new(tel);
    compiler.submit_code(CodeSubmission {
        name: Some("three_unready.fz".to_string()),
        text: "def a(x), do: x + 1\ndef b(x), do: {x, x}\ndef c(x), do: [x]\ndef main() do\n  x = a(1)\n  y = b(2)\n  z = c(3)\n  {{x, y, z}, {z, y, x}}\nend\n"
            .to_string(),
    });
    let root = compiler.submit_root(RootSubmission {
        module_name: None,
        name: "main".to_string(),
        arity: 0,
        need: ExecutableNeed::Value,
    });
    let main = compiler.root_function(root);
    compiler.compile_root_jit(root).expect("compiles");

    let runs = runs.borrow();
    let main_interface_runs: Vec<_> = runs
        .iter()
        .filter(|(job, _, _)| matches!(job, Job::DeriveTransportInterface(executable) if executable.activation.function == main))
        .collect();
    assert_eq!(
        main_interface_runs.len(),
        1,
        "the interface is derived in one run: {:?}",
        main_interface_runs
            .iter()
            .map(|(_, blocked, _)| blocked)
            .collect::<Vec<_>>()
    );
    let (_, blocked, reads) = main_interface_runs[0];
    assert!(
        blocked.is_empty(),
        "nothing it stands on is missing when it starts: {blocked:?}"
    );
    let interface_reads = reads
        .iter()
        .filter(
            |fact| matches!(fact, FactKey::TransportInterface(executable) if executable.activation.function != main),
        )
        .count();
    assert_eq!(
        interface_reads, 3,
        "a tuple of three calls stands on their three interfaces"
    );
}

/// A cycle's cut edge is chosen by the functions' typed origins, not by the
/// order their ids were minted: the same two functions minted in either order
/// cut the same edge, and a function's copies are cut in both directions.
#[test]
fn the_cut_return_edge_follows_typed_origin_not_mint_order() {
    use super::return_edge_is_cut;
    use crate::compiler2::types::{ClosureTarget, Types};

    // `alpha` orders before `beta`; each `Types` mints them in the other order.
    let mut alpha_first = Types::new();
    alpha_first.define_test_callable(ClosureTarget(1), "alpha", 0);
    alpha_first.define_test_callable(ClosureTarget(2), "beta", 0);
    let mut beta_first = Types::new();
    beta_first.define_test_callable(ClosureTarget(1), "beta", 0);
    beta_first.define_test_callable(ClosureTarget(2), "alpha", 0);
    let (one, two) = (FunctionId::from_coordinate(1), FunctionId::from_coordinate(2));

    // owner beta calling callee alpha: alpha does not rise, so the edge is cut.
    assert!(return_edge_is_cut(&alpha_first, one, two));
    assert!(return_edge_is_cut(&beta_first, two, one));
    // owner alpha calling callee beta rises, so the edge survives.
    assert!(!return_edge_is_cut(&alpha_first, two, one));
    assert!(!return_edge_is_cut(&beta_first, one, two));
    // a function's own copies are cut both ways.
    assert!(return_edge_is_cut(&alpha_first, one, one));
}

/// A call site's result is the value its call tail binds, and the call is in
/// tail position exactly when it returns to its caller; an id no call tail
/// names, or one that names no call site of the body, has no result.
#[test]
fn a_call_sites_result_is_the_value_its_call_tail_binds() {
    use super::callsite_result;
    use crate::compiler2::body::{
        CallSiteId, ControlDestination, ControlEntryId, ControlEntryOrigin, DirectCallee, LoweredBody, LoweredEntry,
        LoweredTail, ValueId,
    };
    use crate::source::Span;

    let entry = |tail| LoweredEntry {
        span: Span::DUMMY,
        origin: ControlEntryOrigin::Clause,
        params: Vec::new(),
        captures: Vec::new(),
        capture_owners: Vec::new(),
        physical_captures: Vec::new(),
        physical_params: Vec::new(),
        steps: Vec::new(),
        tail,
    };
    let value = ValueId::from_u32;
    let callsite = CallSiteId::from_u32;
    let body = LoweredBody::clauses(
        Vec::new(),
        vec![
            entry(LoweredTail::ClosureCall {
                value: value(10),
                callsite: callsite(1),
                callee: value(7),
                args: Vec::new(),
                dest: ControlDestination::Deliver(ControlEntryId::from_u32(2)),
            }),
            entry(LoweredTail::Unreachable),
            entry(LoweredTail::DirectCall {
                value: value(20),
                callsite: callsite(0),
                callee: DirectCallee::Function(FunctionId::from_coordinate(0)),
                args: Vec::new(),
                dest: ControlDestination::Return,
            }),
        ],
        Vec::new(),
        21,
    );

    assert_eq!(callsite_result(&body, callsite(0)), Some((value(20), true)));
    assert_eq!(callsite_result(&body, callsite(1)), Some((value(10), false)));
    assert_eq!(callsite_result(&body, callsite(2)), None);
}
