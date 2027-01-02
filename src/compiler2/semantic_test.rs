use super::super::World;
use super::super::identity::{ActivationKey, RootId};
use super::super::semantic::{
    CallSiteSummary, CallTargetSummary, CallableDemand, ClauseOutcome, NoReturnWhy, PathResult, Refused, Rejection,
    RuntimeDemand, SelectedCallee, ShapeDemand, TUPLE_LANE_BUDGET, UnknownWhy, Verdict, callee_takes_no_call_of_arity,
};
use crate::diag::{Diagnostic, codes};
use crate::dispatch_matrix::ProjectedProperty;

fn rejected_by(claim: usize) -> Verdict {
    Verdict::Rejected(vec![Rejection {
        claim,
        refused: Refused {
            diagnostic: Diagnostic::error(codes::SPEC_VIOLATION, "spec".to_string(), crate::source::Span::DUMMY),
            partial: false,
        },
    }])
}

fn claims_of(verdict: &Verdict) -> Vec<usize> {
    match verdict {
        Verdict::Admitted => Vec::new(),
        Verdict::Rejected(held) => held.iter().map(|rejection| rejection.claim).collect(),
    }
}

#[test]
fn a_target_one_arrival_admits_is_admitted_whatever_the_other_arrivals_reject() {
    let mut verdict = rejected_by(0);
    verdict.fold(Verdict::Admitted);
    verdict.fold(rejected_by(1));

    assert!(
        matches!(verdict, Verdict::Admitted),
        "an admitting arrival is a way to reach the target, and a later rejection does not take it back"
    );
}

#[test]
fn a_target_every_arrival_rejects_keeps_the_rejection_of_each_arrival() {
    let mut verdict = rejected_by(0);
    verdict.fold(rejected_by(3));

    assert_eq!(claims_of(&verdict), [0, 3], "each arrival's rejection is held");
}

#[test]
fn a_rejection_no_surviving_path_claimed_is_no_rejection() {
    let mut verdict = rejected_by(0);
    verdict.fold(rejected_by(3));

    assert_eq!(
        claims_of(&verdict.standing(&[3])),
        [3],
        "only the claim a path stands behind stays"
    );
    assert!(
        matches!(verdict.standing(&[1, 2]), Verdict::Admitted),
        "a target none of whose rejections stands is admitted"
    );
}

/// A consumer states a tuple demand field by field, and two consumers of
/// one tuple rarely read the same fields. `TupleFields` is a prefix: a body
/// that reads only field 0 says one field, a body that reads field 1 says
/// two. Joining those is padding the shorter one with `ignore`, not
/// throwing both away -- a value nobody read cannot be evidence about a
/// value somebody did, and the callable obligation on field 0 has to
/// survive the arrival of a sibling.
#[test]
fn joining_tuple_field_demands_of_different_length_keeps_every_field() {
    let mut world = World::new();
    let int = world.types_mut().int();
    let callable = RuntimeDemand::callable(CallableDemand::unnamed(vec![int], world.types_mut()));
    let first_field_only = RuntimeDemand::tuple_fields(vec![callable.clone()]);
    let second_field_only = RuntimeDemand::tuple_fields(vec![RuntimeDemand::ignore(), RuntimeDemand::whole()]);

    let joined = first_field_only.join(&second_field_only);

    let ShapeDemand::TupleFields(fields) = &joined.shape else {
        panic!("two field demands join to a field demand, not {:?}", joined.shape);
    };
    assert_eq!(fields.len(), 2, "the join spans every field either side named");
    assert_eq!(
        fields[0], callable,
        "the callable obligation on a field only one side read still stands"
    );
    assert_eq!(fields[1], RuntimeDemand::whole());
    assert_eq!(
        second_field_only.join(&first_field_only),
        joined,
        "the join does not depend on which consumer is seen first"
    );
}

/// A field reading tells every producer of the tuple which fields it may
/// leave out. Past the lane budget the tuple is built whole, and a built tuple
/// needs every field, so the demand itself becomes `Whole`: no producer is
/// told to leave out a field the box will need.
#[test]
fn a_field_demand_past_the_lane_budget_is_a_demand_for_the_whole_value() {
    let at_budget = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole(); TUPLE_LANE_BUDGET]);
    let past_budget = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole(); TUPLE_LANE_BUDGET + 1]);

    assert!(
        matches!(&at_budget.shape, ShapeDemand::TupleFields(fields) if fields.len() == TUPLE_LANE_BUDGET),
        "a reading inside the budget stays a field reading"
    );
    assert_eq!(past_budget.shape, ShapeDemand::Whole);
}

/// The budget counts lanes, not fields: a field nobody reads asks for no lane,
/// and a field read as a nested tuple asks for as many as its own fields do.
#[test]
fn the_lane_budget_counts_the_lanes_a_demand_asks_for() {
    let mut sparse = vec![RuntimeDemand::ignore(); TUPLE_LANE_BUDGET * 4];
    sparse[0] = RuntimeDemand::whole();
    sparse[TUPLE_LANE_BUDGET * 4 - 1] = RuntimeDemand::whole();
    let sparse = RuntimeDemand::tuple_fields(sparse);
    assert!(
        matches!(sparse.shape, ShapeDemand::TupleFields(_)),
        "two fields read out of many is two lanes"
    );

    let pair = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole(), RuntimeDemand::whole()]);
    let pairs_past_budget = RuntimeDemand::tuple_fields(vec![pair; TUPLE_LANE_BUDGET / 2 + 1]);
    assert_eq!(pairs_past_budget.shape, ShapeDemand::Whole);
}

/// Two consumers that each read a few fields can together read more than the
/// budget holds. Their join is then the whole value, whichever is seen first.
#[test]
fn field_demands_that_join_past_the_lane_budget_join_to_the_whole_value() {
    let front = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole(); TUPLE_LANE_BUDGET]);
    let mut back = vec![RuntimeDemand::ignore(); TUPLE_LANE_BUDGET];
    back.push(RuntimeDemand::whole());
    let back = RuntimeDemand::tuple_fields(back);

    assert_eq!(front.join(&back).shape, ShapeDemand::Whole);
    assert_eq!(back.join(&front).shape, ShapeDemand::Whole);
}

/// A value that one consumer reads only for its map size stays a
/// property-only demand against a consumer that reads nothing, and against
/// another reader of the same property. Any other reader needs the value
/// itself, so the join is the whole value, whichever side the property is on.
#[test]
fn a_projected_property_demand_joins_to_itself_or_to_the_whole_value() {
    let size = RuntimeDemand::projected(ProjectedProperty::MapSize);
    let arity = RuntimeDemand::projected(ProjectedProperty::FunctionArity);
    let fields = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole()]);

    assert_eq!(size.join(&RuntimeDemand::ignore()).shape, size.shape);
    assert_eq!(RuntimeDemand::ignore().join(&size).shape, size.shape);
    assert_eq!(size.join(&size).shape, size.shape);
    for other in [RuntimeDemand::whole(), arity, fields] {
        assert_eq!(size.join(&other).shape, ShapeDemand::Whole);
        assert_eq!(other.join(&size).shape, ShapeDemand::Whole);
    }
}

/// A clause that hands a value back unchanged uses it whole, and another
/// reads some of its fields. Joined lane by lane, the whole use asks for every
/// lane whole, so the value still travels in lanes, and the field the other
/// clause takes apart as a binary stays a cursor -- whichever is seen first.
#[test]
fn a_whole_use_joined_in_lanes_asks_for_every_lane() {
    let reads_fields = RuntimeDemand::tuple_fields(vec![
        RuntimeDemand::whole(),
        RuntimeDemand::ignore(),
        RuntimeDemand::matched(),
    ]);
    let in_lanes = |mut slot: RuntimeDemand, other: &RuntimeDemand| {
        slot.join_assign_in_lanes(other, 4);
        slot
    };
    let every_lane = RuntimeDemand::tuple_fields(vec![
        RuntimeDemand::whole(),
        RuntimeDemand::whole(),
        RuntimeDemand::matched(),
        RuntimeDemand::whole(),
    ]);

    assert_eq!(in_lanes(reads_fields.clone(), &RuntimeDemand::whole()), every_lane);
    assert_eq!(in_lanes(RuntimeDemand::whole(), &reads_fields), every_lane);
    assert_eq!(
        in_lanes(RuntimeDemand::whole(), &RuntimeDemand::whole()),
        RuntimeDemand::whole(),
        "with no field read, a whole use stays one value"
    );
    assert_eq!(
        reads_fields.join(&RuntimeDemand::whole()),
        RuntimeDemand::whole(),
        "the plain join still reads a whole use as one built value"
    );
}

fn unnormalized_fields(fields: Vec<RuntimeDemand>) -> RuntimeDemand {
    RuntimeDemand {
        shape: ShapeDemand::TupleFields(fields),
        callable: CallableDemand::default(),
    }
}

/// The result of joining is the canonical demand however either side was
/// written: trailing `ignore` fields say nothing, and a tuple that names
/// nothing is `Ignore`. Both the value-returning and the in-place join must
/// land on the same canonical value.
#[test]
fn joining_demands_yields_the_canonical_form_whichever_way_they_are_written() {
    let ignore = RuntimeDemand::ignore;
    let whole = RuntimeDemand::whole;
    let cases = [
        (
            "trailing ignore on the left is trimmed",
            unnormalized_fields(vec![whole(), ignore(), ignore()]),
            RuntimeDemand::ignore(),
            RuntimeDemand::tuple_fields(vec![whole()]),
        ),
        (
            "trailing ignore on the right is trimmed",
            RuntimeDemand::ignore(),
            unnormalized_fields(vec![whole(), ignore()]),
            RuntimeDemand::tuple_fields(vec![whole()]),
        ),
        (
            "an all-ignore tuple joined with ignore is ignore",
            unnormalized_fields(vec![ignore(), ignore()]),
            RuntimeDemand::ignore(),
            RuntimeDemand::ignore(),
        ),
        (
            "two all-ignore tuples of different width join to ignore",
            unnormalized_fields(vec![ignore()]),
            unnormalized_fields(vec![ignore(), ignore(), ignore()]),
            RuntimeDemand::ignore(),
        ),
        (
            "an all-ignore tuple on the right leaves whole alone",
            RuntimeDemand::whole(),
            unnormalized_fields(vec![ignore()]),
            RuntimeDemand::whole(),
        ),
        (
            "whole absorbs a padded tuple",
            unnormalized_fields(vec![whole(), ignore()]),
            RuntimeDemand::whole(),
            RuntimeDemand::whole(),
        ),
        (
            "nested padding is trimmed on the side that is longer",
            unnormalized_fields(vec![unnormalized_fields(vec![whole(), ignore()]), ignore(), whole()]),
            unnormalized_fields(vec![ignore()]),
            RuntimeDemand::tuple_fields(vec![RuntimeDemand::tuple_fields(vec![whole()]), ignore(), whole()]),
        ),
        (
            "nested all-ignore fields collapse and trim away",
            unnormalized_fields(vec![whole(), unnormalized_fields(vec![ignore()])]),
            unnormalized_fields(vec![ignore(), unnormalized_fields(vec![ignore(), ignore()])]),
            RuntimeDemand::tuple_fields(vec![whole()]),
        ),
        (
            "fields join pointwise and the result is trimmed",
            unnormalized_fields(vec![ignore(), whole(), ignore()]),
            unnormalized_fields(vec![whole()]),
            RuntimeDemand::tuple_fields(vec![whole(), whole()]),
        ),
    ];
    for (intent, left, right, expected) in cases {
        assert_eq!(left.join(&right), expected, "join: {intent}");
        let mut in_place = left.clone();
        in_place.join_assign(&right);
        assert_eq!(in_place, expected, "join_assign: {intent}");
    }
}

/// A provider boundary is somebody else's code: it publishes a call surface,
/// not a compiler2 executable, so nothing downstream can emit a direct edge
/// to it or ground a return against its executable fact. The activation field
/// is not the test -- a summary carrying one anyway must still be refused,
/// because the callee kind is what decides who owns the body.
#[test]
fn a_provider_boundary_is_never_the_one_owned_target() {
    let mut world = World::new();
    let int = world.types_mut().int();
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "impl", 1);
    let activation = ActivationKey::from_inputs(RootId::for_test(0), function, &[int], world.types_mut());
    let target = |callee| CallTargetSummary {
        selector: None,
        narrowed: false,
        callee,
        surface_inputs: vec![int],
        activation: Some(activation.clone()),
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: PathResult::Unknown(UnknownWhy::PartnerRead),
    };
    let summary = |callee| CallSiteSummary {
        last_resort: None,
        targets: vec![target(callee)],
        return_ty: PathResult::Unknown(UnknownWhy::PartnerRead),
    };

    assert!(
        summary(SelectedCallee::ProviderBoundary(function))
            .single_owned_target()
            .is_none(),
        "a provider boundary owns no executable to call directly",
    );
    assert_eq!(
        summary(SelectedCallee::Function(function))
            .single_owned_target()
            .map(|(_, activation)| activation.clone()),
        Some(activation),
        "a compiler-owned callee with one activation is the target",
    );
}

#[cfg(test)]
mod tests {
    use crate::fast_hash::{HashMap, HashSet};
    use std::collections::BTreeSet;
    use std::rc::Rc;

    use super::super::*;
    use crate::compiler2::body::CallSiteId;
    use crate::compiler2::drive::JobEffects;
    use crate::compiler2::map_base::{BaseVerdict, MapReach, base_verdict};
    use crate::compiler2::{ExecutableNeed, FactKey, Job, RootId, World};
    use crate::telemetry::ConfiguredTelemetry;
    use crate::types::{ClosureTarget, Sigma};

    /// A row whose callers passed its columns as typed: it says nothing about what
    /// they entered as, which the tests of the column antichain do not ask.
    fn typed_row(columns: Vec<crate::compiler2::types::Ty>) -> ActivationInputRow {
        let entry = vec![MapReach::NONE; columns.len()];
        ActivationInputRow::new(columns, entry)
    }
    use fz_engine::FactUse;

    fn test_key(world: &mut World, _tel: &ConfiguredTelemetry) -> ActivationKey {
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let any = world.types_mut().any();
        let function = world.root_function(root);
        ActivationKey::from_inputs(root, function, &[any, any], world.types_mut())
    }

    /// A cycle's demand is owned from outside the cycle. So an ask from outside
    /// moves the asked key's fact when it arrives and when it leaves, even when
    /// it asks for nothing the cycle's own members do not already ask for:
    /// otherwise the members would never hear that their cycle gained or lost
    /// its owner.
    #[test]
    fn an_ask_from_outside_a_cycle_moves_its_fact_even_when_it_asks_nothing_new() {
        use crate::compiler2::ParamSet;
        use crate::compiler2::identity::CycleSeat;
        let mut world = World::new();
        let tel = ConfiguredTelemetry::new();
        let activation = test_key(&mut world, &tel);
        let entry = ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::Value,
        };
        let member = ExecutableKey {
            activation: ActivationKey {
                seat: Some(CycleSeat {
                    entry: (activation.function, activation.arrow),
                    supplied: ParamSet::from_positions([0]),
                }),
                ..activation
            },
            need: ExecutableNeed::Value,
        };
        let from_inside = Job::DeriveRuntimeDemand(member);
        let from_outside = Job::SeedRoot(activation.root);
        let whole = TargetDemandContribution {
            return_demand: Some(RuntimeDemand::whole()),
        };
        let asking = || HashMap::from_iter([(entry.clone(), whole.clone())]);
        let mut asks = crate::compiler2::world::runtime_demand_asks();

        let member_asks = asks.conclude_exact(world.types_mut(), from_inside.clone(), HashSet::default(), asking());
        assert_eq!(member_asks.changed_keys, HashSet::from_iter([entry.clone()]));

        let owner_arrives = asks.conclude_exact(world.types_mut(), from_outside.clone(), HashSet::default(), asking());
        assert_eq!(
            owner_arrives.changed_keys,
            HashSet::from_iter([entry.clone()]),
            "the cycle gained an owner"
        );

        let member_asks_again = asks.conclude_exact(world.types_mut(), from_inside, member_asks.output_keys, asking());
        assert!(member_asks_again.changed_keys.is_empty(), "nothing changed");

        let owner_leaves = asks.conclude_exact(
            world.types_mut(),
            from_outside,
            owner_arrives.output_keys,
            HashMap::default(),
        );
        assert_eq!(
            owner_leaves.changed_keys,
            HashSet::from_iter([entry]),
            "the cycle lost its owner"
        );
    }

    #[test]
    fn runtime_demand_contributions_replace_and_retract_one_exact_publisher() {
        let mut world = World::new();
        let tel = ConfiguredTelemetry::new();
        let activation = test_key(&mut world, &tel);
        let target = ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::Value,
        };
        let left = Job::DeriveRuntimeDemand(target.clone());
        let right = Job::DeriveRuntimeDemand(ExecutableKey {
            activation,
            need: ExecutableNeed::TupleFields(1),
        });
        let mut contributions = RuntimeDemandInputMap::new();

        let returning = TargetDemandContribution {
            return_demand: Some(RuntimeDemand::whole()),
        };
        let first = contributions.conclude_exact(
            world.types_mut(),
            left.clone(),
            HashSet::default(),
            HashMap::from_iter([(target.clone(), returning.clone())]),
        );
        assert_eq!(first.changed_keys, HashSet::from_iter([target.clone()]));

        let equal = contributions.conclude_exact(
            world.types_mut(),
            left.clone(),
            first.output_keys,
            HashMap::from_iter([(target.clone(), returning.clone())]),
        );
        assert!(equal.changed_keys.is_empty(), "an equal exact answer must not move");

        let unasked = TargetDemandContribution {
            return_demand: Some(RuntimeDemand::ignore()),
        };
        let replacement = contributions.conclude_exact(
            world.types_mut(),
            left.clone(),
            equal.output_keys,
            HashMap::from_iter([(target.clone(), unasked.clone())]),
        );
        assert_eq!(replacement.changed_keys, HashSet::from_iter([target.clone()]));
        assert_eq!(
            contributions.get(&target),
            Some(&unasked),
            "a publisher's new answer replaces its old one"
        );

        let second = contributions.conclude_exact(
            world.types_mut(),
            right.clone(),
            HashSet::default(),
            HashMap::from_iter([(target.clone(), returning.clone())]),
        );
        assert_eq!(second.changed_keys, HashSet::from_iter([target.clone()]));
        assert_eq!(contributions.get(&target), Some(&returning));

        let left_retraction =
            contributions.conclude_exact(world.types_mut(), left, replacement.output_keys, HashMap::default());
        assert!(
            left_retraction.changed_keys.is_empty(),
            "retracting the publisher the other already covers must not move the join"
        );
        assert_eq!(contributions.get(&target), Some(&returning));

        let right_retraction =
            contributions.conclude_exact(world.types_mut(), right, second.output_keys, HashMap::default());
        assert_eq!(right_retraction.changed_keys, HashSet::from_iter([target.clone()]));
        assert!(contributions.get(&target).is_none());
    }

    #[test]
    fn equal_runtime_demand_conclusions_do_not_revise_or_wake_exact_readers() {
        let mut world = World::new();
        let tel = ConfiguredTelemetry::new();
        let activation = test_key(&mut world, &tel);
        let target = ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::Value,
        };
        let writer = Job::DeriveRuntimeDemand(target.clone());
        let reader = Job::DeriveRuntimeDemand(ExecutableKey {
            activation,
            need: ExecutableNeed::TupleFields(1),
        });
        let input_fact = FactKey::RuntimeDemandInput(target.clone());
        let reads = vec![FactUse::current(input_fact.clone())];
        world.complete_job(
            reader.clone(),
            JobEffects {
                reads: reads.clone(),
                ..JobEffects::default()
            },
        );
        let target_contribution = TargetDemandContribution {
            return_demand: Some(RuntimeDemand::whole()),
        };
        let first = world.complete_job(
            writer.clone(),
            JobEffects {
                runtime_demand_input_contributions: vec![(target.clone(), target_contribution.clone())],
                ..JobEffects::default()
            },
        );
        assert!(
            first
                .changed
                .iter()
                .any(|change| change.key == crate::compiler2::drive::DependencyKey::Fact(input_fact.clone()))
        );
        assert!(first.wakes.iter().any(|wake| wake.job == reader));
        let input_revision = world.fact_revision(&input_fact);

        world.complete_job(
            reader,
            JobEffects {
                reads,
                ..JobEffects::default()
            },
        );
        let equal = world.complete_job(
            writer,
            JobEffects {
                runtime_demand_input_contributions: vec![(target, target_contribution)],
                ..JobEffects::default()
            },
        );
        assert!(
            equal.changed.is_empty(),
            "equal semantic answers must not move either fact"
        );
        assert!(
            equal.wakes.is_empty(),
            "equal semantic answers must not wake exact readers"
        );
        assert_eq!(world.fact_revision(&input_fact), input_revision);
    }

    #[test]
    fn runtime_demand_and_its_input_answer_move_independently() {
        let mut world = World::new();
        let tel = ConfiguredTelemetry::new();
        let activation = test_key(&mut world, &tel);
        let executable = ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::Value,
        };
        let fact = FactKey::RuntimeDemand(executable.clone());
        let inputs_fact = FactKey::RuntimeDemandInputs(executable.clone());
        let writer = Job::DeriveRuntimeDemand(executable.clone());
        let full_reader = Job::DeriveRuntimeDemand(ExecutableKey {
            activation: activation.clone(),
            need: ExecutableNeed::TupleFields(1),
        });
        let input_reader = Job::DeriveRuntimeDemand(ExecutableKey {
            activation,
            need: ExecutableNeed::TupleFields(2),
        });
        world.complete_job(
            full_reader.clone(),
            JobEffects {
                reads: vec![FactUse::current(fact.clone())],
                ..JobEffects::default()
            },
        );
        world.complete_job(
            input_reader.clone(),
            JobEffects {
                reads: vec![FactUse::current(inputs_fact.clone())],
                ..JobEffects::default()
            },
        );

        let publish = |world: &mut World, changed: Vec<FactKey>| {
            world.complete_job(
                writer.clone(),
                JobEffects {
                    outputs: vec![fact.clone(), inputs_fact.clone()],
                    changed,
                    ..JobEffects::default()
                },
            )
        };
        let reread = |world: &mut World| {
            world.complete_job(
                full_reader.clone(),
                JobEffects {
                    reads: vec![FactUse::current(fact.clone())],
                    ..JobEffects::default()
                },
            );
            world.complete_job(
                input_reader.clone(),
                JobEffects {
                    reads: vec![FactUse::current(inputs_fact.clone())],
                    ..JobEffects::default()
                },
            );
        };

        assert!(world.define_runtime_demand(executable.clone(), Rc::new(ExecutableRuntimeDemand::for_values(0))));
        assert!(world.conclude_runtime_demand_inputs(executable.clone(), Vec::new()));
        let first = publish(&mut world, vec![fact.clone(), inputs_fact.clone()]);
        assert!(first.wakes.iter().any(|wake| wake.job == full_reader));
        assert!(first.wakes.iter().any(|wake| wake.job == input_reader));
        let first_inputs_revision = world.fact_revision(&inputs_fact);

        reread(&mut world);
        let return_only = Rc::new(ExecutableRuntimeDemand {
            return_demand: RuntimeDemand::whole(),
            ..ExecutableRuntimeDemand::for_values(0)
        });
        assert!(world.define_runtime_demand(executable.clone(), return_only));
        assert!(
            !world.conclude_runtime_demand_inputs(executable.clone(), Vec::new()),
            "a new return demand leaves the input answer where it was"
        );
        let return_change = publish(&mut world, vec![fact.clone()]);
        assert!(return_change.wakes.iter().any(|wake| wake.job == full_reader));
        assert!(!return_change.wakes.iter().any(|wake| wake.job == input_reader));
        assert_eq!(world.fact_revision(&inputs_fact), first_inputs_revision);

        let input_change = Rc::new(ExecutableRuntimeDemand {
            return_demand: RuntimeDemand::whole(),
            input_demands: vec![RuntimeDemand::whole()],
            ..ExecutableRuntimeDemand::for_values(0)
        });
        assert!(world.define_runtime_demand(executable.clone(), input_change));
        assert!(world.conclude_runtime_demand_inputs(executable.clone(), vec![RuntimeDemand::whole()]));
        let input_change = publish(&mut world, vec![fact.clone(), inputs_fact.clone()]);
        assert!(input_change.wakes.iter().any(|wake| wake.job == input_reader));

        let retained = Rc::clone(world.runtime_demand(&executable).unwrap());
        assert!(!world.define_runtime_demand(executable.clone(), Rc::new((*retained).clone())));
        assert!(Rc::ptr_eq(world.runtime_demand(&executable).unwrap(), &retained));

        let retracted = world.complete_job(writer.clone(), JobEffects::default());
        for retracted_fact in [&fact, &inputs_fact] {
            assert!(
                retracted
                    .changed
                    .iter()
                    .any(|change| change.key == crate::compiler2::drive::DependencyKey::Fact(retracted_fact.clone()))
            );
        }
        assert!(world.runtime_demand(&executable).is_none());
        assert!(world.runtime_demand_inputs(&executable).is_none());

        reread(&mut world);
        assert!(
            !world.define_runtime_demand(executable.clone(), Rc::new((*retained).clone())),
            "reappearance must reuse the equal stored semantic value",
        );
        assert!(!world.conclude_runtime_demand_inputs(executable.clone(), vec![RuntimeDemand::whole()]));
        let reappeared = publish(&mut world, Vec::new());
        for reappeared_fact in [&fact, &inputs_fact] {
            assert!(
                reappeared
                    .changed
                    .iter()
                    .any(|change| change.key == crate::compiler2::drive::DependencyKey::Fact(reappeared_fact.clone()))
            );
        }
        assert!(reappeared.wakes.iter().any(|wake| wake.job == full_reader));
        assert!(reappeared.wakes.iter().any(|wake| wake.job == input_reader));
        assert!(Rc::ptr_eq(world.runtime_demand(&executable).unwrap(), &retained));
        assert_eq!(
            world.runtime_demand_inputs(&executable),
            Some([RuntimeDemand::whole()].as_slice())
        );
    }

    #[test]
    fn a_waiting_run_adds_to_the_standing_input_answer_but_never_lowers_it() {
        let mut world = World::new();
        let tel = ConfiguredTelemetry::new();
        let executable = ExecutableKey {
            activation: test_key(&mut world, &tel),
            need: ExecutableNeed::Value,
        };
        let writer = Job::DeriveRuntimeDemand(executable.clone());
        let publish = |world: &mut World| {
            world.complete_job(
                writer.clone(),
                JobEffects {
                    outputs: vec![FactKey::RuntimeDemandInputs(executable.clone())],
                    ..JobEffects::default()
                },
            );
        };

        assert!(world.extend_runtime_demand_inputs(executable.clone(), vec![RuntimeDemand::ignore()]));
        publish(&mut world);
        assert!(world.conclude_runtime_demand_inputs(executable.clone(), vec![RuntimeDemand::whole()]));
        publish(&mut world);

        assert!(
            !world.extend_runtime_demand_inputs(executable.clone(), vec![RuntimeDemand::ignore()]),
            "an answer derived without a callee's answer does not take back what was concluded"
        );
        assert_eq!(
            world.runtime_demand_inputs(&executable),
            Some([RuntimeDemand::whole()].as_slice())
        );
        assert!(
            world.conclude_runtime_demand_inputs(executable.clone(), vec![RuntimeDemand::ignore()]),
            "a concluded answer replaces the standing one"
        );
        assert!(
            world.extend_runtime_demand_inputs(executable.clone(), vec![RuntimeDemand::whole()]),
            "a waiting run may still add to the answer"
        );
    }

    #[test]
    fn callsite_targets_ignore_type_payload_ascent() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let activation = test_key(&mut world, &tel);
        let callee = activation.function;
        let int = world.types_mut().int();
        let atom = world.types_mut().atom();
        let any = world.types_mut().any();

        let narrow = CallSiteSummary {
            last_resort: None,
            targets: vec![CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(callee),
                surface_inputs: vec![int],
                activation: Some(activation.clone()),
                activation_inputs: Some(vec![int]),
                extern_params: None,
                extern_projects: None,
                return_ty: PathResult::Value(int),
            }],
            return_ty: PathResult::Value(int),
        };
        let wider = CallSiteSummary {
            last_resort: None,
            targets: vec![CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(callee),
                surface_inputs: vec![any],
                activation: Some(activation),
                activation_inputs: Some(vec![any]),
                extern_params: None,
                extern_projects: None,
                return_ty: PathResult::Value(atom),
            }],
            return_ty: PathResult::Value(atom),
        };

        assert_eq!(
            CallSiteTargets::from_summary(&narrow),
            CallSiteTargets::from_summary(&wider),
            "membership edges are callee+activation identity only; surface and return type ascents must not move them",
        );
    }

    /// What a call target takes is fixed by the target, so its records differ
    /// only in the types they saw, never in how many inputs they list.
    #[test]
    fn two_records_of_one_call_target_join_input_by_input() {
        let mut world = World::new();
        let types = world.types_mut();
        let (int, atom) = (types.int(), types.atom());
        let mut inputs = vec![int, int];

        merge_callsite_input_vec(types, &mut inputs, &[int, atom]);

        assert_eq!(inputs, [int, types.union(int, atom)]);
    }

    #[test]
    #[should_panic(expected = "two records of one call target name the same inputs")]
    fn a_record_that_lists_another_number_of_inputs_is_a_fault() {
        let mut world = World::new();
        let types = world.types_mut();
        let int = types.int();

        merge_callsite_input_vec(types, &mut [int], &[int, int]);
    }

    fn resolved_surface(tys: &[Ty], types: &mut Types) -> CallableDemand {
        CallableDemand::unnamed(tys.to_vec(), types)
    }

    use super::super::super::types::TypeVarId;

    fn surface(tys: &[Ty], types: &mut Types) -> CallableSurface {
        CallableSurface::new(tys.to_vec(), types)
    }

    #[test]
    fn callsite_summary_snapshot_does_not_manufacture_or_retain_activation_keys_for_same_callee() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let caller = world.root_function(root);
        let callee_root = world.submit_root(None, "callee".to_string(), 1, ExecutableNeed::Value);
        let callee = world.root_function(callee_root);
        let int = world.types_mut().int();
        let float = world.types_mut().float();
        let caller_activation = ActivationKey::from_inputs(root, caller, &[], world.types_mut());
        let int_activation = ActivationKey::from_inputs(root, callee, &[int], world.types_mut());
        let float_activation = ActivationKey::from_inputs(root, callee, &[float], world.types_mut());
        let key = CallSiteKey {
            activation: caller_activation,
            callsite: CallSiteId::from_u32(0),
        };
        let summary_for = |activation: ActivationKey, input: Ty| CallSiteSummary {
            last_resort: None,
            targets: vec![CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(callee),
                surface_inputs: vec![input],
                activation: Some(activation),
                activation_inputs: Some(vec![input]),
                extern_params: None,
                extern_projects: None,
                return_ty: PathResult::Value(input),
            }],
            return_ty: PathResult::Value(input),
        };
        let mut map = CallSiteMap::new();

        assert!(map.define(
            world.types_mut(),
            key.clone(),
            CallSiteResolution::Resolved(summary_for(int_activation.clone(), int))
        ));
        assert!(map.define(
            world.types_mut(),
            key.clone(),
            CallSiteResolution::Resolved(summary_for(float_activation.clone(), float))
        ));

        let stored = map.resolved(&key).expect("the stored callsite summary");
        assert_eq!(stored.targets.len(), 1);
        assert!(
            !stored
                .targets
                .iter()
                .any(|target| target.activation.as_ref() == Some(&int_activation)),
            "target membership is a snapshot; stale activations must not linger"
        );
        assert!(
            stored
                .targets
                .iter()
                .any(|target| target.activation.as_ref() == Some(&float_activation))
        );
    }

    #[test]
    fn callsite_summary_keeps_distinct_activations_for_one_callee() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let caller = world.root_function(root);
        let callee_root = world.submit_root(None, "callee".to_string(), 1, ExecutableNeed::Value);
        let callee = world.root_function(callee_root);
        let int = world.types_mut().int();
        let float = world.types_mut().float();
        let caller_activation = ActivationKey::from_inputs(root, caller, &[], world.types_mut());
        let int_activation = ActivationKey::from_inputs(root, callee, &[int], world.types_mut());
        let float_activation = ActivationKey::from_inputs(root, callee, &[float], world.types_mut());
        let key = CallSiteKey {
            activation: caller_activation,
            callsite: CallSiteId::from_u32(0),
        };
        let summary = CallSiteSummary {
            last_resort: None,
            targets: vec![
                CallTargetSummary {
                    selector: None,
                    narrowed: false,
                    callee: SelectedCallee::Function(callee),
                    surface_inputs: vec![int],
                    activation: Some(int_activation.clone()),
                    activation_inputs: Some(vec![int]),
                    extern_params: None,
                    extern_projects: None,
                    return_ty: PathResult::Value(int),
                },
                CallTargetSummary {
                    selector: None,
                    narrowed: false,
                    callee: SelectedCallee::Function(callee),
                    surface_inputs: vec![float],
                    activation: Some(float_activation.clone()),
                    activation_inputs: Some(vec![float]),
                    extern_params: None,
                    extern_projects: None,
                    return_ty: PathResult::Value(float),
                },
            ],
            return_ty: PathResult::Value(world.types_mut().union(int, float)),
        };
        let mut map = CallSiteMap::new();

        assert!(map.define(world.types_mut(), key.clone(), CallSiteResolution::Resolved(summary)));

        let stored = map.resolved(&key).expect("stored callsite summary");
        assert_eq!(stored.targets.len(), 2);
        assert!(
            stored
                .targets
                .iter()
                .any(|target| target.activation.as_ref() == Some(&int_activation))
        );
        assert!(
            stored
                .targets
                .iter()
                .any(|target| target.activation.as_ref() == Some(&float_activation))
        );
    }

    #[test]
    fn a_callsite_observed_again_with_equivalent_types_reports_no_change() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let caller = world.root_function(root);
        let callee_root = world.submit_root(None, "callee".to_string(), 1, ExecutableNeed::Value);
        let callee = world.root_function(callee_root);
        let var = world.types_mut().type_var(TypeVarId(0));
        let empty = world.types_mut().empty_list();
        let non_empty = world.types_mut().non_empty_list(var);
        let joined = world.types_mut().union(empty, non_empty);
        let rejoined = world.types_mut().union(joined, empty);
        assert!(
            world.types().is_equivalent(&joined, &rejoined),
            "test setup needs equivalent but independently joined types",
        );
        let caller_activation = ActivationKey::from_inputs(root, caller, &[], world.types_mut());
        let callee_activation = ActivationKey::from_inputs(root, callee, &[joined], world.types_mut());
        let key = CallSiteKey {
            activation: caller_activation,
            callsite: CallSiteId::from_u32(0),
        };
        let summary = |ty| CallSiteSummary {
            last_resort: None,
            targets: vec![CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(callee),
                surface_inputs: vec![ty],
                activation: Some(callee_activation.clone()),
                activation_inputs: Some(vec![ty]),
                extern_params: None,
                extern_projects: None,
                return_ty: PathResult::Value(ty),
            }],
            return_ty: PathResult::Value(ty),
        };
        let mut map = CallSiteMap::new();

        assert!(map.define(
            world.types_mut(),
            key.clone(),
            CallSiteResolution::Resolved(summary(joined))
        ));
        assert!(
            !map.define(world.types_mut(), key, CallSiteResolution::Resolved(summary(rejoined))),
            "an observation equivalent to the stored one is not a change"
        );
    }

    #[test]
    fn activation_input_vector_join_does_not_lower_existing_union_evidence() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let atom_a = world.types_mut().atom_lit("a");
        let atom_b = world.types_mut().atom_lit("b");
        let union = world.types_mut().union(atom_a, atom_b);
        let mut current = vec![union];

        current.join_assign(&vec![atom_a], world.types_mut());

        assert_eq!(
            current,
            vec![union],
            "activation-input evidence is cumulative; a later narrower observation must not lower the joined slot",
        );
    }

    /// `join_assign` says whether the value it joined into changed, so a store
    /// can tell an entry that stood still from one that grew.
    #[test]
    fn activation_input_joins_report_whether_they_changed() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let atom_a = world.types_mut().atom_lit("a");
        let atom_b = world.types_mut().atom_lit("b");
        let union = world.types_mut().union(atom_a, atom_b);

        let mut columns = vec![atom_a];
        assert!(
            !columns.join_assign(&vec![atom_a], world.types_mut()),
            "an equal input is not news"
        );
        assert!(
            columns.join_assign(&vec![atom_b], world.types_mut()),
            "a wider input is"
        );
        assert_eq!(columns, vec![union]);
        assert!(
            !columns.join_assign(&vec![atom_a], world.types_mut()),
            "a narrower input is not"
        );

        let mut rows = ActivationInputAlternatives::bottom();
        assert!(!rows.join_assign(&ActivationInputAlternatives::bottom(), world.types_mut()));
        assert!(rows.join_assign(
            &ActivationInputAlternatives::from_row(typed_row(vec![atom_a])),
            world.types_mut()
        ));
        assert!(!rows.join_assign(
            &ActivationInputAlternatives::from_row(typed_row(vec![atom_a])),
            world.types_mut()
        ));
        assert!(rows.join_assign(
            &ActivationInputAlternatives::from_row(typed_row(vec![atom_b])),
            world.types_mut()
        ));
        assert!(
            rows.join_assign(
                &ActivationInputAlternatives::from_row(typed_row(vec![union])),
                world.types_mut()
            ),
            "a row that covers the standing rows replaces them",
        );
        assert!(
            !rows.join_assign(
                &ActivationInputAlternatives::from_row(typed_row(vec![atom_b])),
                world.types_mut()
            ),
            "a row the standing rows already cover is not news",
        );
    }

    /// What the callers of a row passed is judged, never keyed: a caller that
    /// sent the row's columns from a wider value says so on a row that already
    /// stands, and the row it dominates or equals takes it in rather than
    /// vanishing with it.
    #[test]
    fn rows_that_merge_join_what_their_callers_passed() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let atom = world.types_mut().atom();
        let any = world.types_mut().any();
        let integer_entry = vec![MapReach::of(world.types(), &int)];
        let dynamic_entry = vec![MapReach::of(world.types(), &any)];
        let row_of = |column, entry: &Vec<MapReach>| ActivationInputRow::new(vec![column], entry.clone());

        let mut rows = ActivationInputAlternatives::from_row(row_of(int, &integer_entry));
        let widened = rows.join_assign(
            &ActivationInputAlternatives::from_row(row_of(int, &dynamic_entry)),
            world.types_mut(),
        );
        assert!(widened, "an equal row from a caller that passed `any` is news");
        assert_eq!(rows.rows().len(), 1, "the entry is no part of a row's identity");
        assert_eq!(rows.rows()[0].entry(), dynamic_entry.as_slice());

        let mut dominated = ActivationInputAlternatives::from_row(row_of(int, &integer_entry));
        let union = world.types_mut().union(int, atom);
        let wide_row = ActivationInputAlternatives::from_row(ActivationInputRow::new(
            vec![union],
            vec![MapReach::of(world.types(), &union)],
        ));
        dominated.join_assign(&wide_row, world.types_mut());
        assert_eq!(dominated.rows().len(), 1, "the wider row covers the narrower one");
        let entered = dominated.rows()[0].entry()[0];
        assert!(
            !entered.grows_by(MapReach::of(world.types(), &int)),
            "the row that covered it kept what the dominated row's caller passed"
        );
    }

    #[test]
    fn activation_input_equivalence_observes_changed_map_reach() {
        let mut world = World::new();
        let int = world.types_mut().int();
        let any = world.types_mut().any();
        let at_site = MapReach::of(world.types_mut(), &int);
        let entered_int = MapReach::of(world.types_mut(), &int);
        let entered_any = MapReach::of(world.types_mut(), &any);
        assert_eq!(base_verdict(at_site, entered_int), BaseVerdict::Error);
        assert_eq!(base_verdict(at_site, entered_any), BaseVerdict::Silent);

        let error = ActivationInputAlternatives::from_row(ActivationInputRow::new(vec![int], vec![entered_int]));
        let silent = ActivationInputAlternatives::from_row(ActivationInputRow::new(vec![int], vec![entered_any]));
        assert!(
            !error.equivalent(&silent, world.types()),
            "a changed entry reach must move the aggregate even when its narrowed column stays equal"
        );

        let key = test_key(&mut world, &ConfiguredTelemetry::new());
        let publisher = Job::AnalyzeActivation(key.clone());
        let mut map = ActivationInputMap::new();
        let first = ActivationInputAlternatives::from_row(ActivationInputRow::new(vec![int], vec![entered_int]));
        map.conclude(
            world.types_mut(),
            publisher.clone(),
            HashSet::default(),
            HashMap::from_iter([(key.clone(), first)]),
            true,
        );
        let second = ActivationInputAlternatives::from_row(ActivationInputRow::new(vec![int], vec![entered_any]));
        let replaced = map.conclude(
            world.types_mut(),
            publisher,
            HashSet::from_iter([key.clone()]),
            HashMap::from_iter([(key.clone(), second)]),
            true,
        );
        assert_eq!(replaced.changed_keys, HashSet::from_iter([key]));
    }

    /// A `[]`-seeded accumulator and the accumulator built from it are one
    /// reduce, so their rows are one row: the seed row is admitted into the
    /// built row with the accumulator widened by `[]`, whichever arrives first.
    #[test]
    fn a_seed_row_and_the_row_built_from_it_fuse() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let types = world.types_mut();
        let int = types.int();
        let arg = types.non_empty_list(int);
        let built_arg = types.list(int);
        let seed = types.empty_list();
        let built = types.non_empty_list(int);
        let fun = types.atom_lit("fun");
        let possibly_empty = types.list(int);

        let seed_row = ActivationInputAlternatives::from_row(typed_row(vec![arg, seed, fun]));
        let built_row = ActivationInputAlternatives::from_row(typed_row(vec![built_arg, built, fun]));
        for (first, second) in [(&seed_row, &built_row), (&built_row, &seed_row)] {
            let mut rows = first.clone();
            rows.join_assign(second, types);
            assert_eq!(rows.rows().len(), 1);
            assert_eq!(rows.rows()[0].columns(), [built_arg, possibly_empty, fun]);
        }
    }

    /// Only emptiness is fused away: rows that differ in what the accumulator
    /// holds stay separate alternatives.
    #[test]
    fn rows_that_differ_beyond_emptiness_stay_apart() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let types = world.types_mut();
        let int = types.int();
        let float = types.float();
        let arg = types.list(int);
        let fun = types.atom_lit("fun");
        let other_fun = types.atom_lit("other_fun");
        let ints = types.non_empty_list(int);
        let floats = types.non_empty_list(float);
        let empty = types.empty_list();

        let apart = |types: &mut Types, left: Vec<Ty>, right: Vec<Ty>| {
            let mut rows = ActivationInputAlternatives::from_row(typed_row(left));
            rows.join_assign(&ActivationInputAlternatives::from_row(typed_row(right)), types);
            rows.rows().len()
        };
        assert_eq!(
            apart(types, vec![arg, ints, fun], vec![arg, floats, fun]),
            2,
            "int vs float elements"
        );
        assert_eq!(
            apart(types, vec![arg, int, fun], vec![arg, float, fun]),
            2,
            "int vs float"
        );
        assert_eq!(
            apart(types, vec![arg, empty, fun], vec![arg, ints, other_fun]),
            2,
            "different callables"
        );
    }

    #[test]
    fn positional_list_fusion_preserves_the_offered_frames_and_their_siblings() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let types = world.types_mut();
        let empty = types.empty_list();
        let marker = types.atom_lit("marker");
        let key = types.atom_lit("key");
        let marker_tail = types.cons_cell(marker, empty);
        let key_tail = types.cons_cell(key, empty);
        let marked_key = types.cons_cell(marker, key_tail);
        let keyed_marker = types.cons_cell(key, marker_tail);
        let original_frames = types.union(marked_key, keyed_marker);
        let narrower = types.int();
        let wide = types.union(narrower, marker);

        let fuse = |types: &mut Types, sibling| {
            let left = ActivationInputAlternatives::from_row(typed_row(vec![narrower, marked_key]));
            let right = ActivationInputAlternatives::from_row(typed_row(vec![sibling, keyed_marker]));
            let mut rows = left;
            rows.join_assign(&right, types);
            rows
        };
        let fused = fuse(types, narrower);
        assert_eq!(fused.rows()[0].columns(), [narrower, original_frames]);
        assert_eq!(fused.rows().len(), 1);

        let separate = fuse(types, wide);
        assert_eq!(
            separate.rows().len(),
            2,
            "the wider sibling did not arrive with both frames"
        );
    }

    /// Emptiness differing in two columns is two differences, not one.
    #[test]
    fn rows_that_differ_by_emptiness_in_two_columns_stay_apart() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let types = world.types_mut();
        let int = types.int();
        let empty = types.empty_list();
        let ints = types.non_empty_list(int);
        let mut rows = ActivationInputAlternatives::from_row(typed_row(vec![empty, ints]));
        rows.join_assign(
            &ActivationInputAlternatives::from_row(typed_row(vec![ints, empty])),
            types,
        );
        assert_eq!(rows.rows().len(), 2);
    }

    /// A function that sends rows into its own recursion through one callsite
    /// climbs one chain: each new row is the next rung of the one before it, so
    /// the publisher holds one row for that callsite, however many shapes the
    /// recursion builds.
    #[test]
    fn rows_one_publisher_sends_through_one_cycle_callsite_are_one_rung() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let caller = test_key(&mut world, &tel).function;
        let types = world.types_mut();
        let binary = types.str_t();
        let mut stack = types.empty_list();
        let rung = Rung {
            caller,
            callsite: CallSiteId::from_u32(7),
            origin: vec![binary, stack].into(),
        };
        let mut rows = ActivationInputAlternatives::bottom();
        for depth in 0..12 {
            let frame = types.atom_lit(&format!("frame_{depth}"));
            stack = types.cons_cell(frame, stack);
            let next = ActivationInputAlternatives::from_row(typed_row(vec![binary, stack]).on_rung(rung.clone()));
            rows.join_assign(&next, types);
        }
        assert_eq!(
            rows.rows().len(),
            1,
            "twelve stack shapes through one callsite are one rung"
        );
        let deepest = rows.rows()[0].columns()[1];
        assert!(types.is_subtype(&stack, &deepest), "the rung holds the deepest stack");
    }

    /// A rung is the next iterate of the rung it climbs from, so the climb
    /// folds where the column repeats itself. A value nested one list deeper
    /// on each step closes into one recursive type instead of carrying every
    /// depth it was sent.
    #[test]
    fn a_rung_that_nests_its_column_deeper_on_each_climb_folds_into_a_recursion() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let caller = test_key(&mut world, &tel).function;
        let types = world.types_mut();
        let int = types.int();
        let nested = |types: &mut Types, depth: usize| {
            (0..depth).fold(int, |value, _| {
                let list = types.list(value);
                types.union(int, list)
            })
        };
        let rung = Rung {
            caller,
            callsite: CallSiteId::from_u32(5),
            origin: vec![int].into(),
        };
        let mut rows = ActivationInputAlternatives::bottom();
        for depth in 1..=4 {
            let value = nested(types, depth);
            let next = ActivationInputAlternatives::from_row(typed_row(vec![value]).on_rung(rung.clone()));
            rows.join_assign(&next, types);
        }
        assert_eq!(rows.rows().len(), 1, "four depths through one callsite are one rung");
        let column = rows.rows()[0].columns()[0];
        let deeper = nested(types, 12);
        assert!(
            types.is_subtype(&deeper, &column),
            "the rung holds every depth, not only the four it was sent: {}",
            types.display(&column)
        );
    }

    /// A chain belongs to the row from outside the recursion it started from.
    /// One caller that recurses on two rows from outside, through one
    /// callsite, climbs two chains: each keeps its own pairing, and no row
    /// pairs one chain's column with the other's.
    #[test]
    fn rungs_from_different_outside_rows_stay_separate_rows() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let key = test_key(&mut world, &tel);
        let types = world.types_mut();
        let int = types.int();
        let left = types.atom_lit("left");
        let right = types.atom_lit("right");
        let ints = types.non_empty_list(int);
        let lefts = types.non_empty_list(left);
        let rights = types.non_empty_list(right);
        let rung = |origin: Vec<Ty>| Rung {
            caller: key.function,
            callsite: CallSiteId::from_u32(3),
            origin: origin.into(),
        };
        let mut published = ActivationInputAlternatives::bottom();
        for columns in [vec![int, ints, lefts], vec![int, rights, ints]] {
            let chain = ActivationInputAlternatives::from_row(typed_row(columns.clone()).on_rung(rung(columns)));
            published.join_assign(&chain, types);
        }
        let mut map = ActivationInputMap::new();
        map.conclude(
            types,
            Job::AnalyzeActivation(key.clone()),
            HashSet::default(),
            HashMap::from_iter([(key.clone(), published)]),
            false,
        );
        let rows = map.get(&key).unwrap();
        assert_eq!(rows.rows().len(), 2, "two chains are two rows");
        assert!(rows.rows().iter().any(|row| row.columns() == [int, ints, lefts]));
        assert!(rows.rows().iter().any(|row| row.columns() == [int, rights, ints]));
    }

    /// Rows that arrive from outside any recursion are alternatives, each
    /// analysed on its own, however many there are: a tag and its payload
    /// stay together in every row.
    #[test]
    fn rows_from_outside_a_recursion_stay_apart_however_many_there_are() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let types = world.types_mut();
        let integer = types.int();
        let list = types.list(integer);
        let pairs = (0..20)
            .map(|index| {
                let tag = types.atom_lit(&format!("tag_{index}"));
                (tag, if index % 2 == 0 { integer } else { list })
            })
            .collect::<Vec<_>>();
        let mut rows = ActivationInputAlternatives::bottom();
        for (tag, payload) in &pairs {
            rows.join_assign(
                &ActivationInputAlternatives::from_row(typed_row(vec![*tag, *payload])),
                types,
            );
        }
        assert_eq!(rows.rows().len(), pairs.len(), "every pair is its own row");
        for (tag, payload) in pairs {
            assert!(
                rows.rows().iter().any(|row| row.columns() == [tag, payload]),
                "each tag keeps its own payload"
            );
        }
    }

    /// Folding every contributor at once settles on the rows that joining them
    /// one at a time does.
    #[test]
    fn folding_contributors_at_once_matches_joining_them_one_by_one() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let atoms = (0..11)
            .map(|index| {
                let first = world.types_mut().atom_lit(&format!("a{index}"));
                let second = world.types_mut().atom_lit(&format!("b{}", index % 2));
                ActivationInputAlternatives::from_row(typed_row(vec![first, second]))
            })
            .collect::<Vec<_>>();
        for count in [1, 2, 8, atoms.len()] {
            let mut one_by_one = ActivationInputAlternatives::bottom();
            for value in &atoms[..count] {
                one_by_one.join_assign(value, world.types_mut());
            }
            let at_once = ActivationInputAlternatives::join_all(world.types_mut(), atoms[..count].iter());
            assert_eq!(at_once, one_by_one, "{count} contributors");
        }
    }

    #[test]
    fn rebased_activation_input_conclusion_preserves_prior_publisher_frontier() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let key = test_key(&mut world, &tel);
        let input = world.types_mut().atom_lit("seen");
        let publisher = Job::AnalyzeActivation(key.clone());
        let mut map = ActivationInputMap::new();

        let first = map.conclude(
            world.types_mut(),
            publisher.clone(),
            HashSet::default(),
            HashMap::from_iter([(
                key.clone(),
                ActivationInputAlternatives::from_row(typed_row(vec![input])),
            )]),
            false,
        );
        assert_eq!(first.output_keys, HashSet::from_iter([key.clone()]));
        assert_eq!(
            map.get(&key),
            Some(&ActivationInputAlternatives::from_row(typed_row(vec![input])))
        );

        let rebased = map.conclude_preserving_frontier(
            world.types_mut(),
            publisher,
            HashSet::from_iter([key.clone()]),
            HashMap::default(),
            &HashSet::default(),
            true,
        );

        assert_eq!(
            rebased.output_keys,
            HashSet::from_iter([key.clone()]),
            "rebased activation-input evidence may pause but must not retract the publisher's prior edge"
        );
        assert!(
            rebased.changed_keys.is_empty(),
            "preserving an unchanged frontier should not mark the activation input dirty"
        );
        assert_eq!(
            map.get(&key),
            Some(&ActivationInputAlternatives::from_row(typed_row(vec![input])))
        );
    }

    /// Silence is not knowledge: a publisher that says nothing about a key it
    /// fed keeps feeding it. Only a key the publisher is told it no longer
    /// feeds leaves, and only that publisher's contribution goes.
    #[test]
    fn a_withdrawn_key_loses_the_publishers_contribution_and_a_silent_key_keeps_it() {
        let mut world = World::new();
        let key = test_key(&mut world, &ConfiguredTelemetry::new());
        let seen = world.types_mut().atom_lit("seen");
        let publisher = Job::AnalyzeActivation(key.clone());
        let mut map = ActivationInputMap::new();
        let row = || {
            HashMap::from_iter([(
                key.clone(),
                ActivationInputAlternatives::from_row(typed_row(vec![seen])),
            )])
        };
        map.conclude(world.types_mut(), publisher.clone(), HashSet::default(), row(), false);
        let standing = HashSet::from_iter([key.clone()]);

        let silent = map.conclude_preserving_frontier(
            world.types_mut(),
            publisher.clone(),
            standing.clone(),
            HashMap::default(),
            &HashSet::default(),
            false,
        );
        assert_eq!(silent.output_keys, standing, "silence withdraws nothing");
        assert!(map.get(&key).is_some());

        let withdrawn = map.conclude_preserving_frontier(
            world.types_mut(),
            publisher,
            standing,
            HashMap::default(),
            &HashSet::from_iter([key.clone()]),
            false,
        );
        assert!(
            withdrawn.output_keys.is_empty(),
            "the withdrawn key leaves the frontier"
        );
        assert_eq!(withdrawn.changed_keys, HashSet::from_iter([key.clone()]));
        assert_eq!(map.get(&key), None, "the sole publisher's row is gone");
    }

    /// A conclusion whose ground shifted replaces the publisher's entry, as
    /// every other publisher's does; one whose ground held joins it with the
    /// entry it already made.
    #[test]
    fn a_rebased_activation_input_conclusion_replaces_where_a_standing_one_joins() {
        let first = |rebased: bool| {
            let mut world = World::new();
            let key = test_key(&mut world, &ConfiguredTelemetry::new());
            let a = world.types_mut().atom_lit("a");
            let b = world.types_mut().atom_lit("b");
            let publisher = Job::AnalyzeActivation(key.clone());
            let mut map = ActivationInputMap::new();
            let entry =
                |ty| HashMap::from_iter([(key.clone(), ActivationInputAlternatives::from_row(typed_row(vec![ty])))]);
            map.conclude(
                world.types_mut(),
                publisher.clone(),
                HashSet::default(),
                entry(a),
                false,
            );
            map.conclude_preserving_frontier(
                world.types_mut(),
                publisher,
                HashSet::from_iter([key.clone()]),
                entry(b),
                &HashSet::default(),
                rebased,
            );
            let joined = map.get(&key).expect("the entry stands").joined()[0];
            let either = world.types_mut().union(a, b);
            (
                world.types().is_equivalent(&joined, &b),
                world.types().is_equivalent(&joined, &either),
            )
        };
        assert_eq!(
            first(true),
            (true, false),
            "a rebased conclusion keeps only its new row"
        );
        assert_eq!(first(false), (false, true), "a standing conclusion joins old and new");
    }

    #[test]
    fn contribution_key_waves_allocate_identically_across_reverse_insertion() {
        let run = |reverse: bool| {
            let mut world = World::new();
            let root = RootId::for_test(92);
            let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "contribution_order", 1);
            let int = world.types_mut().int();
            let float = world.types_mut().float();
            let atom_a = world.types_mut().atom_lit("a");
            let atom_b = world.types_mut().atom_lit("b");
            let list = world.types_mut().list(int);
            let non_empty = world.types_mut().non_empty_list(int);
            let list_key = ActivationKey::from_inputs(root, function, &[list], world.types_mut());
            let non_empty_key = ActivationKey::from_inputs(root, function, &[non_empty], world.types_mut());
            let mut map = ActivationInputMap::new();
            let publisher_a = Job::SeedRoot(root);
            let publisher_b = Job::AnalyzeActivation(list_key.clone());
            let first = HashMap::from_iter([
                (
                    list_key.clone(),
                    ActivationInputAlternatives::from_row(typed_row(vec![int])),
                ),
                (
                    non_empty_key.clone(),
                    ActivationInputAlternatives::from_row(typed_row(vec![float])),
                ),
            ]);
            map.conclude(world.types_mut(), publisher_a, HashSet::default(), first, false);
            let second = if reverse {
                [
                    (
                        non_empty_key.clone(),
                        ActivationInputAlternatives::from_row(typed_row(vec![atom_b])),
                    ),
                    (
                        list_key.clone(),
                        ActivationInputAlternatives::from_row(typed_row(vec![atom_a])),
                    ),
                ]
                .into_iter()
                .collect()
            } else {
                HashMap::from_iter([
                    (
                        list_key.clone(),
                        ActivationInputAlternatives::from_row(typed_row(vec![atom_a])),
                    ),
                    (
                        non_empty_key.clone(),
                        ActivationInputAlternatives::from_row(typed_row(vec![atom_b])),
                    ),
                ])
            };
            map.conclude(
                world.types_mut(),
                publisher_b,
                HashSet::from_iter([list_key.clone(), non_empty_key.clone()]),
                second,
                false,
            );
            (
                map.get(&list_key).expect("list contribution").rows()[0].columns()[0],
                map.get(&non_empty_key).expect("non-empty contribution").rows()[0].columns()[0],
                world.types().identity_inventory(),
            )
        };

        assert_eq!(run(false), run(true));
    }

    #[test]
    fn ground_dispatch_surfaces_drops_a_recurring_var_phantom_beside_a_ground_shape() {
        // A self-grounding demand set: `(atom, int)` is the real dispatch and
        // `(a0, a0)` is a phantom no distinct-argument ground pair instantiates.
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();
        let atom = world.types_mut().atom();
        let a0 = world.types_mut().type_var(TypeVarId(0));

        let resolved = BTreeSet::from([
            surface(&[atom, int], world.types_mut()),
            surface(&[a0, a0], world.types_mut()),
        ]);
        let expected = BTreeSet::from([surface(&[atom, int], world.types_mut())]);

        assert_eq!(
            ground_dispatch_surfaces(world.types(), resolved),
            expected,
            "a ground dispatch shape exists, so the recurring-var phantom is dropped rather than published as its own boundary",
        );
    }

    #[test]
    fn ground_dispatch_surfaces_publishes_a_closure_argument_as_a_ground_shape() {
        // A callable invoked with another callable as its argument: the
        // dispatch shape is `(closure)`. The closure's own arrow variables are
        // its binder, so the shape is ground and the template beside it is the
        // phantom that is dropped.
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let closure = world.types_mut().closure_lit(ClosureTarget(7), vec![], 1);
        let a0 = world.types_mut().type_var(TypeVarId(0));

        let resolved = BTreeSet::from([
            surface(&[closure], world.types_mut()),
            surface(&[a0], world.types_mut()),
        ]);
        let expected = BTreeSet::from([surface(&[closure], world.types_mut())]);

        assert_eq!(
            ground_dispatch_surfaces(world.types(), resolved),
            expected,
            "a closure argument is a runtime shape, so it grounds the dispatch and the template is dropped",
        );
    }

    #[test]
    fn ground_dispatch_surfaces_keeps_a_genuinely_polymorphic_escape() {
        // No ground sibling anywhere: a callable passed through but never invoked
        // at a concrete shape keeps its template — it is the only surface it is
        // ever published at.
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let a0 = world.types_mut().type_var(TypeVarId(0));
        let a1 = world.types_mut().type_var(TypeVarId(1));

        let template = BTreeSet::from([surface(&[a0, a1], world.types_mut())]);

        assert_eq!(
            ground_dispatch_surfaces(world.types(), template.clone()),
            template,
            "an escape with no ground instantiation keeps its template verbatim",
        );
    }

    #[test]
    fn runtime_demand_ignore_plus_resolved_callable_preserves_the_surface() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();

        let joined =
            RuntimeDemand::ignore().join(&RuntimeDemand::callable(resolved_surface(&[int], world.types_mut())));

        assert_eq!(
            joined,
            RuntimeDemand::callable(CallableDemand::unnamed(vec![int], world.types_mut())),
            "bottom must contribute nothing to callable demand",
        );
    }

    #[test]
    fn runtime_demand_resolved_callable_plus_escape_stays_callable_and_marks_first_class() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();

        let joined = RuntimeDemand::callable(resolved_surface(&[int], world.types_mut()))
            .join(&RuntimeDemand::callable(CallableDemand::escaped()));

        assert_eq!(
            joined,
            RuntimeDemand::callable(CallableDemand {
                unnamed: BTreeSet::from([CallableSurface::new(vec![int], world.types_mut())]),
                targets: BTreeSet::new(),
                opaque: false,
                escape: true,
            }),
            "escape is a first-class callable demand, not a reason to erase known surfaces",
        );
    }

    #[test]
    fn runtime_demand_tuple_fields_plus_whole_value_collapses_to_value() {
        let joined = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole(), RuntimeDemand::ignore()])
            .join(&RuntimeDemand::whole());

        assert_eq!(joined, RuntimeDemand::whole());
    }

    #[test]
    fn runtime_demand_callable_escape_preserves_known_resolved_surfaces() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();
        let atom = world.types_mut().atom();

        let left = RuntimeDemand::callable(resolved_surface(&[int], world.types_mut()));
        let right = RuntimeDemand::callable(CallableDemand {
            unnamed: BTreeSet::from([CallableSurface::new(vec![atom], world.types_mut())]),
            targets: BTreeSet::new(),
            opaque: false,
            escape: true,
        });
        let joined = left.join(&right);

        let expected_resolved = BTreeSet::from([
            CallableSurface::new(vec![atom], world.types_mut()),
            CallableSurface::new(vec![int], world.types_mut()),
        ]);
        assert_eq!(
            joined,
            RuntimeDemand::callable(CallableDemand {
                unnamed: expected_resolved,
                targets: BTreeSet::new(),
                opaque: false,
                escape: true,
            }),
            "whole-value callable demand must keep any exact surfaces we already proved",
        );
    }

    #[test]
    fn guarded_returns_do_not_build_the_whole_type_until_a_reader_asks_for_it() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let types = world.types_mut();
        let number = types.int();
        let atom = types.atom_lit("answer");

        let changes = activations.define_guarded_returns(
            types,
            &key,
            vec![
                ([number].as_slice().into(), PathResult::Value(number)),
                ([atom].as_slice().into(), PathResult::Value(atom)),
            ],
            false,
        );
        assert!(changes.whole);
        assert!(changes.rows.iter().all(|(_, changed)| *changed));
        let slot = activations.get(&key).expect("the activation published both guards");
        assert!(slot.has_return_value());
        assert_eq!(
            slot.return_answer(),
            None,
            "publication should leave the whole projection uncomputed"
        );

        let answer = activations.project_return(types, &key, true);
        let expected = types.union(number, atom);
        assert_eq!(answer, Some(PathResult::Value(expected)));
        assert_eq!(
            activations.get(&key).and_then(|slot| slot.return_answer()),
            Some(PathResult::Value(expected))
        );
    }

    #[test]
    fn activation_return_joins_within_an_epoch_and_narrows_only_on_rebase() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let any = world.types_mut().any();
        let int = world.types_mut().int();

        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(any), false));
        // Within an epoch evidence only ascends: int joins into any and
        // disappears — descent is unrepresentable without a ground shift.
        assert!(!activations.define_return(world.types_mut(), &key, PathResult::Value(int), false));
        assert_eq!(
            activations.get(&key).and_then(|slot| slot.return_answer()),
            Some(PathResult::Value(any))
        );

        // The ground shifted (rebase): the fresh derivation replaces.
        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(int), true));
        assert_eq!(
            activations.get(&key).and_then(|slot| slot.return_answer()),
            Some(PathResult::Value(int))
        );
    }

    /// A round that found no value takes none away. The value that stands may no
    /// longer be all, and that is the one thing a reader has to act on. The
    /// return stays open beside its value until a round answers everything.
    #[test]
    fn a_round_without_a_value_leaves_the_standing_one_open() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let int = world.types_mut().int();

        // No evidence adds nothing — before and after real evidence lands.
        assert!(!activations.define_return(
            world.types_mut(),
            &key,
            PathResult::Unknown(UnknownWhy::PartnerRead),
            false
        ));
        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(int), false));
        let open = PathResult::Unknown(UnknownWhy::PartnerRead);
        assert!(activations.define_return(world.types_mut(), &key, open, false));
        assert_eq!(
            activations.get(&key).and_then(|slot| slot.return_answer()),
            Some(PathResult::ValueSoFar(int, UnknownWhy::PartnerRead))
        );
        let still_open = PathResult::Unknown(UnknownWhy::CalleeTypeOpen);
        assert!(
            !activations.define_return(world.types_mut(), &key, still_open, false),
            "another reason for being open is nothing to act on"
        );
        assert!(
            !activations.define_return(world.types_mut(), &key, PathResult::Value(int), false),
            "a value that turns out to be all there is gives no reader anything new"
        );
        assert_eq!(
            activations.get(&key).and_then(|slot| slot.return_answer()),
            Some(PathResult::Value(int))
        );
    }

    /// A return without a value is stored with the reason, the latest one, and
    /// a new reason is nothing for a reader to act on. Neither is a proof that
    /// none will come, since a reader that got no value goes on without one
    /// either way. A value is.
    #[test]
    fn activation_return_keeps_why_it_has_no_value_and_a_new_reason_does_not_move_it() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let int = world.types_mut().int();
        let open = [
            PathResult::Unknown(UnknownWhy::PartnerRead),
            PathResult::Unknown(UnknownWhy::CalleeTypeOpen),
            PathResult::Unknown(UnknownWhy::Awaited),
        ];

        for answer in open {
            assert!(
                !activations.define_return(world.types_mut(), &key, answer, false),
                "{answer:?} gives no reader a value"
            );
            assert_eq!(activations.project_return(world.types_mut(), &key, false), Some(answer));
        }
        let proof = PathResult::NeverReturns(NoReturnWhy::ContractRejects);
        assert!(!activations.define_return(world.types_mut(), &key, proof, false));
        assert_eq!(activations.project_return(world.types_mut(), &key, false), Some(proof));
        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(int), false));
        assert_eq!(
            activations.project_return(world.types_mut(), &key, false),
            Some(PathResult::Value(int))
        );
    }

    /// A reader that acted on the proof that a return never comes has to hear
    /// that the proof no longer stands, though there is still no value.
    #[test]
    fn withdrawing_the_proof_that_a_return_never_comes_moves_it() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let proof = PathResult::NeverReturns(NoReturnWhy::CalleeNeverReturns);
        let other_proof = PathResult::NeverReturns(NoReturnWhy::NoImpl);
        let open = PathResult::Unknown(UnknownWhy::PartnerRead);

        activations.define_return(world.types_mut(), &key, proof, false);
        assert!(!activations.define_return(world.types_mut(), &key, other_proof, false));
        assert!(activations.define_return(world.types_mut(), &key, open, false));
        assert_eq!(activations.project_return(world.types_mut(), &key, false), Some(open));
    }

    #[test]
    fn activation_return_join_ascends_by_union_and_republication_is_quiet() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let int = world.types_mut().int();
        let atom = world.types_mut().atom();
        let both = world.types_mut().union(int, atom);

        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(int), false));
        // Equal republication is quiet — the load-bearing scheduler
        // invariant: changed=false wakes nobody.
        assert!(!activations.define_return(world.types_mut(), &key, PathResult::Value(int), false));
        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(atom), false));
        assert_eq!(
            activations.get(&key).and_then(|slot| slot.return_answer()),
            Some(PathResult::Value(both))
        );
    }

    #[test]
    fn activation_return_does_not_quiet_a_closure_surface_change() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let int = world.types_mut().int();
        let nil = world.types_mut().nil();
        let int_or_nil = world.types_mut().union(int, nil);
        let lambda = world.types_mut().closure_lit(ClosureTarget(7), Vec::new(), 1);
        let narrow = ground_instance(&mut world, lambda, &[int], int);
        let wide = ground_instance(&mut world, lambda, &[int_or_nil], int);
        let narrow_list = world.types_mut().list(narrow);
        let wide_list = world.types_mut().list(wide);

        assert!(world.types().is_subtype(&narrow_list, &wide_list));
        assert!(world.types().is_subtype(&wide_list, &narrow_list));
        let joined = world.types_mut().union(narrow_list, wide_list);
        assert_ne!(joined, narrow_list, "the join must retain the second closure surface");
        assert!(!world.types().row_column_dominates(&joined, &narrow_list));

        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(narrow_list), false));
        assert!(
            activations.define_return(world.types_mut(), &key, PathResult::Value(wide_list), false),
            "a closure shape change must still publish"
        );
        let Some(PathResult::Value(published)) = activations.get(&key).and_then(ActivationSlot::return_answer) else {
            panic!("the values published are all there is");
        };
        assert_eq!(
            world.types().lit_arrow_shapes(&published),
            world.types().lit_arrow_shapes(&joined)
        );
    }

    #[test]
    fn activation_return_does_not_quiet_a_loose_closure_surface() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let int = world.types_mut().int();
        let lambda = world.types_mut().closure_lit(ClosureTarget(8), Vec::new(), 1);
        let ground = ground_instance(&mut world, lambda, &[int], int);
        let loose_list = world.types_mut().list(lambda);
        let ground_list = world.types_mut().list(ground);

        assert!(world.types().is_subtype(&loose_list, &ground_list));
        assert!(world.types().is_subtype(&ground_list, &loose_list));
        let joined = world.types_mut().union(loose_list, ground_list);
        assert_ne!(joined, loose_list, "the join must retain the grounded surface");
        assert!(!world.types().row_column_dominates(&joined, &loose_list));
        assert_ne!(
            world.types().free_var_ids(&loose_list),
            world.types().free_var_ids(&joined)
        );
        assert_ne!(
            world.types().lit_arrow_shapes(&loose_list),
            world.types().lit_arrow_shapes(&joined)
        );
        assert_ne!(
            world.types_mut().callable_clauses(&lambda),
            world.types_mut().callable_clauses(&ground)
        );

        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(loose_list), false));
        assert!(
            activations.define_return(world.types_mut(), &key, PathResult::Value(ground_list), false),
            "grounding a closure surface must still publish"
        );
        let Some(PathResult::Value(published)) = activations.get(&key).and_then(ActivationSlot::return_answer) else {
            panic!("the values published are all there is");
        };
        assert_eq!(
            world.types().free_var_ids(&published),
            world.types().free_var_ids(&joined)
        );
        assert_eq!(
            world.types().lit_arrow_shapes(&published),
            world.types().lit_arrow_shapes(&joined)
        );
        assert_eq!(
            world.types_mut().callable_clauses(&published),
            world.types_mut().callable_clauses(&joined),
        );
    }

    #[test]
    fn activation_return_keeps_a_genuine_exact_length_ascent() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let atom = world.types_mut().atom();
        let any = world.types_mut().any();
        let element = world.types_mut().tuple(&[atom, any]);
        let empty = world.types_mut().empty_list();
        let one = world.types_mut().cons_cell(element, empty);
        let two = world.types_mut().cons_cell(element, one);

        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(one), false));
        assert!(
            activations.define_return(world.types_mut(), &key, PathResult::Value(two), false),
            "a genuinely new exact length must still ascend"
        );
    }

    #[test]
    fn activation_return_join_preserves_closure_identity() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);
        let int = world.types_mut().int();
        let target = world.reference_function(super::super::super::identity::ModuleId::GLOBAL, "f", 1);
        let closure = world.closure_ty(target, vec![int]);

        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(closure), false));
        assert!(activations.define_return(world.types_mut(), &key, PathResult::Value(int), false));
        let Some(PathResult::Value(joined)) = activations.get(&key).and_then(ActivationSlot::return_answer) else {
            panic!("the values published are all there is");
        };
        assert!(
            world.types_mut().callable_clauses(&joined).is_some(),
            "the union join must keep the closure identity resolvable",
        );
    }

    #[test]
    fn a_return_that_gains_an_atom_each_round_ascends_for_every_atom() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);

        // Atom-by-atom growth ascends strictly and never builds a tuple, list,
        // resource or map, so no clash can fold it. Its length is the number
        // of atoms offered, and the slot takes every one.
        let mut reached = world.types_mut().none();
        for index in 0..64 {
            let atom = world.types_mut().atom_lit(&format!("a{index}"));
            reached = world.types_mut().union(reached, atom);
            let changed = activations.define_return(world.types_mut(), &key, PathResult::Value(atom), false);
            assert!(changed, "atom {index} is a strict ascent");
        }
        assert_eq!(
            activations.get(&key).and_then(|slot| slot.return_answer()),
            Some(PathResult::Value(reached)),
            "the return holds every atom it was given",
        );
    }

    #[test]
    fn activation_return_of_ever_deeper_lists_folds_at_the_repeat() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);

        // The canonical divergent ascent: ever-deeper list nests. The third
        // rung gives a list element a list its ancestor already is, so the
        // slot folds and the ascent reaches a fixed point within a few rounds.
        let mut ty = world.types_mut().int();
        for round in 0..8 {
            ty = world.types_mut().list(ty);
            let changed = activations.define_return(world.types_mut(), &key, PathResult::Value(ty), false);
            if !changed {
                assert!(
                    !world.types_mut().take_clash_folds().is_empty(),
                    "the ascent ended because a clash folded, round {round}"
                );
                return;
            }
        }
        panic!("a nested list folds within a few rounds");
    }

    #[test]
    fn activation_return_of_ordinary_ascents_never_folds() {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let mut activations = ActivationMap::new();
        let key = test_key(&mut world, &tel);

        // `[{:ok, int}]` growing to also hold `{:error, int}`, then a binary
        // list: each rung adds a head under a different head, never one an
        // ancestor already has.
        let (ok, error) = (world.types_mut().atom_lit("ok"), world.types_mut().atom_lit("error"));
        let (int, bin) = (world.types_mut().int(), world.types_mut().str_t());
        let ok_int = world.types_mut().tuple(&[ok, int]);
        let error_int = world.types_mut().tuple(&[error, int]);
        let both = world.types_mut().union(ok_int, error_int);
        let rungs = [
            world.types_mut().list(ok_int),
            world.types_mut().list(both),
            world.types_mut().list(bin),
        ];
        for rung in rungs {
            let changed = activations.define_return(world.types_mut(), &key, PathResult::Value(rung), false);
            assert!(changed);
            assert!(
                world.types_mut().take_clash_folds().is_empty(),
                "ordinary growth is not a repeat"
            );
        }
    }

    /// The ground instance of a closure literal at one signature: the same
    /// `fn_id` and captures, with the surface vars `closure_lit` mints for its
    /// parameters and return replaced by concrete types.
    fn ground_instance(world: &mut World, lambda: Ty, args: &[Ty], ret: Ty) -> Ty {
        let shape = world.types_mut().arrow(args, ret);
        let mut sigma = Sigma::default();
        world
            .types_mut()
            .collect_instantiation_subst(&lambda, &shape, &mut sigma);
        world.types_mut().instantiate(&lambda, &sigma)
    }

    /// Push rows into one antichain the way a publisher does, and read back the
    /// column vectors that survived.
    fn settled_rows(world: &mut World, rows: &[Vec<Ty>]) -> Vec<Vec<Ty>> {
        let mut alternatives = ActivationInputAlternatives::from_row(typed_row(rows[0].clone()));
        for row in &rows[1..] {
            alternatives.push_row(world.types_mut(), typed_row(row.clone()));
        }
        alternatives.rows().iter().map(|row| row.columns().to_vec()).collect()
    }

    /// fz-kdt.106: an ascent LADDER is one caller's history, not four
    /// alternatives.
    ///
    /// Every superseded conclusion of one callsite joins its row into the
    /// antichain and never leaves (`conclude_preserving_frontier`), so a
    /// column that widens over an epoch deposits one row per rung. The rungs
    /// are totally ordered -- each covers the one below -- so only the
    /// maximum carries evidence; the rest are the schedule's record of how it
    /// got there.
    #[test]
    fn activation_input_rows_keep_only_the_maximum_of_an_ascending_ladder() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();
        let a = world.types_mut().atom_lit("a");
        let b = world.types_mut().atom_lit("b");
        let c = world.types_mut().atom_lit("c");
        let ab = world.types_mut().union(a, b);
        let abc = world.types_mut().union(ab, c);

        let rows = settled_rows(&mut world, &[vec![int, a], vec![int, ab], vec![int, abc]]);

        assert_eq!(
            rows,
            vec![vec![int, abc]],
            "an ascending ladder covers itself: only its maximum is an alternative",
        );
    }

    #[test]
    fn absorbing_a_row_keeps_each_callable_contract_at_its_tuple_position() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let types = world.types_mut();
        let int = types.int();
        let ok = types.atom_lit("ok");
        let either = types.union(int, ok);
        let lambda = types.closure_lit(ClosureTarget(7), Vec::new(), 1);
        let int_id = ground_instance(&mut world, lambda, &[int], int);
        let atom_id = ground_instance(&mut world, lambda, &[ok], ok);
        let pair = world.types_mut().tuple(&[int_id, atom_id]);
        let crossed = world.types_mut().tuple(&[atom_id, int_id]);
        world.types_mut().define_test_callable(ClosureTarget(7), "identity", 1);
        let offered = vec![vec![int, pair], vec![either, crossed]];
        assert_eq!(settled_rows(&mut world, &offered).len(), 2);
        assert_eq!(settled_rows(&mut world, &[vec![pair], vec![crossed]]).len(), 2);
        let compatible = vec![vec![int, pair], vec![either, pair]];
        assert_eq!(settled_rows(&mut world, &compatible), [vec![either, pair]]);
    }

    #[test]
    fn replacing_a_publishers_callable_positions_changes_the_joined_input() {
        let mut world = World::new();
        let key = test_key(&mut world, &ConfiguredTelemetry::new());
        let publisher = Job::AnalyzeActivation(key.clone());
        let types = world.types_mut();
        let any = types.any();
        let int = types.int();
        let atom = types.atom();
        let first = types.arrow(&[int], any);
        let second = types.arrow(&[atom], any);
        let mut map = ActivationInputMap::new();
        let mut prior = HashSet::default();
        for fields in [[first, second], [second, first]] {
            let pair = world.types_mut().tuple(&fields);
            let row = ActivationInputAlternatives::from_row(typed_row(vec![pair]));
            let next = HashMap::from_iter([(key.clone(), row.clone())]);
            let change = map.conclude_exact(world.types_mut(), publisher.clone(), prior, next);
            assert!(change.changed_keys.contains(&key));
            assert_eq!(map.get(&key), Some(&row));
            prior = change.output_keys;
        }
    }

    /// fz-kdt.106: absorption may not swallow a template row.
    ///
    /// A value-template row and its ground sibling are two DIFFERENT
    /// activations of one body -- the template mints the erased shared
    /// specialization, the ground row its representable instance -- and
    /// `is_subtype` treats a free var as absorbing, so bare subtyping would
    /// let the template eat its own instances and misroute the element
    /// families that depended on them (the `Enum.with_index` shape;
    /// `compiler2_jit_preserves_correlated_with_index_mapper_rows` is the
    /// artifact-level gate). Equal free-var SETS per column is what refuses
    /// it.
    #[test]
    fn activation_input_rows_keep_a_template_row_beside_its_ground_sibling() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();
        let nil = world.types_mut().nil();
        let int_or_nil = world.types_mut().union(int, nil);
        let template = world.types_mut().closure_lit(ClosureTarget(7), Vec::new(), 1);
        let ground = ground_instance(&mut world, template, &[int], int);

        assert!(
            world.types().is_subtype(&template, &ground) && world.types().is_subtype(&ground, &template),
            "the hazard this test guards must actually exist: func_clause_empty judges a \
             var-carrying template arrow and its ground instance over one lambda equivalent",
        );

        assert_ne!(
            world.types().free_var_ids(&template),
            world.types().free_var_ids(&ground),
            "the template's surface vars are what tells the two apart",
        );

        let rows = settled_rows(&mut world, &[vec![int, template], vec![int_or_nil, ground]]);

        assert_eq!(
            rows.len(),
            2,
            "a template row and its ground sibling are two activations, not one: {rows:?}",
        );
    }

    /// fz-kdt.106: `is_subtype` cannot decide a closure-literal column, so
    /// dominance may not be "simplified" back to it.
    ///
    /// `types::emptiness::func_clause_empty` decides `P \ N` for a negative
    /// arrow carrying a `ClosureLit` from `fn_id` and `captures` ALONE -- it
    /// never reads `args` or `ret` -- so two arrows over ONE lambda are judged
    /// mutually subtypes however far apart their signatures are. Absorbing on
    /// that judgement drops a row whose reducer really is a different
    /// specialization. `Types::row_column_dominates` therefore requires the
    /// dominated column's closure-literal arrow shapes to appear verbatim in
    /// the dominator's, which is the part subtyping refuses to look at.
    #[test]
    fn activation_input_rows_keep_arrows_that_differ_only_where_subtyping_is_blind() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();
        let nil = world.types_mut().nil();
        let int_or_nil = world.types_mut().union(int, nil);
        let lambda = world.types_mut().closure_lit(ClosureTarget(7), Vec::new(), 1);
        let narrow = ground_instance(&mut world, lambda, &[int], int);
        let wide = ground_instance(&mut world, lambda, &[int_or_nil], int);

        assert_ne!(narrow, wide, "the two reducer arrows must be distinct types");
        assert!(
            world.types().is_subtype(&narrow, &wide) && world.types().is_subtype(&wide, &narrow),
            "the hazard this test guards must actually exist: func_clause_empty judges two \
             signatures over one lambda equivalent",
        );

        assert_eq!(
            world.types().free_var_ids(&narrow),
            world.types().free_var_ids(&wide),
            "both arrows are ground, so free-var parity cannot be what keeps them apart -- the \
             literal SHAPE has to",
        );

        let rows = settled_rows(&mut world, &[vec![int, narrow], vec![int_or_nil, wide]]);

        assert_eq!(
            rows.len(),
            2,
            "two specializations of one lambda are two rows: subtyping is blind to the only \
             thing that tells them apart: {rows:?}",
        );
    }

    /// fz-kdt.106: the blind spot is STRUCTURAL, so the evidence has to be
    /// collected structurally.
    ///
    /// `func_clause_empty` reaches a lambda wrapped in a tuple exactly as it
    /// reaches a bare one, so `{:tag, fn}` columns over one lambda that differ
    /// only in the nested arrow's signature are mutually subtypes too. A
    /// `lit_arrow_shapes` that walked only the column's own funcs axis would
    /// report no shapes on either side, containment would hold vacuously both
    /// ways, and the pair would absorb -- the depth-0 sibling above, one tuple
    /// deep. Nothing in the corpus builds this row today; the walk is
    /// structural so that nothing has to.
    #[test]
    fn activation_input_rows_keep_nested_arrows_that_differ_only_where_subtyping_is_blind() {
        let _tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        let int = world.types_mut().int();
        let nil = world.types_mut().nil();
        let int_or_nil = world.types_mut().union(int, nil);
        let tag = world.types_mut().atom_lit("tag");
        let lambda = world.types_mut().closure_lit(ClosureTarget(7), Vec::new(), 1);
        let narrow = ground_instance(&mut world, lambda, &[int], int);
        let wide = ground_instance(&mut world, lambda, &[int_or_nil], int);
        let narrow = world.types_mut().tuple(&[tag, narrow]);
        let wide = world.types_mut().tuple(&[tag, wide]);

        assert_ne!(narrow, wide, "the two wrapped reducer arrows must be distinct types");
        assert!(
            world.types().is_subtype(&narrow, &wide) && world.types().is_subtype(&wide, &narrow),
            "the hazard this test guards must actually exist: subtyping is blind to the nested \
             signature exactly as it is blind to a bare one",
        );
        assert_eq!(
            world.types().free_var_ids(&narrow),
            world.types().free_var_ids(&wide),
            "both wrapped arrows are ground, so free-var parity cannot be what keeps them apart",
        );
        assert!(
            !world.types().lit_arrow_shapes(&narrow).is_empty(),
            "the shapes have to be found THROUGH the tuple, or containment holds vacuously",
        );

        let rows = settled_rows(&mut world, &[vec![int, narrow], vec![int_or_nil, wide]]);

        assert_eq!(
            rows.len(),
            2,
            "a nested specialization is still a specialization: {rows:?}",
        );
    }
}

#[cfg(test)]
mod callsite_resolution_tests {
    use super::super::*;
    use crate::compiler2::identity::{FunctionId, RootId};

    fn key(callsite: u32, types: &mut Types) -> CallSiteKey {
        CallSiteKey {
            activation: ActivationKey::from_inputs(RootId::for_test(0), FunctionId::from_coordinate(1), &[], types),
            callsite: crate::compiler2::body::CallSiteId::from_u32(callsite),
        }
    }

    fn boundary_edge() -> CallSiteTargets {
        CallSiteTargets {
            targets: vec![CallTargetEdge {
                callee: SelectedCallee::ProviderBoundary(FunctionId::from_coordinate(7)),
                activation: None,
            }],
        }
    }

    /// fz-kdt.69.2: a reached callsite can give three answers, and they are
    /// three distinct values. A provider boundary is a RESOLVED edge that
    /// names no compiler2 activation; an unresolved callsite names no target
    /// at all; a callsite the walk never reached has no slot. Absence used to
    /// carry the last two together, so this state had no representation.
    #[test]
    fn an_unresolved_edge_is_neither_a_provider_boundary_nor_an_absent_one() {
        let mut types = Types::new();
        let boundary = CallSiteResolution::Resolved(boundary_edge());
        let unresolved: CallSiteMembership = CallSiteResolution::Unresolved(());

        assert_ne!(boundary, unresolved);
        assert!(unresolved.is_unresolved());
        assert!(unresolved.resolved().is_none());
        assert!(
            boundary
                .resolved()
                .is_some_and(|targets| targets.targets[0].activation.is_none()),
            "a provider boundary is a named edge whose activation is None"
        );

        let mut map = CallSiteTargetsMap::new();
        let reached = key(0, &mut types);
        assert!(map.define(reached.clone(), CallSiteResolution::Unresolved(())));
        assert_eq!(map.get(&reached), Some(&CallSiteResolution::Unresolved(())));
        assert_eq!(
            map.get(&key(1, &mut types)),
            None,
            "a callsite the walk never reached has no slot at all"
        );
        assert_eq!(map.resolved(&reached), None, "an unresolved edge names no targets");
    }

    /// `Unresolved` is the lattice BOTTOM: re-emitting it moves nothing, and
    /// it never erases the resolved answer a previous round reached. That is
    /// what lets `preserved_analysis_claims` stop carrying these two kinds.
    #[test]
    fn an_unresolved_re_emission_is_quiet_and_resolving_one_is_a_content_change() {
        let mut types = Types::new();
        let mut map = CallSiteTargetsMap::new();
        let key = key(0, &mut types);

        assert!(
            map.define(key.clone(), CallSiteResolution::Unresolved(())),
            "the first appearance of a reached callsite is a content change"
        );
        assert!(
            !map.define(key.clone(), CallSiteResolution::Unresolved(())),
            "re-emitting the same unresolved answer must not bump the revision"
        );
        assert!(
            map.define(key.clone(), CallSiteResolution::Resolved(boundary_edge())),
            "unresolved -> resolved IS a content change, and must wake the readers"
        );
        assert!(
            !map.define(key.clone(), CallSiteResolution::Unresolved(())),
            "a later round that resolved nothing must not descend"
        );
        assert_eq!(
            map.resolved(&key),
            Some(&boundary_edge()),
            "the resolved answer stands at its own revision"
        );
    }

    /// A round that can no longer name the call's targets keeps the ones an
    /// earlier round named. The call takes this round's answer. A target keeps
    /// the answer it gave, but a callee that was not asked this round may have
    /// more to say, so a proof it gave is withdrawn.
    #[test]
    fn an_unresolved_round_answers_for_the_call_and_leaves_each_target_its_own_answer() {
        let mut world = crate::compiler2::World::new();
        let callee = {
            let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
            let main = world.root_function(root);
            world.activation_key(root, main, &[])
        };
        let types = world.types_mut();
        let ok = types.atom_lit("ok");
        let mut map = CallSiteMap::new();
        let key = key(0, types);
        let summary = |answers: [PathResult; 3], return_ty| {
            let [boundary, proof, value] = answers;
            let target = |seven, activation, return_ty| CallTargetSummary {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::ProviderBoundary(FunctionId::from_coordinate(seven)),
                surface_inputs: Vec::new(),
                activation,
                activation_inputs: None,
                extern_params: None,
                extern_projects: None,
                return_ty,
            };
            CallSiteSummary {
                targets: vec![
                    target(7, None, boundary),
                    target(8, Some(callee.clone()), proof),
                    target(9, Some(callee.clone()), value),
                ],
                return_ty,
                last_resort: None,
            }
        };
        let (value, proof) = (
            PathResult::Value(ok),
            PathResult::NeverReturns(NoReturnWhy::CalleeNeverReturns),
        );
        let named = CallSiteResolution::Resolved(summary([value, proof, value], value));
        map.define(types, key.clone(), named);

        let awaited = PathResult::Unknown(UnknownWhy::Awaited);
        assert!(map.define(types, key.clone(), CallSiteResolution::Unresolved(awaited)));
        let unasked = [
            value,
            PathResult::Unknown(UnknownWhy::PartnerRead),
            PathResult::ValueSoFar(ok, UnknownWhy::PartnerRead),
        ];
        assert_eq!(map.resolved(&key), Some(&summary(unasked, awaited)));
        assert!(
            !map.define(types, key, CallSiteResolution::Unresolved(awaited)),
            "the same answer again is quiet"
        );
    }
}

/// Joining a callable demand adds the surfaces the other side has and this
/// side lacks, and the borrowed view of a demand's surfaces names exactly the
/// surfaces the owned one holds.
#[test]
fn joined_callable_demands_union_their_surfaces_and_the_borrowed_view_agrees() {
    let mut world = World::new();
    let int = world.types_mut().int();
    let float = world.types_mut().float();
    let mut left = CallableDemand::unnamed(vec![int], world.types_mut());
    let right = CallableDemand::unnamed(vec![int, float], world.types_mut());
    let both = left.join(&right);

    left.join_assign(&right);
    left.join_assign(&right);

    assert_eq!(left, both);
    assert_eq!(left.surfaces().len(), 2);
    assert_eq!(
        left.surface_refs().into_iter().cloned().collect::<Vec<_>>(),
        left.surfaces().into_iter().collect::<Vec<_>>()
    );
}

/// A closure's arity is known while its parameter types still carry type
/// variables, so a call of another arity is recognized as the raise it is
/// without waiting for the variables to ground; a callee that may be anything
/// else, or a closure of the call's arity, is no such call.
#[test]
fn a_callee_of_only_closures_of_another_arity_takes_no_call_whether_or_not_its_types_are_ground() {
    let mut world = World::new();
    let one_parameter = world.types_mut().closure_lit(crate::types::ClosureTarget(7), vec![], 1);
    let a0 = world.types_mut().type_var(crate::types::TypeVarId(0));
    let any = world.types_mut().any();
    assert!(
        world.types().has_vars(&one_parameter),
        "the closure's own parameter is a type variable"
    );

    let types = world.types();
    assert!(callee_takes_no_call_of_arity(types, one_parameter, 2));
    assert!(!callee_takes_no_call_of_arity(types, one_parameter, 1));
    assert!(
        !callee_takes_no_call_of_arity(types, any, 2),
        "any may be a function of any arity"
    );
    assert!(
        !callee_takes_no_call_of_arity(types, a0, 2),
        "a bare variable names no function"
    );
}

/// A call hands its target what the call surface sends, and a call that builds
/// `Into` a field hands it one input more: the destination of that field. A
/// call that returns its value hands nothing more.
#[test]
fn a_call_into_a_field_hands_its_target_the_destination_last() {
    use super::super::identity::{ExecutableNeed, FieldRecipe};
    use super::super::semantic::{CallTargetSummary, SelectedCallee};
    let mut world = World::new();
    let int = world.types_mut().int();
    let list = world.types_mut().list(int);
    let destination = world.types_mut().destination();
    let callee = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "concat", 2);
    let target = CallTargetSummary {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(callee),
        surface_inputs: vec![list, list],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: list,
    };
    assert_eq!(
        target
            .call_inputs(ExecutableNeed::Value, destination)
            .collect::<Vec<_>>(),
        [list, list],
        "a call that returns its value hands exactly its surface"
    );
    assert_eq!(
        target
            .call_inputs(ExecutableNeed::Into(FieldRecipe::ListTail), destination)
            .collect::<Vec<_>>(),
        [list, list, destination],
        "a call that fills a list tail hands the tail's destination after its arguments"
    );
}

/// A clause that gives no value so far is silent only when that is proven: a
/// clause that never returns, or returns only `none`, is silent, while one
/// whose answer nobody has yet is open. Unknown is not none.
#[test]
fn a_clause_is_silent_only_when_its_path_proves_it() {
    let mut world = World::new();
    let int = world.types_mut().int();
    let none = world.types_mut().none();
    let types = world.types();
    let table = [
        (PathResult::Value(int), ClauseOutcome::Answers),
        (PathResult::ValueSoFar(int, UnknownWhy::Awaited), ClauseOutcome::Answers),
        (
            PathResult::NeverReturns(NoReturnWhy::Unreachable),
            ClauseOutcome::Silent,
        ),
        (PathResult::Value(none), ClauseOutcome::Silent),
        (PathResult::Unknown(UnknownWhy::Awaited), ClauseOutcome::Open),
        (PathResult::Unknown(UnknownWhy::PartnerRead), ClauseOutcome::Open),
        (
            PathResult::ValueSoFar(none, UnknownWhy::PartnerRead),
            ClauseOutcome::Open,
        ),
    ];
    for (result, outcome) in table {
        assert_eq!(ClauseOutcome::of(result, types), outcome, "{result:?}");
    }
}

/// A clause reached by several input rows answers when any row gives a value,
/// and is silent only when every row is.
#[test]
fn a_clause_reached_by_several_rows_joins_what_each_gives() {
    use ClauseOutcome::{Answers, Open, Silent};
    for (a, b, joined) in [
        (Silent, Silent, Silent),
        (Silent, Open, Open),
        (Open, Answers, Answers),
        (Silent, Answers, Answers),
        (Open, Open, Open),
    ] {
        assert_eq!(a.join(b), joined, "{a:?} joined with {b:?}");
        assert_eq!(b.join(a), joined, "{b:?} joined with {a:?}");
    }
}
