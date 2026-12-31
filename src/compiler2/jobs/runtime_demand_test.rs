use crate::fast_hash::{HashMap, IndexMap};

use crate::compiler2::ValueMap;

/// The bodies these tests build mint no more values than this.
const FIXTURE_VALUES: usize = 3;

use super::super::runtime_demand::{CallableFlowBuilder, LiveDemands, propagate_steps_reverse};
use crate::compiler2::body::{LoweredBody, LoweredStep, ValueId};
use crate::compiler2::executable_facts::ExecutableFacts;
use crate::compiler2::identity::{ActivationKey, ExecutableKey, ExecutableNeed, FunctionId, RootId};
use crate::compiler2::jobs::runtime_demand::RuntimeDemandFormulaSnapshot;
use crate::compiler2::semantic::{
    ActivationAnalysis, EntryReachability, ExecutableRuntimeDemand, Lanes, RuntimeDemand, RuntimeDemandTypeInputs,
    ShapeDemand,
};
use crate::compiler2::types::Types;
use crate::compiler2::value_sources::ValueSources;
use crate::compiler2::world::ConcludedReturn;

/// A field-demand vector is a prefix, and a prefix can be longer than the
/// tuple in front of it: one value's type spans several arities, and a clause
/// that reads three fields states three whether or not this construction has
/// them. Fitting it to the construction is what `ShapeDemand::field_prefix`
/// does -- the entries that name a field are distributed, the surplus names no
/// field here and drops. Widening the whole tuple to `Whole` because the
/// vector was long would make every item needed, including the one the
/// consumer explicitly ignored.
#[test]
fn an_over_long_field_demand_reads_the_fields_the_tuple_has() {
    let types = Types::new();
    let tuple = ValueId::from_u32(0);
    let first = ValueId::from_u32(1);
    let second = ValueId::from_u32(2);
    let steps = vec![LoweredStep::Tuple {
        value: tuple,
        items: vec![
            crate::fz_ir::OwnershipUse::share(first),
            crate::fz_ir::OwnershipUse::share(second),
        ],
    }];

    let demanded = propagate_tuple_step_demand(
        &types,
        &steps,
        tuple,
        RuntimeDemand::tuple_fields(vec![
            RuntimeDemand::whole(),
            RuntimeDemand::ignore(),
            RuntimeDemand::whole(),
        ]),
    );

    assert_eq!(
        demanded.get(&first).map(|demand| demand.shape.clone()),
        Some(ShapeDemand::Whole),
        "field 0 is named and needed",
    );
    assert_eq!(
        demanded.get(&second),
        None,
        "field 1 is named and ignored: the third entry describes a tuple this one is not",
    );
}

#[test]
fn formula_snapshot_takes_peer_input_vectors_without_copying_them() {
    let mut types = Types::new();
    let any = types.any();
    let member = ExecutableKey {
        activation: ActivationKey::from_inputs(RootId::for_test(0), FunctionId::from_coordinate(0), &[], &mut types),
        need: ExecutableNeed::Value,
    };
    let peer = ExecutableKey {
        activation: ActivationKey::from_inputs(RootId::for_test(0), FunctionId::from_coordinate(1), &[any], &mut types),
        need: ExecutableNeed::Value,
    };
    let inputs = vec![RuntimeDemand::whole()];
    let input_buffer = inputs.as_ptr();
    let peer_inputs = HashMap::from_iter([(peer.clone(), inputs)]);

    let snapshot = RuntimeDemandFormulaSnapshot::new(member, RuntimeDemand::ignore(), peer_inputs);

    assert_eq!(
        snapshot
            .target_inputs
            .get(&peer)
            .expect("peer inputs are retained")
            .as_ptr(),
        input_buffer,
        "the snapshot owns the peer input allocation; it must not clone an immutable vector"
    );
}

#[test]
fn a_delivered_value_keeps_both_its_independent_read_and_its_boundary_read() {
    let (_, facts) = step_facts();
    let projections = HashMap::default();
    let facts = facts.runtime_demand_facts(&projections);
    let value = ValueId::from_u32(0);
    let first = RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole()]);
    let second = RuntimeDemand::tuple_fields(vec![RuntimeDemand::ignore(), RuntimeDemand::whole()]);
    let mut live = LiveDemands::from([(value, first)]);
    let mut out = ExecutableRuntimeDemand::for_values(FIXTURE_VALUES);
    super::note_live_demand(&facts, &mut out, &mut live, value, second);
    assert_eq!(
        live[&value],
        RuntimeDemand::tuple_fields(vec![RuntimeDemand::whole(), RuntimeDemand::whole()])
    );
}

#[test]
fn two_entries_can_capture_the_same_value_but_only_one_reads_it() {
    use crate::compiler2::body::ControlEntryId;

    let (_, facts) = step_facts();
    let projections = HashMap::default();
    let facts = facts.runtime_demand_facts(&projections);
    let mut flows = CallableFlowBuilder::for_values(FIXTURE_VALUES);
    let mut out = ExecutableRuntimeDemand::for_values(FIXTURE_VALUES);
    let value = ValueId::from_u32(0);
    let reader = ControlEntryId::from_u32(0);
    let other = ControlEntryId::from_u32(1);
    let mut live = LiveDemands::from([(value, RuntimeDemand::whole())]);
    let ignored = ValueId::from_u32(1);
    let mut unused = LiveDemands::from([(ignored, RuntimeDemand::ignore())]);
    for (entry, demands) in [(reader, &mut live), (other, &mut unused)] {
        let slots = super::entry_capture_slots(&mut out, entry, 2);
        super::record_continuation_captures(&facts, &mut flows, demands, &[value, ignored], slots);
    }
    assert_eq!(
        out.entry_capture_demands[&reader],
        [RuntimeDemand::whole(), RuntimeDemand::ignore()]
    );
    assert_eq!(
        out.entry_capture_demands[&other],
        [RuntimeDemand::ignore(), RuntimeDemand::ignore()]
    );
    assert_eq!(live[&value], RuntimeDemand::whole());
    assert!(unused.is_empty());
}

fn step_facts() -> (ExecutableKey, ExecutableFacts) {
    let mut types_for_key = Types::new();
    let any = types_for_key.any();
    let destination = types_for_key.destination();
    let function = FunctionId::from_coordinate(1);
    let member = ExecutableKey {
        activation: ActivationKey::from_inputs(RootId::for_test(0), function, &[], &mut types_for_key),
        need: ExecutableNeed::Value,
    };
    let facts = ExecutableFacts {
        concluded_return: ConcludedReturn::NoBaseCase,
        analysis: ActivationAnalysis {
            trimmed: Default::default(),
            input_rows: Vec::new(),
            entry_reachability: EntryReachability::new(Vec::new()),
            clause_outcomes: Default::default(),
            reachable_entries: Vec::new(),
            unreachable_call_tails: Vec::new(),
            unanswered_callsites: Vec::new(),
            callsites: Vec::new(),
            value_types: ValueMap::for_values(FIXTURE_VALUES),
        },
        body: LoweredBody::clauses(Vec::new(), Vec::new(), Vec::new(), FIXTURE_VALUES),
        reached_entries: Box::default(),
        extern_wire: None,
        entry_dispatch: None,
        callsite_dispatch_demand: IndexMap::default(),
        callsites: IndexMap::default(),
        callsite_needs: HashMap::default(),
        delivered_value_joins: ValueMap::for_values(FIXTURE_VALUES),
        value_sources: ValueSources::empty(),
        value_origins: ValueMap::for_values(FIXTURE_VALUES),
        callable_origins: ValueMap::for_values(FIXTURE_VALUES),
        folded_capture_types: ValueMap::for_values(FIXTURE_VALUES),
        return_origins: Box::new([]),
        demand_types: RuntimeDemandTypeInputs::new(any, destination),
        callable_activation_inputs: Vec::new(),
        pruned: Default::default(),
        value_flow: Default::default(),
    };
    (member, facts)
}

/// Run the reverse demand walk over `steps` with one live demand on `value`,
/// and answer with the demands it leaves on the values behind it.
fn propagate_tuple_step_demand(
    types: &Types,
    steps: &[LoweredStep],
    value: ValueId,
    demand: RuntimeDemand,
) -> ValueMap<RuntimeDemand> {
    let (member, facts) = step_facts();
    let projections = HashMap::default();
    let facts = facts.runtime_demand_facts(&projections);
    let snapshot = RuntimeDemandFormulaSnapshot::new(member, RuntimeDemand::ignore(), HashMap::default());

    let mut live = LiveDemands::from([(value, demand)]);
    let mut out = ExecutableRuntimeDemand::for_values(FIXTURE_VALUES);
    propagate_steps_reverse(
        types,
        steps,
        &mut live,
        &facts,
        &snapshot,
        &mut out,
        &mut CallableFlowBuilder::for_values(FIXTURE_VALUES),
    );
    out.value_demands
}

/// A call on a module value chooses among its targets by the module. What the
/// choice reads of the module is kept apart from what it reads of the
/// arguments, so the arguments stay one-for-one with the callee's inputs.
#[test]
fn a_call_on_a_module_value_asks_its_choice_of_the_module_and_not_of_a_shared_argument() {
    use crate::compiler2::body::CallSiteId;
    use crate::compiler2::executable_facts::callsite_dispatch_demands;
    use crate::compiler2::semantic::{SelectedCallee, SettledCallSite, SettledTarget};

    let mut types = Types::new();
    let (int, returned) = (types.int(), types.any());
    let mut target = |function: u32, module: &str| SettledTarget {
        selector: Some(types.atom_lit(module)),
        narrowed: false,
        callee: SelectedCallee::Function(FunctionId::from_coordinate(function)),
        surface_inputs: vec![int],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let callsite = CallSiteId::from_u32(0);
    let summaries = IndexMap::from_iter([(
        callsite,
        SettledCallSite {
            targets: vec![target(1, "Elixir.Overdrawn"), target(2, "Elixir.Frozen")],
            return_ty: returned,
            last_resort: None,
        },
    )]);

    let demands = callsite_dispatch_demands(&mut types, &summaries);
    let demand = &demands[&callsite];

    assert!(
        demand.selector.as_ref().is_some_and(|module| module.asks_anything()),
        "the choice reads which module the value is: {demand:?}"
    );
    assert_eq!(demand.args.len(), 1, "one argument, beside the module: {demand:?}");
    assert!(
        !demand.args[0].asks_anything(),
        "both targets take the same argument, so the choice asks it nothing: {demand:?}"
    );
}

/// A call that chooses between two destinations by looking at its second
/// argument alone must hold that argument, wherever it sits, and has no
/// reason to hold the first: what the choice reads comes from the call's own
/// dispatch plan, not from the position of the argument.
#[test]
fn a_call_between_destinations_asks_for_exactly_the_arguments_its_choice_reads() {
    use crate::compiler2::body::{CallArg, CallInputMode, CallSiteId};
    use crate::compiler2::executable_facts::callsite_dispatch_demands;
    use crate::compiler2::semantic::{RuntimeDemandTypeProjection, SelectedCallee, SettledCallSite, SettledTarget};
    use std::rc::Rc;

    let mut types = Types::new();
    let (any, int, atom, float) = (types.any(), types.int(), types.atom(), types.float());
    let destination = types.destination();
    let target = |function: u32, second: crate::compiler2::types::Ty| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(FunctionId::from_coordinate(function)),
        surface_inputs: vec![int, second],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: any,
    };
    let callsite = CallSiteId::from_u32(0);
    let summaries = IndexMap::from_iter([(
        callsite,
        SettledCallSite {
            last_resort: None,
            targets: vec![target(1, int), target(2, atom)],
            return_ty: any,
        },
    )]);
    let dispatch_demand = callsite_dispatch_demands(&mut types, &summaries);

    let (first, second) = (ValueId::from_u32(0), ValueId::from_u32(1));
    let args = [first, second].map(|value| CallArg {
        value,
        span: crate::source::Span::DUMMY,
        ascription: None,
        ownership: crate::fz_ir::OwnershipMode::Share,
    });
    let mut value_types = ValueMap::for_values(FIXTURE_VALUES);
    value_types.extend([(first, int), (second, float)]);
    let projection = |ty, dispatch| {
        (
            ty,
            Rc::new(RuntimeDemandTypeProjection {
                boundary: RuntimeDemand::ignore(),
                dispatch,
                callable_value_demand: None,
                admits_non_callable: true,
                lanes: Lanes::None,
            }),
        )
    };
    let projections = HashMap::from_iter([
        projection(int, RuntimeDemand::ignore()),
        projection(atom, RuntimeDemand::ignore()),
        projection(float, RuntimeDemand::whole()),
        projection(any, RuntimeDemand::ignore()),
    ]);
    let executable = ExecutableKey {
        activation: ActivationKey::from_inputs(RootId::for_test(0), FunctionId::from_coordinate(0), &[], &mut types),
        need: ExecutableNeed::Value,
    };
    let facts = ExecutableFacts {
        concluded_return: ConcludedReturn::NoBaseCase,
        analysis: ActivationAnalysis {
            trimmed: Default::default(),
            input_rows: Vec::new(),
            entry_reachability: EntryReachability::new(Vec::new()),
            clause_outcomes: Default::default(),
            reachable_entries: Vec::new(),
            unreachable_call_tails: Vec::new(),
            unanswered_callsites: Vec::new(),
            callsites: Vec::new(),
            value_types,
        },
        body: LoweredBody::clauses(Vec::new(), Vec::new(), Vec::new(), FIXTURE_VALUES),
        reached_entries: Box::default(),
        extern_wire: None,
        entry_dispatch: None,
        callsite_dispatch_demand: dispatch_demand,
        callsites: summaries,
        callsite_needs: HashMap::default(),
        delivered_value_joins: ValueMap::for_values(FIXTURE_VALUES),
        value_sources: ValueSources::empty(),
        value_origins: ValueMap::for_values(FIXTURE_VALUES),
        callable_origins: ValueMap::for_values(FIXTURE_VALUES),
        folded_capture_types: ValueMap::for_values(FIXTURE_VALUES),
        return_origins: Box::new([]),
        demand_types: RuntimeDemandTypeInputs::new(any, destination),
        callable_activation_inputs: Vec::new(),
        pruned: Default::default(),
        value_flow: Default::default(),
    };
    let facts = facts.runtime_demand_facts(&projections);
    let snapshot = RuntimeDemandFormulaSnapshot::new(executable, RuntimeDemand::ignore(), HashMap::default());

    let demands = super::arg_demands_for_summary(
        &types,
        callsite,
        &args,
        CallInputMode::Direct,
        &facts,
        &snapshot,
        &mut CallableFlowBuilder::for_values(FIXTURE_VALUES),
    );

    assert_eq!(
        demands,
        vec![RuntimeDemand::ignore(), RuntimeDemand::whole()],
        "the choice reads the second argument only"
    );
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use super::FIXTURE_VALUES;
    use crate::compiler2::body::ControlEntryOrigin;
    use crate::compiler2::types::Types;
    use crate::compiler2::value_sources::ValueSources;
    use crate::compiler2::world::ConcludedReturn;
    use crate::fast_hash::IndexMap;
    use crate::source::Span;

    #[test]
    fn first_class_capture_retention_joins_available_exact_targets_without_guessing_missing_inputs() {
        use crate::compiler2::identity::{ActivationKey, RootId};
        use crate::compiler2::semantic::{ActivationAnalysis, EntryReachability, RuntimeDemandTypeInputs};

        let mut types = Types::new();
        let (any, int, atom) = (types.any(), types.int(), types.atom());
        let destination = types.destination();
        let function = FunctionId::from_coordinate(1);
        let root = RootId::for_test(0);
        let target = |input, types: &mut Types| ExecutableKey {
            activation: ActivationKey::from_inputs(root, function, &[any, input], types),
            need: ExecutableNeed::Value,
        };
        let int_target = target(int, &mut types);
        let atom_target = target(atom, &mut types);
        let int_surface = CallableSurface::new(vec![int], &mut types);
        let atom_surface = CallableSurface::new(vec![atom], &mut types);
        let facts = ExecutableFacts {
            concluded_return: ConcludedReturn::NoBaseCase,
            analysis: ActivationAnalysis {
                trimmed: Default::default(),
                input_rows: Vec::new(),
                entry_reachability: EntryReachability::new(Vec::new()),
                clause_outcomes: Default::default(),
                reachable_entries: Vec::new(),
                unreachable_call_tails: Vec::new(),
                unanswered_callsites: Vec::new(),
                callsites: Vec::new(),
                value_types: ValueMap::for_values(FIXTURE_VALUES),
            },
            body: LoweredBody::clauses(Vec::new(), Vec::new(), Vec::new(), FIXTURE_VALUES),
            reached_entries: Box::default(),
            extern_wire: None,
            entry_dispatch: None,
            callsite_dispatch_demand: IndexMap::default(),
            callsites: IndexMap::default(),
            callsite_needs: HashMap::default(),
            delivered_value_joins: ValueMap::for_values(FIXTURE_VALUES),
            value_sources: ValueSources::empty(),
            value_origins: ValueMap::for_values(FIXTURE_VALUES),
            callable_origins: ValueMap::for_values(FIXTURE_VALUES),
            folded_capture_types: ValueMap::for_values(FIXTURE_VALUES),
            return_origins: Box::new([]),
            demand_types: RuntimeDemandTypeInputs::new(any, destination),
            callable_activation_inputs: Vec::new(),
            pruned: Default::default(),
            value_flow: Default::default(),
        };
        let projections = HashMap::default();
        let facts = facts.runtime_demand_facts(&projections);
        let value = ValueId::from_u32(0);
        let capture = ValueId::from_u32(1);
        let mut inputs = RuntimeDemandFormulaSnapshot {
            member: int_target.clone(),
            own_return_demand: RuntimeDemand::ignore(),
            target_inputs: HashMap::default(),
            construction_targets: HashMap::from_iter([
                ((value, int_surface.clone()), int_target.clone()),
                ((value, atom_surface.clone()), atom_target.clone()),
            ]),
        };
        let derive = |inputs: &RuntimeDemandFormulaSnapshot| {
            let mut live = LiveDemands::new();
            let mut out = ExecutableRuntimeDemand::for_values(FIXTURE_VALUES);
            propagate_lambda_capture_demands(
                &types,
                value,
                function,
                &[capture],
                RuntimeDemand::callable(CallableDemand::escaped()),
                &facts,
                inputs,
                &mut live,
                &mut out,
                &mut CallableFlowBuilder::for_values(FIXTURE_VALUES),
            );
            out.value_demands
        };
        assert!(
            derive(&inputs).is_empty(),
            "missing target inputs are unknown, not a Whole escape"
        );
        let capture_demand = |surface: CallableSurface| {
            RuntimeDemand::callable(CallableDemand {
                unnamed: BTreeSet::from([surface]),
                ..CallableDemand::default()
            })
        };
        inputs
            .target_inputs
            .insert(int_target, vec![capture_demand(int_surface.clone())]);
        let partial = derive(&inputs);
        let retained = partial
            .get(&capture)
            .expect("one available target can publish retention");
        assert_eq!(retained.shape, ShapeDemand::Whole);
        assert_eq!(retained.callable.unnamed, BTreeSet::from([int_surface.clone()]));
        inputs
            .target_inputs
            .insert(atom_target, vec![capture_demand(atom_surface.clone())]);
        let complete = derive(&inputs);
        assert_eq!(complete[&capture].shape, ShapeDemand::Whole);
        assert_eq!(
            complete[&capture].callable.unnamed,
            BTreeSet::from([int_surface, atom_surface])
        );
    }

    #[test]
    fn lowered_call_kind_is_preserved_in_transport_origins() {
        let direct_callsite = CallSiteId::from_u32(0);
        let closure_callsite = CallSiteId::from_u32(1);
        let direct_value = ValueId::from_u32(0);
        let closure_value = ValueId::from_u32(1);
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
        let body = LoweredBody::clauses(
            Vec::new(),
            vec![
                entry(LoweredTail::DirectCall {
                    value: direct_value,
                    callsite: direct_callsite,
                    callee: crate::compiler2::body::DirectCallee::Function(FunctionId::from_coordinate(0)),
                    args: Vec::new(),
                    dest: ControlDestination::Return,
                }),
                entry(LoweredTail::ClosureCall {
                    value: closure_value,
                    callsite: closure_callsite,
                    callee: ValueId::from_u32(2),
                    args: Vec::new(),
                    dest: ControlDestination::Return,
                }),
            ],
            Vec::new(),
            FIXTURE_VALUES,
        );

        let value_origins = collect_value_origins(&body, None);

        assert_eq!(
            value_origins.get(&direct_value),
            Some(&TransportOrigin::CallsiteReturn(direct_callsite))
        );
        assert_eq!(
            value_origins.get(&closure_value),
            Some(&TransportOrigin::ClosureCallReturn {
                callsite: closure_callsite,
                callee: ValueId::from_u32(2),
            })
        );
    }
}

/// What a binary is asked to be, as the answers of a whole program say it.
mod binary_demand {
    use super::*;
    use crate::compiler2::{ExecutableNeed, World};
    use crate::telemetry::{Capture, ConfiguredTelemetry, Value};

    /// The input demands of every executable of the function called `name`,
    /// after the program has settled its backend product.
    fn input_demands_of(source: &str, name: &str) -> Vec<Vec<ShapeDemand>> {
        settled_input_demands_of(source, name, &ConfiguredTelemetry::new())
    }

    fn settled_input_demands_of(source: &str, name: &str, tel: &ConfiguredTelemetry) -> Vec<Vec<ShapeDemand>> {
        let mut world = World::new();
        world.submit_code(Some("binary_demand.fz".to_string()), source.to_string());
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let mut sessions = crate::compiler2::pull::ProductSessions::default();
        crate::compiler2::product_drive::drive_retained_root_backend_product(
            &mut world,
            tel,
            &mut sessions,
            root,
            None,
        )
        .expect("the program should settle its backend product");
        world
            .runtime_demand_facts()
            .filter(|(key, _)| world.function_surface(key.activation.function).name == name)
            .map(|(_, demand)| demand.input_demands.iter().map(|d| d.shape.clone()).collect())
            .collect()
    }

    fn only_input(source: &str, name: &str, index: usize) -> ShapeDemand {
        let all = input_demands_of(source, name);
        assert_eq!(all.len(), 1, "one executable of {name}: {all:?}");
        all[0][index].clone()
    }

    /// Where every answer contains what was asked before it, keeping what was
    /// asked changes nothing: a loop that only climbs reports no answer kept.
    #[test]
    fn a_function_whose_own_answers_only_climb_keeps_nothing() {
        let tel = ConfiguredTelemetry::new();
        let walks = Capture::new();
        walks.install(&tel, &["fz", "compiler2", "runtime_demand", "walk"]);

        let all = settled_input_demands_of(
            "def count(<<_, rest::binary>>, n), do: count(rest, n + 1)\n\
             def count(<<>>, n), do: n\n\
             def main(), do: count(\"hello world\", 0)\n",
            "count",
            &tel,
        );

        assert_eq!(all.len(), 1, "one executable of count: {all:?}");
        assert_eq!(all[0][0], ShapeDemand::Matched);
        assert_eq!(own_input_demands_kept(&walks), 0);
    }

    /// How many evaluations, over every runtime-demand run, answered without
    /// something the run had already asked of the executable's calls to
    /// itself.
    fn own_input_demands_kept(walks: &Capture) -> u64 {
        walks
            .events()
            .iter()
            .map(|event| match event.measurements.get("own_input_demands_kept") {
                Some(Value::U64(kept)) => *kept,
                other => panic!("the walk reports own_input_demands_kept, found {other:?}"),
            })
            .sum()
    }

    /// A binary that is only read from the front is matched: the consumer
    /// takes it apart and never holds it.
    #[test]
    fn a_binary_that_is_only_matched_is_asked_matched() {
        let demand = only_input(
            "def count(<<_, rest::binary>>, n), do: count(rest, n + 1)\n\
             def count(<<>>, n), do: n\n\
             def main(), do: count(\"hello world\", 0)\n",
            "count",
            0,
        );
        assert_eq!(demand, ShapeDemand::Matched);
    }

    /// A matcher in another function asks its caller the same thing: the
    /// caller hands the binary on and need not hold it whole either.
    #[test]
    fn a_binary_passed_to_a_matcher_in_another_function_is_asked_matched() {
        let demand = only_input(
            "def first(<<b, _::binary>>), do: b\n\
             def pass(bytes), do: first(bytes)\n\
             def main(), do: pass(\"hello\")\n",
            "pass",
            0,
        );
        assert_eq!(demand, ShapeDemand::Matched);
    }

    /// A binary whose only use is its byte count is asked matched: the count
    /// is arithmetic on a cursor, so the binary need not be made.
    #[test]
    fn a_binary_that_is_only_measured_is_asked_matched() {
        let demand = only_input(
            "def measure(bytes), do: byte_size(bytes)\n\
             def main(), do: measure(\"hello\")\n",
            "measure",
            0,
        );
        assert_eq!(demand, ShapeDemand::Matched);
    }

    /// A binary that is matched and also kept is still asked matched: a
    /// cursor makes the whole binary where the kept use needs it, so the
    /// matching reads keep their cheap form.
    #[test]
    fn a_binary_that_is_matched_and_stored_is_asked_matched() {
        let demand = only_input(
            "def keep(<<b, _::binary>> = bytes), do: {b, bytes}\n\
             def main(), do: keep(\"hello\")\n",
            "keep",
            0,
        );
        assert_eq!(demand, ShapeDemand::Matched);
    }

    /// A function with a tuple clause and a binary clause asks of each
    /// executable only what the clauses that executable reaches read. The
    /// binary-typed executable reaches the binary clause and asks Matched; the
    /// tuple-typed one reaches only the tuple clause and asks for its first
    /// field whole. The clause a run of that executable never reaches asks
    /// nothing.
    #[test]
    fn a_tuple_or_binary_function_asks_each_executable_what_its_reached_clauses_read() {
        let asked: Vec<ShapeDemand> = input_demands_of(
            "def take({a, _}), do: a\n\
             def take(<<b, _::binary>>), do: b\n\
             def main(), do: take(\"hello\") + take({1, 2})\n",
            "take",
        )
        .into_iter()
        .map(|inputs| inputs[0].clone())
        .collect();
        let first_field_whole = ShapeDemand::TupleFields(vec![RuntimeDemand::whole()]);
        assert_eq!(asked.len(), 2, "one executable per argument type: {asked:?}");
        assert!(
            asked.contains(&ShapeDemand::Matched),
            "the binary executable matches: {asked:?}"
        );
        assert!(
            asked.contains(&first_field_whole),
            "the tuple executable reads its first field: {asked:?}"
        );
    }

    /// The shape each executable of the function called `name` takes its first
    /// input in, after the program has settled its backend product.
    fn first_input_shapes_of(source: &str, name: &str) -> Vec<crate::compiler2::transport::ShapeDescr> {
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        world.submit_code(Some("binary_demand.fz".to_string()), source.to_string());
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let mut sessions = crate::compiler2::pull::ProductSessions::default();
        let program = crate::compiler2::product_drive::drive_retained_root_backend_product(
            &mut world,
            &tel,
            &mut sessions,
            root,
            None,
        )
        .expect("the program should settle its backend product");
        program
            .executables()
            .iter()
            .filter(|executable| world.function_surface(executable.key.activation.function).name == name)
            .map(|executable| world.shape(executable.abi.semantic_inputs[0].layout.structural).clone())
            .collect()
    }

    /// A value that may be a binary or a tuple, taken apart as a binary by one
    /// clause and by its tuple fields by another, is asked matched, and travels
    /// as the one value it is: a cursor is made only of a type that is proven
    /// to be a binary, so the clause that reads fields never meets one.
    #[test]
    fn a_value_that_is_a_binary_or_a_tuple_is_matched_and_travels_whole() {
        let source = "def take({a, _}), do: a\n\
                      def take(<<b, _::binary>>), do: b\n\
                      def either(n), do: if(n > 1, do: \"hello\", else: {1, 2})\n\
                      def main(), do: take(either(System.alloc_stats()[:binview_allocs]))\n";
        assert_eq!(only_input(source, "take", 0), ShapeDemand::Matched);
        let shapes = first_input_shapes_of(source, "take");
        assert!(!shapes.is_empty(), "the union is taken by an executable");
        for shape in shapes {
            assert!(
                matches!(shape, crate::compiler2::transport::ShapeDescr::Lane(_)),
                "a binary-or-tuple travels as one value lane, not {shape:?}"
            );
        }
    }

    /// A binary field of a one-shape return that its reader only matches is
    /// asked matched of the producer.
    #[test]
    fn a_matched_field_of_a_one_shape_return_is_asked_matched_of_its_producer() {
        let demand = only_input(
            "def split(<<a, rest::binary>>), do: {a, rest}\n\
             def sum({a, <<b, _::binary>>}), do: a + b\n\
             def main(), do: sum(split(\"hello\"))\n",
            "split",
            0,
        );
        assert_eq!(demand, ShapeDemand::Matched);
    }
}

/// A closure called by name whose callee has two member targets is called
/// through the boxed apply seam, so it is reached first-class.
mod closure_call_through_the_seam {
    use crate::compiler2::drive_harness::locate_fixture;
    use crate::compiler2::{ExecutableNeed, World};
    use crate::telemetry::ConfiguredTelemetry;

    #[test]
    fn a_closure_call_naming_two_member_targets_records_a_first_class_edge() {
        let (path, name) = locate_fixture(1986);
        let tel = ConfiguredTelemetry::new();
        let mut world = World::new();
        world.submit_code(
            Some(name),
            std::fs::read_to_string(path).expect("the fixture is readable"),
        );
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let mut sessions = crate::compiler2::pull::ProductSessions::default();
        crate::compiler2::product_drive::drive_retained_root_backend_product(
            &mut world,
            &tel,
            &mut sessions,
            root,
            None,
        )
        .expect("the fixture should settle its backend product");
        let flows: Vec<_> = world
            .runtime_demand_facts()
            .filter(|(key, _)| world.function_surface(key.activation.function).name == "tuple_capture")
            .flat_map(|(_, demand)| {
                demand
                    .callable_flows
                    .iter()
                    .map(|(_, flow)| flow.clone())
                    .collect::<Vec<_>>()
            })
            .collect();
        assert!(
            flows
                .iter()
                .any(|flow| flow.opaque && !flow.first_class_edges.is_empty()),
            "the opaque closure carries first-class edges for its member targets: {flows:?}"
        );
    }
}

/// What one runtime-demand walk holds is what each entry asks of values
/// outside itself: a value is taken out where it is defined, so a body of
/// sequential calls holds a few demands per call, not every demand of every
/// call after it.
mod held_demands {
    use crate::compiler2::{ExecutableNeed, World};
    use crate::telemetry::{Capture, ConfiguredTelemetry, Value};

    #[test]
    fn each_further_call_in_a_body_adds_the_same_held_demands() {
        let held = [20, 40, 60].map(demands_held_by_a_chain_of);
        assert_eq!(
            held[2] - held[1],
            held[1] - held[0],
            "twenty more calls add the same held demands wherever they come in the body: {held:?}"
        );
    }

    /// What one walk of a body whose every call result stays live to a final
    /// sum reports. A result is read again only by the sum, so an entry that
    /// nothing else enters has no reason to remember what is live below it.
    #[test]
    fn a_body_whose_results_all_stay_live_holds_demands_in_proportion_to_its_calls() {
        let [small, large] = [100, 200].map(walks_of_calls_all_live_until_a_sum);
        assert!(
            large.entries_walked > 2 * 200 - 2 && small.entries_walked > 2 * 100 - 2,
            "the walk reaches every call's continuation: {small:?} then {large:?}"
        );
        assert!(
            large.demands_held <= 2 * small.demands_held,
            "twice the calls hold at most twice the demands, not four times: {small:?} then {large:?}"
        );
    }

    #[test]
    fn a_straight_line_carries_live_values_without_merging_maps() {
        let walk = walks_of_calls_all_live_until_a_sum(20);
        assert!(walk.entries_walked >= 39, "the walk reaches the calls and the sum");
        assert_eq!(
            walk.demands_merged, 0,
            "a straight path has no competing set of demands"
        );
    }

    #[derive(Debug)]
    struct BigWalk {
        entries_walked: u64,
        demands_held: u64,
        demands_merged: u64,
    }

    /// The walk of `all_live` that visits the most entries, for a `all_live` of
    /// `calls` calls each bound to a name that the last line sums.
    fn walks_of_calls_all_live_until_a_sum(calls: usize) -> BigWalk {
        let bound = (1..=calls).map(|i| format!("    a{i} = f({i})\n")).collect::<String>();
        let sum = (1..=calls).map(|i| format!("a{i}")).collect::<Vec<_>>().join(" + ");
        let source = format!(
            "defmodule Main do\n  def f(x), do: x\n  def all_live() do\n{bound}    IO.inspect({sum})\n  end\nend\ndef main(), do: Main.all_live()\n"
        );
        let (walks, all_live) = walks_of(source, "all_live");
        walks
            .events()
            .iter()
            .filter(|event| matches!(event.metadata.get("function_id"), Some(Value::U64(id)) if *id == all_live))
            .map(|event| BigWalk {
                entries_walked: measurement(event, "entries_walked"),
                demands_held: measurement(event, "demands_held"),
                demands_merged: measurement(event, "demands_merged"),
            })
            .max_by_key(|walk| walk.entries_walked)
            .expect("all_live's runtime demand is walked")
    }

    /// The demands the walks of `f` hold, compiling a body of `calls`
    /// sequential calls each of whose results the next one reads.
    fn demands_held_by_a_chain_of(calls: usize) -> u64 {
        let steps = (1..=calls).map(|i| format!("    x = x + {i}\n")).collect::<String>();
        let source = format!("def f(x) do\n{steps}    x\nend\ndef main(), do: IO.inspect(f(0))\n");
        let (walks, f) = walks_of(source, "f");
        walks
            .events()
            .iter()
            .filter(|event| matches!(event.metadata.get("function_id"), Some(Value::U64(id)) if *id == f))
            .map(|event| measurement(event, "demands_held"))
            .sum()
    }

    /// Compiles `source` from its `main`, answering the runtime-demand walk
    /// events and the id of the function named `name`.
    fn walks_of(source: String, name: &str) -> (Capture, u64) {
        let tel = ConfiguredTelemetry::new();
        let walks = Capture::new();
        walks.install(&tel, &["fz", "compiler2", "runtime_demand", "walk"]);
        let mut world = World::new();
        world.submit_code(Some("held.fz".to_string()), source);
        let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
        let mut sessions = crate::compiler2::pull::ProductSessions::default();
        crate::compiler2::product_drive::drive_retained_root_backend_product(
            &mut world,
            &tel,
            &mut sessions,
            root,
            None,
        )
        .expect("the program should settle its backend product");
        let function = world
            .runtime_demand_facts()
            .map(|(key, _)| key.activation.function)
            .find(|function| world.function_surface(*function).name == name)
            .unwrap_or_else(|| panic!("{name} has a runtime demand"));
        (walks, u64::from(function.as_u32()))
    }

    fn measurement(event: &crate::telemetry::capture::OwnedEvent, name: &str) -> u64 {
        match event.measurements.get(name) {
            Some(Value::U64(count)) => *count,
            other => panic!("the walk reports {name}, found {other:?}"),
        }
    }
}

mod walk_depth {
    use crate::compiler2::drive::FactKey;
    use crate::compiler2::drive_harness::{entries_walked, on_a_small_stack, settle_only};
    use crate::compiler2::{ExecutableNeed, World};
    use crate::telemetry::{Capture, ConfiguredTelemetry};

    /// Derives the runtime demand of `f`, whose body is `steps` then `x`, on a
    /// small stack, demanding nothing but that one fact; `f` is the root, so
    /// its executable is the root's. Answers the most entries one walk of it
    /// visited.
    fn deepest_demand_walk(steps: String) -> u64 {
        on_a_small_stack(move || {
            let tel = ConfiguredTelemetry::new();
            let walks = Capture::new();
            walks.install(&tel, &["fz", "compiler2", "runtime_demand", "walk"]);
            let mut world = World::new();
            world.submit_code(
                Some("long_body.fz".to_string()),
                format!("def f(x) do\n{steps}    x\nend\n"),
            );
            let root = world.submit_root(None, "f".to_string(), 1, ExecutableNeed::Value);
            let fact = FactKey::RuntimeDemand(world.root_entry_executable(root));
            settle_only(&mut world, &tel, &fact);
            entries_walked(&walks)
                .into_iter()
                .max()
                .expect("f's runtime demand is walked")
        })
    }

    /// Each entry's demand is what the entry it delivers to demands, so the
    /// walk reaches the end of a chain of ten thousand calls before it can
    /// answer the first; it holds that chain on the heap. The walk table
    /// counts the entries a call delivers to, each walked once; the clause's
    /// own entry is walked for what it reads and is not recorded.
    #[test]
    fn a_chain_of_ten_thousand_calls_derives_its_demand_on_a_small_stack() {
        let steps = (1..=10_000).map(|i| format!("    x = x + {i}\n")).collect::<String>();
        assert_eq!(
            deepest_demand_walk(steps),
            9_999,
            "every entry after the clause's, each walked once"
        );
    }

    /// Both arms of each `if` deliver to the join that continues the body, so
    /// the walk reaches the rest of the body through every earlier `if`; the
    /// join, reached again with the demand it was walked with, answers from
    /// the walk table.
    #[test]
    fn a_chain_of_two_thousand_ifs_derives_its_demand_on_a_small_stack() {
        let steps = (1..=2_000)
            .map(|i| format!("    x = if x > {i}, do: x + 1, else: x + 2\n"))
            .collect::<String>();
        assert!(
            deepest_demand_walk(steps) >= 2_000 * 3,
            "each if walks its own entry and both arms"
        );
    }
}

#[test]
fn only_concluding_sends_trace_the_consumers_of_call_results() {
    use crate::compiler2::World;
    use crate::compiler2::drive::FactKey;
    use crate::compiler2::drive_harness::settle_only;
    use crate::compiler2::jobs::runtime_demand::derive_runtime_demand_fact;
    use crate::telemetry::ConfiguredTelemetry;

    let tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world.submit_code(
        Some("consumers.fz".to_string()),
        "def produce(x), do: x\ndef consume(x), do: x\ndef main(), do: consume(produce(1))\n".to_string(),
    );
    let root = world.submit_root(None, "main".to_string(), 0, ExecutableNeed::Value);
    let main = world.root_entry_executable(root);
    settle_only(&mut world, &tel, &FactKey::ExecutableFacts(main.clone()));

    let pending = derive_runtime_demand_fact(&mut world, &tel, &main).unwrap();
    assert!(!pending.waits.is_empty(), "main still needs the consumer's answer");
    assert!(
        !pending.runtime_demand_input_contributions.is_empty(),
        "the consumer must receive provisional demand"
    );
    assert!(
        pending.send_reads.is_empty(),
        "provisional sends stand on the caller's reads"
    );

    settle_only(&mut world, &tel, &FactKey::RuntimeDemand(main.clone()));
    let complete = derive_runtime_demand_fact(&mut world, &tel, &main).unwrap();
    assert!(complete.waits.is_empty());
    let callee = |name| {
        complete
            .send_reads
            .keys()
            .find(|key| world.function_surface(key.activation.function).name == name)
            .unwrap()
    };
    let producer = callee("produce");
    let consumer = callee("consume");
    let answer = FactKey::RuntimeDemandInputs(consumer.clone());
    assert!(complete.send_reads[producer].iter().any(|read| read.fact() == &answer));
    assert!(!complete.send_reads[consumer].iter().any(|read| read.fact() == &answer));
}

#[test]
fn a_callers_single_return_request_is_joined_once_per_run() {
    use crate::compiler2::World;
    use crate::compiler2::drive::FactKey;
    use crate::compiler2::drive_harness::settle_only;
    use crate::telemetry::{Capture, ConfiguredTelemetry, Value};

    let tel = ConfiguredTelemetry::new();
    let walks = Capture::new();
    walks.install(&tel, &["fz", "compiler2", "runtime_demand", "walk"]);
    let mut world = World::new();
    world.submit_code(Some("caller.fz".into()), "def f(x), do: g(x)\ndef g(x), do: x\n".into());
    let root = world.submit_root(None, "f".into(), 1, ExecutableNeed::Value);
    let caller = world.root_entry_executable(root);
    let function = u64::from(caller.activation.function.as_u32());
    settle_only(&mut world, &tel, &FactKey::RuntimeDemand(caller));
    let events = walks.events();
    let mut runs = events
        .iter()
        .filter(|event| matches!(event.metadata.get("function_id"), Some(Value::U64(id)) if *id == function))
        .peekable();
    assert!(runs.peek().is_some(), "the caller must run");
    for run in runs {
        let Some(Value::U64(requests)) = run.measurements.get("return_requests") else {
            panic!("missing request count")
        };
        assert_eq!(*requests, 1, "f asks g for one result whether it waits or concludes");
    }
}

#[test]
fn when_neither_call_can_go_first_both_receive_their_lower_bounds() {
    use super::{callees_in_answer_order, target_return_demand_contributions};
    use crate::compiler2::body::CallSiteId;
    use crate::compiler2::drive::FactKey;
    use crate::fast_hash::HashSet;
    use fz_engine::FactUse;

    let mut types = Types::new();
    let calls = [0, 1].map(|id| {
        (
            CallSiteId::from_u32(id),
            ExecutableKey {
                activation: ActivationKey::from_inputs(
                    RootId::for_test(0),
                    FunctionId::from_coordinate(id),
                    &[],
                    &mut types,
                ),
                need: ExecutableNeed::Value,
            },
        )
    });
    let unanswered = HashSet::from_iter(calls.iter().map(|(_, target)| target.clone()));
    let withheld = HashSet::from_iter(calls.iter().map(|(site, _)| *site));
    let waits = calls
        .iter()
        .map(|(_, target)| FactUse::concluded(FactKey::RuntimeDemandInputs(target.clone())))
        .collect::<Vec<_>>();
    let mut requests = 0;
    let (waiting, sends) = callees_in_answer_order(waits.clone(), &unanswered, &withheld, |excluded| {
        let observed = calls
            .iter()
            .filter(|(site, _)| !excluded.contains(site))
            .map(|(_, target)| (target.clone(), RuntimeDemand::ignore()));
        target_return_demand_contributions(&mut requests, observed, [])
    });
    assert_eq!(waiting, waits);
    for target in unanswered {
        assert_eq!(sends[&target].return_demand, Some(RuntimeDemand::ignore()));
    }
}

/// `[1, 2] ++ [3, 4]` builds its result into an open list tail, so the call to
/// the concatenation hands its callee one argument more than its call surface
/// names: the tail's destination. Runtime demand reads a type for every
/// argument a call passes, that one included, and the program settles.
#[test]
fn every_argument_of_a_call_into_a_field_has_a_type_to_read() {
    let settled =
        crate::compiler2::drive_harness::Drive::fixture(531).dump_stage(crate::compiler2::dump::DumpStage::Backend);
    assert!(
        !settled.backend_program().executables().is_empty(),
        "fixture 00531 settles a backend program"
    );
}

/// Runtime demand asks only what the code that runs reads. In 01008,
/// `for x <- [2, 3], into: [1], do: x` lowers closure calls along branches
/// the analysis proves no run takes, and their arguments have no type,
/// because nothing settles a value that is never made. Runtime demand and the
/// facts that prepare its surfaces visit only the entries the analysis
/// reached, so every argument they read has a type, and the program settles.
#[test]
fn runtime_demand_reads_no_value_of_an_entry_no_run_reaches() {
    let settled =
        crate::compiler2::drive_harness::Drive::fixture(1008).dump_stage(crate::compiler2::dump::DumpStage::Backend);
    assert!(
        !settled.backend_program().executables().is_empty(),
        "fixture 01008 settles a backend program"
    );
}
