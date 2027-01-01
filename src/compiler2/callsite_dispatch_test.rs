//! What a plan asks, and in what order.

use super::*;

use crate::compiler2::dispatch_reachability::calculate_dispatch_reachability;
use crate::compiler2::types::ClosureTarget;
use crate::compiler2::{SelectedCallee, World};
use crate::dispatch_matrix::{DispatchNode, Region, RegionPredicate, SubjectId, SubjectSource};
use crate::telemetry::ConfiguredTelemetry;

/// The measured shape, written in atoms so the relations are the type
/// calculator's own and not a fixture's: two arms that OVERLAP at input 0 --
/// `:a` lies inside `:a | :b`, so no value there is turned away by the other
/// arm's question -- and SEPARATE at input 1, where `:x` and `:y` share no
/// value.
///
/// `List.reduce_while_step/3`'s `delivered_resume` selection is this pair:
/// `{:cont, {[int], int}}` inside `{:cont | :halt, {[int], int}}` at the
/// accumulator, two disjoint closure sets at the reducer.
struct OverlapThenSeparate {
    observable: Vec<Vec<Ty>>,
    questions: Vec<Vec<RuntimeTypePredicate>>,
    /// `[a, b, x, y]`.
    atoms: Vec<Ty>,
}

/// What a plan asks the runtime about a value of each of `inputs`.
fn asked(types: &mut Types, inputs: &[Ty]) -> Vec<RuntimeTypePredicate> {
    inputs
        .iter()
        .map(|input| {
            let observable = types.runtime_type_test_envelope(*input);
            types.runtime_type_predicate(&observable)
        })
        .collect()
}

fn target_questions(types: &mut Types, targets: &[SettledTarget]) -> Vec<Vec<RuntimeTypePredicate>> {
    targets
        .iter()
        .map(|target| asked(types, &target_surface(target)))
        .collect()
}

fn overlap_then_separate(world: &mut World) -> OverlapThenSeparate {
    let types = world.types_mut();
    let a = types.atom_lit("a");
    let b = types.atom_lit("b");
    let a_or_b = types.union(a, b);
    let x = types.atom_lit("x");
    let y = types.atom_lit("y");
    let surfaces = vec![vec![a, x], vec![a_or_b, y]];
    let observable = surfaces.clone();
    let questions = surfaces.iter().map(|inputs| asked(types, inputs)).collect();
    OverlapThenSeparate {
        observable,
        questions,
        atoms: vec![a, b, x, y],
    }
}

/// The plan asks the input that keeps the arms apart before the one that
/// cannot.
///
/// Input 0 is the narrower arm's whole reason for existing and input 1 is what
/// the runtime can actually decide between them on. Asked in input order the
/// plan leads with the question that admits both arms' values; asked in this
/// order it leads with the one that admits exactly one arm's.
#[test]
fn the_separating_input_is_asked_before_the_one_the_arms_only_overlap_at() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let pair = overlap_then_separate(&mut world);
    assert!(
        pair.questions[0][0].overlaps(&pair.questions[1][0]),
        "`:a` inside `:a | :b` is an overlap, so input 0 turns no value away",
    );
    assert!(
        !pair.questions[0][1].overlaps(&pair.questions[1][1]),
        "`:x` and `:y` share no value, so input 1 is what the plan's own test separates the arms by",
    );
    assert_eq!(
        dispatch_columns(2, &pair.observable, &pair.questions),
        vec![1, 0],
        "a separating input leads; the input the arms only overlap at follows it",
    );
}

/// A selection costs one question per arm the value walks through, whichever of
/// two separated arms is tested first.
///
/// Three values can reach this pair: `:a`/`:x` belongs to the `:a` arm, and
/// `:a`/`:y` and `:b`/`:y` to the `:a | :b` one. Asked in INPUT order the first
/// arm's question at input 0 admits a value the second arm owns: `:a`/`:y`
/// answers it, is turned away by the separating question behind it, and then
/// answers the second arm's two, three matched questions where two were due.
#[test]
fn a_selection_costs_one_question_per_arm_in_either_order() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let pair = overlap_then_separate(&mut world);
    let (a, b, x, y) = (pair.atoms[0], pair.atoms[1], pair.atoms[2], pair.atoms[3]);
    let values = [vec![a, x], vec![a, y], vec![b, y]];
    let columns = dispatch_columns(2, &pair.observable, &pair.questions);

    for order in [vec![0, 1], vec![1, 0]] {
        let rows = order
            .iter()
            .enumerate()
            .map(|(body, arm)| dispatch_row(&pair.observable[*arm], 2, &columns, body as PatternBodyId))
            .collect::<Vec<_>>();
        let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(2, rows)).expect("plan compiles");
        let matched = values
            .iter()
            .map(|value| matched_questions(world.types(), &plan, value))
            .collect::<Vec<_>>();
        assert_eq!(
            matched,
            vec![2, 2, 2],
            "with the arms tested in the order {order:?}, every value answers one question per arm it walks through",
        );
    }
}

/// How many questions a value answers YES to on its way through a plan -- the
/// quantity `SURFACE_MEMBERSHIP_CENSUS` counts on the production interpreter.
///
/// The arms here carry atoms at every input, and an atom test admits exactly
/// the atoms it names, so asking the calculator whether the value's type lies
/// inside the question's is asking what the emitted test asks.
fn matched_questions(types: &Types, plan: &PatternDispatchPlan<Ty>, value: &[Ty]) -> usize {
    let mut node = plan.graph.root;
    let mut matched = 0;
    loop {
        match plan.graph.node(node).expect("a plan's edges name its own nodes") {
            DispatchNode::Fail | DispatchNode::Outcome { .. } => return matched,
            DispatchNode::Test {
                predicate,
                on_match,
                on_miss,
            } => {
                let Region::Type(asked) = &predicate.region else {
                    panic!("this witness asks type questions only");
                };
                let held = value[input_ordinal(plan, predicate.subject)];
                node = if types.is_subtype(&held, asked) {
                    matched += 1;
                    on_match.target
                } else {
                    on_miss.target
                };
            }
        }
    }
}

/// The declared input a subject names. Every subject of a selection plan is one:
/// its rows are wildcards carrying preconditions, so nothing is projected.
fn input_ordinal(plan: &PatternDispatchPlan<Ty>, subject: SubjectId) -> usize {
    match &plan.graph.subjects[subject.0 as usize].source {
        SubjectSource::Input { ordinal } => *ordinal as usize,
        SubjectSource::Projection(_) => panic!("a selection plan projects nothing"),
    }
}

#[test]
fn multi_target_summary_builds_receiver_type_dispatch_rows() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let list_impl = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "list_impl", 1);
    let range_impl = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "range_impl", 1);
    let any = world.types_mut().any();
    let proper_list = world.types_mut().list(any);
    let any_list = world.types_mut().any_list();
    let range = world
        .types_mut()
        .nominal_protocol_target(crate::modules::identity::ModuleName::from_segments(vec![
            "Range".into(),
        ]));
    let summary = SettledCallSite {
        last_resort: None,
        targets: vec![
            SettledTarget {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(list_impl),
                surface_inputs: vec![proper_list],
                activation: None,
                activation_inputs: None,
                extern_params: None,
                extern_projects: None,
                return_ty: returned,
            },
            SettledTarget {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(range_impl),
                surface_inputs: vec![range],
                activation: None,
                activation_inputs: None,
                extern_params: None,
                extern_projects: None,
                return_ty: returned,
            },
        ],
        return_ty: returned,
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("dispatch should compile")
    else {
        panic!("multi-target summary should dispatch");
    };

    assert_eq!(dispatch.targets, summary.targets);
    assert_eq!(dispatch.plan.input_count, 1);
    assert_eq!(
        dispatch.plan.graph.subjects.first().map(|subject| &subject.source),
        Some(&SubjectSource::Input { ordinal: 0 }),
        "callsite dispatch should test the receiver input"
    );
    assert_eq!(
        dispatch
            .plan
            .outcomes
            .iter()
            .map(|outcome| outcome.body_id)
            .collect::<Vec<_>>(),
        vec![0, 1],
        "body ids should stay parallel to summary targets"
    );
    let type_regions = dispatch
        .plan
        .graph
        .nodes
        .iter()
        .filter_map(|node| match node {
            DispatchNode::Test {
                predicate:
                    RegionPredicate {
                        region: Region::Type(ty),
                        ..
                    },
                ..
            } => Some(*ty),
            _ => None,
        })
        .collect::<Vec<_>>();
    // A run-time list test reads one cell and never the terminator, so the list target's region is
    // every list, not the proper lists its surface names.
    assert!(type_regions.contains(&any_list) && type_regions.contains(&range));
    assert!(
        matches!(
            dispatch.plan.graph.node(dispatch.plan.graph.root),
            Some(DispatchNode::Test { .. })
        ),
        "multi-target callsite dispatch should compile to a real decision graph"
    );
}

#[test]
fn single_target_summary_stays_direct() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "impl", 1);
    let any = world.types_mut().any();
    let summary = SettledCallSite {
        last_resort: None,
        targets: vec![SettledTarget {
            selector: None,
            narrowed: false,
            callee: SelectedCallee::Function(function),
            surface_inputs: vec![any],
            activation: None,
            activation_inputs: None,
            extern_params: None,
            extern_projects: None,
            return_ty: returned,
        }],
        return_ty: returned,
    };

    assert!(
        matches!(
            call_route(world.types_mut(), &summary).expect("single target should not fail"),
            CallRoute::Direct(_)
        ),
        "single-target callsites must remain ordinary direct calls"
    );
}

/// A call whose one implementation takes only part of its receiver can miss:
/// it tests the receiver, raises where the implementation does not take it,
/// and asks for the receiver to be read. A call that cannot miss stays direct.
#[test]
fn a_one_target_call_that_can_miss_tests_its_receiver_and_raises_at_a_miss() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "impl", 1);
    let int = world.types_mut().int();
    let target = SettledTarget {
        narrowed: false,
        callee: SelectedCallee::Function(function),
        selector: None,
        surface_inputs: vec![int],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let summary = |last_resort| SettledCallSite {
        last_resort,
        targets: vec![target.clone()],
        return_ty: returned,
    };
    let can_miss = summary(Some(LastResort::protocol_undefined("Elixir.P".to_string())));
    assert!(can_miss.is_decision());
    assert!(!summary(None).is_decision());

    let CallRoute::Dispatch(dispatch) =
        call_route(world.types_mut(), &can_miss).expect("one target with a last resort has a plan")
    else {
        panic!("a call that can miss is a decision, not a direct call");
    };
    assert_eq!(dispatch.plan.last_resort, can_miss.last_resort);
    assert!(
        dispatch.plan.can_fail(),
        "a receiver beyond the implementation is a miss"
    );

    let callsite = crate::compiler2::body::CallSiteId::from_u32(0);
    let demands = crate::compiler2::executable_facts::callsite_dispatch_demands(
        world.types_mut(),
        &crate::fast_hash::IndexMap::from_iter([(callsite, can_miss)]),
    );
    assert_ne!(
        demands.get(&callsite).and_then(|demand| demand.args.first()),
        Some(&crate::dispatch_matrix::demand::DispatchDemand::Ignore),
        "the call reads the receiver it tests"
    );
}

/// Two different functions are two destinations however their domains nest: only
/// rows of one function may share a body. The one named for less is tested
/// first, so a value both take runs the function named for it.
#[test]
fn a_wider_domain_on_another_function_stays_a_destination_of_its_own() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let list = world.types_mut().list(int);
    let pair = world.types_mut().tuple(&[list, int]);
    let cont_atom = world.types_mut().atom_lit("cont");
    let halt_atom = world.types_mut().atom_lit("halt");
    let cont = world.types_mut().tuple(&[cont_atom, pair]);
    let halt = world.types_mut().tuple(&[halt_atom, pair]);
    let command = world.types_mut().union(cont, halt);
    let wide_fn = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "wide_impl", 2);
    let narrow_fn = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "narrow_impl", 2);
    let target = |function, state| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(function),
        surface_inputs: vec![list, state],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let summary = SettledCallSite {
        last_resort: None,
        targets: vec![target(wide_fn, command), target(narrow_fn, cont)],
        return_ty: returned,
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("destinations should compile")
    else {
        panic!("two functions are two destinations, however their domains nest");
    };
    assert_eq!(
        dispatch.targets,
        vec![target(narrow_fn, cont), target(wide_fn, command)],
        "both functions stay, and the one named for less is tested first",
    );
}

/// `int` beside `int | float`. A value that passes the `int` test is an int, so
/// the narrow arm takes only what it holds, and the wide arm still receives
/// everything the narrow test refuses. Tested the other way round the narrow arm
/// would receive nothing.
#[test]
fn a_narrower_arm_is_tested_before_a_wider_one() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let float = world.types_mut().float();
    let ints_floats = world.types_mut().union(int, float);
    let bump = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "bump", 1);
    let target = |input| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(bump),
        surface_inputs: vec![input],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let narrow = target(int);
    let wide = target(ints_floats);

    for arrival in [vec![narrow.clone(), wide.clone()], vec![wide.clone(), narrow.clone()]] {
        let summary = SettledCallSite {
            last_resort: None,
            targets: arrival.clone(),
            return_ty: returned,
        };
        let CallRoute::Dispatch(dispatch) =
            call_route(world.types_mut(), &summary).expect("destinations should compile")
        else {
            panic!("an int arm the runtime can recognize is a destination, arrived {arrival:?}");
        };
        assert_eq!(
            dispatch.targets,
            vec![narrow.clone(), wide.clone()],
            "the arm named for less is tested first -- arrived {arrival:?}",
        );
    }
}

/// The narrower type can carry the WIDER test.
///
/// `[int | :ok]` less `[:ok]` is a strict subtype of `[int | :ok]`, but a
/// subtracted list clause cannot be put as a question about a head, so the narrow
/// arm asks "is it a list" where the wide one asks "is it a list whose first
/// element is an int or `:ok`". Tested first, the narrow arm would take `[:ok]`,
/// which only the wide arm holds.
///
/// The subtraction takes `[]` with it, so `[]` is joined back: the pair then
/// differs in this one way only.
#[test]
fn an_arm_that_asks_more_than_it_holds_is_tested_last() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let ok_atom = world.types_mut().atom_lit("ok");
    let ints_oks = world.types_mut().union(int, ok_atom);
    let ok_list = world.types_mut().list(ok_atom);
    let wide_list = world.types_mut().list(ints_oks);
    let carved = world.types_mut().difference(wide_list, ok_list);
    let empty_list = world.types_mut().empty_list();
    let narrow_list = world.types_mut().union(empty_list, carved);
    let step = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "reduce_while_step", 1);
    let target = |list| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(step),
        surface_inputs: vec![list],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let narrow = target(narrow_list);
    let wide = target(wide_list);

    assert!(
        world.types_mut().is_subtype(&narrow_list, &wide_list) && narrow_list != wide_list,
        "the carved type is a strict subtype",
    );
    let questions = target_questions(world.types_mut(), &[narrow.clone(), wide.clone()]);
    assert!(
        !questions[0][0].contained_in(&questions[1][0]) && questions[1][0].contained_in(&questions[0][0]),
        "the narrower type asks the wider question",
    );

    for arrival in [vec![narrow.clone(), wide.clone()], vec![wide.clone(), narrow.clone()]] {
        let summary = SettledCallSite {
            last_resort: None,
            targets: arrival.clone(),
            return_ty: returned,
        };
        let CallRoute::Dispatch(dispatch) =
            call_route(world.types_mut(), &summary).expect("destinations should compile")
        else {
            panic!("an arm admitting values its sibling refuses is a destination, arrived {arrival:?}");
        };
        assert_eq!(
            dispatch.targets,
            vec![wide.clone(), narrow.clone()],
            "the arm whose test admits more than it holds goes last -- arrived {arrival:?}",
        );
    }
}

/// The function a closure was made from is a question a running program can ask.
///
/// The wide arm is `({:cont, int} | {:halt, int}, #66closure[])` and the narrow
/// one `({:cont, int}, #68closure[])`, the shape `Range.reduce_step/6` settles.
/// A closure value's heap word names the function it was made from, so each arm
/// is reached only by the values it was built for, and `{:halt, 3}` reaches the
/// arm that handles it because the reducer it travels with says so.
#[test]
fn a_closure_literal_tells_two_indistinguishable_states_apart() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let cont_atom = world.types_mut().atom_lit("cont");
    let halt_atom = world.types_mut().atom_lit("halt");
    let cont = world.types_mut().tuple(&[cont_atom, int]);
    let halt = world.types_mut().tuple(&[halt_atom, int]);
    let command = world.types_mut().union(cont, halt);
    let halting_reducer = world.types_mut().closure_lit(ClosureTarget(66), Vec::new(), 2);
    let plain_reducer = world.types_mut().closure_lit(ClosureTarget(68), Vec::new(), 2);
    let step = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "reduce_step", 2);
    let target = |state, reducer| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(step),
        surface_inputs: vec![state, reducer],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let summary = SettledCallSite {
        last_resort: None,
        targets: vec![target(command, halting_reducer), target(cont, plain_reducer)],
        return_ty: returned,
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("destinations should compile")
    else {
        panic!("two reducers the runtime can name are two destinations");
    };

    assert!(
        dispatch.targets.len() == summary.targets.len()
            && summary.targets.iter().all(|target| dispatch.targets.contains(target)),
        "both arms are destinations: {:#?}",
        dispatch.targets,
    );
    assert!(
        dispatch.plan.graph.nodes.iter().any(|node| matches!(
            node,
            DispatchNode::Test {
                predicate: RegionPredicate {
                    subject: SubjectId(1),
                    ..
                },
                ..
            }
        )),
        "the compiled graph must ask which reducer arrived: {:#?}",
        dispatch.plan.graph.nodes,
    );
}

/// The callable envelope reaches a closure NESTED IN A TUPLE, and it names
/// which callable it is.
///
/// `{:tag, #66}` and `{:tag, #68}` are two questions: a closure value's
/// heap word at `+8` names the code it was minted from, the tuple test
/// reads position 1 with the very same comparison a top-level argument
/// would get, and neither arm can take the other's values.
#[test]
fn a_closure_nested_in_a_tuple_is_named_by_the_test() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    world
        .types_mut()
        .define_test_callable(ClosureTarget(66), "boxed_one", 1);
    world
        .types_mut()
        .define_test_callable(ClosureTarget(68), "boxed_other", 1);
    let tag = world.types_mut().atom_lit("tag");
    let one = world.types_mut().closure_lit(ClosureTarget(66), Vec::new(), 1);
    let other = world.types_mut().closure_lit(ClosureTarget(68), Vec::new(), 1);
    let boxed_one = world.types_mut().tuple(&[tag, one]);
    let boxed_other = world.types_mut().tuple(&[tag, other]);
    let apply = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "apply_boxed", 1);
    let target = |boxed| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(apply),
        surface_inputs: vec![boxed],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };

    let questions = target_questions(world.types_mut(), &[target(boxed_one), target(boxed_other)]);
    assert_ne!(
        questions[0], questions[1],
        "a nested callable position must be a question, or the tuple hides the one thing \
             about a closure the runtime can read",
    );
    assert!(
        !questions[0][0].overlaps(&questions[1][0]),
        "and the two questions must be disjoint: no value passes both",
    );

    let CallRoute::Dispatch(dispatch) = call_route(
        world.types_mut(),
        &SettledCallSite {
            last_resort: None,
            targets: vec![target(boxed_one), target(boxed_other)],
            return_ty: returned,
        },
    )
    .expect("destinations should compile") else {
        panic!("two boxed lambdas the runtime can name are two destinations");
    };
    assert_eq!(dispatch.targets.len(), 2, "neither arm stands in for the other");
}

/// The other half of the same law: the envelope preserves the whole
/// CONSTRUCTION, identity and captures alike.
///
/// A closure's heap word at `+8` is the address of the construction
/// wrapper that minted it, and a wrapper is one function at ONE capture
/// layout -- so one callable closed over an `int` and the same callable
/// closed over a `float` are two words, and the runtime can tell them
/// apart without ever loading a capture. `{:tag, #66(int)}` and
/// `{:tag, #66(float)}` are therefore two questions at every depth,
/// exactly as they are at depth 0.
#[test]
fn a_nested_callables_captures_are_a_question() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    world
        .types_mut()
        .define_test_callable(ClosureTarget(66), "capturing_callable", 1);
    let tag = world.types_mut().atom_lit("tag");
    let int = world.types_mut().int();
    let float = world.types_mut().float();
    let over_int = world.types_mut().closure_lit(ClosureTarget(66), vec![int], 1);
    let over_float = world.types_mut().closure_lit(ClosureTarget(66), vec![float], 1);
    let boxed_int = world.types_mut().tuple(&[tag, over_int]);
    let boxed_float = world.types_mut().tuple(&[tag, over_float]);
    let apply = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "apply_boxed", 1);
    let target = |boxed| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(apply),
        surface_inputs: vec![boxed],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };

    assert_ne!(boxed_int, boxed_float, "the lattice keeps the two capture types apart");
    let questions = target_questions(world.types_mut(), &[target(boxed_int), target(boxed_float)]);
    assert_ne!(
        questions[0], questions[1],
        "and so does the runtime: two capture layouts are two construction wrappers, one \
             tuple deep as at the top",
    );
    assert!(
        !questions[0][0].overlaps(&questions[1][0]),
        "and the two questions must be disjoint: no value passes both",
    );

    let CallRoute::Dispatch(dispatch) = call_route(
        world.types_mut(),
        &SettledCallSite {
            last_resort: None,
            targets: vec![target(boxed_int), target(boxed_float)],
            return_ty: returned,
        },
    )
    .expect("destinations should compile") else {
        panic!("two boxed constructions the runtime can name are two destinations");
    };
    assert_eq!(dispatch.targets.len(), 2, "neither arm stands in for the other");
}

/// Two arms alike in everything but which lambda they were keyed on.
///
/// `Pipeline.run/2` forwards its callable, so one generalized body serves
/// both lambdas and its one callsite names both specializations of
/// `apply_twice/2`. The lambda is the only thing that tells them apart.
#[test]
fn arms_that_differ_only_in_their_lambda_are_told_apart_by_it() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    world
        .types_mut()
        .define_test_callable(ClosureTarget(66), "multiply_by_two", 2);
    world
        .types_mut()
        .define_test_callable(ClosureTarget(68), "multiply_by_three", 2);
    let int = world.types_mut().int();
    let one_reducer = world.types_mut().closure_lit(ClosureTarget(66), Vec::new(), 2);
    let other_reducer = world.types_mut().closure_lit(ClosureTarget(68), Vec::new(), 2);
    let apply = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "apply_twice", 2);
    let target = |reducer| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(apply),
        surface_inputs: vec![int, reducer],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let summary = SettledCallSite {
        last_resort: None,
        targets: vec![target(one_reducer), target(other_reducer)],
        return_ty: returned,
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("destinations should compile")
    else {
        panic!("two lambdas the runtime can name are two destinations");
    };
    assert!(
        dispatch.targets.len() == summary.targets.len()
            && summary.targets.iter().all(|target| dispatch.targets.contains(target)),
        "both arms stay, and now each is reachable: {:#?}",
        dispatch.targets,
    );
    assert!(
        matches!(
            dispatch.plan.graph.node(dispatch.plan.graph.root),
            Some(DispatchNode::Test { .. })
        ),
        "the plan must ask which lambda arrived rather than resolve unconditionally",
    );
}

/// The other side of the same rule. `:timeout` beside `any` is a real
/// specialization: the runtime CAN tell an atom from everything else, so
/// the narrow test matches only values its own domain names and the rest
/// fall through. Whichever order they are tested in, every value lands in
/// an arm whose domain contains it -- order costs precision here, not
/// meaning -- so both arms stay.
///
/// And precision is worth spending: `:timeout` is tested first, so a
/// `:timeout` runs the body specialized on it rather than the one that
/// takes anything.
#[test]
fn a_narrower_arm_the_runtime_can_still_recognize_stays() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let any = world.types_mut().any();
    let timeout = world.types_mut().atom_lit("timeout");
    let bump = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "bump", 1);
    let target = |input| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(bump),
        surface_inputs: vec![input],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let summary = SettledCallSite {
        last_resort: None,
        targets: vec![target(any), target(timeout)],
        return_ty: returned,
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("destinations should compile")
    else {
        panic!("a recognizable narrow arm must survive as a dispatch alternative");
    };
    assert_eq!(
        dispatch.targets,
        vec![target(timeout), target(any)],
        "both arms ask questions the runtime can tell apart, and the narrower one is tested first",
    );
}

/// The narrow arm, `{:halt, :false}` reduced by one function, is tested before
/// the wide one, `{:cont, :true} | {:halt, :false}` reduced by any of three,
/// whichever arrived first: the pair `List.reduce_while_step/3` settles. A
/// `{:cont, :true}` fails the narrow arm's first question, so it can go first
/// without taking what only the wide arm holds.
#[test]
fn the_order_arms_are_tested_in_does_not_depend_on_how_they_arrived() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let list = world.types_mut().list(int);
    let cont_atom = world.types_mut().atom_lit("cont");
    let halt_atom = world.types_mut().atom_lit("halt");
    let true_atom = world.types_mut().atom_lit("true");
    let false_atom = world.types_mut().atom_lit("false");
    let cont_true = world.types_mut().tuple(&[cont_atom, true_atom]);
    let halt_false = world.types_mut().tuple(&[halt_atom, false_atom]);
    let wide_state = world.types_mut().union(cont_true, halt_false);
    let empty = world.types_mut().closure_lit(ClosureTarget(1), Vec::new(), 2);
    let all_one = world.types_mut().closure_lit(ClosureTarget(2), Vec::new(), 2);
    let all_two = world.types_mut().closure_lit(ClosureTarget(3), Vec::new(), 2);
    let some_all = world.types_mut().union(all_one, all_two);
    let wide_reducer = world.types_mut().union(some_all, empty);
    let step = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "reduce_while_step", 3);
    let target = |state, reducer| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(step),
        surface_inputs: vec![list, state, reducer],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let narrow = target(halt_false, empty);
    let wide = target(wide_state, wide_reducer);

    for arrival in [vec![wide.clone(), narrow.clone()], vec![narrow.clone(), wide.clone()]] {
        let summary = SettledCallSite {
            last_resort: None,
            targets: arrival.clone(),
            return_ty: returned,
        };
        let CallRoute::Dispatch(dispatch) =
            call_route(world.types_mut(), &summary).expect("destinations should compile")
        else {
            panic!("two arms the callable axis separates are two destinations");
        };
        assert_eq!(
            dispatch.targets,
            vec![narrow.clone(), wide.clone()],
            "the narrower arm is tested first -- arrived {arrival:#?}",
        );
    }
}

/// Wherever two types share a value, the tests they project to must admit one.
///
/// Two arms whose tests share nothing are left apart and may be tested in either
/// order, so a projection that called two tests disjoint when a value lies in
/// both types would send that value by an order nobody chose.
///
/// It holds by construction: a test admits everything its type holds, so a value
/// in both types passes both tests. The battery's pairs exercise each way the
/// projection can lose precision: `any` against every kind, an inexact tuple
/// against an exact one, a cofinite atom set, a list that admits `[]` beside one
/// that cannot, callable captures wide and narrow, a list, a tuple or a map with
/// some of its own values subtracted, and the same shapes one level down inside a
/// tuple.
#[test]
fn tests_that_refuse_each_other_belong_to_types_that_share_no_value() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let t = world.types_mut();
    let any = t.any();
    let int = t.int();
    let float = t.float();
    let ok = t.atom_lit("ok");
    let tail = t.atom_lit("tail");
    let nil = t.atom_lit("nil");
    let int_or_tail = t.union(int, tail);
    let ok_or_tail = t.union(ok, tail);
    let empty = t.empty_list();
    let int_list = t.list(int);
    let tail_list = t.list(tail);
    let any_list = t.list(any);
    let mixed_list = t.list(int_or_tail);
    let ok_tail_list = t.list(ok_or_tail);
    let int_list_or_empty = t.union(int_list, empty);
    let any_pair = t.tuple(&[any, any]);
    let int_pair = t.tuple(&[int, int]);
    let cont_pair = t.tuple(&[ok, int_list]);
    let halt_pair = t.tuple(&[tail, mixed_list]);
    let listy_pair = t.tuple(&[int_list, ok]);
    let listy_pair_wide = t.tuple(&[mixed_list, ok_or_tail]);
    let triple = t.tuple(&[int, int, int]);
    let lam_any = t.closure_lit(ClosureTarget(7), vec![any], 1);
    let lam_int = t.closure_lit(ClosureTarget(7), vec![int], 1);
    let lam_float = t.closure_lit(ClosureTarget(7), vec![float], 1);
    let lam_list = t.closure_lit(ClosureTarget(7), vec![int_list], 1);
    let lam_mixed = t.closure_lit(ClosureTarget(7), vec![mixed_list], 1);
    let other_lam = t.closure_lit(ClosureTarget(8), vec![int], 1);
    let lam_either = t.union(lam_int, other_lam);
    let map_one = t.map(&[]);
    let brand_x = t.mint_brand(int, "X");
    let brand_y = t.mint_brand(int, "Y");
    let not_ok = t.difference(any, ok);
    let not_int = t.difference(any, int);
    let not_lam_int = t.difference(any, lam_int);
    let not_two_ints = t.difference(any_pair, int_pair);
    let not_an_int_pair = t.difference(any, int_pair);
    let not_all_ints = t.difference(mixed_list, int_list);
    let map_of_int = t.map(&[(crate::ground_value::MapKey::Atom("a".to_string()), int)]);
    let not_an_int_map = t.difference(map_one, map_of_int);
    let map_pair = t.tuple(&[ok, map_one]);
    let int_map_pair = t.tuple(&[ok, map_of_int]);
    let not_an_int_map_pair = t.difference(map_pair, int_map_pair);
    let battery = [
        any,
        int,
        float,
        ok,
        tail,
        nil,
        int_or_tail,
        empty,
        int_list,
        tail_list,
        any_list,
        mixed_list,
        ok_tail_list,
        int_list_or_empty,
        any_pair,
        int_pair,
        cont_pair,
        halt_pair,
        listy_pair,
        listy_pair_wide,
        triple,
        lam_any,
        lam_int,
        lam_float,
        lam_list,
        lam_mixed,
        other_lam,
        lam_either,
        map_one,
        brand_x,
        brand_y,
        not_ok,
        not_int,
        not_lam_int,
        not_two_ints,
        not_an_int_pair,
        not_all_ints,
        map_of_int,
        not_an_int_map,
        map_pair,
        int_map_pair,
        not_an_int_map_pair,
    ];

    let mut over_separated = Vec::new();
    let mut shared = 0;
    for left in battery {
        for right in battery {
            let both = world.types_mut().intersect(left, right);
            if world.types().is_empty(&both) {
                continue;
            }
            shared += 1;
            let types = world.types();
            if !types
                .runtime_type_predicate(&left)
                .overlaps(&types.runtime_type_predicate(&right))
            {
                over_separated.push(format!(
                    "{} and {} share {} and their tests claim to be disjoint",
                    types.display(&left),
                    types.display(&right),
                    types.display(&both),
                ));
            }
        }
    }
    assert!(
        over_separated.is_empty(),
        "a test admits everything its type holds, so it cannot refuse a value both types hold: {over_separated:#?}",
    );
    assert!(
        shared > 100,
        "the battery must actually meet: {shared} pairs shared a value",
    );
    let asymmetric = {
        let types = world.types();
        let mut asymmetric = Vec::new();
        for left in battery {
            for right in battery {
                let (a, b) = (
                    types.runtime_type_predicate(&left),
                    types.runtime_type_predicate(&right),
                );
                if a.overlaps(&b) != b.overlaps(&a) {
                    asymmetric.push(format!("{} and {}", types.display(&left), types.display(&right)));
                }
            }
        }
        asymmetric
    };
    assert!(
        asymmetric.is_empty(),
        "whether one value passes both tests has no direction: {asymmetric:#?}",
    );
    let types = world.types();
    let self_blind = battery
        .into_iter()
        .filter(|ty| !types.is_empty(ty))
        .filter(|ty| {
            let test = types.runtime_type_predicate(ty);
            !test.overlaps(&test)
        })
        .map(|ty| types.display(&ty))
        .collect::<Vec<_>>();
    assert!(
        self_blind.is_empty(),
        "every type here holds a value, so its test must admit one: {self_blind:#?}",
    );
}

#[test]
fn callsite_summary_dispatches_on_the_surface_argument_that_distinguishes_targets() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let cont = world.types_mut().atom();
    let halt = world.types_mut().tuple(&[int]);
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "step", 2);
    let summary = SettledCallSite {
        last_resort: None,
        targets: vec![
            SettledTarget {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(function),
                surface_inputs: vec![int, cont],
                activation: None,
                activation_inputs: None,
                extern_params: None,
                extern_projects: None,
                return_ty: returned,
            },
            SettledTarget {
                selector: None,
                narrowed: false,
                callee: SelectedCallee::Function(function),
                surface_inputs: vec![int, halt],
                activation: None,
                activation_inputs: None,
                extern_params: None,
                extern_projects: None,
                return_ty: returned,
            },
        ],
        return_ty: returned,
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("dispatch should compile")
    else {
        panic!("distinct targets require dispatch");
    };

    assert!(
        dispatch
            .plan
            .graph
            .subjects
            .iter()
            .any(|subject| subject.source == SubjectSource::Input { ordinal: 1 }),
        "the callsite must discriminate its command argument, not its shared first argument"
    );
}

/// A call on a module value has one target per module the value can be. The
/// targets take the same arguments, so nothing but the module tells them
/// apart: the plan reads the module ahead of the arguments and asks the
/// arguments nothing.
#[test]
fn a_call_on_a_module_value_is_chosen_by_the_module_ahead_of_its_arguments() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let mut target = |module: &str| {
        let owner = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
            module.to_string(),
        ]));
        SettledTarget {
            selector: Some(world.types_mut().atom_lit(&format!("Elixir.{module}"))),
            narrowed: false,
            callee: SelectedCallee::Function(world.reference_function(owner, "exception", 1)),
            surface_inputs: vec![int],
            activation: None,
            activation_inputs: None,
            extern_params: None,
            extern_projects: None,
            return_ty: returned,
        }
    };
    let summary = SettledCallSite {
        targets: vec![target("Overdrawn"), target("Frozen")],
        return_ty: returned,
        last_resort: None,
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("dispatch should compile")
    else {
        panic!("two modules are two destinations");
    };

    assert_eq!(
        dispatch.targets.len(),
        2,
        "each module keeps its own target: the atoms are disjoint, so neither stands in for the other"
    );
    assert_eq!(
        dispatch.plan.input_demand().len(),
        2,
        "the plan's inputs are the module and then the one argument"
    );
    assert!(
        dispatch.plan.required_input(0),
        "the module is the only thing that tells the targets apart"
    );
    assert!(
        !dispatch.plan.required_input(1),
        "both targets take the same argument, so the choice does not read it"
    );
}

/// A call on any atom has a target per module that has the function and one
/// more, the miss, selected by every other value. The miss is a destination
/// like the rest: the plan tells it from the module by reading the module, and
/// a call with nothing but the miss needs no plan at all.
#[test]
fn a_miss_is_one_more_destination_selected_by_every_value_no_module_claims() {
    use super::super::semantic::UndefinedFunction;

    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let returned = world.types_mut().any();
    let int = world.types_mut().int();
    let none = world.types_mut().none();
    let owner = world.reference_module(crate::modules::identity::ModuleName::from_segments(vec![
        "Square".to_string(),
    ]));
    let square = world.types_mut().atom_lit("Elixir.Square");
    let any = world.types_mut().any();
    let every_other_value = world.types_mut().difference(any, square);
    let hit = SettledTarget {
        selector: Some(square),
        narrowed: false,
        callee: SelectedCallee::Function(world.reference_function(owner, "area", 1)),
        surface_inputs: vec![int],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    let miss = |selector| SettledTarget {
        selector: Some(selector),
        narrowed: false,
        callee: SelectedCallee::Undefined(std::rc::Rc::new(UndefinedFunction {
            function: "area".to_string(),
            arity: 1,
            modules_without: Vec::new(),
        })),
        surface_inputs: vec![int],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: none,
    };

    let summary = SettledCallSite {
        targets: vec![hit, miss(every_other_value)],
        return_ty: returned,
        last_resort: None,
    };
    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("dispatch should compile")
    else {
        panic!("a module and a miss are two destinations");
    };
    assert_eq!(dispatch.targets.len(), 2, "the module and the miss");
    assert!(
        dispatch.plan.required_input(0),
        "only the module value tells a hit from a miss"
    );
    assert!(
        !dispatch.plan.required_input(1),
        "the argument is the same either way, so the choice does not read it"
    );

    let only_a_miss = SettledCallSite {
        targets: vec![miss(any)],
        return_ty: none,
        last_resort: None,
    };
    assert!(
        matches!(
            call_route(world.types_mut(), &only_a_miss).expect("one destination"),
            CallRoute::Direct(_)
        ),
        "a call no module answers goes straight to the raise"
    );
}

/// A protocol call whose receiver no implementation takes has no target; its
/// plan is the raise alone, and the raise shows the receiver, so the receiver
/// is an input the call must pass.
#[test]
fn a_call_with_no_target_and_a_last_resort_passes_the_receiver_it_raises_for() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let summary = SettledCallSite {
        targets: Vec::new(),
        return_ty: world.types_mut().none(),
        last_resort: Some(LastResort::protocol_undefined("Enumerable".to_string())),
    };

    let CallRoute::Dispatch(dispatch) = call_route(world.types_mut(), &summary).expect("a raise-only plan builds")
    else {
        panic!("a call that only raises is a decision with no arm");
    };

    assert!(dispatch.targets.is_empty(), "no implementation is called");
    assert!(
        dispatch.plan.required_input(0),
        "the raise shows the receiver, so the call passes it"
    );
}

#[test]
fn callable_flow_dispatches_on_the_surface_argument_that_distinguishes_members() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let int = world.types_mut().int();
    let atom = world.types_mut().atom();
    let tuple = world.types_mut().tuple(&[int]);
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "lambda", 2);
    let mut edge = |state| CallableFlowEdge {
        surface: super::super::semantic::CallableSurface {
            inputs: vec![int, state],
        },
        resolution: super::super::identity::ExecutableKey {
            activation: super::super::identity::ActivationKey::from_inputs(
                crate::compiler2::RootId::for_test(0),
                function,
                &[int, state],
                world.types_mut(),
            ),
            need: crate::compiler2::ExecutableNeed::Value,
        },
        capture_semantic_inputs: Box::default(),
        surface_semantic_inputs: Box::from([0, 1]),
    };

    let edges = [edge(atom), edge(tuple)];
    let dispatch = construction_member_selection(world.types_mut(), &edges)
        .expect("callable flow dispatch should compile")
        .plan
        .expect("distinct callable members require dispatch");

    assert!(
        dispatch
            .graph
            .subjects
            .iter()
            .any(|subject| subject.source == SubjectSource::Input { ordinal: 1 }),
        "the bridge must discriminate its state argument, not its shared entry argument"
    );
}

/// A construction wrapper's member, told by its surface and nothing else.
fn wrapper_edge(world: &mut World, surface: Vec<Ty>) -> CallableFlowEdge {
    let function = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "wrapped", surface.len());
    let activation = super::super::identity::ActivationKey::from_inputs(
        crate::compiler2::RootId::for_test(0),
        function,
        &surface,
        world.types_mut(),
    );
    CallableFlowEdge {
        surface: super::super::semantic::CallableSurface {
            inputs: surface.clone(),
        },
        resolution: super::super::identity::ExecutableKey {
            activation,
            need: crate::compiler2::ExecutableNeed::Value,
        },
        capture_semantic_inputs: Box::default(),
        surface_semantic_inputs: (0..surface.len()).collect(),
    }
}

/// A wrapper tests its members in its own order, and row `i` of the plan enters
/// member `i` of that order, not edge `i`. The narrow member is edge 1 here and
/// is tested first, so reading the edges' order would enter the wrong body.
#[test]
fn a_selection_row_is_the_index_of_the_member_it_enters() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let (ok, ok_or_tail, carved) = {
        let types = world.types_mut();
        let any = types.any();
        let int = types.int();
        let ok = types.atom_lit("ok");
        let tail = types.atom_lit("tail");
        let ok_or_tail = types.union(ok, tail);
        let any_pair = types.tuple(&[any, any]);
        let int_pair = types.tuple(&[int, int]);
        let carved = types.difference(any_pair, int_pair);
        (ok, ok_or_tail, carved)
    };
    let edges = [
        wrapper_edge(&mut world, vec![ok_or_tail, carved]),
        wrapper_edge(&mut world, vec![ok, carved]),
    ];

    let selection = construction_member_selection(world.types_mut(), &edges).expect("selection should compile");
    assert_eq!(
        selection.members,
        vec![1, 0],
        "the narrow member is edge 1 and is tested first",
    );
    let plan = selection
        .plan
        .expect("two members the runtime can tell apart need a plan");
    assert_eq!(
        plan.outcomes
            .iter()
            .map(|outcome| outcome.body_id as usize)
            .collect::<Vec<_>>(),
        (0..selection.members.len()).collect::<Vec<_>>(),
        "row i's body_id is i, indexing the members in the order they are tested",
    );
}

/// The callable-flow bridge dispatches on callable identity too. Two members reached by two different lambdas are two runtime
/// questions, and semantic reachability agrees with the routing the plan
/// emits rather than with source order.
#[test]
fn callable_flow_dispatch_discriminates_callable_correlations() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    world
        .types_mut()
        .define_test_callable(ClosureTarget(66), "closure_a", 1);
    world
        .types_mut()
        .define_test_callable(ClosureTarget(68), "closure_b", 1);
    let closure_a = world.types_mut().closure_lit(ClosureTarget(66), Vec::new(), 1);
    let closure_b = world.types_mut().closure_lit(ClosureTarget(68), Vec::new(), 1);
    let target_a = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "target_a", 1);
    let target_b = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "target_b", 1);
    let root = crate::compiler2::RootId::for_test(0);
    let edges = [
        CallableFlowEdge {
            surface: super::super::semantic::CallableSurface {
                inputs: vec![closure_a],
            },
            resolution: super::super::identity::ExecutableKey {
                activation: super::super::identity::ActivationKey::from_inputs(
                    root,
                    target_a,
                    &[closure_a],
                    world.types_mut(),
                ),
                need: crate::compiler2::ExecutableNeed::Value,
            },
            capture_semantic_inputs: Box::default(),
            surface_semantic_inputs: Box::from([0]),
        },
        CallableFlowEdge {
            surface: super::super::semantic::CallableSurface {
                inputs: vec![closure_b],
            },
            resolution: super::super::identity::ExecutableKey {
                activation: super::super::identity::ActivationKey::from_inputs(
                    root,
                    target_b,
                    &[closure_b],
                    world.types_mut(),
                ),
                need: crate::compiler2::ExecutableNeed::Value,
            },
            capture_semantic_inputs: Box::default(),
            surface_semantic_inputs: Box::from([0]),
        },
    ];
    let plan = construction_member_selection(world.types_mut(), &edges)
        .expect("callable flow dispatch should compile")
        .plan
        .expect("distinct callable correlations should produce a plan");
    assert_ne!(
        world.types().runtime_type_predicate(&closure_a),
        world.types().runtime_type_predicate(&closure_b),
        "distinct callables are distinct runtime-observable predicates",
    );
    assert!(
        plan.graph
            .nodes
            .iter()
            .any(|node| matches!(node, DispatchNode::Test { .. })),
        "callable-flow dispatch must ask which callable arrived",
    );
    let reachability = calculate_dispatch_reachability(world.types_mut(), &plan, &[closure_b], &[]);
    let bodies = plan
        .outcomes
        .iter()
        .enumerate()
        .filter(|(index, _)| {
            reachability
                .outcomes
                .contains(&crate::dispatch_matrix::OutcomeId(*index as u32))
        })
        .map(|(_, outcome)| outcome.body_id)
        .collect::<Vec<_>>();
    assert_eq!(
        bodies,
        vec![1],
        "the member keyed on the callable that arrived is the one that runs",
    );
}

/// Two specializations of one function whose inputs are lists that differ
/// only in length -- one cell, and two or more -- share no value. A call that
/// may hold either must reach the one whose input holds the value it sends:
/// the two-cell specialization's entry is built for two cells, so a one-cell
/// list routed into it has no second cell to read.
#[test]
fn list_inputs_that_differ_only_in_length_are_both_destinations() {
    let _tel = ConfiguredTelemetry::new();
    let mut world = World::new();
    let types = world.types_mut();
    let int = types.int();
    let returned = types.any();
    let empty = types.empty_list();
    let one_cell = types.cons_cell(int, empty);
    let tail = types.non_empty_list(int);
    let two_or_more = types.cons_cell(int, tail);
    assert!(types.is_disjoint(&one_cell, &two_or_more));
    let reverse = world.reference_function(crate::compiler2::ModuleId::GLOBAL, "reverse", 1);
    let target = |input| SettledTarget {
        selector: None,
        narrowed: false,
        callee: SelectedCallee::Function(reverse),
        surface_inputs: vec![input],
        activation: None,
        activation_inputs: None,
        extern_params: None,
        extern_projects: None,
        return_ty: returned,
    };
    for arrival in [
        vec![target(one_cell), target(two_or_more)],
        vec![target(two_or_more), target(one_cell)],
    ] {
        let summary = SettledCallSite {
            last_resort: None,
            targets: arrival,
            return_ty: returned,
        };
        let route = call_route(world.types_mut(), &summary).expect("destinations should compile");
        let CallRoute::Dispatch(dispatch) = route else {
            panic!("both lengths stay destinations: {route:?}");
        };
        for sent in [one_cell, two_or_more] {
            let reached = calculate_dispatch_reachability(world.types_mut(), &dispatch.plan, &[sent], &[]);
            let inputs = reached
                .outcomes
                .iter()
                .map(|outcome| dispatch.targets[outcome.0 as usize].surface_inputs[0])
                .collect::<Vec<_>>();
            assert_eq!(
                inputs,
                [sent],
                "{} reaches only the target built for it, whatever order the targets arrived in",
                world.types().display(&sent)
            );
        }
    }
}
