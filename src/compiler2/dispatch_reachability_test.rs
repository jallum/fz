use super::*;
use crate::ast::{BinOp, Expr, Pattern, Spanned, Var};
use crate::compiler2::drive_harness::{Drive, Settled, function_id_in_module};
use crate::compiler2::types::{MapDomain, MapKey, MapTypeEntry, MapTypeKey, Sigma, TypeVarId};
use crate::dispatch_matrix::demand::DispatchDemand;
use crate::dispatch_matrix::pattern::{
    PatternRow, PatternSubjectRef, RowTarget, SourcePatternRows, pattern_dispatch_from_source,
};

fn row(pattern: Pattern, body_id: u32) -> PatternRow<Ty> {
    PatternRow {
        patterns: vec![Spanned::dummy(pattern)],
        preconditions: Vec::new(),
        guard: None,
        target: RowTarget::Body(body_id),
    }
}

fn row2(first: Pattern, second: Pattern, body_id: u32) -> PatternRow<Ty> {
    PatternRow {
        patterns: vec![Spanned::dummy(first), Spanned::dummy(second)],
        preconditions: Vec::new(),
        guard: None,
        target: RowTarget::Body(body_id),
    }
}

#[test]
fn tuple_alternatives_stay_joined_without_two_varying_siblings() {
    let variable = |name| Spanned::dummy(Pattern::Var(Var::user(name)));
    let wildcard = || Spanned::dummy(Pattern::Wildcard);
    let tuple = |last| Pattern::Tuple(vec![variable("tag"), wildcard(), last]);
    let mut types = Types::new();
    let left = types.atom_lit("left");
    let right = types.atom_lit("right");
    let stable = types.atom_lit("stable");
    let left = types.tuple(&[left, right, stable]);
    let right = types.tuple(&[right, left, stable]);
    let either = types.union(left, right);
    for last in [wildcard(), variable("stable")] {
        let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(1, vec![row(tuple(last), 0)])).unwrap();
        let reachability = calculate_dispatch_reachability(&mut types, &plan, &[either], &[]);
        assert_eq!(reachability.outcome_inputs.len(), 1);
        assert_eq!(reachability.outcome_inputs[0].1, [either]);
    }

    let other_input = Pattern::Tuple(vec![variable("other"), wildcard(), wildcard()]);
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        2,
        vec![row2(tuple(wildcard()), other_input, 0)],
    ))
    .unwrap();
    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[either, either], &[]);
    assert_eq!(reachability.outcome_inputs.len(), 1);
    assert_eq!(reachability.outcome_inputs[0].1, [either, either]);
}

/// An input nobody typed is the caller's fault, never a value that could be
/// anything.
#[test]
#[should_panic(expected = "a dispatch over 2 inputs was given the types of 1")]
fn a_dispatch_given_too_few_input_types_stops_the_compile() {
    let wildcard = || Pattern::Wildcard;
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(2, vec![row2(wildcard(), wildcard(), 0)]))
        .expect("two wildcards are a dispatch");
    let mut types = Types::new();
    let int = types.int();
    calculate_dispatch_reachability(&mut types, &plan, &[int], &[]);
}

/// A guard uses a carrier subject to enter the graph, but that carrier is
/// not necessarily a runtime read. Its leaves are the authority for which
/// inputs reachability may envelope.
#[test]
fn a_guard_envelopes_only_the_input_its_leaves_read() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        3,
        vec![
            PatternRow {
                patterns: vec![
                    Spanned::dummy(Pattern::Var(Var::user("first"))),
                    Spanned::dummy(Pattern::Var(Var::user("second"))),
                    Spanned::dummy(Pattern::Var(Var::user("tested"))),
                ],
                preconditions: Vec::new(),
                guard: Some(Spanned::dummy(Expr::Var(Var::user("tested")))),
                target: RowTarget::Body(0),
            },
            PatternRow {
                patterns: vec![
                    Spanned::dummy(Pattern::Wildcard),
                    Spanned::dummy(Pattern::Wildcard),
                    Spanned::dummy(Pattern::Wildcard),
                ],
                preconditions: Vec::new(),
                guard: None,
                target: RowTarget::Body(1),
            },
        ],
    ))
    .expect("the guard reads its third input");
    assert_eq!(
        plan.input_demand(),
        [DispatchDemand::Ignore, DispatchDemand::Ignore, DispatchDemand::Whole],
        "the plan, not reachability, records the guard's exact input read"
    );

    let mut types = Types::new();
    let first = types.type_var(TypeVarId(40));
    let second = types.type_var(TypeVarId(41));
    let tested = types.type_var(TypeVarId(42));
    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[first, second, tested], &[]);
    let any = types.any();

    assert_eq!(
        reachable_body_ids(&plan, &reachability),
        vec![0, 1],
        "the guard and fallback both remain reachable"
    );
    for (outcome, inputs) in &reachability.outcome_inputs {
        assert_eq!(
            inputs[0], first,
            "outcome {outcome:?} must retain its first untouched variable"
        );
        assert_eq!(
            inputs[1], second,
            "outcome {outcome:?} must retain its second untouched variable"
        );
        assert!(
            types.is_equivalent(&inputs[2], &any),
            "outcome {outcome:?} must envelope only the guard's third input"
        );
    }
}

fn reachable_body_ids(plan: &PatternDispatchPlan<Ty>, reachability: &DispatchReachability) -> Vec<u32> {
    plan.outcomes
        .iter()
        .enumerate()
        .filter(|(index, _)| reachability.outcomes.binary_search(&OutcomeId(*index as u32)).is_ok())
        .map(|(_, outcome)| outcome.body_id)
        .collect()
}

#[test]
fn invisible_brands_do_not_rule_out_a_repeated_tuple_variable() {
    let variable = Spanned::dummy(Pattern::Var(Var::user("value")));
    let sibling = Pattern::Tuple(vec![variable.clone(), variable]);
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![row(sibling, 0), row(Pattern::Wildcard, 1)],
    ))
    .expect("the repeated variable tests identity");
    let mut types = Types::new();
    let literal = types.atom_lit("same");
    let left = types.mint_brand(literal, "left");
    let right = types.mint_brand(literal, "right");
    let input = types.tuple(&[left, right]);
    let reach = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);
    assert!(
        reachable_body_ids(&plan, &reach).contains(&0),
        "the two typing brands can carry the same runtime atom",
    );
}

#[test]
fn named_struct_field_constraints_refine_their_exact_root_and_reject_other_families() {
    use crate::compiler2::dispatch::SourcePatternResolver;
    use crate::compiler2::{Namespace, World};
    use crate::dispatch_matrix::pattern::pattern_dispatch_from_source_with_resolver;
    use crate::modules::identity::ModuleName;

    let mut world = World::new();
    let name = ModuleName::parse_dotted("Nested.Box").unwrap();
    let module = world.reference_module(name.clone());
    let other_module = world.reference_module(ModuleName::parse_dotted("Other.Box").unwrap());
    let mut resolver = SourcePatternResolver {
        world: &mut world,
        namespace: Namespace::default(),
        guard: |_world: &mut World, _callee: &crate::ast::CallableName, _arity: usize| Ok(None),
    };
    let plan = pattern_dispatch_from_source_with_resolver(
        &SourcePatternRows::lexical(
            1,
            vec![
                row(
                    Pattern::Tuple(vec![Spanned::dummy(Pattern::Struct {
                        module: crate::ast::ModuleTarget::Unresolved(name),
                        fields: vec![("value".into(), Spanned::dummy(Pattern::Atom("hit".into())))],
                    })]),
                    0,
                ),
                row(Pattern::Wildcard, 1),
            ],
        ),
        &mut resolver,
    )
    .unwrap();
    let hit = world.types_mut().atom_lit("hit");
    let miss = world.types_mut().atom_lit("miss");
    let values = world.types_mut().union(hit, miss);
    let fields = vec!["value".into()];
    let named = world.struct_value_ty(module, &fields, &[values]);
    let named_hit = world.struct_value_ty(module, &fields, &[hit]);
    let named_miss = world.struct_value_ty(module, &fields, &[miss]);
    let wrong = world.struct_value_ty(other_module, &fields, &[hit]);
    let plain = world.types_mut().map_literal(&[(MapKey::Atom("value".into()), hit)]);
    // A map known only by its field may be the struct or any other map.
    let any_map_with_the_field = world.types_mut().map(&[(MapKey::Atom("value".into()), hit)]);
    let types = world.types_mut();
    for (input, expected) in [
        (named_hit, vec![0]),
        (named_miss, vec![1]),
        (wrong, vec![1]),
        (plain, vec![1]),
        (any_map_with_the_field, vec![0, 1]),
    ] {
        let input = types.tuple(&[input]);
        let reach = calculate_dispatch_reachability(types, &plan, &[input], &[]);
        assert_eq!(reachable_body_ids(&plan, &reach), expected);
        assert!(!reach.fail_reachable());
    }
    let input = types.tuple(&[named]);
    let reach = calculate_dispatch_reachability(types, &plan, &[input], &[]);
    assert_eq!(reachable_body_ids(&plan, &reach), vec![0, 1]);
    let matched_root = reach
        .outcome_inputs
        .iter()
        .find(|(outcome, _)| *outcome == OutcomeId(0))
        .unwrap()
        .1[0];
    let expected = types.tuple(&[named_hit]);
    assert!(
        types.is_equivalent(&matched_root, &expected),
        "field evidence must lift through the enclosing tuple without losing its struct tag"
    );
}

fn list_pattern(length: usize, open_tail: bool) -> Pattern {
    Pattern::List(
        (0..length).map(|_| Spanned::dummy(Pattern::Wildcard)).collect(),
        open_tail.then(|| Box::new(Spanned::dummy(Pattern::Wildcard))),
    )
}

/// The root a reachable outcome sees.
fn outcome_root(reachability: &DispatchReachability, outcome: u32) -> Ty {
    reachability
        .outcome_inputs
        .iter()
        .find(|(id, _)| *id == OutcomeId(outcome))
        .expect("the outcome is reachable")
        .1[0]
}

/// A pattern on a list's first cell narrows the whole list it was read from:
/// the row that matches sees a list whose head is the tested atom, and the row
/// after it sees exactly the lists whose head is anything else, with the cells
/// and the terminator untouched.
#[test]
fn a_test_on_a_lists_head_narrows_the_list_on_the_hit_edge_and_on_the_miss_edge() {
    let head_a = Pattern::List(
        vec![Spanned::dummy(Pattern::Atom("a".into()))],
        Some(Box::new(Spanned::dummy(Pattern::Wildcard))),
    );
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![row(head_a, 0), row(Pattern::Wildcard, 1)],
    ))
    .expect("a head test compiles");
    let mut types = Types::new();
    let (a, b, int) = (types.atom_lit("a"), types.atom_lit("b"), types.int());
    let heads = types.union(a, b);
    let cells = types.union(heads, int);
    let rest = types.list(cells);
    let input = types.cons(heads, rest);

    let reach = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reach), vec![0, 1]);
    let hit = types.cons(a, rest);
    let miss = types.cons(b, rest);
    assert_eq!(
        outcome_root(&reach, 0),
        hit,
        "the hit edge holds the lists headed by :a"
    );
    assert_eq!(
        outcome_root(&reach, 1),
        miss,
        "the miss edge holds exactly the lists headed by :b"
    );
}

#[test]
fn proper_list_domain_is_exhausted_by_zero_one_and_two_plus_rows() {
    let total = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            row(list_pattern(0, false), 0),
            row(list_pattern(1, false), 1),
            row(list_pattern(2, true), 2),
        ],
    ))
    .expect("list length partitions should compile");
    let partial = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![row(list_pattern(0, false), 0), row(list_pattern(2, true), 1)],
    ))
    .expect("partial list length partitions should compile");
    let mut types = Types::new();
    let any = types.any();
    let input = types.list(any);

    let total_reachability = calculate_dispatch_reachability(&mut types, &total, &[input], &[]);
    let partial_reachability = calculate_dispatch_reachability(&mut types, &partial, &[input], &[]);
    let unconstrained_reachability = calculate_dispatch_reachability(&mut types, &total, &[any], &[]);

    assert_eq!(reachable_body_ids(&total, &total_reachability), vec![0, 1, 2]);
    assert!(!total_reachability.fail_reachable());
    assert!(partial_reachability.fail_reachable());
    assert!(
        unconstrained_reachability.fail_reachable(),
        "the list partition must not consume non-list values"
    );
}

#[test]
fn bare_template_inputs_are_refined_as_runtime_values() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![row(Pattern::Atom("x".to_string()), 0), row(Pattern::Wildcard, 1)],
    ))
    .expect("atom patterns should compile");
    let mut types = Types::new();
    let input = types.type_var(TypeVarId(0));

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0, 1]);
    let atom_input = reachability
        .outcome_inputs
        .iter()
        .find_map(|(outcome, inputs)| (plan.outcome(*outcome)?.body_id == 0).then_some(inputs[0]))
        .expect("the atom outcome should retain its refined input");
    let x = types.atom_lit("x");
    assert!(types.is_equivalent(&atom_input, &x));
}

#[test]
fn nested_template_inputs_keep_their_runtime_structure() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            row(
                Pattern::Tuple(vec![
                    Spanned::dummy(Pattern::Atom("x".to_string())),
                    Spanned::dummy(Pattern::Wildcard),
                ]),
                0,
            ),
            row(Pattern::Wildcard, 1),
        ],
    ))
    .expect("tuple patterns should compile");
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let beta = types.type_var(TypeVarId(1));
    let input = types.tuple(&[alpha, beta]);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0, 1]);
    let refined = reachability
        .outcome_inputs
        .iter()
        .find_map(|(outcome, inputs)| (plan.outcome(*outcome)?.body_id == 0).then_some(inputs[0]))
        .expect("the tuple outcome should retain its refined input");
    assert_eq!(types.max_tuple_arity(&refined), 2);
    assert!(!types.has_vars(&refined));
}

#[test]
fn nested_positive_runtime_envelope_grounds_projectable_structures() {
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let list = types.list(alpha);
    let map = types.map(&[(MapKey::Atom("items".to_string()), list)]);
    let input = types.tuple(&[map]);
    let envelope = types.runtime_envelope(input);
    let any = types.any();
    let list = types.list(any);
    let map = types.map(&[(MapKey::Atom("items".to_string()), list)]);
    let expected = types.tuple(&[map]);

    assert!(types.is_equivalent(&envelope, &expected));
    assert!(!types.has_vars(&envelope));
}

#[test]
fn callable_template_inputs_keep_their_callable_correlation() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(1, vec![row(Pattern::Wildcard, 0)]))
        .expect("wildcard patterns should compile");
    let mut types = Types::new();
    let input = types.closure_lit(crate::compiler2::types::ClosureTarget(7), Vec::new(), 2);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0]);
    assert!(types.is_equivalent(&reachability.outcome_inputs[0].1[0], &input));
}

#[test]
fn ground_dispatch_inputs_are_unchanged() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![row(Pattern::Atom("x".to_string()), 0), row(Pattern::Wildcard, 1)],
    ))
    .expect("atom patterns should compile");
    let mut types = Types::new();
    let input = types.atom_lit("x");

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0]);
    assert!(types.is_equivalent(&reachability.outcome_inputs[0].1[0], &input));
}

#[test]
fn symbolic_wide_tuple_decision_chain_stays_graph_bounded() {
    let width = 16;
    let mut rows = (0..width)
        .map(|index| {
            let mut fields = (0..width)
                .map(|_| Spanned::dummy(Pattern::Wildcard))
                .collect::<Vec<_>>();
            fields[index] = Spanned::dummy(Pattern::Bool(true));
            row(Pattern::Tuple(fields), index as u32)
        })
        .collect::<Vec<_>>();
    rows.push(row(
        Pattern::Tuple((0..width).map(|_| Spanned::dummy(Pattern::Wildcard)).collect()),
        width as u32,
    ));
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(1, rows))
        .expect("wide tuple patterns should compile through the production pattern builder");
    let mut types = Types::new();
    let boolean = types.bool();
    let fields = types.repeat(boolean, width);
    let input = types.tuple(&fields);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(
        reachable_body_ids(&plan, &reachability),
        (0..=width as u32).collect::<Vec<_>>()
    );
    assert!(!reachability.fail_reachable());
}

#[test]
fn negative_tuple_conjunction_remains_a_conservative_root_alternative() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            row(
                Pattern::Tuple(vec![
                    Spanned::dummy(Pattern::Atom("a".to_string())),
                    Spanned::dummy(Pattern::Wildcard),
                ]),
                0,
            ),
            row(Pattern::Wildcard, 1),
        ],
    ))
    .expect("tuple patterns should compile");
    let mut types = Types::new();
    let atom = types.atom();
    let any_pair = types.tuple(&[atom, atom]);
    let a = types.atom_lit("a");
    let any = types.any();
    let excluded = types.tuple(&[a, any]);
    let input = types.difference(any_pair, excluded);

    assert_eq!(types.projection_alternatives(input), vec![input]);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert!(reachable_body_ids(&plan, &reachability).contains(&1));
    assert!(!reachability.fail_reachable());
}

#[test]
fn unresolved_negative_tuple_exclusion_keeps_both_dispatch_rows_reachable() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            row(
                Pattern::Tuple(vec![
                    Spanned::dummy(Pattern::Atom("a".to_string())),
                    Spanned::dummy(Pattern::Wildcard),
                ]),
                0,
            ),
            row(Pattern::Wildcard, 1),
        ],
    ))
    .expect("tuple patterns should compile");
    let mut types = Types::new();
    let any = types.any();
    let universe = types.tuple(&[any, any]);
    let a = types.atom_lit("a");
    let alpha = types.type_var(TypeVarId(0));
    let excluded = types.tuple(&[a, alpha]);
    let input = types.difference(universe, excluded);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0, 1]);
    assert!(!reachability.fail_reachable());
}

#[test]
fn mixed_runtime_envelope_keeps_the_grounded_part_of_an_exclusion() {
    let mut types = Types::new();
    let any = types.any();
    let alpha = types.type_var(TypeVarId(0));
    let lists = types.list(any);
    let alpha_lists = types.list(alpha);
    let non_alpha_lists = types.difference(lists, alpha_lists);
    let map = types.map(&[(MapKey::Atom("items".to_string()), non_alpha_lists)]);
    let input = types.tuple(&[map]);
    let envelope = types.runtime_envelope(input);
    let non_empty_lists = types.non_empty_list(any);
    let map = types.map(&[(MapKey::Atom("items".to_string()), non_empty_lists)]);
    let expected = types.tuple(&[map]);

    assert!(types.is_equivalent(&envelope, &expected));
    assert!(!types.has_vars(&envelope));
}

#[test]
fn positive_resource_envelope_grounds_its_payload() {
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let input = types.resource(alpha);
    let envelope = types.runtime_envelope(input);
    let any = types.any();
    let expected = types.resource(any);

    assert!(types.is_equivalent(&envelope, &expected));
    assert!(!types.has_vars(&envelope));
}

#[test]
fn nested_resource_envelope_grounds_every_inspectable_payload() {
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let inner = types.resource(alpha);
    let input = types.resource(inner);
    let envelope = types.runtime_envelope(input);
    let any = types.any();
    let inner = types.resource(any);
    let expected = types.resource(inner);

    assert!(types.is_equivalent(&envelope, &expected));
    assert!(!types.has_vars(&envelope));
}

#[test]
fn negative_resource_envelope_does_not_widen_its_exclusion() {
    let mut types = Types::new();
    let any = types.any();
    let resources = types.resource(any);
    let alpha = types.type_var(TypeVarId(0));
    let alpha_resources = types.resource(alpha);
    let input = types.difference(resources, alpha_resources);
    let envelope = types.runtime_envelope(input);

    assert!(types.is_equivalent(&envelope, &resources));
    assert!(!types.has_vars(&envelope));
}

#[test]
fn resource_envelopes_contain_representative_concrete_instantiations() {
    let mut types = Types::new();
    let alpha_id = TypeVarId(0);
    let alpha = types.type_var(alpha_id);
    let resource = types.resource(alpha);
    let nested = types.resource(resource);
    let any = types.any();
    let resources = types.resource(any);
    let excluded = types.difference(resources, resource);
    let templates = [resource, nested, excluded];
    let envelopes = templates.map(|template| types.runtime_envelope(template));
    let int = types.int();
    let atom = types.atom();
    let list = types.list(int);

    for witness in [int, atom, list] {
        let mut sigma = Sigma::default();
        sigma.insert(alpha_id, witness);
        for (template, envelope) in templates.iter().zip(envelopes.iter()) {
            let instantiated = types.instantiate(template, &sigma);
            assert!(types.is_subtype(&instantiated, envelope));
        }
    }
}

#[test]
fn cofinite_variable_double_negation_preserves_possible_tuple_values() {
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let any = types.any();
    let not_alpha = types.difference(any, alpha);
    let universe = types.tuple(&[any]);
    let excluded = types.tuple(&[not_alpha]);
    let input = types.difference(universe, excluded);
    let envelope = types.runtime_envelope(input);

    assert!(types.is_equivalent(&envelope, &universe));
    assert!(!types.is_empty(&envelope));
}

#[test]
fn finite_negative_variable_branch_preserves_mixed_ground_axes() {
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let int = types.int();
    let alpha_or_int = types.union(alpha, int);
    let any = types.any();
    let universe = types.tuple(&[any]);
    let excluded = types.tuple(&[alpha_or_int]);
    let input = types.difference(universe, excluded);
    let envelope = types.runtime_envelope(input);
    let excluded = types.tuple(&[int]);
    let expected = types.difference(universe, excluded);

    assert!(types.is_equivalent(&envelope, &expected));
}

#[test]
fn positive_cofinite_variable_branch_remains_a_runtime_top() {
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let any = types.any();
    let not_alpha = types.difference(any, alpha);
    let envelope = types.runtime_envelope(not_alpha);

    assert!(types.is_equivalent(&envelope, &any));
}

#[test]
fn saturated_variable_axis_without_exclusions_remains_ordinary_top() {
    let mut types = Types::new();
    let any = types.any();
    let universe = types.tuple(&[any]);
    let input = types.difference(universe, universe);
    let envelope = types.runtime_envelope(input);

    assert!(types.is_empty(&envelope));
}

#[test]
fn cofinite_variable_double_negation_preserves_possible_resource_values() {
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let any = types.any();
    let not_alpha = types.difference(any, alpha);
    let resources = types.resource(any);
    let excluded = types.resource(not_alpha);
    let input = types.difference(resources, excluded);
    let envelope = types.runtime_envelope(input);

    assert!(types.is_equivalent(&envelope, &resources));
    assert!(!types.is_empty(&envelope));
}

#[test]
fn cofinite_double_negation_envelopes_contain_concrete_instantiations() {
    let mut types = Types::new();
    let alpha_id = TypeVarId(0);
    let alpha = types.type_var(alpha_id);
    let any = types.any();
    let not_alpha = types.difference(any, alpha);
    let tuple_universe = types.tuple(&[any]);
    let tuple_excluded = types.tuple(&[not_alpha]);
    let tuple_template = types.difference(tuple_universe, tuple_excluded);
    let resource_universe = types.resource(any);
    let resource_excluded = types.resource(not_alpha);
    let resource_template = types.difference(resource_universe, resource_excluded);
    let templates = [tuple_template, resource_template];
    let envelopes = templates.map(|template| types.runtime_envelope(template));
    let int = types.int();
    let atom = types.atom();
    let list = types.list(int);

    for witness in [int, atom, list] {
        let mut sigma = Sigma::default();
        sigma.insert(alpha_id, witness);
        for (template, envelope) in templates.iter().zip(envelopes.iter()) {
            let instantiated = types.instantiate(template, &sigma);
            assert!(types.is_subtype(&instantiated, envelope));
        }
    }
}

#[test]
fn unresolved_resource_payload_keeps_matching_type_precondition_reachable() {
    let mut types = Types::new();
    let int = types.int();
    let resource_int = types.resource(int);
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            PatternRow {
                patterns: vec![Spanned::dummy(Pattern::Wildcard)],
                preconditions: vec![vec![(PatternSubjectRef::Input(0), resource_int)]],
                guard: None,
                target: RowTarget::Body(0),
            },
            row(Pattern::Wildcard, 1),
        ],
    ))
    .expect("resource preconditions should compile");
    let alpha = types.type_var(TypeVarId(0));
    let input = types.resource(alpha);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0, 1]);
    assert!(!reachability.fail_reachable());
}

#[test]
fn mixed_axis_union_remains_conservative_through_tuple_projection() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            row(
                Pattern::Tuple(vec![
                    Spanned::dummy(Pattern::Atom("a".to_string())),
                    Spanned::dummy(Pattern::Atom("x".to_string())),
                ]),
                0,
            ),
            row(Pattern::Wildcard, 1),
        ],
    ))
    .expect("tuple patterns should compile");
    let mut types = Types::new();
    let a = types.atom_lit("a");
    let x = types.atom_lit("x");
    let pair = types.tuple(&[a, x]);
    let other = types.atom_lit("other");
    let input = types.union(pair, other);

    assert_eq!(types.projection_alternatives(input), vec![input]);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0, 1]);
    assert!(!reachability.fail_reachable());
}

/// fz-f98.14.11 — a slot no test looks at comes back exactly as it went
/// in. The runtime envelope answers "what could this be at runtime", which
/// is `any` for a type variable, and that is right for deciding which
/// clauses a value can reach. But the refined inputs are also what types
/// the clause's parameters, and there a variable means NOT-YET-KNOWN, not
/// "anything" -- graduating it to `any` there loses the binding the
/// fixpoint is still working out, and cumulative joins never take it back.
/// A slot that appears in no test cannot change any test's outcome, so it
/// needs no envelope at all.
#[test]
fn a_slot_no_test_looks_at_keeps_its_type_variable() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        2,
        vec![
            row2(Pattern::Atom("x".to_string()), Pattern::Wildcard, 0),
            row2(Pattern::Wildcard, Pattern::Wildcard, 1),
        ],
    ))
    .expect("atom patterns should compile");
    let mut types = Types::new();
    let tested = types.type_var(TypeVarId(0));
    let untested = types.type_var(TypeVarId(1));

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[tested, untested], &[]);

    assert_eq!(reachable_body_ids(&plan, &reachability), vec![0, 1]);
    assert!(
        !reachability.outcome_inputs.is_empty(),
        "both clauses should be reachable with refined inputs"
    );
    let any = types.any();
    for (outcome, inputs) in &reachability.outcome_inputs {
        assert_eq!(
            inputs[1],
            untested,
            "outcome {outcome:?}: the untested slot should keep its variable, got `{}`",
            types.display(&inputs[1])
        );
        assert!(
            !types.is_equivalent(&inputs[1], &any),
            "outcome {outcome:?}: the untested slot must not graduate to any"
        );
    }
}

/// `%{nil => v}` reads the key `nil` as the atom `:nil`, as `%{nil: v}` writes
/// it: a map whose type requires `nil` holds it, so nothing can miss it.
#[test]
fn a_nil_map_key_is_the_atom_nil() {
    let mut types = Types::new();
    let (int, plain) = (types.int(), types.plain_map());
    let literal = types.map(&[(MapKey::Atom("nil".to_string()), int)]);
    let input = types.intersect(literal, plain);
    let plan = map_pattern(Pattern::Nil);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert!(reachability.outcomes.len() == 1 && !reachability.fail_reachable());
}

/// A map type that requires a key holds it, so a pattern that names the key
/// cannot miss it: `true`, `false` and an integer name keys as `nil` and an
/// atom do.
fn a_map_requiring(key: MapKey, types: &mut Types) -> Ty {
    let (int, plain) = (types.int(), types.plain_map());
    let literal = types.map(&[(key, int)]);
    types.intersect(literal, plain)
}

fn key_pattern_cannot_miss(key: MapKey, pattern: Pattern) -> bool {
    let mut types = Types::new();
    let input = a_map_requiring(key, &mut types);
    let plan = map_pattern(pattern);
    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);
    reachability.outcomes.len() == 1 && !reachability.fail_reachable()
}

#[test]
fn a_true_map_key_is_the_atom_true() {
    assert!(key_pattern_cannot_miss(
        MapKey::Atom("true".to_string()),
        Pattern::Bool(true)
    ));
}

#[test]
fn a_false_map_key_is_the_atom_false() {
    assert!(key_pattern_cannot_miss(
        MapKey::Atom("false".to_string()),
        Pattern::Bool(false)
    ));
}

#[test]
fn an_integer_map_key_is_that_integer() {
    assert!(key_pattern_cannot_miss(MapKey::Int(1), Pattern::Int(1)));
}

/// The activation's plan after reachability, for a clause `<<fields...>>` over
/// one input of type `input`, with a catch-all row behind it.
/// The plan of `<<fields...>> -> 0; _ -> 1` trimmed to what an `input` can
/// reach, built by the production resolver, whose types say what a pattern
/// tests for.
fn trimmed_bitstring_plan(
    world: &mut crate::compiler2::World,
    input: Ty,
    fields: Vec<crate::ast::PatternField>,
) -> Rc<PatternDispatchPlan<Ty>> {
    use crate::compiler2::dispatch::SourcePatternResolver;
    use crate::dispatch_matrix::pattern::pattern_dispatch_from_source_with_resolver;
    let mut resolver = SourcePatternResolver {
        world: &mut *world,
        namespace: crate::compiler2::Namespace::default(),
        guard: |_world: &mut crate::compiler2::World, _callee: &crate::ast::CallableName, _arity: usize| Ok(None),
    };
    let plan = pattern_dispatch_from_source_with_resolver(
        &SourcePatternRows::lexical(1, vec![row(Pattern::Bitstring(fields), 0), row(Pattern::Wildcard, 1)]),
        &mut resolver,
    )
    .expect("a bitstring pattern compiles");
    let types = world.types_mut();
    let reachability = calculate_dispatch_reachability(types, &plan, &[input], &[]);
    let mut reached = ReachedEdges::of(Rc::new(plan));
    reached.absorb(&reachability);
    reached.trimmed(types)
}

fn bit_field(name: &str, ty: crate::ast::BitType, bits: Option<u32>) -> crate::ast::PatternField {
    use crate::ast::{BitFieldSpec, PatternBitSize};
    let value = if name == "_" {
        Pattern::Wildcard
    } else {
        Pattern::Var(Var::user(name))
    };
    crate::ast::BitField {
        value: Spanned::dummy(value),
        spec: BitFieldSpec {
            ty,
            size: bits.map(PatternBitSize::Literal),
            ..BitFieldSpec::default()
        },
    }
}

/// What the plan's one bitstring test asks of its last field's end.
fn last_field_kind(plan: &PatternDispatchPlan<Ty>) -> BitType {
    let shape = plan
        .graph
        .nodes
        .iter()
        .find_map(|node| match node {
            DispatchNode::Test {
                predicate:
                    RegionPredicate {
                        region: Region::Bitstring(shape),
                        ..
                    },
                ..
            } => Some(shape),
            _ => None,
        })
        .expect("the plan asks one bitstring question");
    let last = shape.fields.last().expect("the pattern has fields");
    plan.bitstring_extraction(*last).spec.runtime_kind()
}

/// A `binary` rest is whole bytes only if the subject is a binary and the fields
/// before it are whole bytes; when both are proven the end-of-rest test is not
/// asked of either backend (they read `runtime_kind`, and `Bits` has no test).
#[test]
fn a_binary_rest_after_whole_bytes_of_a_binary_subject_is_not_tested() {
    use crate::ast::BitType;
    let mut world = crate::compiler2::World::new();
    let binary = world.types_mut().str_t();
    for (prefix, why) in [
        (vec![bit_field("_", BitType::Integer, Some(8))], "a byte"),
        (vec![bit_field("_", BitType::Integer, Some(16))], "two bytes"),
        (vec![bit_field("_", BitType::Utf8, None)], "a utf8 scalar"),
        (vec![bit_field("_", BitType::Binary, Some(2))], "two binary units"),
        (
            vec![
                bit_field("_", BitType::Integer, Some(3)),
                bit_field("_", BitType::Integer, Some(5)),
            ],
            "three bits and five bits, which together are a byte",
        ),
    ] {
        let mut fields = prefix;
        fields.push(bit_field("rest", BitType::Binary, None));
        let plan = trimmed_bitstring_plan(&mut world, binary, fields);
        assert_eq!(
            last_field_kind(&plan),
            BitType::Bits,
            "after {why} of a binary the rest is whole bytes"
        );
    }
}

/// `<<rest::binary>>` holds of exactly the binaries, so a binary subject
/// decides it: the trimmed plan asks nothing, and `rest` is the subject itself,
/// which needs no question to read.
#[test]
fn a_pattern_that_is_one_binary_rest_asks_a_binary_subject_nothing() {
    use crate::ast::BitType;
    let mut world = crate::compiler2::World::new();
    let binary = world.types_mut().str_t();
    let plan = trimmed_bitstring_plan(&mut world, binary, vec![bit_field("rest", BitType::Binary, None)]);
    assert!(
        !plan
            .graph
            .nodes
            .iter()
            .any(|node| matches!(node, DispatchNode::Test { .. })),
        "every binary matches <<rest::binary>>"
    );
    let rest = &plan.outcomes[0].bindings[0];
    assert_eq!(
        plan.subject(rest.source),
        &crate::dispatch_matrix::SubjectSource::Input { ordinal: 0 },
        "rest binds the subject itself"
    );
}

#[test]
fn a_binary_rest_is_tested_unless_subject_and_prefix_are_both_whole_bytes() {
    use crate::ast::BitType;
    let mut world = crate::compiler2::World::new();
    let bitstring = world.types_mut().bitstring();
    let any = world.types_mut().any();
    let whole = || vec![bit_field("_", BitType::Integer, Some(8))];
    let partial = || vec![bit_field("_", BitType::Integer, Some(3))];
    for (input, prefix, why) in [
        (bitstring, whole(), "a bitstring subject may end between bytes"),
        (any, whole(), "an unknown subject may end between bytes"),
        (bitstring, partial(), "three bits leave the rest between bytes"),
    ] {
        let mut fields = prefix;
        fields.push(bit_field("rest", BitType::Binary, None));
        let plan = trimmed_bitstring_plan(&mut world, input, fields);
        assert_eq!(
            last_field_kind(&plan),
            BitType::Binary,
            "{why}: the rest keeps its whole-byte test"
        );
    }
}

/// A binary is whole bytes, so after three bits a `binary` rest cannot start on
/// a byte: the pattern never matches a binary subject and its plan asks nothing.
#[test]
fn a_binary_rest_after_three_bits_never_matches_a_binary_subject() {
    use crate::ast::BitType;
    let mut world = crate::compiler2::World::new();
    let binary = world.types_mut().str_t();
    let fields = vec![
        bit_field("_", BitType::Integer, Some(3)),
        bit_field("rest", BitType::Binary, None),
    ];
    let plan = trimmed_bitstring_plan(&mut world, binary, fields);
    assert!(
        !plan.graph.nodes.iter().any(|node| matches!(
            node,
            DispatchNode::Test {
                predicate: RegionPredicate {
                    region: Region::Bitstring(_),
                    ..
                },
                ..
            }
        )),
        "no bitstring question is left to ask of a binary"
    );
}

/// The type the first reachable outcome of a one-input map pattern gives its
/// first binding.
fn value_a_map_pattern_binds(
    types: &mut Types,
    plan: &PatternDispatchPlan<Ty>,
    input: Ty,
    scope_pins: &[Option<Ty>],
) -> Ty {
    let reachability = calculate_dispatch_reachability(types, plan, &[input], scope_pins);
    let (outcome, inputs) = reachability.outcome_inputs.first().expect("the pattern can match");
    let binding = &plan.outcome(*outcome).expect("a reachable outcome").bindings[0];
    project_subject(types, plan, inputs, scope_pins, binding.source)
}

fn map_pattern(key: Pattern) -> PatternDispatchPlan<Ty> {
    let entry = (Spanned::dummy(key), Spanned::dummy(Pattern::Var(Var::user("value"))));
    pattern_dispatch_from_source(SourcePatternRows::lexical(1, vec![row(Pattern::Map(vec![entry]), 0)]))
        .expect("a one-entry map pattern compiles")
}

/// A match proves the key was there, so what the pattern binds is what the
/// map holds under it, never `nil` for absence.
#[test]
fn a_pattern_on_an_optional_field_binds_the_field_without_nil() {
    let mut types = Types::new();
    let binary = types.str_t();
    let optional = MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Atom("b".to_string())),
        optional: true,
        value: binary,
    };
    let input = types.map_of_entries(&[optional]);
    let plan = map_pattern(Pattern::Atom("b".to_string()));

    let bound = value_a_map_pattern_binds(&mut types, &plan, input, &[]);

    assert!(
        types.is_equivalent(&bound, &binary),
        "bound `{}`, expected `binary`",
        types.display(&bound)
    );
}

#[test]
fn a_pattern_on_an_atom_domain_binds_the_domain_without_nil() {
    let mut types = Types::new();
    let int = types.int();
    let by_atom = MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Atom),
        optional: true,
        value: int,
    };
    let input = types.map_of_entries(&[by_atom]);
    let plan = map_pattern(Pattern::Atom("a".to_string()));

    let bound = value_a_map_pattern_binds(&mut types, &plan, input, &[]);

    assert!(
        types.is_equivalent(&bound, &int),
        "bound `{}`, expected `int`",
        types.display(&bound)
    );
}

fn binary_domain_map(types: &mut Types, value: Ty) -> Ty {
    let by_binary = MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Binary),
        optional: true,
        value,
    };
    types.map_of_entries(&[by_binary])
}

#[test]
fn a_pattern_with_a_binary_key_binds_the_binary_domain() {
    let mut types = Types::new();
    let int = types.int();
    let input = binary_domain_map(&mut types, int);
    let plan = map_pattern(Pattern::Binary(b"a".to_vec()));

    let bound = value_a_map_pattern_binds(&mut types, &plan, input, &[]);

    assert!(
        types.is_equivalent(&bound, &int),
        "bound `{}`, expected `int`",
        types.display(&bound)
    );
}

#[test]
fn a_pattern_with_a_float_key_binds_the_float_domain() {
    let mut types = Types::new();
    let int = types.int();
    let by_float = MapTypeEntry {
        key: MapTypeKey::Domain(MapDomain::Float),
        optional: true,
        value: int,
    };
    let input = types.map_of_entries(&[by_float]);
    let plan = map_pattern(Pattern::Float(1.5));

    let bound = value_a_map_pattern_binds(&mut types, &plan, input, &[]);

    assert!(
        types.is_equivalent(&bound, &int),
        "bound `{}`, expected `int`",
        types.display(&bound)
    );
}

/// A pinned key is a value the enclosing scope holds: the scope's type for
/// it addresses the map, and a pin the scope cannot type reads nothing.
#[test]
fn a_pattern_with_a_pinned_key_reads_the_type_the_scope_holds_it_at() {
    let mut types = Types::new();
    let (binary, int, any) = (types.str_t(), types.int(), types.any());
    let input = binary_domain_map(&mut types, int);
    let plan = map_pattern(Pattern::Pinned(Var::user("k")));

    let typed = value_a_map_pattern_binds(&mut types, &plan, input, &[Some(binary)]);
    let untyped = value_a_map_pattern_binds(&mut types, &plan, input, &[None]);

    assert!(
        types.is_equivalent(&typed, &int),
        "typed pin bound `{}`",
        types.display(&typed)
    );
    assert!(
        types.is_equivalent(&untyped, &any),
        "untyped pin bound `{}`",
        types.display(&untyped)
    );
}

/// An arm that binds a value that cannot exist can never run, whichever way the
/// pattern names the key. The map type below admits a key of the asked kind
/// only with the value type `none`, so the key is never present.
fn arm_survives(types: &mut Types, input: Ty, key: Pattern, scope_pins: &[Option<Ty>]) -> bool {
    let plan = map_pattern(key);
    let reachability = calculate_dispatch_reachability(types, &plan, &[input], scope_pins);
    !reachability.outcomes.is_empty()
}

#[test]
fn an_arm_whose_pinned_key_can_hold_only_none_is_dead() {
    let mut types = Types::new();
    let (binary, none) = (types.str_t(), types.none());
    let input = binary_domain_map(&mut types, none);

    assert!(
        !arm_survives(&mut types, input, Pattern::Pinned(Var::user("k")), &[Some(binary)]),
        "a pinned binary key on a map whose binary domain holds `none` binds nothing"
    );
}

#[test]
fn an_arm_whose_binary_key_can_hold_only_none_is_dead() {
    let mut types = Types::new();
    let none = types.none();
    let input = binary_domain_map(&mut types, none);

    assert!(!arm_survives(&mut types, input, Pattern::Binary(b"a".to_vec()), &[]));
}

#[test]
fn an_arm_whose_atom_key_can_hold_only_none_is_dead() {
    let mut types = Types::new();
    let none = types.none();
    let optional = MapTypeEntry {
        key: MapTypeKey::Literal(MapKey::Atom("a".to_string())),
        optional: true,
        value: none,
    };
    let input = types.map_of_entries(&[optional]);

    assert!(!arm_survives(&mut types, input, Pattern::Atom("a".to_string()), &[]));
}

#[test]
fn an_arm_whose_pinned_key_can_hold_a_value_survives() {
    let mut types = Types::new();
    let (binary, int) = (types.str_t(), types.int());
    let input = binary_domain_map(&mut types, int);

    assert!(arm_survives(
        &mut types,
        input,
        Pattern::Pinned(Var::user("k")),
        &[Some(binary)]
    ));
}

/// A pattern names the keys it needs and no others, so a map that also holds
/// keys of kinds the pattern never mentions still reaches its arm.
#[test]
fn a_pattern_on_an_atom_key_matches_a_map_that_also_holds_a_binary_key() {
    let mut types = Types::new();
    let int = types.int();
    let entries = [
        MapTypeEntry {
            key: MapTypeKey::Literal(MapKey::Atom("a".to_string())),
            optional: false,
            value: int,
        },
        MapTypeEntry {
            key: MapTypeKey::Domain(MapDomain::Binary),
            optional: true,
            value: int,
        },
    ];
    let input = types.map_literal_of_entries(&entries);

    assert!(arm_survives(&mut types, input, Pattern::Atom("a".to_string()), &[]));
}

/// A map type that writes only binary keys cannot hold the atom a pattern
/// asks for: the arm is dead.
#[test]
fn a_pattern_on_an_atom_key_cannot_match_a_type_that_writes_only_binary_keys() {
    let mut types = Types::new();
    let int = types.int();
    let input = binary_domain_map(&mut types, int);

    assert!(!arm_survives(&mut types, input, Pattern::Atom("a".to_string()), &[]));
}

/// A miss of a clause with several components only says that SOME component
/// failed. The later clause is reached on every way the miss can happen, each
/// way a row of its own, so no component is refined on its own account: the
/// rows together still cover every value the second component can hold.
#[test]
fn a_multi_component_miss_leaves_each_component_unrefined_unless_the_others_match() {
    let pair = |first: Pattern| Pattern::Tuple(vec![Spanned::dummy(first), Spanned::dummy(Pattern::Wildcard)]);
    let has_k = Pattern::Map(vec![(
        Spanned::dummy(Pattern::Atom("k".to_string())),
        Spanned::dummy(Pattern::Wildcard),
    )]);
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        2,
        vec![
            row2(pair(Pattern::Atom("a".to_string())), has_k, 0),
            row2(pair(Pattern::Wildcard), Pattern::Var(Var::user("m")), 1),
        ],
    ))
    .expect("two clauses over a tuple and a map compile");
    let mut types = Types::new();
    let any = types.any();

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[any, any], &[]);

    let second_columns = reachability
        .outcome_inputs
        .iter()
        .filter(|(outcome, _)| plan.outcome(*outcome).is_some_and(|outcome| outcome.body_id == 1))
        .map(|(_, inputs)| inputs[1])
        .collect::<Vec<_>>();
    let covered = second_columns
        .iter()
        .fold(types.none(), |covered, column| types.union(covered, *column));
    assert!(
        types.is_equivalent(&covered, &any),
        "the rows reaching the later clause must still cover maps and non-maps alike: {}",
        types.display(&covered)
    );
}

/// Whether a one-entry pattern that pins its key can fail to find it.
fn pinned_key_can_miss(types: &mut Types, input: Ty, key: Ty) -> bool {
    let plan = map_pattern(Pattern::Pinned(Var::user("k")));
    calculate_dispatch_reachability(types, &plan, &[input], &[Some(key)]).fail_reachable()
}

/// `Map.get(m, :b)` pins `:b`. A plain map whose type requires `b` holds it, so
/// the read has no miss to answer nil for.
#[test]
fn a_pinned_atom_key_a_plain_map_requires_is_found() {
    let mut types = Types::new();
    let (int, plain, key) = (types.int(), types.plain_map(), types.atom_lit("b"));
    let literal = types.map(&[(MapKey::Atom("b".to_string()), int)]);
    let input = types.intersect(literal, plain);

    assert!(!pinned_key_can_miss(&mut types, input, key));
}

#[test]
fn a_pinned_atom_key_a_plain_map_does_not_require_can_miss() {
    let mut types = Types::new();
    let (int, plain, key) = (types.int(), types.plain_map(), types.atom_lit("b"));
    let literal = types.map(&[(MapKey::Atom("a".to_string()), int)]);
    let input = types.intersect(literal, plain);

    assert!(pinned_key_can_miss(&mut types, input, key));
}

/// A struct type requires a field only where something proved it, a
/// construction or a test, so a struct type that requires `b` holds it as a
/// plain map's would.
#[test]
fn a_pinned_atom_key_a_struct_type_requires_is_found() {
    let mut types = Types::new();
    let (int, key) = (types.int(), types.atom_lit("b"));
    let name = fz_runtime::module_name::ModuleName::from_atom_name("Elixir.Pt").expect("a module atom");
    let input = types.struct_map(&name, &[(MapKey::Atom("b".to_string()), int)]);

    assert!(!pinned_key_can_miss(&mut types, input, key));
}

/// The struct a `%Pt{}` pattern proves, `__struct__` alone, may have lost `b`.
#[test]
fn a_pinned_atom_key_a_struct_type_does_not_require_can_miss() {
    let mut types = Types::new();
    let key = types.atom_lit("b");
    let name = fz_runtime::module_name::ModuleName::from_atom_name("Elixir.Pt").expect("a module atom");
    let input = types.struct_map(&name, &[]);

    assert!(pinned_key_can_miss(&mut types, input, key));
}

/// A key that may be the atom or something else is not the atom: the map
/// below holds the atom `a` and the integer 3, and a pinned key of `int | :a`
/// may be 1, which it lacks.
#[test]
fn a_pinned_key_that_may_be_an_atom_or_an_integer_can_miss_a_map_holding_the_atom() {
    let mut types = Types::new();
    let (int, atom_a) = (types.int(), types.atom_lit("a"));
    let key = types.union(int, atom_a);
    let literal = types.map(&[(MapKey::Atom("a".to_string()), int), (MapKey::Int(3), int)]);
    let plain = types.plain_map();
    let input = types.intersect(literal, plain);

    assert!(pinned_key_can_miss(&mut types, input, key));
}

#[test]
fn a_pinned_key_that_may_be_an_atom_or_a_binary_can_miss_a_map_holding_the_atom() {
    let mut types = Types::new();
    let (int, binary, atom_a) = (types.int(), types.str_t(), types.atom_lit("a"));
    let key = types.union(binary, atom_a);
    let literal = types.map(&[(MapKey::Atom("a".to_string()), int), (MapKey::Int(3), int)]);
    let plain = types.plain_map();
    let input = types.intersect(literal, plain);

    assert!(pinned_key_can_miss(&mut types, input, key));
}

/// A projection climbs only as far as the nearest subject whose type is
/// known. In `{{x}}`, once the inner tuple is known to be `{int}`, `x` is an
/// int, whatever the outer input's type would have given.
#[test]
fn a_projection_stops_at_the_nearest_subject_whose_type_is_known() {
    let mut types = Types::new();
    let x = Spanned::dummy(Pattern::Var(Var::user("x")));
    let inner = Spanned::dummy(Pattern::Tuple(vec![x]));
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(1, vec![row(Pattern::Tuple(vec![inner]), 0)]))
        .expect("a nested tuple pattern compiles");
    let bound = plan.outcome(OutcomeId(0)).expect("the one outcome").bindings[0].source;
    let SubjectSource::Projection(projection) = plan.subject(bound) else {
        panic!("x is read out of the inner tuple");
    };
    let inner_subject = projection.source;
    let int = types.int();
    let inner_ty = types.tuple(&[int]);
    let any = types.any();

    let known = |subject: SubjectId| (subject == inner_subject).then_some(inner_ty);
    assert_eq!(
        project_subject_from(&mut types, &plan, &[any], &[], &known, bound),
        int,
        "x is read from the inner tuple's known type"
    );
    assert_eq!(
        project_subject(&mut types, &plan, &[any], &[], bound),
        any,
        "with nothing known, x is read from the input"
    );
}

/// The rows a `cond` clause is decided with, `nil -> miss; false -> miss;
/// _ -> 0`: the falsy values end the decision with no outcome.
fn truthiness_plan() -> PatternDispatchPlan<Ty> {
    let miss = |pattern| PatternRow {
        patterns: vec![Spanned::dummy(pattern)],
        preconditions: Vec::new(),
        guard: None,
        target: RowTarget::Miss,
    };
    pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            miss(Pattern::Nil),
            miss(Pattern::Bool(false)),
            row(Pattern::Wildcard, 0),
        ],
    ))
    .expect("miss rows compile")
}

/// The plan an activation is left with when its one input has type `input`.
fn trimmed_for(types: &mut Types, plan: PatternDispatchPlan<Ty>, input: Ty) -> Rc<PatternDispatchPlan<Ty>> {
    let reachability = calculate_dispatch_reachability(types, &plan, &[input], &[]);
    let mut reached = ReachedEdges::of(Rc::new(plan));
    reached.absorb(&reachability);
    reached.trimmed(types)
}

fn test_count(plan: &PatternDispatchPlan<Ty>) -> usize {
    plan.graph
        .nodes
        .iter()
        .filter(|node| matches!(node, DispatchNode::Test { .. }))
        .count()
}

/// The first row that matches decides, and a miss row decides too: `nil` and
/// `false` reach the miss and never the `_` behind them, and every other
/// value reaches only the `_`.
#[test]
fn a_value_a_miss_row_matches_reaches_the_miss_and_not_a_later_row() {
    let plan = truthiness_plan();
    let mut types = Types::new();
    let cases = [
        (types.nil(), false),
        (types.bool_lit(false), false),
        (types.bool_lit(true), true),
        (types.atom_lit("other"), true),
        (types.int(), true),
    ];
    for (input, truthy) in cases {
        let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);
        let shown = types.display(&input);
        let expected: Vec<u32> = if truthy { vec![0] } else { Vec::new() };
        assert_eq!(
            reachable_body_ids(&plan, &reachability),
            expected,
            "a subject of type `{shown}`"
        );
        assert_eq!(
            reachability.fail_reachable(),
            !truthy,
            "a subject of type `{shown}` reaches the miss"
        );
    }
}

/// A subject that can only be `nil` or `false` matches one of two miss rows
/// either way, so the decision is the miss with nothing asked.
#[test]
fn a_subject_that_is_only_falsy_folds_to_the_miss() {
    let mut types = Types::new();
    let (nil, falsity) = (types.nil(), types.bool_lit(false));
    let falsy = types.union(nil, falsity);

    let plan = trimmed_for(&mut types, truthiness_plan(), falsy);

    assert!(
        matches!(plan.graph.node(plan.graph.root), Some(DispatchNode::Fail)),
        "nothing is left to ask of `nil | false`"
    );
}

/// A truthy subject is decided with no test and the plan can no longer
/// fail; a boolean is never `nil`, so it is asked only whether it is `false`.
#[test]
fn a_truthy_subject_folds_to_the_body_and_a_boolean_is_asked_once() {
    let mut types = Types::new();
    for truthy in [types.bool_lit(true), types.int()] {
        let plan = trimmed_for(&mut types, truthiness_plan(), truthy);
        assert!(
            plan.is_direct_outcome(),
            "`{}` is decided with nothing asked",
            types.display(&truthy)
        );
        assert!(!plan.can_fail());
    }

    let boolean = types.bool();
    let plan = trimmed_for(&mut types, truthiness_plan(), boolean);
    assert_eq!(test_count(&plan), 1, "a boolean is asked only whether it is `false`");
}

/// The `(k, v)` pairs a one-clause pattern binding two fields of its one
/// input hands its body: one pair per row of the outcome's inputs.
fn bound_pairs(types: &mut Types, plan: &PatternDispatchPlan<Ty>, input: Ty) -> Vec<(String, String)> {
    let reachability = calculate_dispatch_reachability(types, plan, &[input], &[]);
    let bindings = &plan.outcome(OutcomeId(0)).expect("the clause is reachable").bindings;
    assert_eq!(bindings.len(), 2, "the clause binds k and v");
    let mut pairs = Vec::new();
    for (_, row) in &reachability.outcome_inputs {
        let [k, v] = [&bindings[0], &bindings[1]].map(|binding| {
            let ty = project_subject(types, plan, row, &[], binding.source);
            types.display(&ty)
        });
        pairs.push((k, v));
    }
    pairs.sort();
    pairs
}

fn two_atom_fields_pattern(
    pattern: impl FnOnce(Vec<(String, Spanned<Pattern>)>) -> Pattern,
) -> PatternDispatchPlan<Ty> {
    let var = |name| Spanned::dummy(Pattern::Var(Var::user(name)));
    let fields = vec![("k".to_string(), var("k")), ("v".to_string(), var("v"))];
    pattern_dispatch_from_source(SourcePatternRows::lexical(1, vec![row(pattern(fields), 0)]))
        .expect("a two-field pattern compiles")
}

/// A clause that binds two fields of one map input is handed the pairs the
/// map union holds. `%{k: :a, v: :x} | %{k: :b, v: :y}` never holds `(:a, :y)`,
/// so a body that would answer only for it is never reached.
#[test]
fn two_values_bound_from_one_map_input_arrive_as_the_pairs_the_union_holds() {
    let plan = two_atom_fields_pattern(|fields| {
        Pattern::Map(
            fields
                .into_iter()
                .map(|(name, var)| (Spanned::dummy(Pattern::Atom(name)), var))
                .collect(),
        )
    });
    let mut types = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
    let first = types.map_literal(&[(MapKey::Atom("k".into()), a), (MapKey::Atom("v".into()), x)]);
    let second = types.map_literal(&[(MapKey::Atom("k".into()), b), (MapKey::Atom("v".into()), y)]);
    let input = types.union(first, second);
    assert_eq!(
        bound_pairs(&mut types, &plan, input),
        [
            (":a".to_string(), ":x".to_string()),
            (":b".to_string(), ":y".to_string())
        ]
    );
}

/// The same for a struct input: `f(%S{k: k, v: v})` of `%S{k: :a, v: :x} |
/// %S{k: :b, v: :y}` hands `g(k, v)` exactly `(:a, :x)` and `(:b, :y)`.
#[test]
fn two_values_bound_from_one_struct_input_arrive_as_the_pairs_the_union_holds() {
    use crate::compiler2::dispatch::SourcePatternResolver;
    use crate::compiler2::{Namespace, World};
    use crate::dispatch_matrix::pattern::pattern_dispatch_from_source_with_resolver;
    use crate::modules::identity::ModuleName;

    let mut world = World::new();
    let name = ModuleName::parse_dotted("S").unwrap();
    let module = world.reference_module(name.clone());
    let mut resolver = SourcePatternResolver {
        world: &mut world,
        namespace: Namespace::default(),
        guard: |_world: &mut World, _callee: &crate::ast::CallableName, _arity: usize| Ok(None),
    };
    let var = |name| Spanned::dummy(Pattern::Var(Var::user(name)));
    let plan = pattern_dispatch_from_source_with_resolver(
        &SourcePatternRows::lexical(
            1,
            vec![row(
                Pattern::Struct {
                    module: crate::ast::ModuleTarget::Unresolved(name),
                    fields: vec![("k".into(), var("k")), ("v".into(), var("v"))],
                },
                0,
            )],
        ),
        &mut resolver,
    )
    .unwrap();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| world.types_mut().atom_lit(name));
    let fields = vec!["k".to_string(), "v".to_string()];
    let first = world.struct_value_ty(module, &fields, &[a, x]);
    let second = world.struct_value_ty(module, &fields, &[b, y]);
    let input = world.types_mut().union(first, second);
    assert_eq!(
        bound_pairs(world.types_mut(), &plan, input),
        [
            (":a".to_string(), ":x".to_string()),
            (":b".to_string(), ":y".to_string())
        ]
    );
}

/// The single-input plan `%{key => _} -> 0; _ -> 1`: the first arm asks its
/// one subject twice, whether it is a map and whether it holds `key`.
fn key_then_anything(key: Pattern) -> PatternDispatchPlan<Ty> {
    let has_key = Pattern::Map(vec![(Spanned::dummy(key), Spanned::dummy(Pattern::Wildcard))]);
    pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![row(has_key, 0), row(Pattern::Wildcard, 1)],
    ))
    .expect("a map pattern and a catch-all compile")
}

fn rows_reaching(reachability: &DispatchReachability, outcome: u32) -> Vec<Vec<Ty>> {
    reachability
        .outcome_inputs
        .iter()
        .filter(|(reached, _)| *reached == OutcomeId(outcome))
        .map(|(_, inputs)| inputs.clone())
        .collect()
}

/// The misses of an arm's questions about one input meet at the next clause
/// as one row, their union. `is_map` misses `int`; `has :first` misses the
/// maps of `%{b: int}` that lack `first`, as only those miss it at run time.
#[test]
fn an_arms_misses_of_one_input_reach_the_next_clause_as_one_row() {
    let plan = key_then_anything(Pattern::Atom("first".into()));
    let mut types = Types::new();
    let (int, any) = (types.int(), types.any());
    let with_first = types.map(&[(MapKey::Atom("first".into()), int)]);
    let with_b = types.map(&[(MapKey::Atom("b".into()), int)]);
    let maps = types.union(with_first, with_b);
    let input = types.union(maps, int);
    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    let holds_first = types.map(&[(MapKey::Atom("first".into()), any)]);
    let with_b_lacking_first = types.difference(with_b, holds_first);
    let missed = types.union(int, with_b_lacking_first);
    let rows = rows_reaching(&reachability, 1);
    assert!(
        rows.len() == 1 && types.is_equivalent(&rows[0][0], &missed),
        "the catch-all is reached by one row, `int | %{{b: int}} & not %{{first: any}}`; got {:?}",
        rows.iter().map(|row| types.display(&row[0])).collect::<Vec<_>>()
    );
}

/// When the arm's last question decides nothing, such as whether a map holds
/// a binary key, which the types know only as a binary, nothing is
/// subtracted: the catch-all is reached by the input exactly as it entered
/// the arm.
#[test]
fn an_arm_that_decides_nothing_misses_as_the_input_it_was_handed() {
    let plan = key_then_anything(Pattern::Binary(b"first".to_vec()));
    let mut types = Types::new();
    let int = types.int();
    let any_map = types.map_top();
    let input = types.union(any_map, int);
    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    let rows = rows_reaching(&reachability, 1);
    assert_eq!(
        rows,
        [vec![input]],
        "the catch-all is reached by the very input the arm was handed; got {:?}",
        rows.iter().map(|row| types.display(&row[0])).collect::<Vec<_>>()
    );
}

/// The misses of `f(:a, :x)` restrict different inputs, so they stay apart:
/// `(:b, :x | :y)` and `(:a, :y)`. Joined into one row per input they would
/// be `(:a | :b, :x | :y)`, which holds the `(:a, :x)` the first arm took.
#[test]
fn misses_that_restrict_different_inputs_stay_separate_rows() {
    let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
        2,
        vec![
            row2(Pattern::Atom("a".into()), Pattern::Atom("x".into()), 0),
            row2(Pattern::Var(Var::user("x")), Pattern::Var(Var::user("y")), 1),
        ],
    ))
    .expect("two literal columns and a catch-all compile");
    let mut types = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
    let a_or_b = types.union(a, b);
    let x_or_y = types.union(x, y);
    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[a_or_b, x_or_y], &[]);

    let rows = rows_reaching(&reachability, 1);
    let expected = [[b, x_or_y], [a, y]];
    let matches = |row: &Vec<Ty>, want: &[Ty; 2], types: &Types| {
        row.iter().zip(want).all(|(got, want)| types.is_equivalent(got, want))
    };
    assert!(
        rows.len() == expected.len()
            && expected
                .iter()
                .all(|want| rows.iter().any(|row| matches(row, want, &types))),
        "the second arm is reached by exactly (:b, :x | :y) and (:a, :y); got {:?}",
        rows.iter()
            .map(|row| row.iter().map(|ty| types.display(ty)).collect::<Vec<_>>())
            .collect::<Vec<_>>()
    );
}

/// A join merges rows that differ in one input into their union there, and
/// keeps rows that differ in two apart.
#[test]
fn a_join_merges_rows_that_differ_in_one_input_only() {
    let mut types = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
    let row = |inputs: Vec<Ty>| FlowRow {
        inputs,
        list_shapes: Vec::new(),
        missed: None,
    };
    let met = Vec::meet(vec![vec![row(vec![a, x])], vec![row(vec![b, x])]], &mut types);
    let a_or_b = types.union(a, b);
    assert_eq!(met, [row(vec![a_or_b, x])], "(:a, :x) and (:b, :x) are (:a | :b, :x)");

    let met = Vec::meet(vec![vec![row(vec![a, x])], vec![row(vec![b, y])]], &mut types);
    assert_eq!(met.len(), 2, "(:a, :x) and (:b, :y) stay apart");
}

/// Two rows that differ in one input merge only where they carry the same
/// brand there: `Meters(int) | {:b}` would widen to `int | {:b}` of any
/// brand, so the two stay apart, each as branded as it arrived.
#[test]
fn a_join_keeps_rows_whose_brands_differ_apart() {
    let mut types = Types::new();
    let int = types.int();
    let meters = types.mint_brand(int, "Meters");
    let b = types.atom_lit("b");
    let tuple_b = types.tuple(&[b]);
    let row = |input| FlowRow {
        inputs: vec![input],
        list_shapes: Vec::new(),
        missed: None,
    };
    let met = Vec::meet(vec![vec![row(meters)], vec![row(tuple_b)]], &mut types);
    assert!(
        met.len() == 2 && met.contains(&row(meters)) && met.contains(&row(tuple_b)),
        "Meters(int) and {{:b}} stay two rows; got {:?}",
        met.iter().map(|row| types.display(&row.inputs[0])).collect::<Vec<_>>()
    );
}

/// The analysed input rows of `Main.<name>/<arity>`, each as the tuple of its
/// columns.
fn analysed_rows(settled: &mut Settled, name: &str, arity: u64) -> Vec<Ty> {
    let function = function_id_in_module(settled.functions(), settled.modules(), "Main", name, arity);
    let world = settled.world();
    let rows: BTreeSet<Vec<Ty>> = settled
        .return_types()
        .records_for_function(settled.root(), function)
        .into_iter()
        .filter(|record| world.activation_analysis(&record.activation).is_some())
        .filter_map(|record| world.activation_input_types(&record.activation).map(<[Ty]>::to_vec))
        .collect();
    let types = settled.compiler_mut().world_mut().types_mut();
    rows.iter().map(|columns| types.tuple(columns)).collect()
}

fn displayed(settled: &Settled, tys: &[Ty]) -> Vec<String> {
    tys.iter()
        .map(|ty| settled.compiler().display_ty_for_test(*ty))
        .collect()
}

/// `(:a | :b | nil, :x | :y | nil)` and the like: each column one of `atoms`
/// or `nil`, the type `Enum.at` returns for a list of those atoms.
fn atoms_or_nil(types: &mut Types, atoms: &[&str]) -> Ty {
    atoms.iter().fold(types.nil(), |held, name| {
        let atom = types.atom_lit(name);
        types.union(held, atom)
    })
}

/// 02488: `g/2` is analysed only at pairs the first two clauses miss. Its
/// keys together are every pair of the arguments but `(:b, :x)`, compared by
/// subtyping both ways, and no key holds `(:b, :x)`. `f(:a, 1)` subtracts
/// nothing: `1` is one integer of many.
#[test]
fn the_catch_all_of_two_parameter_clauses_is_analysed_only_at_pairs_they_miss() {
    let mut settled = Drive::fixture(2488).settle();
    let keys = analysed_rows(&mut settled, "g", 2);
    let types = settled.compiler_mut().world_mut().types_mut();
    let [b, x] = ["b", "x"].map(|name| types.atom_lit(name));
    let taken = types.tuple(&[b, x]);
    let first = atoms_or_nil(types, &["a", "b"]);
    let x_or_nil = atoms_or_nil(types, &["x"]);
    let int = types.int();
    let second = types.union(x_or_nil, int);
    let arguments = types.tuple(&[first, second]);
    let missed = types.difference(arguments, taken);
    let together = keys.iter().fold(types.none(), |held, key| types.union(held, *key));
    let holds_taken = keys.iter().any(|key| types.is_subtype(&taken, key));
    let exact = types.is_equivalent(&together, &missed);
    assert!(
        !holds_taken && exact,
        "g/2's keys are every argument pair but (:b, :x), and none holds it; got {:?}",
        displayed(&settled, &keys)
    );
}

/// 02510: the three misses of `f({:a, 1}, _)` and `f({:b, :x}, _)` each
/// restrict only the first input, so they reach `f(t, u)` as one row and
/// `g/2` is analysed once.
#[test]
fn misses_that_restrict_one_input_reach_the_next_clause_as_one_activation() {
    let mut settled = Drive::fixture(2510).settle();
    let keys = analysed_rows(&mut settled, "g", 2);
    assert_eq!(
        keys.len(),
        1,
        "g/2 is analysed at one row; got {:?}",
        displayed(&settled, &keys)
    );
}

/// 02489: a struct clause missed on either field hands the next clause the
/// pairs it can miss, so `g/2` is never analysed at `(:a, :x)`, and its keys
/// together are every pair but that one.
#[test]
fn a_struct_clause_missed_on_either_field_hands_the_next_clause_the_exact_pairs() {
    let mut settled = Drive::fixture(2489).settle();
    let keys = analysed_rows(&mut settled, "g", 2);
    let types = settled.compiler_mut().world_mut().types_mut();
    let [a, x] = ["a", "x"].map(|name| types.atom_lit(name));
    let taken = types.tuple(&[a, x]);
    let k = atoms_or_nil(types, &["a", "b"]);
    let v = atoms_or_nil(types, &["x", "y"]);
    let arguments = types.tuple(&[k, v]);
    let missed = types.difference(arguments, taken);
    let together = keys.iter().fold(types.none(), |held, key| types.union(held, *key));
    let holds_taken = keys.iter().any(|key| types.is_subtype(&taken, key));
    let exact = types.is_equivalent(&together, &missed);
    assert!(
        !holds_taken && exact,
        "g/2's keys are every field pair but (:a, :x), and none holds it; got {:?}",
        displayed(&settled, &keys)
    );
}

/// 02511: `f(:a, :x)` missed on either parameter hands `f(x, y)` two rows,
/// `(:b | nil, :x | :y | nil)` and `(:a, :y | nil)`. Neither holds `(:a, :x)`.
#[test]
fn a_two_parameter_miss_reaches_the_next_clause_as_two_exact_rows() {
    let mut settled = Drive::fixture(2511).settle();
    let keys = analysed_rows(&mut settled, "g", 2);
    let types = settled.compiler_mut().world_mut().types_mut();
    let a = types.atom_lit("a");
    let b_or_nil = atoms_or_nil(types, &["b"]);
    let x_or_y_or_nil = atoms_or_nil(types, &["x", "y"]);
    let y_or_nil = atoms_or_nil(types, &["y"]);
    let expected = [types.tuple(&[b_or_nil, x_or_y_or_nil]), types.tuple(&[a, y_or_nil])];
    let exact = keys.len() == expected.len()
        && expected
            .iter()
            .all(|want| keys.iter().any(|key| types.is_equivalent(key, want)));
    assert!(
        exact,
        "g/2 is analysed at (:b | nil, :x | :y | nil) and (:a, :y | nil); got {:?}",
        displayed(&settled, &keys)
    );
}

/// 02512: `f([h | t]) when h > 0` is missed by the empty list (a list shape
/// fact) and by a non-empty list whose head fails the guard. The two misses
/// disagree on the shape, so their meet keeps none, and `f([] = x)` is still
/// reached with `[]`.
#[test]
fn misses_that_disagree_on_a_list_shape_still_reach_the_empty_list_clause() {
    let settled = Drive::fixture(2512).settle();
    assert_eq!(
        settled.rows_keyed_at("e"),
        BTreeSet::from(["[]".to_string()]),
        "e/1 is analysed at the empty list"
    );
}

/// An ordered comparison proves nothing of its subject's type (Elixir does
/// not narrow on it), so the clauses after `f(x) when x < 0` are keyed at
/// everything the first clause's type test does not take. Reaching each node once leaves
/// that as it was.
#[test]
fn clauses_after_a_guard_that_proves_nothing_are_keyed_at_what_the_type_test_left() {
    let source = r#"
defmodule Main do
  def f(x) when is_integer(x), do: {:one, g1(x)}
  def f(x) when x < 0, do: {:two, g2(x)}
  def f(x), do: {:three, g3(x)}

  def g1(x), do: x
  def g2(x), do: x
  def g3(x), do: x

  def main() do
    xs = [1, 2.5, :a, -1.5]
    Enum.each(xs, fn x -> IO.inspect(f(x)) end)
  end
end

Main.main()
"#;
    let mut settled = Drive::source("guard_proves_nothing", source).settle();
    let [g1, g2, g3] = ["g1", "g2", "g3"].map(|name| analysed_rows(&mut settled, name, 1));
    let types = settled.compiler_mut().world_mut().types_mut();
    let int = types.int();
    let float = types.float();
    let a = types.atom_lit("a");
    let float_or_a = types.union(float, a);
    let [int, float_or_a] = [int, float_or_a].map(|column| types.tuple(&[column]));
    let keyed_at = |keys: &[Ty], want: Ty, types: &Types| keys.len() == 1 && types.is_equivalent(&keys[0], &want);
    assert!(
        keyed_at(&g1, int, types) && keyed_at(&g2, float_or_a, types) && keyed_at(&g3, float_or_a, types),
        "g1 is keyed at int, g2 and g3 at float | :a; got {:?}, {:?}, {:?}",
        displayed(&settled, &g1),
        displayed(&settled, &g2),
        displayed(&settled, &g3)
    );
}

/// The two fields of one tuple input stay paired through the calls they
/// reach: `step({tag, acc})` of `{:array, []} | {:object, [{:key, 1}]}`
/// calls `push/2` with each pair, never with `(:array, [{:key, 1}])`.
#[test]
fn a_tuple_input_bound_whole_keeps_its_fields_paired() {
    let source = r#"
defmodule Main do
  def seed(<<97, _::binary>>), do: {:array, []}
  def seed(_), do: {:object, [{:key, 1}]}
  def step({tag, acc}), do: push(tag, acc)
  def push(:array, []), do: :array_empty
  def push(:object, [_ | _]), do: :object_entries
  def push(:object, []), do: :object_empty
  def push(:array, [_ | _]), do: :array_entries

  def main() do
    IO.inspect(step(seed("abc")))
    IO.inspect(step(seed("xyz")))
  end
end

Main.main()
"#;
    let mut settled = Drive::source("paired_fields", source).settle();
    let keys = analysed_rows(&mut settled, "push", 2);
    let types = settled.compiler_mut().world_mut().types_mut();
    let [array, object, key] = ["array", "object", "key"].map(|name| types.atom_lit(name));
    let empty = types.empty_list();
    let int = types.int();
    let entry = types.tuple(&[key, int]);
    let all_entries = types.list(entry);
    let entries = types.cons(entry, all_entries);
    let expected = [types.tuple(&[array, empty]), types.tuple(&[object, entries])];
    let exact = keys.len() == expected.len()
        && expected
            .iter()
            .all(|want| keys.iter().any(|key| types.is_equivalent(key, want)));
    assert!(
        exact,
        "push/2 is keyed at (:array, []) and (:object, [{{:key, int}}]); got {:?}",
        displayed(&settled, &keys)
    );
}

/// What fails a match reaches its miss as the input less what the pattern
/// matches, when the pattern says exactly which values match: `{:ok, v}` over
/// `{:ok, int} | {:error, :e} | :none` leaves `{:error, :e} | :none`, as
/// Elixir's `with ... else` does. `{:ok, 1}` refuses `{:ok, 2}`, so what fails
/// it keeps every type.
#[test]
fn the_rows_that_fail_a_match_are_the_input_less_what_it_matches_exactly() {
    let element = |pattern| Spanned::dummy(pattern);
    let ok_tuple = |second| Pattern::Tuple(vec![element(Pattern::Atom("ok".into())), element(second)]);
    let mut types = Types::new();
    let ok = types.atom_lit("ok");
    let int = types.int();
    let ok_int = types.tuple(&[ok, int]);
    let error = types.atom_lit("error");
    let e = types.atom_lit("e");
    let error_e = types.tuple(&[error, e]);
    let none = types.atom_lit("none");
    let refused = types.union(error_e, none);
    let input = types.union(ok_int, refused);

    let fail_inputs = |types: &mut Types, pattern| {
        let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(1, vec![row(pattern, 0)])).unwrap();
        calculate_dispatch_reachability(types, &plan, &[input], &[]).fail_inputs
    };
    assert_eq!(
        fail_inputs(&mut types, ok_tuple(Pattern::Var(Var::user("v")))),
        vec![vec![refused]],
        "every {{:ok, int}} matches {{:ok, v}}, so only {{:error, :e}} | :none fails it"
    );
    assert_eq!(
        fail_inputs(&mut types, ok_tuple(Pattern::Int(1))),
        vec![vec![input]],
        "{{:ok, 2}} fails {{:ok, 1}}, so a failing value may be any of the input"
    );
}

/// A pin the enclosing scope holds at a type variable is a value nothing typed:
/// at run time it may equal any subject. So `^p` (or `{:tag, ^p}`) must keep its
/// arm whatever the subject is, the way a subject input nothing types keeps
/// every arm.
#[test]
fn a_pin_held_at_a_type_variable_keeps_the_arm_it_may_equal() {
    let element = |pattern| Spanned::dummy(pattern);
    let pin = || Pattern::Pinned(Var::user("p"));
    let mut types = Types::new();
    let alpha = types.type_var(TypeVarId(0));
    let int = types.int();
    let tag = types.atom_lit("tag");
    let tagged = types.tuple(&[tag, int]);
    let k = types.atom_lit("k");
    let cases = [
        ("an integer", pin(), int),
        (
            "{:tag, int}",
            Pattern::Tuple(vec![element(Pattern::Atom("tag".into())), element(pin())]),
            tagged,
        ),
        ("the atom :k", pin(), k),
    ];
    for (subject, pattern, input) in cases {
        let plan = pattern_dispatch_from_source(SourcePatternRows::lexical(
            1,
            vec![row(pattern, 0), row(Pattern::Wildcard, 1)],
        ))
        .expect("a pinned pattern and a catch-all compile");
        let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[Some(alpha)]);
        assert_eq!(
            reachable_body_ids(&plan, &reachability),
            vec![0, 1],
            "a pin held at a type variable may equal {subject}, so its arm stays"
        );
    }
}

fn atom_key(name: &str) -> MapKey {
    MapKey::Atom(name.into())
}

/// A map pattern whose atom keys hold the given patterns.
fn map_of(entries: Vec<(impl Into<String>, Pattern)>) -> Pattern {
    Pattern::Map(
        entries
            .into_iter()
            .map(|(key, value)| (Spanned::dummy(Pattern::Atom(key.into())), Spanned::dummy(value)))
            .collect(),
    )
}

fn single_input_plan(patterns: Vec<Pattern>) -> PatternDispatchPlan<Ty> {
    let rows = patterns
        .into_iter()
        .enumerate()
        .map(|(body, pattern)| row(pattern, body as u32))
        .collect();
    pattern_dispatch_from_source(SourcePatternRows::lexical(1, rows)).expect("single-input clauses compile")
}

/// Asserts the one input each listed outcome is reached with, and that no
/// other outcome is reached.
fn assert_outcome_inputs(types: &mut Types, reachability: &DispatchReachability, expected: &[(u32, Ty)], intent: &str) {
    let reached = reachability
        .outcome_inputs
        .iter()
        .map(|(outcome, inputs)| (outcome.0, types.display(&inputs[0])))
        .collect::<Vec<_>>();
    let exact = reachability.outcome_inputs.len() == expected.len()
        && expected.iter().all(|(outcome, want)| {
            reachability
                .outcome_inputs
                .iter()
                .any(|(reached, inputs)| reached.0 == *outcome && types.is_equivalent(&inputs[0], want))
        });
    let wanted = expected
        .iter()
        .map(|(outcome, want)| (*outcome, types.display(want)))
        .collect::<Vec<_>>();
    assert!(exact, "{intent}: want {wanted:?}, got {reached:?}");
}

/// A value pattern under an atom key refines the map it was read from, as a
/// struct field does: `%{a: :x}` over `%{a: int | :x}` is reached with
/// `%{a: :x}`, and the clause after it with `%{a: int}`, what Elixir's
/// `%{a: p}` = `%{..., a: p}` gives.
#[test]
fn a_value_under_an_atom_key_refines_its_map_on_the_hit_edge_and_on_the_miss_edge() {
    let plan = single_input_plan(vec![map_of(vec![("a", Pattern::Atom("x".into()))]), Pattern::Wildcard]);
    let mut types = Types::new();
    let int = types.int();
    let x = types.atom_lit("x");
    let int_or_x = types.union(int, x);
    let input = types.map_literal(&[(atom_key("a"), int_or_x)]);
    let with_x = types.map_literal(&[(atom_key("a"), x)]);
    let with_int = types.map_literal(&[(atom_key("a"), int)]);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_outcome_inputs(
        &mut types,
        &reachability,
        &[(0, with_x), (1, with_int)],
        "%{a: :x} takes the maps holding :x and leaves the ones holding an int",
    );
}

/// On a map of unknown keys, `%{status: :ok}` proves the key and its value:
/// the clause is reached with `%{..., status: :ok}`, as Elixir types `m` in
/// `case m do %{status: :ok} -> m`.
#[test]
fn a_value_under_an_atom_key_refines_a_map_of_unknown_keys() {
    let plan = single_input_plan(vec![
        map_of(vec![("status", Pattern::Atom("ok".into()))]),
        Pattern::Wildcard,
    ]);
    let mut types = Types::new();
    let input = types.map_top();
    let ok = types.atom_lit("ok");
    let with_ok = types.map(&[(atom_key("status"), ok)]);
    let without_ok = types.difference(input, with_ok);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_outcome_inputs(
        &mut types,
        &reachability,
        &[(0, with_ok), (1, without_ok)],
        "the hit holds status: :ok; the miss lacks the key or holds something else there",
    );
}

/// Clauses that each test a key of their own over a map of unknown keys: what
/// each clause misses is one type, so what reaches the last clause grows by
/// one field for each clause before it.
#[test]
fn clauses_testing_keys_of_their_own_leave_one_alternative() {
    let clauses = (0..6).map(|at| map_of(vec![(format!("k{at}"), Pattern::Atom(format!("v{at}")))]));
    let plan = single_input_plan(clauses.chain([Pattern::Wildcard]).collect());
    let mut types = Types::new();
    let input = types.map_top();

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    let (_, missed) = reachability
        .outcome_inputs
        .iter()
        .find(|(outcome, _)| outcome.0 == 6)
        .expect("a map that holds none of the values reaches the last clause");
    let missed = missed[0];
    assert_eq!(
        types.projection_alternatives(missed),
        vec![missed],
        "the last clause is reached with one alternative, got {}",
        types.display(&missed)
    );
}

/// Clauses that each test two keys of their own. A clause is missed at either
/// key, and both misses together are what reached it less its pattern, so the
/// last clause is reached with one alternative and not with one for each way
/// to miss every clause before it.
#[test]
fn clauses_testing_two_keys_of_their_own_leave_one_alternative() {
    let clauses = (0..8).map(|at| {
        map_of(vec![
            (format!("a{at}"), Pattern::Atom("x".into())),
            (format!("b{at}"), Pattern::Atom("y".into())),
        ])
    });
    let plan = single_input_plan(clauses.chain([Pattern::Wildcard]).collect());
    let mut types = Types::new();
    let [x, y] = ["x", "y"].map(|name| types.atom_lit(name));
    let input = types.map_top();
    let expected = (0..8).fold(input, |left, at| {
        let pattern = types.map(&[(atom_key(&format!("a{at}")), x), (atom_key(&format!("b{at}")), y)]);
        types.difference(left, pattern)
    });

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    let (_, missed) = reachability
        .outcome_inputs
        .iter()
        .find(|(outcome, _)| outcome.0 == 8)
        .expect("a map that answers no clause reaches the last one");
    assert_eq!(missed, &vec![expected], "got {}", types.display(&missed[0]));
    assert_eq!(types.projection_alternatives(expected), vec![expected]);
}

/// `{:a, :x}`, then `{k, v}`: the second clause reads both places of what the
/// first left, so it is reached once for each way to miss `{:a, :x}`, and no
/// row pairs `:a` with `:x`.
#[test]
fn a_clause_that_reads_both_places_of_a_missed_tuple_gets_the_pairs_that_miss_it() {
    let atom = |name: &str| Spanned::dummy(Pattern::Atom(name.into()));
    let var = |name: &str| Spanned::dummy(Pattern::Var(Var::user(name)));
    let plan = single_input_plan(vec![
        Pattern::Tuple(vec![atom("a"), atom("x")]),
        Pattern::Tuple(vec![var("k"), var("v")]),
    ]);
    let mut types = Types::new();
    let [a, b, x, y] = ["a", "b", "x", "y"].map(|name| types.atom_lit(name));
    let [ab, xy] = [(a, b), (x, y)].map(|(left, right)| types.union(left, right));
    let input = types.tuple(&[ab, xy]);
    let [taken, other_k, other_v] = [[a, x], [b, xy], [a, y]].map(|pair| types.tuple(&pair));

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_outcome_inputs(
        &mut types,
        &reachability,
        &[(0, taken), (1, other_k), (1, other_v)],
        "{k, v} is reached with {:b, :x | :y} and with {:a, :y}",
    );
}

/// Two keys that hold one variable narrow each other: the clause is reached
/// with the value both may hold under each key.
#[test]
fn a_variable_repeated_under_two_keys_refines_the_map_at_both() {
    let var = || Pattern::Var(Var::user("x"));
    let plan = single_input_plan(vec![map_of(vec![("a", var()), ("b", var())]), Pattern::Wildcard]);
    let mut types = Types::new();
    let int = types.int();
    let c = types.atom_lit("c");
    let int_or_c = types.union(int, c);
    let input = types.map_literal(&[(atom_key("a"), int_or_c), (atom_key("b"), int)]);
    let both_int = types.map_literal(&[(atom_key("a"), int), (atom_key("b"), int)]);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_outcome_inputs(
        &mut types,
        &reachability,
        &[(0, both_int), (1, input)],
        "%{a: x, b: x} takes the maps whose a is an int, and any map may miss it",
    );
}

/// `%{k: :a, v: v}`, then `%{v: v}`, over `%{k: :a, v: int} | %{k: :b, v:
/// binary}`: the first clause binds `v` as an int and the second as a binary
/// (`p2 split_val`).
#[test]
fn a_tag_value_selects_the_map_alternative_the_next_binding_reads() {
    let var = |name| Pattern::Var(Var::user(name));
    let plan = single_input_plan(vec![
        map_of(vec![("k", Pattern::Atom("a".into())), ("v", var("v"))]),
        map_of(vec![("v", var("v"))]),
    ]);
    let mut types = Types::new();
    let [a, b] = ["a", "b"].map(|name| types.atom_lit(name));
    let int = types.int();
    let binary = types.str_t();
    let tagged_a = types.map_literal(&[(atom_key("k"), a), (atom_key("v"), int)]);
    let tagged_b = types.map_literal(&[(atom_key("k"), b), (atom_key("v"), binary)]);
    let input = types.union(tagged_a, tagged_b);

    let reachability = calculate_dispatch_reachability(&mut types, &plan, &[input], &[]);

    assert_outcome_inputs(
        &mut types,
        &reachability,
        &[(0, tagged_a), (1, tagged_b)],
        "k: :a takes the first alternative and the second clause reads the other",
    );
}

/// `case m do %{a: v} when is_integer(v) -> g(m); other -> h(other) end` over
/// `%{a: int | :x}`: `g` is keyed at `%{a: int}` and `h` at `%{a: :x}`, the
/// types Elixir 1.20 gives `m` and `other` (`p1 guard_hit`).
#[test]
fn a_guard_on_a_map_value_refines_the_map_each_clause_receives() {
    let source = r#"
defmodule Main do
  def value(0), do: 1
  def value(_), do: :x

  def classify(m) do
    case m do
      %{a: v} when is_integer(v) -> g(m)
      other -> h(other)
    end
  end

  def g(m), do: m
  def h(m), do: m

  def main() do
    classify(%{a: value(length(System.argv()))})
  end
end

def main(), do: Main.main()
"#;
    let settled = Drive::source("map_value_guard", source).settle();
    settled.assert_keyed_only_at(&["g"], "%{:a: int}", "the clause whose guard passed sees a: int");
    settled.assert_keyed_only_at(&["h"], "%{:a: :x}", "the clause after it sees a: :x");
}

/// `name(n) when n > <bound> -> 0; name(_) -> 1`, asked of an input typed
/// `int`, the narrowing an `is_integer(n)` outcome leaves.
fn positive_or_other(bound: i64) -> PatternDispatchPlan<Ty> {
    let n = || Spanned::dummy(Expr::Var(Var::user("n")));
    let guard = Expr::BinOp(BinOp::Gt, Box::new(n()), Box::new(Spanned::dummy(Expr::Int(bound))));
    pattern_dispatch_from_source(SourcePatternRows::lexical(
        1,
        vec![
            PatternRow {
                patterns: vec![Spanned::dummy(Pattern::Var(Var::user("n")))],
                preconditions: Vec::new(),
                guard: Some(Spanned::dummy(guard)),
                target: RowTarget::Body(0),
            },
            row(Pattern::Wildcard, 1),
        ],
    ))
    .expect("the plan builds")
}

/// The one guard `plan` asks, answered `passed`.
fn answered(plan: &PatternDispatchPlan<Ty>, passed: bool) -> Vec<GuardFact> {
    let guards = plan
        .graph
        .nodes
        .iter()
        .filter_map(|node| match node {
            DispatchNode::Test { predicate, .. } => match predicate.region {
                Region::Guard(guard) => plan.guard_key(guard),
                _ => None,
            },
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(guards.len(), 1, "the plan asks one guard it can name");
    guards.into_iter().map(|key| GuardFact { key, passed }).collect()
}

/// An integer that passed `n > 0` in one function passes it in
/// another that asks the same of the same value, so that function takes its
/// first clause and never its second. The fact is the guard written against
/// the plan's inputs, so it carries from one plan to another.
#[test]
fn a_guard_already_passed_by_the_same_value_decides_the_same_guard_in_another_plan() {
    let mut types = Types::new();
    let int = types.int();
    let val = positive_or_other(0);
    let tag = positive_or_other(0);

    let unknown = calculate_dispatch_reachability(&mut types, &tag, &[int], &[]);
    assert_eq!(
        reachable_body_ids(&tag, &unknown),
        [0, 1],
        "an int may or may not be above 0"
    );

    let passed = answered(&val, true);
    let known = calculate_dispatch_reachability_knowing(&mut types, &tag, &[int], &[], &passed);
    assert_eq!(
        reachable_body_ids(&tag, &known),
        [0],
        "a value known above 0 takes the first clause"
    );

    let failed = answered(&val, false);
    let known = calculate_dispatch_reachability_knowing(&mut types, &tag, &[int], &[], &failed);
    assert_eq!(
        reachable_body_ids(&tag, &known),
        [1],
        "a value known not above 0 takes the second"
    );
}

/// Only the same guard is decided: `n > 0` passed says nothing this module
/// claims about `n > 5`, though it follows for some values.
#[test]
fn a_guard_answered_decides_no_other_guard() {
    let mut types = Types::new();
    let int = types.int();
    let passed = answered(&positive_or_other(0), true);
    let above_five = positive_or_other(5);
    let known = calculate_dispatch_reachability_knowing(&mut types, &above_five, &[int], &[], &passed);
    assert_eq!(reachable_body_ids(&above_five, &known), [0, 1]);
}
