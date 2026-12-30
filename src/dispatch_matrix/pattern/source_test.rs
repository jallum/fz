use super::*;
use crate::ast::{Expr, Pattern, Spanned};
use crate::compiler2::dispatch::SourcePatternResolver;
use crate::compiler2::{Namespace, Ty, Types, World};
use crate::dispatch_matrix::pattern::{
    PatternDispatchError, PatternSubjectRef, pattern_dispatch_from_source, pattern_dispatch_from_source_with_resolver,
};

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::dummy(node)
}

fn row(patterns: Vec<Pattern>, body_id: PatternBodyId) -> PatternRow<Ty> {
    PatternRow {
        patterns: patterns.into_iter().map(sp).collect(),
        preconditions: Vec::new(),
        guard: None,
        body_id,
    }
}

fn row_with_guard(patterns: Vec<Pattern>, body_id: PatternBodyId) -> PatternRow<Ty> {
    row_with_guard_expr(patterns, body_id, Expr::Bool(true))
}

fn row_with_guard_expr(patterns: Vec<Pattern>, body_id: PatternBodyId, guard: Expr) -> PatternRow<Ty> {
    PatternRow {
        patterns: patterns.into_iter().map(sp).collect(),
        preconditions: Vec::new(),
        guard: Some(sp(guard)),
        body_id,
    }
}

/// Compiles `patterns` and reports its redundant rows through the production
/// resolver, whose typed reachability calculator decides which bodies are dead.
fn redundant_rows(patterns: &SourcePatternRows<Ty>) -> Vec<RedundantRow> {
    let mut world = World::new();
    let mut resolver = SourcePatternResolver {
        world: &mut world,
        namespace: Namespace::default(),
        guard: |_world: &mut World, _callee: &crate::ast::CallableName, _arity: usize| Ok(None),
    };
    let plan = pattern_dispatch_from_source_with_resolver(patterns, &mut resolver).expect("test patterns must compile");
    find_redundant_rows_with_resolver(patterns, &plan, &mut resolver)
}

fn redundant_body_ids(patterns: &SourcePatternRows<Ty>) -> Vec<PatternBodyId> {
    redundant_rows(patterns).into_iter().map(|row| row.body_id).collect()
}

#[test]
fn source_pattern_rows_reject_non_monotonic_body_ids() {
    let patterns = SourcePatternRows::lexical(
        1,
        vec![row(vec![Pattern::Wildcard], 2), row(vec![Pattern::Wildcard], 1)],
    );

    let err = pattern_dispatch_from_source(patterns).expect_err("source order must be monotonic");
    assert!(matches!(
        err,
        PatternDispatchError::SourcePattern(SourcePatternError::NonMonotonicBodyId {
            previous: 2,
            current: 1,
        })
    ));
}

/// A plan made from rows taken out of a larger function keeps their body ids,
/// so a body is found by its id and not by its position among the outcomes.
#[test]
fn a_plan_over_a_subset_of_rows_finds_each_body_by_its_id() {
    let rows = [
        row(vec![Pattern::Int(1)], 3),
        row(vec![Pattern::Int(2)], 7),
        row(vec![Pattern::Int(3)], 12),
    ];
    let mut resolver = |_callee: &crate::ast::CallableName, _arity: usize| Ok(None);
    let plan = crate::dispatch_matrix::pattern::pattern_dispatch_from_rows(
        1,
        &Prematch::Lexical,
        None,
        rows.iter(),
        &mut resolver,
    )
    .expect("rows compile");

    for body_id in [3, 7, 12] {
        let outcome = plan.outcome_of_body(body_id).expect("each row made an outcome");
        assert_eq!(outcome.body_id, body_id);
    }
    assert!(
        plan.outcome_of_body(5).is_none(),
        "a body no row carries has no outcome"
    );
}

/// The earlier row that completes a redundant row's coverage is named by body
/// id even when body ids are not row positions.
#[test]
fn a_redundant_row_with_sparse_body_ids_names_the_row_that_covers_it() {
    let patterns = SourcePatternRows::lexical(1, vec![row(vec![Pattern::Wildcard], 4), row(vec![Pattern::Int(42)], 9)]);

    assert_eq!(
        redundant_rows(&patterns),
        vec![RedundantRow {
            body_id: 9,
            always_matches: 4
        }]
    );
}

#[test]
fn unreachable_row_after_wildcard_detected() {
    let patterns = SourcePatternRows::lexical(1, vec![row(vec![Pattern::Wildcard], 0), row(vec![Pattern::Int(42)], 1)]);

    let redundant = redundant_rows(&patterns);
    assert_eq!(
        redundant,
        vec![RedundantRow {
            body_id: 1,
            always_matches: 0
        }]
    );
}

#[test]
fn duplicate_literal_rows_are_unreachable() {
    let floats = SourcePatternRows::lexical(
        1,
        vec![row(vec![Pattern::Float(1.5)], 0), row(vec![Pattern::Float(1.5)], 1)],
    );
    let binaries = SourcePatternRows::lexical(
        1,
        vec![
            row(vec![Pattern::Binary(b"hi".to_vec())], 0),
            row(vec![Pattern::Binary(b"hi".to_vec())], 1),
        ],
    );

    assert_eq!(redundant_body_ids(&floats), vec![1]);
    assert_eq!(redundant_body_ids(&binaries), vec![1]);
}

#[test]
fn guarded_row_does_not_dominate_later_row() {
    let patterns = SourcePatternRows::lexical(
        1,
        vec![
            row_with_guard(vec![Pattern::Wildcard], 0),
            row(vec![Pattern::Wildcard], 1),
        ],
    );

    assert!(redundant_rows(&patterns).is_empty());
}

#[test]
fn unguarded_wildcard_still_dominates_after_guarded_row() {
    let patterns = SourcePatternRows::lexical(
        1,
        vec![
            row_with_guard(vec![Pattern::Wildcard], 0),
            row(vec![Pattern::Wildcard], 1),
            row(vec![Pattern::Int(42)], 2),
        ],
    );

    assert_eq!(redundant_body_ids(&patterns), vec![2]);
    assert_eq!(redundant_rows(&patterns)[0].always_matches, 1);
}

#[test]
fn guarded_row_unreachable_under_unguarded_cover() {
    let patterns = SourcePatternRows::lexical(
        1,
        vec![
            row(vec![Pattern::Wildcard], 0),
            row_with_guard(vec![Pattern::Wildcard], 1),
        ],
    );

    assert_eq!(
        redundant_rows(&patterns),
        vec![RedundantRow {
            body_id: 1,
            always_matches: 0
        }]
    );
}

#[test]
fn source_pattern_rows_reject_row_arity_mismatch() {
    let patterns = SourcePatternRows::lexical(1, vec![row(vec![Pattern::Wildcard, Pattern::Wildcard], 0)]);

    let err = pattern_dispatch_from_source(patterns).expect_err("row arity must match input count");
    assert!(matches!(
        err,
        PatternDispatchError::SourcePattern(SourcePatternError::RowPatternArity {
            expected: 1,
            actual: 2,
            body_id: 0,
        })
    ));
}

#[test]
fn source_pattern_rows_reject_unknown_input_precondition() {
    let mut types = Types::new();
    let patterns = SourcePatternRows::lexical(
        1,
        vec![PatternRow {
            patterns: vec![sp(Pattern::Wildcard)],
            preconditions: vec![(PatternSubjectRef::Input(1), types.int())],
            guard: None,
            body_id: 0,
        }],
    );

    let err = pattern_dispatch_from_source(patterns).expect_err("precondition inputs must exist");
    assert!(matches!(
        err,
        PatternDispatchError::SourcePattern(SourcePatternError::UnknownSubject(PatternSubjectRef::Input(1)))
    ));
}

fn guard_extern(
    params: &[crate::fz_ir::ExternTy],
    ret: crate::fz_ir::ExternReturn,
    variadic: bool,
) -> Result<crate::dispatch_matrix::pattern::GuardExtern, SourcePatternError> {
    crate::dispatch_matrix::pattern::GuardExtern::new(
        crate::compiler2::FunctionId::from_coordinate(0),
        crate::fz_ir::ExternAbi::C,
        "probe",
        params,
        ret,
        variadic,
    )
}

#[test]
fn a_guard_extern_of_integers_and_reference_words_is_admitted() {
    use crate::fz_ir::{ExternReturn, ExternTy};
    let admitted = guard_extern(
        &[ExternTy::Any, ExternTy::I64],
        ExternReturn::Scalar(ExternTy::Any),
        false,
    )
    .expect("integer and reference-word classes are the two every guard evaluator carries");
    assert!(!admitted.fails_the_guard());
}

#[test]
fn a_guard_extern_returning_never_fails_the_guard() {
    use crate::fz_ir::{ExternReturn, ExternTy};
    let aborting = guard_extern(&[ExternTy::Any], ExternReturn::Scalar(ExternTy::Never), false)
        .expect("a call that aborts is how a guard function says its argument is outside its domain");
    assert!(aborting.fails_the_guard());
}

/// Intent: an `fz` extern's `binary` parameter is the binary's tagged word,
/// which every guard evaluator carries, so `==` and `<` of two binaries are
/// guards; a `C` extern's `binary` is a pointer without a length, which none do.
#[test]
fn a_binary_parameter_is_admitted_only_to_a_guard_extern_of_the_fz_abi() {
    use crate::fz_ir::{ExternAbi, ExternReturn, ExternTy};
    let params = [ExternTy::Binary, ExternTy::Binary];
    let ret = ExternReturn::Scalar(ExternTy::Bool);
    let fz = crate::dispatch_matrix::pattern::GuardExtern::new(
        crate::compiler2::FunctionId::from_coordinate(0),
        ExternAbi::Fz,
        "probe",
        &params,
        ret.clone(),
        false,
    );
    assert!(fz.is_ok(), "an fz binary crosses as its tagged word: {fz:?}");
    let c = crate::dispatch_matrix::pattern::GuardExtern::new(
        crate::compiler2::FunctionId::from_coordinate(0),
        ExternAbi::C,
        "probe",
        &params,
        ret,
        false,
    );
    assert!(matches!(c, Err(SourcePatternError::GuardExternClass { .. })));
}

#[test]
fn a_guard_extern_of_any_other_class_is_refused_where_the_node_is_made() {
    use crate::fz_ir::{ExternReturn, ExternTy};
    let refused = [
        guard_extern(&[ExternTy::Binary], ExternReturn::Scalar(ExternTy::I64), false),
        guard_extern(&[ExternTy::Any], ExternReturn::Scalar(ExternTy::Unit), false),
        guard_extern(&[ExternTy::Any], ExternReturn::Scalar(ExternTy::I64), true),
    ];
    for result in refused {
        assert!(
            matches!(result, Err(SourcePatternError::GuardExternClass { .. })),
            "expected a class refusal, got {result:?}"
        );
    }
}

/// Intent: a guard function may answer a boolean, which is how a comparison
/// such as `===` is a guard, plainly or with a declared failure.
#[test]
fn a_guard_extern_may_return_a_boolean() {
    use crate::fz_ir::{ExternReturn, ExternTy};
    let admitted = guard_extern(
        &[ExternTy::Any, ExternTy::Any],
        ExternReturn::Scalar(ExternTy::Bool),
        false,
    );
    assert!(admitted.is_ok(), "expected the extern to be admitted, got {admitted:?}");
}

/// Intent: a guard may call an extern that takes a value of any kind as its
/// stored word and kind, which is how `==` and `Kernel.compare/2` reach the
/// runtime without boxing a number.
#[test]
fn a_guard_extern_may_take_a_stored_value() {
    use crate::fz_ir::{ExternReturn, ExternTy};
    let admitted = guard_extern(
        &[ExternTy::StoredValue, ExternTy::StoredValue],
        ExternReturn::Scalar(ExternTy::I64),
        false,
    );
    assert!(admitted.is_ok(), "expected the extern to be admitted, got {admitted:?}");
}

/// Intent: a guard may call an extern that answers a value of any kind as its
/// stored word and kind, which is how a guard carries a value of unknown kind
/// without boxing a number.
#[test]
fn a_guard_extern_may_answer_a_stored_value() {
    use crate::fz_ir::{ExternReturn, ExternTy};
    let admitted = guard_extern(&[ExternTy::Any], ExternReturn::Scalar(ExternTy::StoredValue), false);
    assert!(admitted.is_ok(), "expected the extern to be admitted, got {admitted:?}");
}

/// Intent: a checked `stored_value` result stays refused, and the refusal says
/// why: a checked result is one value and a failure flag, and a stored value is
/// already two words, so there is no register for the flag.
#[test]
fn a_guard_extern_may_not_answer_a_checked_stored_value() {
    use crate::dispatch_matrix::pattern::LastResort;
    use crate::fz_ir::{ExternReturn, ExternTy};
    let failure = LastResort::declared("Elixir.ArithmeticError".to_string(), "bad", Some("badarith"));
    let refused = guard_extern(
        &[ExternTy::Any],
        ExternReturn::Checked(ExternTy::StoredValue, failure),
        false,
    );
    match refused {
        Err(SourcePatternError::GuardExternClass { why, .. }) => {
            assert!(
                why.contains("no register for the failure flag"),
                "the refusal says why: {why}"
            );
        }
        other => panic!("expected a class refusal, got {other:?}"),
    }
}

/// Intent: a guard function may take and return numbers, and may declare a
/// failure, because a guard calls the same Kernel operators a body does.
#[test]
fn a_guard_extern_may_carry_floats_and_declare_a_checked_failure() {
    use crate::dispatch_matrix::pattern::LastResort;
    use crate::fz_ir::{ExternReturn, ExternTy};
    let overflow = || {
        LastResort::declared(
            "Elixir.ArithmeticError".to_string(),
            "bad argument in arithmetic expression",
            Some("badarith"),
        )
    };
    let admitted = [
        guard_extern(
            &[ExternTy::F64, ExternTy::F64],
            ExternReturn::Scalar(ExternTy::F64),
            false,
        ),
        guard_extern(
            &[ExternTy::I64, ExternTy::I64],
            ExternReturn::Checked(ExternTy::I64, overflow()),
            false,
        ),
        guard_extern(
            &[ExternTy::I64, ExternTy::I64],
            ExternReturn::Checked(ExternTy::F64, overflow()),
            false,
        ),
    ];
    for result in admitted {
        assert!(result.is_ok(), "expected the extern to be admitted, got {result:?}");
    }
}

fn both(left: Pattern, right: Pattern) -> Pattern {
    Pattern::Both(Box::new(sp(left)), Box::new(sp(right)))
}

/// Intent: `{a, _} = {_, b}` binds the names of both sides, so a name on
/// either side is visible to the clause body.
#[test]
fn both_sides_of_an_equals_pattern_contribute_bound_names() {
    let pattern = both(
        Pattern::Tuple(vec![sp(Pattern::Var(Var::user("a"))), sp(Pattern::Wildcard)]),
        Pattern::Tuple(vec![sp(Pattern::Wildcard), sp(Pattern::Var(Var::user("b")))]),
    );
    let mut names = BTreeSet::new();
    collect_bound_names_in_pattern(&pattern, &mut names);

    assert_eq!(names, BTreeSet::from([Var::user("a"), Var::user("b")]));
}

/// Intent: a pin on either side of `=` is a requirement of the clause.
#[test]
fn a_pin_on_either_side_of_an_equals_pattern_is_collected() {
    let pattern = both(Pattern::Pinned(Var::user("p")), Pattern::Pinned(Var::user("q")));
    let mut pins = Vec::new();
    collect_pinned_names_in_pattern(&sp(pattern), &mut pins);

    let names: Vec<_> = pins.iter().map(|pin| pin.name.name.clone()).collect();
    assert_eq!(names, vec!["p", "q"]);
}

/// Intent: asking the same shape question twice of one subject compiles, and
/// the row it guards is still reached.
#[test]
fn the_same_question_twice_on_one_subject_compiles_to_one_reachable_row() {
    let pair = || Pattern::Tuple(vec![sp(Pattern::Wildcard), sp(Pattern::Wildcard)]);
    let patterns = SourcePatternRows::lexical(
        1,
        vec![row(vec![both(pair(), pair())], 0), row(vec![Pattern::Wildcard], 1)],
    );

    assert!(redundant_rows(&patterns).is_empty());
}

/// Intent: a guard function may take and return a pid or a reference, which
/// the guard evaluators carry in their own kind.
#[test]
fn a_guard_extern_may_carry_a_pid_and_a_reference() {
    use crate::fz_ir::{ExternReturn, ExternTy};
    use fz_runtime::any_value::ValueKind;
    let admitted = guard_extern(
        &[ExternTy::Opaque(ValueKind::PID), ExternTy::Opaque(ValueKind::REF)],
        ExternReturn::Scalar(ExternTy::Opaque(ValueKind::PID)),
        false,
    );
    assert!(admitted.is_ok(), "expected the extern to be admitted, got {admitted:?}");
}
