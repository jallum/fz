use super::*;
use crate::ast::{BinOp, Expr, Pattern, Spanned, UnOp, Var};
use crate::compiler2::dispatch::SourcePatternResolver;
use crate::compiler2::{Namespace, Ty, Types, World};
use crate::dispatch_matrix::pattern::{
    PatternDispatchError, PatternSubjectRef, pattern_dispatch_from_source, pattern_dispatch_from_source_with_resolver,
};
use crate::dispatch_matrix::{ArmTarget, DispatchNode, OutcomeId};

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::dummy(node)
}

fn row(patterns: Vec<Pattern>, body_id: PatternBodyId) -> PatternRow<Ty> {
    PatternRow {
        patterns: patterns.into_iter().map(sp).collect(),
        preconditions: Vec::new(),
        guard: None,
        target: RowTarget::Body(body_id),
    }
}

/// A row whose guard only the running program can answer.
fn row_with_guard(patterns: Vec<Pattern>, body_id: PatternBodyId) -> PatternRow<Ty> {
    row_with_guard_expr(patterns, body_id, Expr::Var(Var::user("flag")))
}

fn row_with_guard_expr(patterns: Vec<Pattern>, body_id: PatternBodyId, guard: Expr) -> PatternRow<Ty> {
    PatternRow {
        patterns: patterns.into_iter().map(sp).collect(),
        preconditions: Vec::new(),
        guard: Some(sp(guard)),
        target: RowTarget::Body(body_id),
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

fn redundant_positions(patterns: &SourcePatternRows<Ty>) -> Vec<usize> {
    redundant_rows(patterns).into_iter().map(|row| row.row).collect()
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

/// A redundant row and the earlier row that completes its coverage are named
/// by their positions, which is how a caller finds their spans, even when
/// body ids are not row positions.
#[test]
fn a_redundant_row_with_sparse_body_ids_is_named_by_its_position() {
    let patterns = SourcePatternRows::lexical(1, vec![row(vec![Pattern::Wildcard], 4), row(vec![Pattern::Int(42)], 9)]);

    assert_eq!(
        redundant_rows(&patterns),
        vec![RedundantRow {
            row: 1,
            covered_by: 0,
            cover_always_matches: true
        }]
    );
}

fn miss_row(pattern: Pattern) -> PatternRow<Ty> {
    PatternRow {
        patterns: vec![sp(pattern)],
        preconditions: Vec::new(),
        guard: None,
        target: RowTarget::Miss,
    }
}

/// The rows a `cond` clause is decided with: `nil` and `false` lead to the
/// miss, and `_` to the body.
fn truthiness_rows() -> SourcePatternRows<Ty> {
    SourcePatternRows::lexical(
        1,
        vec![
            miss_row(Pattern::Nil),
            miss_row(Pattern::Bool(false)),
            row(vec![Pattern::Wildcard], 0),
        ],
    )
}

/// A row that leads to the miss makes an arm and no outcome; its leaf is the
/// plan's one fail, the node a subject no row claims also reaches.
#[test]
fn a_row_that_leads_to_the_miss_ends_at_the_plans_fail() {
    let plan = pattern_dispatch_from_source(truthiness_rows()).expect("miss rows compile");

    let bodies: Vec<PatternBodyId> = plan.outcomes.iter().map(|outcome| outcome.body_id).collect();
    assert_eq!(bodies, vec![0], "only the body row has an outcome");
    let targets: Vec<_> = plan.source_matrix.arms.iter().map(|arm| arm.target).collect();
    assert_eq!(
        targets,
        vec![ArmTarget::Miss, ArmTarget::Miss, ArmTarget::Outcome(OutcomeId(0))],
        "one arm per row, in row order"
    );
    assert!(plan.can_fail(), "`nil` and `false` end the decision with no outcome");
    assert!(
        !plan
            .graph
            .nodes
            .iter()
            .any(|node| matches!(node, DispatchNode::Outcome { outcome, .. } if *outcome != OutcomeId(0))),
        "no outcome stands for the miss"
    );
}

/// Body ids need only increase among the rows that have one: a miss row
/// between two body rows does not break their order.
#[test]
fn miss_rows_take_no_part_in_body_order() {
    let patterns = SourcePatternRows::lexical(
        1,
        vec![
            row(vec![Pattern::Int(1)], 0),
            miss_row(Pattern::Int(2)),
            row(vec![Pattern::Wildcard], 1),
        ],
    );

    let plan = pattern_dispatch_from_source(patterns).expect("body ids increase among body rows");
    assert_eq!(plan.outcomes.len(), 2);
}

/// A miss row loses no body, so it is never redundant, and the `_` behind
/// the falsy rows still takes every truthy value, so it is not redundant
/// either.
#[test]
fn neither_a_miss_row_nor_the_row_behind_it_is_redundant() {
    assert!(redundant_rows(&truthiness_rows()).is_empty());
}

/// A body row every value of which an earlier miss row takes is redundant,
/// and the miss row is the row that covers it.
#[test]
fn a_miss_row_may_be_the_row_that_covers_a_redundant_one() {
    let patterns = SourcePatternRows::lexical(1, vec![miss_row(Pattern::Wildcard), row(vec![Pattern::Int(42)], 0)]);

    assert_eq!(
        redundant_rows(&patterns),
        vec![RedundantRow {
            row: 1,
            covered_by: 0,
            cover_always_matches: true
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
            row: 1,
            covered_by: 0,
            cover_always_matches: true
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

    assert!(
        !redundant_rows(&floats)[0].cover_always_matches,
        "the first 1.5 takes only what the second would"
    );
    assert_eq!(redundant_positions(&floats), vec![1]);
    assert_eq!(redundant_positions(&binaries), vec![1]);
}

/// A literal's type does not say which literal it is, so only the questions
/// themselves tell that the third clause asks what the first one asked.
#[test]
fn a_repeated_clause_is_redundant_past_a_clause_between() {
    let tagged = |tag: &str, value| Pattern::Tuple(vec![sp(Pattern::Atom(tag.to_string())), sp(value)]);
    let clauses: [[Pattern; 3]; 4] = [
        [Pattern::Int(1), Pattern::Int(2), Pattern::Int(1)],
        [
            Pattern::Binary(b"a".to_vec()),
            Pattern::Binary(b"b".to_vec()),
            Pattern::Binary(b"a".to_vec()),
        ],
        [
            tagged("a", Pattern::Int(1)),
            tagged("b", Pattern::Int(1)),
            tagged("a", Pattern::Int(1)),
        ],
        [
            tagged("a", Pattern::Int(1)),
            tagged("b", Pattern::Wildcard),
            tagged("a", Pattern::Int(1)),
        ],
    ];
    for patterns in clauses {
        let shown = format!("{patterns:?}");
        let rows = patterns
            .into_iter()
            .zip(0..)
            .map(|(pattern, body)| row(vec![pattern], body))
            .collect();
        let found = redundant_rows(&SourcePatternRows::lexical(1, rows));
        assert_eq!(
            found,
            vec![RedundantRow {
                row: 2,
                covered_by: 0,
                cover_always_matches: false
            }],
            "{shown}"
        );
    }
}

/// `{_, 1}` takes every value `{:a, 1}` would, though the two are written
/// differently and a clause stands between them.
#[test]
fn a_clause_that_asks_more_than_an_earlier_one_is_redundant() {
    let pair = |left, right| Pattern::Tuple(vec![sp(left), sp(right)]);
    let patterns = SourcePatternRows::lexical(
        1,
        vec![
            row(vec![pair(Pattern::Wildcard, Pattern::Int(1))], 0),
            row(vec![pair(Pattern::Atom("b".to_string()), Pattern::Int(2))], 1),
            row(vec![pair(Pattern::Atom("a".to_string()), Pattern::Int(1))], 2),
        ],
    );

    assert_eq!(redundant_positions(&patterns), vec![2]);
}

/// Each later clause leaves out or changes one question of the first, so a
/// value the first refused can still reach it.
#[test]
fn a_clause_that_asks_less_or_other_than_an_earlier_one_is_reached() {
    let pair = |left, right| Pattern::Tuple(vec![sp(left), sp(right)]);
    let patterns = SourcePatternRows::lexical(
        1,
        vec![
            row(vec![pair(Pattern::Int(1), Pattern::Int(1))], 0),
            row(vec![pair(Pattern::Int(1), Pattern::Int(2))], 1),
            row(vec![pair(Pattern::Int(2), Pattern::Int(1))], 2),
            row(vec![pair(Pattern::Int(1), Pattern::Wildcard)], 3),
            row(vec![pair(Pattern::Wildcard, Pattern::Int(1))], 4),
        ],
    );

    assert!(redundant_rows(&patterns).is_empty());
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

    assert_eq!(redundant_positions(&patterns), vec![2]);
    assert_eq!(redundant_rows(&patterns)[0].covered_by, 1);
}

fn either(left: Expr, right: Expr) -> Expr {
    Expr::BinOp(BinOp::Or, Box::new(sp(left)), Box::new(sp(right)))
}

/// A guard made of constants has one answer, so a clause whose guard is
/// `true` takes every value its patterns match, as it would with no guard.
#[test]
fn a_row_whose_guard_is_always_true_covers_the_rows_behind_it() {
    let always_true = [
        Expr::Bool(true),
        Expr::UnOp(UnOp::Not, Box::new(sp(Expr::Bool(false)))),
        either(Expr::Bool(true), Expr::Var(Var::user("flag"))),
    ];
    for guard in always_true {
        let shown = format!("{guard:?}");
        let patterns = SourcePatternRows::lexical(
            1,
            vec![
                row_with_guard_expr(vec![Pattern::Wildcard], 0, guard),
                row(vec![Pattern::Int(42)], 1),
            ],
        );
        assert_eq!(
            redundant_rows(&patterns),
            vec![RedundantRow {
                row: 1,
                covered_by: 0,
                cover_always_matches: true
            }],
            "{shown}"
        );
    }
}

/// No earlier row keeps a value from a row whose own guard is `false`, so no
/// earlier row is named as its cover, and it covers nothing itself.
#[test]
fn a_row_that_cannot_match_alone_is_covered_by_no_row_and_covers_none() {
    let patterns = SourcePatternRows::lexical(
        1,
        vec![
            row(vec![Pattern::Int(1)], 0),
            row_with_guard_expr(vec![Pattern::Wildcard], 1, Expr::Bool(false)),
            row(vec![Pattern::Int(2)], 2),
        ],
    );

    assert!(redundant_rows(&patterns).is_empty());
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
            row: 1,
            covered_by: 0,
            cover_always_matches: true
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
            target: RowTarget::Body(0),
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
            preconditions: vec![vec![(PatternSubjectRef::Input(1), types.int())]],
            guard: None,
            target: RowTarget::Body(0),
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
