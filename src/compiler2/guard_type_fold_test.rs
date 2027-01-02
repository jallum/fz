//! A spec-form predicate in a guard and the is_* guard it stands for are one
//! dispatch row.
//!
//! Fixture 00651 spells the same clause both ways. These tests read the
//! entry plans and the settled return types the fixture produces.

use super::drive_harness::{Drive, EntryDispatchCapture, Settled, latest_entry_dispatch};
use super::{FunctionId, Ty};
use crate::dispatch_matrix::pattern::PatternDispatchPlan;
use crate::dispatch_matrix::{DispatchNode, Region};
use std::rc::Rc;

const FIXTURE: u32 = 651;

struct Planned {
    settled: Settled,
    plans: EntryDispatchCapture,
}

fn planned() -> Planned {
    planned_from(FIXTURE)
}

fn planned_from(fixture: u32) -> Planned {
    let drive = Drive::fixture(fixture);
    let plans = EntryDispatchCapture::new();
    plans.install(drive.telemetry());
    Planned {
        settled: drive.settle(),
        plans,
    }
}

impl Planned {
    fn plan(&self, name: &str, arity: u64) -> Rc<PatternDispatchPlan<Ty>> {
        latest_entry_dispatch(&self.plans, self.settled.function(name, arity))
    }

    fn function(&self, name: &str, arity: u64) -> FunctionId {
        self.settled.function(name, arity)
    }
}

fn has_region(plan: &PatternDispatchPlan<Ty>, wanted: impl Fn(&Region<Ty>) -> bool) -> bool {
    plan.graph.nodes.iter().any(|node| {
        matches!(
            node,
            DispatchNode::Test { predicate, .. } if wanted(&predicate.region)
        )
    })
}

fn type_question_count(plan: &PatternDispatchPlan<Ty>) -> usize {
    plan.graph
        .nodes
        .iter()
        .filter(|node| {
            matches!(
                node,
                DispatchNode::Test {
                    predicate,
                    ..
                } if matches!(predicate.region, Region::Type(_))
            )
        })
        .count()
}

fn assert_same_row(planned: &Planned, reference: (&str, u64), spelled: &[(&str, u64)]) {
    let expected = planned.plan(reference.0, reference.1);
    assert!(expected.guards.is_empty(), "{} asks only type questions", reference.0);
    for (name, arity) in spelled {
        let plan = planned.plan(name, *arity);
        assert_eq!(
            plan.graph, expected.graph,
            "{name}/{arity} asks exactly what {}/{} asks",
            reference.0, reference.1
        );
        assert!(plan.guards.is_empty(), "{name}/{arity} keeps no guard");
    }
}

#[test]
fn every_spelling_of_an_integer_test_builds_the_row_is_integer_builds() {
    assert_same_row(
        &planned(),
        ("guarded", 1),
        &[("user_guarded", 1), ("qualified", 1), ("doubled", 1)],
    );
}

#[test]
fn a_helper_over_two_parameters_builds_the_row_an_and_chain_builds() {
    assert_same_row(&planned(), ("pair_anded", 2), &[("pair_guarded", 2)]);
}

#[test]
fn a_helper_over_boolean_and_one_over_nil_build_the_rows_is_boolean_and_is_nil_build() {
    let planned = planned();
    assert_same_row(&planned, ("boolean_guarded", 1), &[("boolean_by_spec", 1)]);
    assert_same_row(&planned, ("nil_guarded", 1), &[("nil_by_spec", 1)]);
}

#[test]
fn a_size_comparison_beside_a_type_test_is_one_more_question_and_no_guard() {
    let plan = planned().plan("partial", 1);

    assert_eq!(type_question_count(&plan), 1, "is_map(m) is a type question");
    assert!(
        has_region(&plan, |region| matches!(region, Region::MapSize(0))),
        "map_size(m) == 0 asks the map whether it has no entries"
    );
    assert!(plan.guards.is_empty(), "nothing is left of the guard");
}

#[test]
fn a_negated_type_test_is_the_question_for_the_complement_type_and_no_guard() {
    let plan = planned().plan("negated", 1);

    assert!(plan.guards.is_empty(), "not is_integer(x) keeps no guard");
    assert_eq!(type_question_count(&plan), 1, "the complement of integer is asked");
}

#[test]
fn an_or_of_type_tests_is_one_type_question_over_their_union() {
    let plan = planned().plan("either", 1);

    assert!(plan.guards.is_empty(), "is_integer(x) or is_binary(x) keeps no guard");
    assert_eq!(
        type_question_count(&plan),
        1,
        "x is asked once, whether it is an integer or a binary"
    );
}

/// `elem/2` answers only for a tuple and fails the guard for anything else,
/// so `is_integer(elem(t, 0))` holds only when `t` is a tuple. The row asks
/// that of `t` before the guard, and the guard itself is left whole.
#[test]
fn a_guard_sure_to_call_a_function_asks_the_type_the_function_answers_for() {
    let plan = planned().plan("projected", 1);

    assert_eq!(plan.guards.len(), 1, "is_integer(elem(t, 0)) stays the guard");
    assert_eq!(type_question_count(&plan), 1, "t is asked to be a tuple");
}

#[test]
fn a_spec_form_predicate_narrows_the_body_as_is_integer_does() {
    let planned = planned();
    let by_spec = planned.function("narrow_by_spec", 1);
    let guarded = planned.function("narrow_guarded", 1);
    let settled = &planned.settled;
    let return_of = |function| {
        settled
            .return_types()
            .last_for_function(settled.root(), function)
            .return_ty
    };
    let (by_spec_ty, guarded_ty) = (return_of(by_spec), return_of(guarded));

    assert!(
        settled.compiler().types_equivalent_for_test(by_spec_ty, guarded_ty),
        "narrow_by_spec returns {}, narrow_guarded returns {}",
        settled.compiler().display_ty_for_test(by_spec_ty),
        settled.compiler().display_ty_for_test(guarded_ty),
    );
}

#[test]
fn a_negated_or_of_two_type_tests_is_the_complement_of_their_union() {
    let plan = planned_from(1897).plan("shape", 1);

    assert!(
        plan.guards.is_empty(),
        "is_list(x) or is_map(x) is one type question, and not of it is its complement"
    );
    assert_eq!(
        type_question_count(&plan),
        1,
        "x is asked once, whether it is neither a list nor a map"
    );
}

#[test]
fn a_negated_and_of_two_tests_stays_the_one_guard() {
    let plan = planned_from(1897).plan("unless_both", 2);

    assert_eq!(
        plan.guards.len(),
        1,
        "not (is_integer(x) and is_atom(y)) is two complements, which is more ways than a row keeps"
    );
    assert_eq!(
        plan.source_matrix.arms.len(),
        2,
        "one arm for the first clause and one for the fallback"
    );
    assert_eq!(plan.source_matrix.outcomes.len(), 2);
}

#[test]
fn a_negated_conjunction_with_a_comparison_stays_the_one_guard() {
    let plan = planned_from(1896).plan("check", 1);

    assert_eq!(
        plan.guards.len(),
        1,
        "the comparison has no complement, so not (..) stays whole"
    );
    assert_eq!(type_question_count(&plan), 0, "no type question is lifted");
}

/// Helpers whose clauses ask an atom literal, a cons cell and a function's
/// arity, each negated in a guard.
const NEGATIONS: &str = r#"
def ok?(:ok), do: true
def ok?(_), do: false

def nonempty?([_ | _]), do: true
def nonempty?(_), do: false

def not_ok(x) when not ok?(x), do: :other
def not_ok(_), do: :ok

def empty_or_other(l) when not nonempty?(l), do: :not_cons
def empty_or_other(_), do: :cons

def not_pair_fun(f) when not is_function(f, 2), do: :other
def not_pair_fun(_), do: :pair

def main() do
  {not_ok(:ok), not_ok(1), empty_or_other([]), empty_or_other([1]),
   not_pair_fun(fn a, _ -> a end), not_pair_fun(1)}
end
"#;

fn planned_negations() -> Planned {
    let drive = Drive::source("negations.fz", NEGATIONS);
    let plans = EntryDispatchCapture::new();
    plans.install(drive.telemetry());
    Planned {
        settled: drive.settle(),
        plans,
    }
}

/// A run-time type test can ask for every value but one atom, every value but
/// a non-empty list, and every value but the functions of two arguments, so
/// `not` of an equality with an atom, of a cons test and of a function's
/// arity is the one type question of the complement.
#[test]
fn a_negated_atom_equality_cons_or_arity_test_is_the_question_for_the_complement_type_and_no_guard() {
    let planned = planned_negations();
    for name in ["not_ok", "empty_or_other", "not_pair_fun"] {
        let plan = planned.plan(name, 1);
        assert!(plan.guards.is_empty(), "{name}/1 keeps no guard");
        assert_eq!(type_question_count(&plan), 1, "{name}/1 asks the complement type");
    }
}
