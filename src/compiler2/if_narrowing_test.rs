//! An `if` narrows each branch by its condition, as a guard does.
//!
//! Fixture 02270 draws its values from a list of integers and tuples, so the
//! functions it defines see the union; the tests read each function's settled
//! return type. Fixture 02277 holds the conditions that earn no test.

use super::drive_harness::{Drive, Settled};
use super::{LoweredBody, LoweredTail};

fn return_type_of(settled: &Settled, name: &str) -> String {
    let function = settled.function(name, 1);
    let ty = settled
        .return_types()
        .last_for_function(settled.root(), function)
        .return_ty;
    settled.compiler().display_ty_for_test(ty)
}

/// How many of the function's `if`s carry a test for analysis to narrow by.
fn tested_ifs(settled: &Settled, name: &str) -> usize {
    let LoweredBody::Clauses { entries, .. } = settled.lowered_body(settled.function(name, 1));
    entries
        .iter()
        .filter(|entry| matches!(entry.tail, LoweredTail::If { test: Some(_), .. }))
        .count()
}

#[test]
fn the_branch_that_tests_for_a_tuple_returns_the_tuple_and_the_other_returns_its_atom() {
    let settled = Drive::fixture(2270).settle();

    assert_eq!(return_type_of(&settled, "tuple_or_no"), ":no | {int}");
}

#[test]
fn a_branch_that_cannot_run_for_the_value_at_hand_does_not_make_the_function_ill_typed() {
    let settled = Drive::fixture(2271).settle();

    assert_eq!(return_type_of(&settled, "size_or_zero"), "int");
}

#[test]
fn an_if_on_a_type_test_of_a_name_carries_a_test_for_analysis() {
    let settled = Drive::fixture(2270).settle();

    for name in [
        "tuple_or_no",
        "first_or_self",
        "successor_or_first",
        "first_or_minus_one",
    ] {
        assert_eq!(tested_ifs(&settled, name), 1, "{name} narrows by its condition");
    }
}

#[test]
fn an_if_whose_condition_asks_no_type_of_a_name_carries_no_test() {
    let settled = Drive::fixture(2277).settle();

    assert_eq!(
        tested_ifs(&settled, "bigger_than_three"),
        0,
        "a comparison narrows nothing"
    );
}

#[test]
fn an_if_whose_condition_calls_what_a_guard_may_not_carries_no_test() {
    let settled = Drive::fixture(2277).settle();

    assert_eq!(tested_ifs(&settled, "classify"), 0, "noisy/1 is not a guard function");
}
