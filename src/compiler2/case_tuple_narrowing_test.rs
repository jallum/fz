//! A `case` on a tuple literal narrows the values the tuple was built from,
//! as Elixir's type checker does: the subject `{x, y}` is checked against
//! each clause's pattern item by item, so a clause body sees `x` and `y` as
//! what that clause's pattern, and the patterns before it, leave them. Each
//! test reads the rows fixture 02531's helpers are keyed at, where the
//! narrowing shows.

use super::drive_harness::{Drive, Settled};

/// `x` is `:ok | int` and `y` is `binary | :e` in every case of fixture
/// 02531.
fn settled() -> Settled {
    Drive::fixture(2531).settle()
}

fn assert_keyed_only_at(settled: &Settled, helper: &str, arity: u64, expected: &str, intent: &str) {
    assert_eq!(
        settled.rows_of_arity_keyed_at(helper, arity),
        std::collections::BTreeSet::from([expected.to_string()]),
        "{intent}"
    );
}

#[test]
fn each_clause_of_a_case_on_a_tuple_literal_sees_its_items_as_the_clauses_leave_them() {
    let settled = settled();
    assert_keyed_only_at(&settled, "g", 1, ":ok", "{:ok, _} matches only when x is :ok");
    assert_keyed_only_at(
        &settled,
        "h",
        2,
        "int, :e",
        "{_, :e} after {:ok, _} matches when x is not :ok and y is :e",
    );
    assert_keyed_only_at(
        &settled,
        "k",
        2,
        "int, binary",
        "a value past {:ok, _} and {_, :e} has an integer x and a binary y",
    );
}

#[test]
fn a_guard_on_an_item_of_a_case_tuple_literal_narrows_the_value_it_was_built_from() {
    let settled = settled();
    assert_keyed_only_at(
        &settled,
        "integer_first",
        2,
        "int, binary | :e",
        "{p, q} when is_integer(p) binds p to x, so x is an integer in the clause",
    );
    assert_keyed_only_at(
        &settled,
        "other_first",
        1,
        ":ok",
        "a value whose first item fails is_integer has x as :ok, the rest of :ok | int",
    );
}
