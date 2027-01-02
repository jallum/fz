//! A guard `or` whose every side asks one subject a question that holds of
//! exactly a type is one type question over the union of those types, as
//! Elixir's type checker reads it: the edge that passed has the union, and
//! the edge after it has the subject without the union. So `x in [:a, :b]`,
//! which expands to `x === :a or x === :b`, narrows. Each test passes a
//! caller's union through such a guard into helpers and reads the rows the
//! helpers are keyed at, which is where the proof shows.

use super::drive_harness::{Drive, Settled};

/// `pick/1` returns `:a | :b | :c | int | float`; each `f*` clause pair splits
/// it by one guard and passes the subject to a helper per edge.
fn settled() -> Settled {
    Drive::source(
        "guard_union.fz",
        r#"defmodule Main do
  def pick(0), do: :a
  def pick(1), do: :b
  def pick(2), do: :c
  def pick(3), do: 1.0
  def pick(n), do: n

  def member(x) when x in [:a, :b], do: member_hit(x)
  def member(x), do: member_miss(x)

  def number(x) when is_integer(x) or is_float(x), do: number_hit(x)
  def number(x), do: number_miss(x)

  def mixed(x) when x === :a or is_integer(x), do: mixed_hit(x)
  def mixed(x), do: mixed_miss(x)

  def not_member(x) when x not in [:a, :b], do: not_member_hit(x)
  def not_member(x), do: not_member_miss(x)

  def member_hit(x), do: x
  def member_miss(x), do: x
  def number_hit(x), do: x
  def number_miss(x), do: x
  def mixed_hit(x), do: x
  def mixed_miss(x), do: x
  def not_member_hit(x), do: x
  def not_member_miss(x), do: x

  # Each helper is handed its own value. Handed one value, the first call
  # would decide the later ones and key each helper once per branch.
  def main() do
    n = length(System.argv())
    {member(pick(n)), number(pick(n)), mixed(pick(n)), not_member(pick(n))}
  end
end

def main(), do: Main.main()
"#,
    )
    .settle()
}

#[test]
fn membership_in_a_list_of_atoms_proves_their_union_and_removes_it_on_the_miss_edge() {
    let settled = settled();
    settled.assert_keyed_only_at(&["member_hit"], ":a | :b", "x in [:a, :b] passes only :a and :b");
    settled.assert_keyed_only_at(
        &["member_miss"],
        "int | float | :c",
        "a value that is neither :a nor :b is :c or a number",
    );
}

#[test]
fn an_or_of_two_type_tests_proves_the_union_of_their_types() {
    let settled = settled();
    settled.assert_keyed_only_at(
        &["number_hit"],
        "int | float",
        "is_integer(x) or is_float(x) passes the numbers",
    );
    settled.assert_keyed_only_at(&["number_miss"], ":a | :b | :c", "a value that is no number is an atom");
}

#[test]
fn an_or_of_an_atom_equality_and_a_type_test_proves_their_union() {
    let settled = settled();
    settled.assert_keyed_only_at(
        &["mixed_hit"],
        "int | :a",
        "x === :a or is_integer(x) passes :a and the integers",
    );
    settled.assert_keyed_only_at(
        &["mixed_miss"],
        "float | :b | :c",
        "a value that is neither :a nor an integer is a float, :b or :c",
    );
}

#[test]
fn membership_negated_is_the_complement_of_the_union() {
    let settled = settled();
    settled.assert_keyed_only_at(
        &["not_member_hit"],
        "int | float | :c",
        "x not in [:a, :b] passes every value but :a and :b",
    );
    settled.assert_keyed_only_at(&["not_member_miss"], ":a | :b", "only :a and :b fail x not in [:a, :b]");
}
