//! A guard that compares a variable with a constant asks the same equality
//! question a pattern of that constant asks, as Elixir's type checker reads
//! it: `x === c` (and `x == c` when `c` is no number) proves `x` has `c`'s
//! type, and when that type is one atom, a value that fails it is not `c`.
//! Each test passes a caller's union through such a guard into helpers and
//! reads the rows the helpers are keyed at, which is where the proof shows.

use super::drive_harness::{Drive, Settled};

/// `pick/1` returns `:a | :b | int`; each `f*` clause pair splits it by one
/// guard and passes the subject to a helper per edge.
fn settled() -> Settled {
    Drive::source(
        "guard_equality.fz",
        r#"defmodule Main do
  def pick(0), do: :a
  def pick(1), do: :b
  def pick(n), do: n

  def strict(x) when x === :a, do: strict_hit(x)
  def strict(x), do: strict_miss(x)

  def loose(x) when :a == x, do: loose_hit(x)
  def loose(x), do: loose_miss(x)

  def strict_int(x) when x === 3, do: strict_int_hit(x)
  def strict_int(x), do: strict_int_miss(x)

  def negated(x) when not (x === :a), do: negated_hit(x)
  def negated(x), do: negated_miss(x)

  def strict_hit(x), do: x
  def strict_miss(x), do: x
  def loose_hit(x), do: x
  def loose_miss(x), do: x
  def strict_int_hit(x), do: x
  def strict_int_miss(x), do: x
  def negated_hit(x), do: x
  def negated_miss(x), do: x

  # Each helper is handed its own value. Handed one value, the first call
  # would decide the later ones and key each helper once per branch.
  def main() do
    n = length(System.argv())
    {strict(pick(n)), loose(pick(n)), strict_int(pick(n)), negated(pick(n))}
  end
end

def main(), do: Main.main()
"#,
    )
    .settle()
}

#[test]
fn a_strict_equality_to_an_atom_proves_the_atom_on_its_hit_edge_and_removes_it_on_its_miss_edge() {
    let settled = settled();
    settled.assert_keyed_only_at(&["strict_hit"], ":a", "x === :a passes only :a");
    settled.assert_keyed_only_at(
        &["strict_miss"],
        "int | :b",
        "a value of :a | :b | int that is not :a is :b or an int",
    );
}

#[test]
fn a_loose_equality_to_an_atom_is_the_strict_one_whichever_side_the_atom_is_on() {
    let settled = settled();
    settled.assert_keyed_only_at(
        &["loose_hit"],
        ":a",
        ":a == x passes only :a, as no number equals an atom",
    );
    settled.assert_keyed_only_at(&["loose_miss"], "int | :b", "a value that is not :a is :b or an int");
}

#[test]
fn a_strict_equality_to_an_integer_proves_an_integer_and_keeps_every_type_on_its_miss_edge() {
    let settled = settled();
    settled.assert_keyed_only_at(&["strict_int_hit"], "int", "x === 3 passes only the integer 3");
    settled.assert_keyed_only_at(
        &["strict_int_miss"],
        "int | :a | :b",
        "an integer other than 3 fails x === 3, so the miss edge keeps every type",
    );
}

#[test]
fn not_of_a_strict_equality_to_an_atom_is_its_complement() {
    let settled = settled();
    settled.assert_keyed_only_at(&["negated_hit"], "int | :b", "not (x === :a) passes every value but :a");
    settled.assert_keyed_only_at(&["negated_miss"], ":a", "only :a fails not (x === :a)");
}
