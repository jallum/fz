//! An equality question proves its subject equal to a value: a literal, a
//! pinned variable or a subject the pattern bound before. On the edge that
//! matches, the subject has the type the two share; on the edge that does
//! not, it loses the value only when the value's type is one atom. Each test
//! passes a caller's union through such a pattern into helpers and reads the
//! rows the helpers are keyed at, which is where the proof shows.

use super::drive_harness::Drive;

#[test]
fn a_subject_that_matches_a_pin_of_one_atom_is_that_atom() {
    let settled = Drive::fixture(2482).settle();
    settled.assert_keyed_only_at(
        &["hit"],
        ":a",
        "the caller passes :a | :b and the pin holds :a, so only :a matches",
    );
}

#[test]
fn a_subject_that_does_not_match_a_pin_of_one_atom_is_not_that_atom() {
    let settled = Drive::fixture(2482).settle();
    settled.assert_keyed_only_at(
        &["miss"],
        ":b",
        "the caller passes :a | :b and the pin holds :a, so every value that does not match is :b",
    );
}

#[test]
fn a_subject_that_matches_a_pin_of_any_integer_is_an_integer() {
    let settled = Drive::fixture(2482).settle();
    settled.assert_keyed_only_at(
        &["hit_int"],
        "int",
        "the caller passes int | :c and the pin holds an int, so only an int matches",
    );
}

#[test]
fn a_subject_that_does_not_match_a_pin_of_any_integer_may_still_be_any_integer() {
    let settled = Drive::fixture(2482).settle();
    settled.assert_keyed_only_at(
        &["miss_int"],
        "int | :c",
        "an integer other than the pinned one does not match, so the edge that does not match keeps every integer",
    );
}

#[test]
fn a_variable_repeated_across_two_inputs_has_the_type_both_inputs_share() {
    let settled = Drive::fixture(2483).settle();
    settled.assert_keyed_only_at(
        &["g_first", "g_second"],
        "int",
        "first/2 and second/2 take (int | :c, int) and (int, int | :c) with x in both positions, so x is an int \
         whichever position binds it",
    );
}

#[test]
fn a_variable_repeated_in_tuples_of_different_depths_has_the_type_both_positions_share() {
    let settled = Drive::fixture(2483).settle();
    settled.assert_keyed_only_at(
        &["g_nested"],
        "int",
        "nested/1 takes {int | :c, {int}} and matches {x, {x}}, so x is an int",
    );
}

#[test]
fn a_variable_repeated_in_a_list_has_the_type_both_elements_share() {
    let settled = Drive::source(
        "repeated_list_element.fz",
        r#"defmodule Main do
  def pick_num(0), do: 1
  def pick_num(_), do: :c

  def listed([x, x]), do: g_listed(x)
  def listed(_), do: :no

  def g_listed(x), do: x

  def main() do
    n = length(System.argv())
    listed([pick_num(n), 1])
  end
end

def main(), do: Main.main()
"#,
    )
    .settle();
    settled.assert_keyed_only_at(
        &["g_listed"],
        "int",
        "listed/1 takes [int | :c, int] and matches [x, x], so x is an int",
    );
}

#[test]
fn a_map_whose_two_values_cannot_be_equal_does_not_match_a_variable_repeated_in_it() {
    let settled = Drive::source(
        "repeated_map_value.fz",
        r#"defmodule Main do
  def build(n), do: %{a: n, b: :c}

  def valued(%{a: x, b: x}), do: g_valued(x)
  def valued(_), do: :no

  def g_valued(x), do: x

  def main() do
    n = length(System.argv())
    valued(build(n))
  end
end

def main(), do: Main.main()
"#,
    )
    .settle();
    assert!(
        settled.rows_keyed_at("g_valued").is_empty(),
        "valued/1 takes %{{a: int, b: :c}}, whose values are never equal, so the clause that binds x is never entered; g_valued/1 is keyed at {:?}",
        settled.rows_keyed_at("g_valued"),
    );
}
