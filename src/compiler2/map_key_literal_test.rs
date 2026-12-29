//! A literal key in a map pattern names the same key whatever the literal is:
//! an atom, `nil`, `true`, `false` or an integer. The value bound under it is
//! what the map's type stores under that key. Each test compiles a program
//! whose `probe/1` binds `v` under one key of a map typed by `@spec` and reads
//! back the return type `probe/1` settles to.

use super::Ty;
use super::drive_harness::Drive;
use super::types::Types;

fn binds_under_key(key: &str, spec_entry: &str, expected: impl FnOnce(&mut Types) -> Ty, intent: &str) {
    let source = format!(
        "defmodule Main do\n  @spec the_map() :: %{{{spec_entry}}}\n  def the_map(), do: %{{{key} => 1}}\n  def probe(%{{{key} => v}}), do: v\nend\ndef main(), do: Main.probe(Main.the_map())\n"
    );
    let mut settled = Drive::source("map_key_literal.fz", &source).settle();
    let function = settled.functions().id_in_module("Main", "probe", 1);
    let actual = settled
        .return_types()
        .last_for_function(settled.root(), function)
        .return_ty;
    let expected = expected(settled.compiler_mut().types_mut_for_test());
    assert!(
        settled.compiler().types_equivalent_for_test(actual, expected),
        "{intent}: probe/1 settles to `{}`, expected `{}`",
        settled.compiler().display_ty_for_test(actual),
        settled.compiler().display_ty_for_test(expected),
    );
}

fn int(types: &mut Types) -> Ty {
    types.int()
}

#[test]
fn a_value_bound_under_an_atom_key_has_the_type_stored_under_it() {
    binds_under_key(":ok", "ok: integer", int, "atom key");
}

#[test]
fn a_value_bound_under_a_nil_key_has_the_type_stored_under_it() {
    binds_under_key("nil", "nil => integer", int, "nil key");
}

#[test]
fn a_value_bound_under_a_true_key_has_the_type_stored_under_it() {
    binds_under_key("true", "true => integer", int, "true key");
}

#[test]
fn a_value_bound_under_a_false_key_has_the_type_stored_under_it() {
    binds_under_key("false", "false => integer", int, "false key");
}

#[test]
fn a_value_bound_under_an_integer_key_has_the_type_stored_under_it() {
    binds_under_key("1", "1 => integer", int, "integer key");
}
