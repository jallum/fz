//! A struct the program builds holds exactly the keys its `defstruct`
//! declares: a literal `%S{..}` and an update of one are closed, so a question
//! about a key `S` does not declare is decided where the value is known to be
//! built. A `%S{}` the program *writes*, as a pattern or as a type, stays open:
//! at run time the pattern tests `__struct__` and the fields it names, so a
//! map that names `S` and grew a key or lost a field still matches it, and a
//! written type promises no more than a pattern can prove.
//!
//! Each test compiles one small program and reads back the return type one of
//! its functions settles to.

use super::Ty;
use super::drive_harness::Drive;
use super::types::Types;

const S: &str = "defmodule S do\n  defstruct a: 1, b: 2\nend\n";

/// The return type `Main.<name>/<arity>` settles to in `S` followed by `main`.
fn settles_to(main: &str, name: &str, arity: u64, expected: impl FnOnce(&mut Types) -> Ty, intent: &str) {
    let mut settled = Drive::source("struct_type.fz", &format!("{S}{main}")).settle();
    let function = settled.functions().id_in_module("Main", name, arity);
    let actual = settled
        .return_types()
        .last_for_function(settled.root(), function)
        .return_ty;
    let expected = expected(settled.compiler_mut().types_mut_for_test());
    assert!(
        settled.compiler().types_equivalent_for_test(actual, expected),
        "{intent}: {name}/{arity} settles to `{}`, expected `{}`",
        settled.compiler().display_ty_for_test(actual),
        settled.compiler().display_ty_for_test(expected),
    );
}

fn false_lit(types: &mut Types) -> Ty {
    types.bool_lit(false)
}

fn boolean(types: &mut Types) -> Ty {
    types.bool()
}

fn atom(name: &'static str) -> impl FnOnce(&mut Types) -> Ty {
    move |types| types.atom_lit(name)
}

/// The probes of one built value of `S`: whether it holds `:z`, and which arm
/// of a case on `%{z: _}` it takes.
fn probes_of(built: &str) -> String {
    format!(
        "defmodule Main do\n  def the_s(), do: {built}\n  def has_z(s), do: Map.has_key?(s, :z)\n  def arm(s) do\n    case s do\n      %{{z: _}} -> :has_z\n      _ -> :no_z\n    end\n  end\nend\ndef main(), do: {{Main.has_z(Main.the_s()), Main.arm(Main.the_s())}}\n"
    )
}

#[test]
fn a_struct_literal_holds_no_key_its_defstruct_does_not_declare() {
    let program = probes_of("%S{a: 3}");
    settles_to(&program, "has_z", 1, false_lit, "a built %S{} never holds :z");
    settles_to(
        &program,
        "arm",
        1,
        atom("no_z"),
        "a %{z: _} arm never takes a built %S{}",
    );
}

#[test]
fn an_update_of_a_built_struct_still_holds_only_the_declared_keys() {
    let program = probes_of("%{%S{a: 3} | b: 4}");
    settles_to(&program, "has_z", 1, false_lit, "an updated %S{} never holds :z");
    settles_to(
        &program,
        "arm",
        1,
        atom("no_z"),
        "a %{z: _} arm never takes an updated %S{}",
    );
}

/// A `%S{}` pattern tests `__struct__` alone, so a map that names `S` enters
/// its clause whether it holds every declared field, lacks one (a `%S{}` that
/// lost a field) or holds another key (one that grew a key).
#[test]
fn a_struct_pattern_takes_every_map_that_names_the_struct() {
    for (map, intent) in [
        ("%{__struct__: S}", "a map naming S and holding no field"),
        ("%{__struct__: S, b: 2}", "a map naming S that lacks a declared field"),
        (
            "%{__struct__: S, a: 1, b: 2, z: 3}",
            "a map naming S that holds another key",
        ),
    ] {
        let program = format!(
            "defmodule Main do\n  def kind(%S{{}}), do: :s\n  def kind(_), do: :other\n  def probe(), do: kind({map})\nend\ndef main(), do: Main.probe()\n"
        );
        settles_to(&program, "probe", 0, atom("s"), intent);
    }
}

/// A written `%S{}` parameter type admits what a `%S{}` pattern admits: a map
/// that names `S` and holds another key is a value of it, as in Elixir, and
/// passes through it holding that key, so the key question is answered.
#[test]
fn a_written_struct_parameter_type_admits_a_map_that_grew_a_key() {
    let program = "defmodule Main do\n  @spec f(%S{}) :: boolean\n  def f(s), do: Map.has_key?(s, :z)\n  def grown(), do: f(Map.put(%S{a: 1}, :z, 1))\n  def by_hand(), do: f(%{__struct__: S, a: 1, b: 2, z: 3})\nend\ndef main(), do: {Main.grown(), Main.by_hand()}\n";
    settles_to(
        program,
        "by_hand",
        0,
        atom("true"),
        "a hand-built map naming S that holds :z is a %S{} that holds :z",
    );
}

/// A value whose only type is a written `%S{}` return may hold a key `S` does
/// not declare: a pattern, the only proof such a type can rest on, proves no
/// less.
#[test]
fn a_written_struct_return_type_leaves_other_keys_unknown() {
    let program = "defmodule Main do\n  def via_msg(v) do\n    send(self(), v)\n    receive do\n      m -> m\n    end\n  end\n\n  @spec grown(integer) :: %S{}\n  def grown(n), do: via_msg(Map.put(%S{a: n}, :z, 1))\n  def has_z(n), do: Map.has_key?(grown(n), :z)\nend\ndef main(), do: Main.has_z(1)\n";
    settles_to(
        program,
        "has_z",
        1,
        boolean,
        "a %S{} written as a return type may hold :z",
    );
}

/// A value whose only type is a written `%S{}` return may lack a field `S`
/// declares: a pattern, the only proof such a type can rest on, tests none of
/// them. So whether it holds `:b` is asked at run time, by a literal key and
/// by a pinned one alike.
#[test]
fn a_written_struct_return_type_proves_no_field_it_does_not_write() {
    let program = "defmodule Main do\n  def via_msg(v) do\n    send(self(), v)\n    receive do\n      m -> m\n    end\n  end\n\n  @spec shrunk(integer) :: %S{}\n  def shrunk(n), do: via_msg(Map.delete(%S{a: n}, :b))\n  def has_b(n), do: Map.has_key?(shrunk(n), :b)\n  def arm(n) do\n    case shrunk(n) do\n      %{b: _} -> :has_b\n      _ -> :no_b\n    end\n  end\nend\ndef main(), do: {Main.has_b(1), Main.arm(1)}\n";
    settles_to(
        program,
        "has_b",
        1,
        boolean,
        "a %S{} written as a return type may lack :b",
    );
    settles_to(
        program,
        "arm",
        1,
        |types| {
            let has_b = types.atom_lit("has_b");
            let no_b = types.atom_lit("no_b");
            types.union(has_b, no_b)
        },
        "a %{b: _} arm may or may not take a written %S{} return",
    );
}
