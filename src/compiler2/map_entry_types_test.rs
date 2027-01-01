//! Reading a map in bulk hands the reader what the map's type holds: the keys
//! of `%{binary => integer}` are binaries and its values integers, through
//! `Map.keys`, `Map.values`, `Map.to_list` and through every `Enum` call and
//! `for` that walks a map. Each test compiles one small program whose `probe/1`
//! reads a typed map one way, and reads back the return type `probe/1` settles
//! to. One program per reading keeps one reader's closures from sharing an
//! activation with another's.

use super::Ty;
use super::drive_harness::Drive;
use super::types::Types;

/// A program whose `probe/1` is `body` applied to the map `map_fn` returns,
/// the map typed by `spec` (the literal in `map_fn` satisfies it).
fn program(spec: &str, literal: &str, body: &str) -> String {
    format!(
        "defmodule Main do\n  @spec the_map() :: {spec}\n  def the_map(), do: {literal}\n  def probe(m), do: {body}\nend\ndef main(), do: Main.probe(Main.the_map())\n"
    )
}

fn probe_returns(spec: &str, literal: &str, body: &str, expected: impl FnOnce(&mut Types) -> Ty, intent: &str) {
    let mut settled = Drive::source("map_entry_types.fz", &program(spec, literal, body)).settle();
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

const BY_BINARY: &str = "%{binary => integer}";
const BY_BINARY_LITERAL: &str = "%{\"a\" => 1, \"b\" => 2}";

/// A map that arrives in a message: only its spec says what it holds.
const RECEIVED: &str = "(receive do\n    m -> m\n  end)";

fn list_of_binary(types: &mut Types) -> Ty {
    let binary = types.str_t();
    types.list(binary)
}

fn list_of_int(types: &mut Types) -> Ty {
    let int = types.int();
    types.list(int)
}

fn list_of_binary_int_pairs(types: &mut Types) -> Ty {
    let (binary, int) = (types.str_t(), types.int());
    let pair = types.tuple(&[binary, int]);
    types.list(pair)
}

#[test]
fn the_keys_of_a_map_typed_by_binary_keys_are_binaries() {
    probe_returns(BY_BINARY, BY_BINARY_LITERAL, "Map.keys(m)", list_of_binary, "Map.keys");
}

#[test]
fn the_values_of_a_map_typed_by_binary_keys_are_the_values_type() {
    probe_returns(BY_BINARY, BY_BINARY_LITERAL, "Map.values(m)", list_of_int, "Map.values");
}

#[test]
fn the_entries_of_a_map_typed_by_binary_keys_pair_a_binary_with_an_integer() {
    probe_returns(
        BY_BINARY,
        BY_BINARY_LITERAL,
        "Map.to_list(m)",
        list_of_binary_int_pairs,
        "Map.to_list",
    );
}

#[test]
fn an_enum_closure_over_a_map_receives_a_key_and_a_value_of_the_maps_types() {
    probe_returns(
        BY_BINARY,
        BY_BINARY_LITERAL,
        "Enum.map(m, fn {k, _v} -> k end)",
        list_of_binary,
        "k in Enum.map",
    );
    probe_returns(
        BY_BINARY,
        BY_BINARY_LITERAL,
        "Enum.map(m, fn {_k, v} -> v end)",
        list_of_int,
        "v in Enum.map",
    );
}

#[test]
fn a_for_generator_over_a_map_binds_a_key_and_a_value_of_the_maps_types() {
    probe_returns(
        BY_BINARY,
        BY_BINARY_LITERAL,
        "for {k, _v} <- m, do: k",
        list_of_binary,
        "k in for",
    );
    probe_returns(
        BY_BINARY,
        BY_BINARY_LITERAL,
        "for {_k, v} <- m, do: v",
        list_of_int,
        "v in for",
    );
}

#[test]
fn a_map_whose_body_the_compiler_cannot_type_takes_the_types_its_spec_declares() {
    probe_returns(
        BY_BINARY,
        RECEIVED,
        "Map.to_list(m)",
        list_of_binary_int_pairs,
        "a map the spec types",
    );
}

#[test]
fn a_mixed_map_keeps_each_key_paired_with_its_own_value() {
    probe_returns(
        "%{required(:a) => integer, binary => float}",
        "%{:a => 7, \"x\" => 2.5}",
        "Map.to_list(m)",
        |types| {
            let (a, binary, int, float) = (types.atom_lit("a"), types.str_t(), types.int(), types.float());
            let (named, written) = (types.tuple(&[a, int]), types.tuple(&[binary, float]));
            let pair = types.union(named, written);
            types.list(pair)
        },
        "Map.to_list of %{required(:a) => integer, binary => float}",
    );
}

#[test]
fn a_map_known_only_to_be_a_map_has_keys_and_values_of_any_type() {
    let open = |types: &mut Types| {
        let any = types.any();
        types.list(any)
    };
    probe_returns("map", RECEIVED, "Map.keys(m)", open, "keys of an open map");
    probe_returns("map", RECEIVED, "Map.values(m)", open, "values of an open map");
}

fn list_of_any_pairs(types: &mut Types) -> Ty {
    let any = types.any();
    let pair = types.tuple(&[any, any]);
    types.list(pair)
}

/// Whatever is known of the map, its entries are a list of `{key, value}`
/// pairs: an open map's are `[{any, any}]`, never a bare `any`.
#[test]
fn the_entries_of_an_open_map_are_a_list_of_pairs() {
    probe_returns(
        "map",
        RECEIVED,
        "Map.to_list(m)",
        list_of_any_pairs,
        "entries of an open map",
    );
}

/// `[:__struct__ | :a | :b]`: the keys a built `%Pt{}` holds.
fn list_of_pt_keys(types: &mut Types) -> Ty {
    let keys = ["__struct__", "a", "b"].map(|key| types.atom_lit(key));
    let key = keys
        .into_iter()
        .reduce(|acc, key| types.union(acc, key))
        .expect("Pt holds keys");
    types.list(key)
}

/// `[int | Pt]`: the values a built `%Pt{a: 1, b: 2}` holds.
fn list_of_pt_values(types: &mut Types) -> Ty {
    let (int, pt) = (types.int(), types.atom_lit("Elixir.Pt"));
    let value = types.union(int, pt);
    types.list(value)
}

/// `[{:__struct__, Pt} | {:a | :b, int}]`: the entries of a built
/// `%Pt{a: 1, b: 2}`.
fn list_of_pt_entries(types: &mut Types) -> Ty {
    let (struct_key, pt) = (types.atom_lit("__struct__"), types.atom_lit("Elixir.Pt"));
    let module = types.tuple(&[struct_key, pt]);
    let (a, b, int) = (types.atom_lit("a"), types.atom_lit("b"), types.int());
    let field = types.union(a, b);
    let field = types.tuple(&[field, int]);
    let entry = types.union(module, field);
    types.list(entry)
}

/// A struct read as a map lists its keys, values and pairs as lists. A built
/// `%Pt{}` holds exactly the keys its defstruct declares, so each list holds
/// what those keys and their values are.
#[test]
fn a_struct_read_as_a_map_lists_its_parts_as_lists() {
    let program = |body: &str| {
        format!(
            "defmodule Pt do\n  defstruct [:a, :b]\nend\ndefmodule Main do\n  def the_map(), do: %Pt{{a: 1, b: 2}}\n  def probe(m), do: {body}\nend\ndef main(), do: Main.probe(Main.the_map())\n"
        )
    };
    for (body, expected, intent) in [
        (
            "Map.keys(m)",
            list_of_pt_keys as fn(&mut Types) -> Ty,
            "keys of a built struct",
        ),
        ("Map.values(m)", list_of_pt_values, "values of a built struct"),
        ("Map.to_list(m)", list_of_pt_entries, "entries of a built struct"),
    ] {
        let mut settled = Drive::source("map_entry_types.fz", &program(body)).settle();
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
}
