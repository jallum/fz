//! A map literal's type holds the keys the literal writes and no other, so
//! what the program does with the map is typed from those keys alone.

use super::drive_harness::{Drive, Settled};
use super::{SelectedCallee, Ty};

fn return_of(settled: &Settled, name: &str) -> Ty {
    let function = settled.functions().id_in_module("Main", name, 0);
    settled
        .return_types()
        .last_for_function(settled.root(), function)
        .return_ty
}

#[test]
fn the_entries_of_a_map_literal_are_the_entries_it_writes() {
    let source = "defmodule Main do\n  def keys(), do: Map.keys(%{a: 1})\n  def entries(), do: Map.to_list(%{a: 1})\nend\ndef main(), do: {Main.keys(), Main.entries()}\n";
    let mut settled = Drive::source("map_literal_entries.fz", source).settle();
    let (keys, entries) = (return_of(&settled, "keys"), return_of(&settled, "entries"));
    let types = settled.compiler_mut().types_mut_for_test();
    let (a, int) = (types.atom_lit("a"), types.int());
    let pair = types.tuple(&[a, int]);
    let (list_of_a, list_of_pair) = (types.list(a), types.list(pair));

    assert!(types.is_equivalent(&keys, &list_of_a), "{}", types.display(&keys));
    assert!(
        types.is_equivalent(&entries, &list_of_pair),
        "{}",
        types.display(&entries)
    );
}

/// `key_error/0` of fixture 01151 rescues what `Map.fetch!(%{a: 1}, :b)`
/// raises and asks for its message. The literal has no `:b`, so the call never
/// returns, and what was rescued is one of the exceptions the program raises:
/// every argument `Exception.message/1` is sent names its module. An argument
/// that did not would have `message/1` of every module analysed for it.
#[test]
fn an_exception_rescued_from_a_fetch_a_literal_cannot_answer_names_its_module() {
    let settled = Drive::fixture(1151).settle();
    let key_error = settled.functions().id_in_module("Main", "key_error", 0);
    let message = settled.functions().id_in_module("Exception", "message", 1);
    let sent: Vec<Ty> = settled
        .callsites()
        .all()
        .iter()
        .filter(|call| call.key.activation.function == key_error)
        .flat_map(|call| &call.summary.targets)
        .filter(|target| target.callee == SelectedCallee::Function(message))
        .map(|target| target.surface_inputs[0])
        .collect();
    let unnamed: Vec<String> = sent
        .iter()
        .filter(|exception| settled.world().types().listed_structs(exception).is_none())
        .map(|exception| settled.compiler().display_ty_for_test(*exception))
        .collect();

    assert!(!sent.is_empty(), "key_error/0 calls Exception.message/1");
    assert!(unnamed.is_empty(), "key_error/0 sends {unnamed:?}");
}
