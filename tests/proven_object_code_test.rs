//! What the compiler emits to read a value a test has proven is a heap
//! object. A value of unknown type is held as the word a container stores for
//! it and its kind. Only a number has to be boxed to be given a reference, so
//! once a test has passed that only a tuple passes, the tuple's reference is
//! its kind over its word and no call is made to ask the runtime for one.
//! A test that only a tuple of one arity passes also proves where its fields
//! are, so each field is read at a fixed offset: the header is not read again
//! for the arity, and the runtime is not asked for the size of a tuple too
//! large for its header to hold.
//! Both programs take a tuple apart that arrived as a message, which is a
//! value the compiler knows nothing of.

use std::fs::{read_to_string, write};
use std::process::Command;
mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

const RECEIVE: &str = r#"defmodule Main do
  def loop(0, _tag, acc), do: acc
  def loop(n, tag, acc) do
    send(self(), {tag, {n, acc}})
    receive do
      {^tag, {a, b} = pair} when a > 0 -> loop(n - 1, tag, a + b + tuple_size(pair) - 2)
      {:other, _} -> :other
    end
  end

  def main() do
    [a] = System.argv()
    IO.inspect(loop(3, String.to_atom(a), 0))
  end
end
Main.main()
"#;

const CASE: &str = r#"defmodule Main do
  def next() do
    receive do
      x -> x
    end
  end

  def drain(0, acc), do: acc
  def drain(n, acc) do
    send(self(), {:ok, n})
    case next() do
      {:ok, m} -> drain(n - 1, acc + m)
      {:error, _} -> drain(n - 1, acc)
      _ -> -1
    end
  end

  def main(), do: IO.inspect(drain(3, 0))
end
Main.main()
"#;

fn dump_of(name: &str, program: &str, expected: &str) -> String {
    let source = ScratchPath::new(name, ".fz");
    let clif = ScratchPath::new(name, ".clif");
    write(&source, program).expect("write the program");
    let ran = Command::new(FZ2_BIN)
        .arg("run")
        .arg("--dump")
        .arg(format!("clif={}", clif.display()))
        .arg(&*source)
        .arg("go")
        .output()
        .expect("run fz2");
    assert!(
        ran.status.success(),
        "fz2 run failed: {}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), expected);
    read_to_string(&clif).expect("the clif dump")
}

/// Every function of the dump whose name `is_wanted` admits: its name, and
/// its CLIF with the names of the functions it calls.
fn functions(dump: &str, is_wanted: impl Fn(&str) -> bool) -> Vec<(&str, &str)> {
    let found: Vec<_> = dump
        .split("\n; fn ")
        .filter_map(|function| {
            let name = function.trim_start_matches("; fn ").split(" (").next()?;
            is_wanted(name).then_some((name, function))
        })
        .collect();
    assert!(!found.is_empty(), "the dump holds none of the functions the test reads");
    found
}

fn assert_asks_for_no_reference(functions: Vec<(&str, &str)>) {
    for (name, clif) in functions {
        assert!(
            !clif.contains("= fz_refuse_number_ref"),
            "{name} asks the runtime for the reference of a value it has proven is a tuple:\n{clif}"
        );
    }
}

/// A field read that does not know the arity takes it from the header, where
/// the count `8191` says the tuple is too large for the header to hold it and
/// the runtime has to be asked.
fn asks_for_no_arity(functions: Vec<(&str, &str)>) {
    for (name, clif) in functions {
        assert!(
            !clif.contains("= fz_tuple_size"),
            "{name} asks the runtime for the arity of a tuple whose arity it has tested:\n{clif}"
        );
        assert!(
            !clif.contains("iconst.i64 8191"),
            "{name} reads the arity out of the header of a tuple whose arity it has tested:\n{clif}"
        );
    }
}

/// A receive's matcher tests the message for a two-element tuple, then reads
/// both fields, and the second field the same way.
#[test]
fn a_matcher_reads_the_tuple_it_proved_without_asking_for_its_reference() {
    let dump = dump_of("proven_object_receive", RECEIVE, "6");
    assert_asks_for_no_reference(functions(&dump, |name| name.starts_with("receive_matcher_")));
}

/// A `case` over a message makes the same test and the same reads in the body
/// that resumes with the message.
#[test]
fn a_case_reads_the_tuple_it_proved_without_asking_for_its_reference() {
    let dump = dump_of("proven_object_case", CASE, "6");
    assert_asks_for_no_reference(functions(&dump, |name| {
        name.starts_with("drain__e") && name.contains("__resume_")
    }));
}

/// The matcher's test for a two-element tuple is the only time it needs the
/// tuple's header.
#[test]
fn a_matcher_reads_the_fields_of_a_tuple_whose_arity_it_tested_at_fixed_offsets() {
    let dump = dump_of("tested_arity_receive", RECEIVE, "6");
    asks_for_no_arity(functions(&dump, |name| name.starts_with("receive_matcher_")));
}

/// A `case` over a message reads the fields the same way.
#[test]
fn a_case_reads_the_fields_of_a_tuple_whose_arity_it_tested_at_fixed_offsets() {
    let dump = dump_of("tested_arity_case", CASE, "6");
    asks_for_no_arity(functions(&dump, |name| {
        name.starts_with("drain__e") && name.contains("__resume_")
    }));
}

/// The receive's projector reads `a` and `b` out of `pair` once the message
/// is the receiver's own. It runs only for the clause the matcher chose, and
/// every way to that clause tested `pair` for a two-element tuple.
#[test]
fn a_projector_reads_the_fields_of_a_tuple_its_matcher_tested_at_fixed_offsets() {
    let dump = dump_of("tested_arity_projector", RECEIVE, "6");
    asks_for_no_arity(functions(&dump, |name| name.starts_with("receive_projector_")));
}

/// A ref is the kind shifted over the word. A function that only reads the
/// fields of a tuple it holds as a stored word and kind never shifts a kind:
/// the word already holds the address the reads need.
fn builds_no_reference(functions: Vec<(&str, &str)>) {
    for (name, clif) in functions {
        assert!(
            !clif.contains(" = ishl"),
            "{name} builds the reference of a tuple it only reads the fields of:\n{clif}"
        );
    }
}

/// The matcher tests the message's layout and reads its two fields, all at
/// the address in the message's stored word.
#[test]
fn a_matcher_reads_a_proven_tuple_at_the_address_in_its_stored_word() {
    let dump = dump_of("stored_word_receive", RECEIVE, "6");
    builds_no_reference(functions(&dump, |name| name.starts_with("receive_matcher_")));
}

/// The projector reads `a` and `b` the same way.
#[test]
fn a_projector_reads_a_proven_tuple_at_the_address_in_its_stored_word() {
    let dump = dump_of("stored_word_projector", RECEIVE, "6");
    builds_no_reference(functions(&dump, |name| name.starts_with("receive_projector_")));
}
