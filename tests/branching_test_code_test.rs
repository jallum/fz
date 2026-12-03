//! What the compiler emits for a test whose answer only chooses between two
//! blocks: the test branches. Its answer is never made into a boolean that a
//! second test then reads, two conditions that must both hold are two
//! branches, and a test with a common way and a rare way branches from each
//! of them without the two meeting first.
//! The matcher of the receive below asks, of a message it knows nothing of,
//! whether its first field is the pinned atom and whether its second is
//! greater than zero.

use std::fs::{read_to_string, write};
use std::process::Command;
mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

const RECEIVE: &str = r#"defmodule Main do
  def loop(0, _tag, acc), do: acc
  def loop(n, tag, acc) do
    send(self(), {tag, n})
    receive do
      {^tag, m} when m > 0 -> loop(n - 1, tag, acc + m)
    end
  end

  def main() do
    [a] = System.argv()
    IO.inspect(loop(3, String.to_atom(a), 0))
  end
end
Main.main()
"#;

fn matcher() -> String {
    let source = ScratchPath::new("branching_test_receive", ".fz");
    let clif = ScratchPath::new("branching_test_receive", ".clif");
    write(&source, RECEIVE).expect("write the program");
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
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "6");
    let dump = read_to_string(&clif).expect("the clif dump");
    dump.split("\n; fn ")
        .find(|function| function.trim_start_matches("; fn ").starts_with("receive_matcher_"))
        .expect("the dump holds the matcher")
        .to_string()
}

/// The instruction that defines the value named `name` in `clif`.
fn definition<'a>(clif: &'a str, name: &str) -> Option<&'a str> {
    clif.lines()
        .filter_map(|line| line.trim().split_once(" = "))
        .find_map(|(defined, instruction)| (defined == name).then_some(instruction))
}

#[test]
fn a_guard_answer_is_not_made_a_boolean_to_be_tested_again() {
    let matcher = matcher();
    assert!(
        !matcher.contains("select"),
        "the matcher chooses between the atoms true and false:\n{matcher}"
    );
}

#[test]
fn the_ways_of_a_test_do_not_meet_before_they_branch() {
    let matcher = matcher();
    assert!(
        !matcher.contains(": i8"),
        "a block of the matcher takes a test's answer as a parameter:\n{matcher}"
    );
}

#[test]
fn two_conditions_that_must_both_hold_are_two_branches() {
    let matcher = matcher();
    let joined: Vec<_> = matcher
        .lines()
        .filter_map(|line| line.trim().split_once(" = band "))
        .filter(|(_, operands)| {
            operands
                .split([',', ' '])
                .filter_map(|operand| definition(&matcher, operand))
                .any(|operand| operand.starts_with("icmp"))
        })
        .collect();
    assert!(
        joined.is_empty(),
        "the matcher joins comparisons {joined:?}:\n{matcher}"
    );
}

/// What `clif` declares under `name`, such as `fn0` or `sig2`.
fn declaration<'a>(clif: &'a str, name: &str) -> &'a str {
    clif.lines()
        .filter_map(|line| line.trim().split_once(" = "))
        .find_map(|(declared, declaration)| (declared == name).then_some(declaration))
        .unwrap_or_else(|| panic!("`{name}` is declared"))
}

/// The signature of each call in `clif` that returns to it.
fn called_signatures(clif: &str) -> Vec<&str> {
    clif.lines()
        .filter(|line| !line.contains("return_call"))
        .filter_map(|line| line.split_once("call ")?.1.split('(').next())
        .map(|callee| {
            let signature = declaration(clif, callee)
                .split_whitespace()
                .last()
                .expect("a function's declaration names its signature");
            declaration(clif, signature)
        })
        .collect()
}

/// The matcher's one call is the ordering of a second field that is not an
/// integer, which the common message never reaches. It is made under the
/// convention that clobbers no register, so the common way through the
/// matcher saves and restores nothing for it.
#[test]
fn the_rare_ordering_call_clobbers_no_register() {
    let matcher = matcher();
    let signatures = called_signatures(&matcher);
    assert_eq!(signatures.len(), 1, "the matcher makes one call:\n{matcher}");
    assert!(
        signatures[0].ends_with("preserve_all"),
        "the call is made under `{}`:\n{matcher}",
        signatures[0]
    );
}

const MAP_KEY_PATTERN: &str = r#"defmodule Main do
  def f(%{"k" => v}), do: v
  def f(_), do: 0

  def main() do
    [a] = System.argv()
    IO.inspect(f(%{a => 7}))
  end
end
Main.main()
"#;

/// Whether a map holds a key is the kind its read answers: a miss is a
/// branch on that word. The test is not a call to the runtime's value
/// equality, which would compare two scalars the compiler already knows.
#[test]
fn a_map_pattern_key_is_tested_without_asking_the_runtime_for_equality() {
    let source = ScratchPath::new("branching_test_map_key", ".fz");
    let clif = ScratchPath::new("branching_test_map_key", ".clif");
    write(&source, MAP_KEY_PATTERN).expect("write the program");
    let ran = Command::new(FZ2_BIN)
        .arg("run")
        .arg("--dump")
        .arg(format!("clif={}", clif.display()))
        .arg(&*source)
        .arg("k")
        .output()
        .expect("run fz2");
    assert!(
        ran.status.success(),
        "fz2 run failed: {}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "7");
    let dump = read_to_string(&clif).expect("the clif dump");
    let calls: Vec<_> = dump.lines().filter(|line| line.contains("fz_value_eq_ref")).collect();
    assert!(calls.is_empty(), "the program asks the runtime for equality: {calls:?}");
}
