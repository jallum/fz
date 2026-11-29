//! A guard that does arithmetic over operands of mixed number lanes answers as
//! Elixir does, on the interpreter, the JIT and the AOT build.
//!
//! The programs are independent, so the test compiles them as one: each becomes
//! a module of a single source whose `main` calls every module's `main` in
//! table order, and each program prints exactly one line. The source is built
//! and run on each path once, not 296 times, and a line that differs from
//! Elixir's names its program.
//!
//! `tests/guard_matrix/programs.json` holds every generated program and the
//! list Elixir prints for it. Each program is an entry guard or a receive guard
//! over one arithmetic operator and one pair of operand kinds (integer, float,
//! `integer | float`, untyped, or a literal), evaluated at every value pair its
//! kinds allow. Elixir's answers are captured once, so this test needs no
//! Elixir. To regenerate the table, with `elixir` on PATH:
//!
//!     python3 tests/guard_matrix/generate.py tests/guard_matrix/programs.json

use std::fs;

#[path = "support/every_door.rs"]
mod every_door;
use every_door::on_every_door;

const TABLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/guard_matrix/programs.json");

struct Program {
    name: String,
    source: String,
    expected: String,
}

fn programs() -> Vec<Program> {
    let table = fs::read_to_string(TABLE).unwrap_or_else(|e| panic!("read {TABLE}: {e}"));
    let rows: serde_json::Value = serde_json::from_str(&table).expect("the table is JSON");
    rows.as_array()
        .expect("the table is a list of programs")
        .iter()
        .map(|row| {
            let field = |key: &str| {
                row[key]
                    .as_str()
                    .unwrap_or_else(|| panic!("a row has `{key}`"))
                    .to_string()
            };
            Program {
                name: field("name"),
                source: field("source"),
                expected: field("expected"),
            }
        })
        .collect()
}

/// `add_int_lit_int_entry` names the module `AddIntLitIntEntry` and
/// `neg_int_-_entry` names `NegIntEntry` (any other character is a word break), so a compile
/// diagnostic in the combined source names the program it is about.
fn module_name(program: &Program) -> String {
    program
        .name
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|word| !word.is_empty())
        .map(|word| {
            let mut letters = word.chars();
            letters
                .next()
                .map(|first| first.to_uppercase().chain(letters).collect::<String>())
                .unwrap_or_default()
        })
        .collect()
}

/// Every program as a module, and a `main` that runs them in order.
fn combined_source(programs: &[Program]) -> String {
    let modules: String = programs
        .iter()
        .map(|program| {
            let body: String = program.source.lines().map(|line| format!("  {line}\n")).collect();
            format!("defmodule {} do\n{body}end\n", module_name(program))
        })
        .collect();
    let calls: String = programs
        .iter()
        .map(|program| format!("  {}.main()\n", module_name(program)))
        .collect();
    format!("{modules}def main() do\n{calls}end\n")
}

/// The programs whose line differs from Elixir's, for one path.
fn mismatches(programs: &[Program], path: &str, output: &std::process::Output) -> Vec<String> {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    if !output.status.success() || lines.len() != programs.len() {
        return vec![format!(
            "{path}: {} with {} lines for {} programs; stderr: {}",
            output.status,
            lines.len(),
            programs.len(),
            String::from_utf8_lossy(&output.stderr).lines().next().unwrap_or("")
        )];
    }
    programs
        .iter()
        .zip(lines)
        .filter(|(program, got)| program.expected != **got)
        .map(|(program, got)| format!("{} via {path}: Elixir {}, fz {got}", program.name, program.expected))
        .collect()
}

#[test]
fn mixed_lane_guard_arithmetic_answers_as_elixir_does_on_every_path() {
    let programs = programs();
    assert_eq!(programs.len(), 296, "the table holds every generated program");
    let modules: std::collections::BTreeSet<String> = programs.iter().map(module_name).collect();
    assert_eq!(modules.len(), programs.len(), "every program names its own module");
    let mut failures: Vec<String> = on_every_door(&combined_source(&programs), None)
        .iter()
        .flat_map(|(path, output)| mismatches(&programs, path, output))
        .collect();
    failures.sort();
    assert!(
        failures.is_empty(),
        "{} program/path pairs differ from Elixir:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
