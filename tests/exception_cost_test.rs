//! What the exception facility costs a compile, counted in jobs.
//!
//! A program that can raise pays a fixed amount once: its entry runs `main`
//! under the handler that words an uncaught raise. Beyond that the cost
//! follows what the program says about exceptions and nothing else: a function
//! that neither raises nor handles adds what it would add to a program with no
//! raise in it, and each raise site, each handler and each exception type adds
//! a bounded number of jobs however many there are.
//!
//! The count is the `compiler2.job` spans in `--log-telemetry`.

use std::fs::{File, write};
use std::io::{BufRead, BufReader};
use std::process::Command;

mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

const JOB_LINE: &str = r#"{"name":["fz","compiler2","job"]"#;
const SPAN_START: &str = r#""kind":"span_start""#;

/// `pick/1` has a clause calling each `name{i}/1`, and `main` calls it with a
/// number no clause but the last matches, so the program compiles every one
/// of them and exits cleanly. `last` is what `main` then does when its
/// argument count is one no run has.
fn program(definitions: &str, name: &str, count: usize, last: &str) -> String {
    let clauses: String = (0..count)
        .map(|i| format!("def pick({i}), do: {name}{i}({i})\n"))
        .collect();
    format!(
        "{definitions}{clauses}def pick(_), do: :ok\n\
         def main() do\n  n = length(System.argv()) + 100\n  pick(n)\n  if n == 0, do: {last}\n  :ok\nend\n"
    )
}

fn plain_functions(count: usize, last: &str) -> String {
    let definitions: String = (0..count).map(|i| format!("def p{i}(x), do: [x, {i}]\n")).collect();
    program(&definitions, "p", count, last)
}

fn raise_sites(count: usize) -> String {
    let definitions: String = (0..count)
        .map(|i| format!("def f{i}(x), do: raise(ArgumentError, \"bad {i}\")\n"))
        .collect();
    program(&definitions, "f", count, ":done")
}

fn handlers(count: usize) -> String {
    let definitions: String = (0..count)
        .map(|i| {
            format!(
                "def g{i}(n) do\n  try do\n    if n == {i}, do: raise(ArgumentError, \"bad\")\n    :ok\n  \
                 rescue\n    e in ArgumentError -> e.message\n  end\nend\n"
            )
        })
        .collect();
    program(&definitions, "g", count, ":done")
}

fn exception_types(count: usize) -> String {
    let definitions: String = (0..count)
        .map(|i| {
            format!("defmodule E{i} do\n  defexception [:message]\nend\ndef f{i}(x), do: raise(E{i}, \"bad {i}\")\n")
        })
        .collect();
    program(&definitions, "f", count, ":done")
}

fn jobs(label: &str, source: String) -> usize {
    let program = ScratchPath::new(&format!("fz2_exception_cost_{label}"), ".fz");
    let trace = ScratchPath::new(&format!("fz2_exception_cost_{label}"), ".jsonl");
    write(&program, source).expect("write program");
    let output = Command::new(FZ2_BIN)
        .arg("--log-telemetry")
        .arg(&trace)
        .arg("interp")
        .arg(&program)
        .output()
        .expect("invoke fz2 interp with telemetry");
    assert!(
        output.status.success(),
        "{label}: fz2 interp exited {}:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    BufReader::new(File::open(&trace).expect("open telemetry trace"))
        .lines()
        .map(|line| line.expect("telemetry line is UTF-8"))
        .filter(|line| line.starts_with(JOB_LINE) && line.contains(SPAN_START))
        .count()
}

/// The jobs each further unit adds, measured over two stretches of the same
/// family. The two agree when the cost is the same for every unit.
fn jobs_per_unit(label: &str, family: impl Fn(usize) -> String, counts: [usize; 3]) -> usize {
    let [few, some, many] = counts.map(|count| (count, jobs(&format!("{label}{count}"), family(count))));
    let per_unit = |(low, low_jobs): (usize, usize), (high, high_jobs): (usize, usize)| {
        let (added, units) = (high_jobs - low_jobs, high - low);
        assert_eq!(added % units, 0, "{label}: {added} jobs over {units} units");
        added / units
    };
    let early = per_unit(few, some);
    assert_eq!(
        early,
        per_unit(some, many),
        "{label}: every unit costs what the first ones cost"
    );
    early
}

#[test]
fn a_function_that_neither_raises_nor_handles_pays_nothing_for_exceptions() {
    let quiet = jobs_per_unit("quiet", |count| plain_functions(count, ":done"), [1, 5, 20]);
    let raising = jobs_per_unit(
        "raising",
        |count| plain_functions(count, "raise(ArgumentError, \"x\")"),
        [1, 5, 20],
    );
    assert_eq!(
        raising, quiet,
        "a plain function costs the same whether or not the program around it raises"
    );
}

#[test]
fn each_raise_site_and_handler_costs_a_fixed_number_of_jobs() {
    assert_eq!(jobs_per_unit("site", raise_sites, [1, 5, 20]), 17, "per raise site");
    assert_eq!(jobs_per_unit("handler", handlers, [1, 4, 16]), 18, "per handler");
}

/// The slope above says what each handler adds; this says what the first one
/// is. A program of one function that raises an `ArgumentError`, rescues it
/// and reads `e.message` compiles in exactly this many jobs. A handler that
/// reads a key its exception type does not prove makes `KeyError`, then
/// `FunctionClauseError` and `Protocol.UndefinedError` raisable, and each of
/// those wakes every handler again: the per-handler slope stays put while the
/// base moves, so only the absolute count sees it.
#[test]
fn one_handler_reading_the_message_of_the_exception_it_raised_costs_five_hundred_and_twenty_eight_jobs() {
    assert_eq!(jobs("one_handler", handlers(1)), 528);
}

/// An exception type costs 45 jobs: 15 for the function that raises it, 7 for
/// its `exception/1`, 11 for its `message/1`, one to define its module, eight
/// transport-layout jobs, and one materialized body for each of its three
/// executables. All types share the entry call graph. The
/// type adds three executables (the raiser, `exception/1` and `message/1`),
/// and each owns one `TransportReturn` and one `TransportBody` job.
/// `exception/1` and `message/1` read their inputs and own a `TransportInputs`
/// job each; the raiser ignores its argument and owns none.
/// The `DeriveStaticReach` that answers its recursion takes the place of one
/// `DeriveRecursive` run. `Exception.message/1` dispatches to every type's
/// `message/1` through a call on a module value, which prepares every callee
/// together. Each `message/1` is analysed from its caller's row and never
/// seeded wide, and `Exception.message/1` is analysed once, not again for
/// each type.
#[test]
fn each_exception_type_costs_forty_five_jobs() {
    let one = jobs("few_types1", exception_types(1));
    let six = jobs("few_types6", exception_types(6));
    assert_eq!(six - one, 5 * 45, "five further exception types");
}

/// However many types follow, the program pays forty-five jobs for each and
/// nothing beyond them. `Kernel.panic/1` keeps one row of inputs for each
/// exception raised into it, and `Kernel.__construction_failed__/1` raises its
/// `ArgumentError` with `__raise__`, not into `panic/1`, so it adds no row of
/// its own. The count is the same whatever order jobs run in, so the extra is
/// exactly none at 16 types and at 26.
#[test]
fn many_exception_types_cost_no_job_more_for_the_union_raised() {
    let one = jobs("many_types1", exception_types(1));
    let extra = |count: usize| jobs(&format!("many_types{count}"), exception_types(count)) - one - (count - 1) * 45;
    assert_eq!(extra(16), 0, "sixteen types cost forty-five each and no job beyond");
    assert_eq!(extra(26), 0, "twenty-six types cost forty-five each and no job beyond");
}
