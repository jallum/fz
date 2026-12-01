//! A body of N non-tail calls is cut into N resume entries, and entry K holds
//! the K values still live after the Kth call. An entry reached from exactly
//! one other entry reuses that entry's transport layout for a capture both
//! hold, so the layouts the body fact derives are linear in N, not N^2/2.
//!
//! Every position of an executable's body is laid out by one
//! `DeriveTransportBody` job, so what grows with N is the reads that job and
//! its neighbours hand, not the jobs. The totals come from the
//! `work_graph.applied` completions in `--log-telemetry`: the derivations stay
//! the same however many calls the body holds, and each further call hands
//! two more reads, one for each of the two entries it adds.

use std::fs::{File, write};
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::Command;

mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

const APPLIED_LINE: &str = r#"{"name":["fz","compiler2","work_graph","applied"]"#;

/// `main` calls `f` N times, binds each result, and sums them last, so every
/// result stays live across all the calls after it.
fn sequential_calls_program(calls: usize) -> String {
    let binds: String = (1..=calls).map(|i| format!("  a{i} = f({i})\n")).collect();
    let sum = (1..=calls).map(|i| format!("a{i}")).collect::<Vec<_>>().join(" + ");
    format!("def f(x), do: x + 1\ndef main() do\n{binds}  IO.inspect({sum})\nend\n")
}

/// What a compile spends: derivations and reads handed over every completion.
#[derive(Debug)]
struct Spend {
    typed_reach_runs: u64,
    typed_reach_reads: u64,
    derivations: u64,
    reads_handed: u64,
}

fn compile_spend(program: &Path, trace: &Path) -> (String, Spend) {
    let output = Command::new(FZ2_BIN)
        .arg("--log-telemetry")
        .arg(trace)
        .arg("interp")
        .arg(program)
        .output()
        .expect("invoke fz2 interp with telemetry");
    assert!(
        output.status.success(),
        "fz2 interp exited {}:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let lines = BufReader::new(File::open(trace).expect("open telemetry trace"));
    let mut spend = Spend {
        typed_reach_runs: 0,
        typed_reach_reads: 0,
        derivations: 0,
        reads_handed: 0,
    };
    for line in lines.lines().map(|line| line.expect("telemetry line is UTF-8")) {
        if !line.starts_with(APPLIED_LINE) {
            continue;
        }
        let event: serde_json::Value = serde_json::from_str(&line).expect("applied event is JSON");
        let completion = &event["metadata"]["completion"];
        spend.derivations += completion["derivations"].as_u64().unwrap_or(0);
        let reads = completion["reads_handed"]
            .as_u64()
            .expect("a completion counts its reads");
        spend.reads_handed += reads;
        if completion["kind"] == "DeriveExecutableReach" {
            spend.typed_reach_runs += 1;
            spend.typed_reach_reads += reads;
        }
    }
    (String::from_utf8(output.stdout).expect("stdout is UTF-8"), spend)
}

fn spend_for_sequential_calls(calls: usize) -> Spend {
    let program = ScratchPath::new(&format!("fz2_entry_capture_{calls}"), ".fz");
    let trace = ScratchPath::new(&format!("fz2_entry_capture_{calls}"), ".jsonl");
    write(&program, sequential_calls_program(calls)).expect("write program");
    let (stdout, spend) = compile_spend(&program, &trace);
    let sum: usize = (1..=calls).map(|i| i + 1).sum();
    assert_eq!(stdout.trim(), sum.to_string(), "the program computes the sum");
    spend
}

#[test]
fn each_sequential_call_adds_two_reads_and_no_derivation() {
    let (few, many) = (3, 308);
    let (few_spend, many_spend) = (spend_for_sequential_calls(few), spend_for_sequential_calls(many));
    assert_eq!(
        many_spend.derivations, few_spend.derivations,
        "the body's layouts are derived by the same jobs however many calls it holds"
    );
    assert_eq!(
        many_spend.reads_handed - few_spend.reads_handed,
        2 * (many - few) as u64,
        "{many} sequential calls whose results stay live read {few} calls' worth plus two for each \
         further call: an entry reached from one entry reuses its capture layouts, so each call \
         adds two, not N/2"
    );
}

#[derive(Clone, Copy, Debug)]
enum ChainEntry {
    Direct,
    ThroughClosure,
    Escaped,
}

fn spend_for_call_chain(length: usize, entry: ChainEntry) -> Spend {
    let program = ScratchPath::new(&format!("fz2_call_spine_{length}"), ".fz");
    let trace = ScratchPath::new(&format!("fz2_call_spine_{length}"), ".jsonl");
    let mut source = String::from("def f0(x), do: x\n");
    for i in 1..=length {
        source.push_str(&format!("def f{i}(x), do: f{}(x) + 1\n", i - 1));
    }
    match entry {
        ChainEntry::Direct => source.push_str(&format!("def main(), do: IO.inspect(f{length}(0))\n")),
        ChainEntry::ThroughClosure => source.push_str(&format!(
            "def invoke(k, x), do: k.(x)\ndef main(), do: IO.inspect(invoke(&f{length}/1, 0))\n"
        )),
        ChainEntry::Escaped => source.push_str(&format!("def main(), do: IO.inspect(&f{length}/1)\n")),
    }
    write(&program, source).expect("write chain of calls");
    let (stdout, spend) = compile_spend(&program, &trace);
    match entry {
        ChainEntry::Escaped => assert!(
            stdout.trim().starts_with("#fn<") && stdout.trim().ends_with("/1>"),
            "{stdout}"
        ),
        _ => assert_eq!(stdout.trim(), length.to_string()),
    }
    spend
}

#[test]
fn extending_a_call_chain_does_not_read_its_existing_suffixes_again() {
    for entry in [ChainEntry::Direct, ChainEntry::ThroughClosure, ChainEntry::Escaped] {
        let [small, medium, large] = [32, 64, 96].map(|n| spend_for_call_chain(n, entry));
        assert_eq!(
            [
                medium.typed_reach_reads - small.typed_reach_reads,
                large.typed_reach_reads - medium.typed_reach_reads
            ],
            [32, 32],
            "each additional member contributes one read of its typed calls ({entry:?})"
        );
        if !matches!(entry, ChainEntry::Escaped) {
            assert!(
                large.reads_handed - medium.reads_handed <= medium.reads_handed - small.reads_handed,
                "the whole compile also grows linearly when the chain is called ({entry:?}): {small:?}, {medium:?}, {large:?}"
            );
        }
    }
}

#[test]
fn the_entry_wrapper_for_a_literal_needs_no_typed_reach_graph() {
    let program = ScratchPath::new("literal_without_a_cycle_question", ".fz");
    let trace = ScratchPath::new("literal_without_a_cycle_question", ".jsonl");
    write(&program, "def main(), do: 3\n").expect("write literal program");
    let (_, spend) = compile_spend(&program, &trace);
    assert_eq!(
        spend.typed_reach_runs, 0,
        "the wrapper can return the literal without asking for a typed reach graph"
    );
}
