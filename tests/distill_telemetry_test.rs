//! `tools/distill-telemetry.exs` reads a `--log-telemetry` JSONL stream and
//! prints, among other sections, a per-kind runs-vs-subjects census and the
//! cause of every wake. Both are pure counts over the stream's own
//! `time_ns`/`elapsed_ns` fields, so a fixed trace produces byte-identical
//! output on every machine and every run, and the whole of stdout is compared.
//!
//! `tests/distill_telemetry/main_returns_one.jsonl` (`def main(), do: 1`) is
//! the smallest program there is: 22 job runs over 20 subjects, 2 re-runs
//! (`ScopeCode`, 4 runs over 2 subjects). The cause table counts every
//! wake that started its job -- 12 of them, none already pending -- and one of those
//! (`ScopeCode` woken by the nested `def/1` macro root's
//! `Product(root_backend_product)` settling) arrives on
//! `work_graph.dependencies_moved`, not `work_graph.applied`, which is why
//! the distiller reads all three step-carrying events. The per-reason
//! `work_starts` counts sum to the 22 job runs. The trace was captured with:
//!
//!     cargo build
//!     target/debug/fz2 --log-telemetry tests/distill_telemetry/main_returns_one.jsonl \
//!         interp tests/distill_telemetry/main_returns_one.fz
//!
//! `main_returns_one.expected.txt` is what real `elixir` prints for that trace;
//! regenerate it with `elixir tools/distill-telemetry.exs
//! tests/distill_telemetry/main_returns_one.jsonl`. `fz2` running the same
//! script through `interp`, `run` and `build` must print it byte for byte.
//!
//! `tests/distill_telemetry/tied_rows.jsonl` (`def main(), do: Map.get(%{a: 1}, :a)`)
//! is a trace in which rows tie on the figure a table sorts by, at the `--top 32`
//! cut. Every table breaks ties by the row's own label, so the rows a cut keeps
//! do not depend on the order a map hands its entries back in, which Elixir
//! leaves unspecified and fz does not reproduce. `tied_rows.expected.txt` is what
//! `elixir tools/distill-telemetry.exs --top 32` prints for it. The trace is kept
//! as captured, with its wake `disposition` fields renamed to `admission`
//! (`enqueued` -> `started`): a fresh capture has different timings and may
//! not tie.
//!
//! Compiling the script is itself a measurement. All of its roots and
//! schemas share a single drive. The ceilings below bound its request
//! count, derivations and reads.

use std::fs::{File, create_dir, read_dir, read_to_string, write};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");
const SCRIPT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tools/distill-telemetry.exs");
const TRACE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/distill_telemetry/main_returns_one.jsonl"
);
const EXPECTED: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/distill_telemetry/main_returns_one.expected.txt"
);

/// `fz2 interp --log-telemetry` of `def main(), do: 0` with the drive limit set to zero.
const DRIVE_TIMED_OUT_TRACE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/distill_telemetry/drive_timed_out.jsonl"
);

const TIED_TRACE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/distill_telemetry/tied_rows.jsonl");
const TIED_EXPECTED: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/distill_telemetry/tied_rows.expected.txt"
);
const TIED_ARGS: [&str; 3] = ["--top", "32", TIED_TRACE];

fn expected_stdout() -> String {
    expectation(EXPECTED)
}

fn expectation(path: &str) -> String {
    read_to_string(path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

fn stdout_of_success(output: Output, what: &str) -> String {
    assert!(
        output.status.success(),
        "{what} exited {}:\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.stderr.is_empty(),
        "{what} wrote to stderr:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap_or_else(|e| panic!("{what} stdout is UTF-8: {e}"))
}

fn assert_prints_expected(actual: &str, what: &str) {
    assert_prints(actual, &expected_stdout(), what);
}

fn assert_prints(actual: &str, expected: &str, what: &str) {
    assert!(
        actual == expected,
        "{what} did not print what real elixir prints for the same trace.\n--- expected ---\n{expected}\n--- actual ---\n{actual}"
    );
}

/// The reference: the checked-in expectation is what `elixir` prints today.
#[test]
fn elixir_prints_the_checked_in_expectation() {
    let output = Command::new("elixir")
        .arg(SCRIPT)
        .arg(TRACE)
        .output()
        .expect("spawn `elixir tools/distill-telemetry.exs` (is Elixir installed and on PATH?)");
    assert_prints_expected(&stdout_of_success(output, "elixir distill-telemetry.exs"), "elixir");
}

/// The reference for the trace whose rows tie at the cut.
#[test]
fn elixir_prints_the_checked_in_expectation_for_tied_rows() {
    let output = Command::new("elixir")
        .arg(SCRIPT)
        .args(TIED_ARGS)
        .output()
        .expect("spawn `elixir tools/distill-telemetry.exs` (is Elixir installed and on PATH?)");
    assert_prints(
        &stdout_of_success(output, "elixir distill-telemetry.exs --top 32"),
        &expectation(TIED_EXPECTED),
        "elixir, tied rows",
    );
}

/// The distiller under the interpreter prints exactly what elixir prints.
#[test]
fn interp_runs_the_distiller_as_elixir_does() {
    let output = Command::new(FZ2_BIN)
        .args(["interp", SCRIPT, TRACE])
        .output()
        .expect("invoke fz2 interp");
    assert_prints_expected(&stdout_of_success(output, "fz2 interp"), "fz2 interp");
}

/// The distiller under the JIT prints exactly what elixir prints.
#[test]
fn run_runs_the_distiller_as_elixir_does() {
    let output = Command::new(FZ2_BIN)
        .args(["run", SCRIPT, TRACE])
        .output()
        .expect("invoke fz2 run");
    assert_prints_expected(&stdout_of_success(output, "fz2 run"), "fz2 run");
}

/// The distiller built ahead of time prints exactly what elixir prints.
#[test]
fn build_links_the_distiller_that_prints_as_elixir_does() {
    let scratch = ScratchPath::new("fz2_distiller", ".bin");
    let binary = &*scratch;
    let build = Command::new(FZ2_BIN)
        .arg("build")
        .arg("-o")
        .arg(binary)
        .arg(SCRIPT)
        .output()
        .expect("invoke fz2 build");
    stdout_of_success(build, "fz2 build");
    let run = Command::new(binary).arg(TRACE).output();
    let tied = Command::new(binary).args(TIED_ARGS).output();
    let run = run.expect("run the built distiller");
    assert_prints_expected(&stdout_of_success(run, "the built distiller"), "the built distiller");
    // Rows that tie at the cut are the same rows elixir keeps, whatever order
    // a map's entries come back in.
    let tied = tied.expect("run the built distiller over tied rows");
    assert_prints(
        &stdout_of_success(tied, "the built distiller, tied rows"),
        &expectation(TIED_EXPECTED),
        "the built distiller, tied rows",
    );
}

/// What a compile's telemetry says it spent on the product stack.
#[derive(Debug, PartialEq, Eq)]
struct CompileSpend {
    /// Every `pull.product.requested` in the build.
    requests: u64,
    /// `requests` of each `pull.drive.finished`, in drive order.
    drives: Vec<u64>,
    /// Every derivation the World's job completions filed, over all jobs.
    derivations: u64,
    /// Every read those derivations handed the World, counted per derivation.
    reads_handed: u64,
    /// How each `drive` span stopped, in drive order.
    drive_stops: Vec<DriveStop>,
    /// The limit a `drive.timed_out` event carried, in milliseconds.
    drive_limit_ms: Option<u64>,
    /// The CPU time each drive's thread ran, from `[fz, compiler2, drive, cpu]`.
    drive_cpu_ns: Vec<u64>,
}

/// A `drive` span's stop: the wall time the drive took and how it ended.
#[derive(Debug, PartialEq, Eq)]
struct DriveStop {
    elapsed_ns: u64,
    status: String,
    jobs_ran: Option<u64>,
    pending_jobs: Option<u64>,
}

const REQUESTED_LINE: &str = r#"{"name":["fz","compiler2","pull","product","requested"]"#;
const APPLIED_LINE: &str = r#"{"name":["fz","compiler2","work_graph","applied"]"#;
const DRIVE_FINISHED_LINE: &str = r#"{"name":["fz","compiler2","pull","drive","finished"]"#;
const DRIVE_TIMED_OUT_LINE: &str = r#"{"name":["fz","compiler2","drive","timed_out"]"#;
const DRIVE_CPU_LINE: &str = r#"{"name":["fz","compiler2","drive","cpu"]"#;
const DRIVE_SPAN_STOP_PREFIX: &str = r#"{"name":["fz","compiler2","drive"],"#;

fn read_compile_spend(trace: &Path) -> CompileSpend {
    let lines = BufReader::new(File::open(trace).unwrap_or_else(|e| panic!("open {}: {e}", trace.display())));
    let mut spend = CompileSpend {
        requests: 0,
        drives: Vec::new(),
        derivations: 0,
        reads_handed: 0,
        drive_stops: Vec::new(),
        drive_limit_ms: None,
        drive_cpu_ns: Vec::new(),
    };
    for line in lines.lines() {
        let line = line.expect("telemetry line is UTF-8");
        if line.starts_with(REQUESTED_LINE) {
            spend.requests += 1;
        } else if line.starts_with(DRIVE_FINISHED_LINE) {
            let event: serde_json::Value = serde_json::from_str(&line).expect("drive event is JSON");
            let requests = event["metadata"]["requests"]
                .as_u64()
                .expect("drive.finished carries requests");
            spend.drives.push(requests);
        } else if line.starts_with(DRIVE_SPAN_STOP_PREFIX) && line.contains(r#""kind":"span_stop""#) {
            let event: serde_json::Value = serde_json::from_str(&line).expect("drive span event is JSON");
            let outcome = &event["metadata"]["outcome"];
            spend.drive_stops.push(DriveStop {
                elapsed_ns: event["elapsed_ns"]
                    .as_u64()
                    .expect("a drive span stop carries elapsed_ns"),
                status: outcome["status"]
                    .as_str()
                    .expect("a drive span stop carries its outcome status")
                    .to_string(),
                jobs_ran: outcome["jobs_ran"].as_u64(),
                pending_jobs: outcome["pending_jobs"].as_u64(),
            });
        } else if line.starts_with(DRIVE_CPU_LINE) {
            let event: serde_json::Value = serde_json::from_str(&line).expect("drive cpu event is JSON");
            spend.drive_cpu_ns.push(
                event["metadata"]["cpu"]["cpu_ns"]
                    .as_u64()
                    .expect("drive.cpu carries cpu_ns"),
            );
        } else if line.starts_with(DRIVE_TIMED_OUT_LINE) {
            let event: serde_json::Value = serde_json::from_str(&line).expect("timed_out event is JSON");
            spend.drive_limit_ms = event["metadata"]["timeout"]["timeout_ms"].as_u64();
        } else if line.starts_with(APPLIED_LINE) {
            let event: serde_json::Value = serde_json::from_str(&line).expect("applied event is JSON");
            let completion = &event["metadata"]["completion"];
            spend.derivations += completion["derivations"].as_u64().unwrap_or(0);
            spend.reads_handed += completion["reads_handed"].as_u64().unwrap_or(0);
        }
    }
    spend
}

/// Where the distiller compile's drive time is left for the CI job summary:
/// `CARGO_TARGET_TMPDIR` is cargo's own place for a test's output, and the
/// workflow prints the file after the coverage step, passing or failing.
const DRIVE_TIME_REPORT: &str = concat!(env!("CARGO_TARGET_TMPDIR"), "/distiller_compile_drive_time.md");

/// The line the job summary shows for a compile's drive: the wall time it took
/// and the CPU its thread ran, beside the work it did, so a slow runner and a
/// heavier compile read differently. The limit counts the CPU. A drive that hit
/// it reports that too, with the limit and the jobs it had run and left, since
/// that is the run whose time is most wanted.
fn drive_time_report(spend: &CompileSpend) -> String {
    let [stop] = &spend.drive_stops[..] else {
        panic!(
            "one drive span stops per compile, got {} stops",
            spend.drive_stops.len()
        )
    };
    let [cpu_ns] = spend.drive_cpu_ns[..] else {
        panic!(
            "one drive cpu reading per compile, got {} readings",
            spend.drive_cpu_ns.len()
        )
    };
    let work = format!(
        "{} requests, {} derivations, {} reads handed",
        spend.requests, spend.derivations, spend.reads_handed
    );
    let seconds = stop.elapsed_ns as f64 / 1e9;
    let cpu = cpu_ns as f64 / 1e9;
    if stop.status != "timed_out" {
        return format!(
            "- the distiller's compile (`fz2 interp`): drive wall time {seconds:.2} s, CPU time {cpu:.2} s; {work}\n"
        );
    }
    let limit_ms = spend.drive_limit_ms.expect("a timed-out drive records its limit");
    let jobs_ran = stop.jobs_ran.expect("a timed-out drive records the jobs it ran");
    let pending = stop.pending_jobs.expect("a timed-out drive records the jobs it left");
    format!(
        "- the distiller's compile (`fz2 interp`): drive TIMED OUT at {cpu:.2} s CPU ({seconds:.2} s wall) of its {limit_ms} ms CPU limit; {jobs_ran} jobs ran, {pending} pending; {work}\n"
    )
}

/// The most the distiller's compile may spend, part by part, before any change
/// in flight moves it. Each is develop's measured value when the moves were last
/// folded in. A change that moves the spend records the move in a file of its
/// own under `CEILING_MOVES`, so changes in flight never edit the same lines.
const CEILINGS: [(&str, u64); 3] = [
    // The drive `PRODUCT_DRIVE_BUDGET` (50,000) bounds: its headroom is the margin
    // before the compile stops with a budget error.
    ("total requests", 11_559),
    ("derivations", 18_943),
    // A reach job reads the edge fact of every node in its cone, so each of its
    // runs hands one read per node.
    ("reads handed", 136_381),
];

/// One `<ticket>.moves` file per change: lines of `<part> <signed delta>`, and
/// `#` lines saying why the spend moved and who accepted a rise.
const CEILING_MOVES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/distill_telemetry/ceiling_moves");

/// One change's movement of the ceilings, read from its `.moves` file.
struct CeilingMove {
    ticket: String,
    deltas: Vec<(String, i64)>,
}

impl CeilingMove {
    fn delta_of(&self, part: &str) -> Option<i64> {
        self.deltas
            .iter()
            .find_map(|(moved, delta)| (moved == part).then_some(*delta))
    }
}

fn read_ceiling_moves(dir: &Path) -> Vec<CeilingMove> {
    let mut files: Vec<PathBuf> = read_dir(dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
        .map(|entry| entry.expect("ceiling_moves entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "moves"))
        .collect();
    // Sorted so the printed breakdown reads the same on every machine.
    files.sort();
    files.iter().map(|file| read_ceiling_move(file)).collect()
}

fn read_ceiling_move(file: &Path) -> CeilingMove {
    let ticket = file
        .file_stem()
        .expect("a .moves file has a stem")
        .to_string_lossy()
        .into_owned();
    let text = read_to_string(file).unwrap_or_else(|e| panic!("read {}: {e}", file.display()));
    let mut deltas: Vec<(String, i64)> = Vec::new();
    for line in text.lines().map(str::trim) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (part, delta) = parse_delta(&ticket, line);
        assert!(
            CEILINGS.iter().any(|(known, _)| *known == part),
            "{ticket}.moves moves {part:?}, which is not a ceiling"
        );
        assert!(
            deltas.iter().all(|(moved, _)| *moved != part),
            "{ticket}.moves moves {part:?} twice"
        );
        deltas.push((part, delta));
    }
    CeilingMove { ticket, deltas }
}

fn parse_delta(ticket: &str, line: &str) -> (String, i64) {
    let (part, delta) = line
        .rsplit_once(char::is_whitespace)
        .unwrap_or_else(|| panic!("{ticket}.moves line {line:?} is not `<part> <signed delta>`"));
    let delta = delta
        .parse::<i64>()
        .unwrap_or_else(|e| panic!("{ticket}.moves line {line:?}: delta {delta:?}: {e}"));
    (part.trim().to_string(), delta)
}

/// A part's ceiling: its base plus every change's move, with the breakdown the
/// test prints beside it.
fn ceiling_of(part: &str, base: u64, moves: &[CeilingMove]) -> (u64, String) {
    let mut limit = i128::from(base);
    let mut breakdown = base.to_string();
    for (ticket, delta) in moves
        .iter()
        .filter_map(|change| change.delta_of(part).map(|delta| (&change.ticket, delta)))
    {
        limit += i128::from(delta);
        breakdown.push_str(&format!(" {delta:+} {ticket}"));
    }
    let limit = u64::try_from(limit).unwrap_or_else(|_| panic!("{part}'s ceiling {breakdown} is below zero"));
    (limit, breakdown)
}

/// Compiling the distiller spends no more of the product stack and of the
/// World's completions than its ceilings allow. The test prints what it
/// measured beside each ceiling's breakdown, so a move is the difference
/// between the measured figure and the ceiling, copied into the change's own
/// `.moves` file.
#[test]
fn the_distiller_compiles_inside_its_ceilings() {
    let scratch = ScratchPath::new("fz2_distiller_compile", ".jsonl");
    let trace = &*scratch;
    let output = Command::new(FZ2_BIN)
        .arg("--log-telemetry")
        .arg(trace)
        .args(["interp", SCRIPT, TRACE])
        .output()
        .expect("invoke fz2 interp with telemetry");
    // The report is written before the run's success is judged: a compile that
    // hit its drive limit is the run whose time is most wanted.
    let spend = read_compile_spend(trace);
    write(DRIVE_TIME_REPORT, drive_time_report(&spend)).expect("write the drive time report");
    let stdout = stdout_of_success(output, "fz2 interp --log-telemetry");
    assert_prints_expected(&stdout, "fz2 interp --log-telemetry");

    assert_eq!(
        spend.drives,
        [spend.requests],
        "one drive accounts for every product request"
    );
    let measured = [spend.requests, spend.derivations, spend.reads_handed];
    let moves = read_ceiling_moves(Path::new(CEILING_MOVES));
    let mut overshoots = Vec::new();
    for ((part, base), value) in CEILINGS.into_iter().zip(measured) {
        let (ceiling, breakdown) = ceiling_of(part, base, &moves);
        println!("{part}: {value} (ceiling {ceiling} = {breakdown})");
        if value > ceiling {
            overshoots.push(format!(
                "{part} is {value}, {} over its ceiling of {ceiling} ({breakdown})",
                value - ceiling
            ));
        }
    }
    assert!(
        overshoots.is_empty(),
        "the distiller's compile spent more than its ceilings allow: {}. A rise is investigated \
         before a ceiling moves.",
        overshoots.join("; ")
    );
}

fn ceiling_moves_dir(files: &[(&str, &str)]) -> ScratchPath {
    let dir = ScratchPath::new("fz2_ceiling_moves", "");
    create_dir(&*dir).expect("create ceiling_moves dir");
    for (name, text) in files {
        write(dir.join(name), text).expect("write a moves file");
    }
    dir
}

/// Two changes in flight each record their own move in a file of their own,
/// and the ceiling is the base plus both: neither edits a line the other does.
#[test]
fn moves_from_changes_in_flight_add_to_the_base() {
    let dir = ceiling_moves_dir(&[
        ("fz-a.moves", "# a rise the user accepted\nderivations +2\n"),
        ("fz-b.moves", "derivations -1\ntotal requests +1\n"),
        ("README.md", "derivations +1000\n"),
    ]);
    let moves = read_ceiling_moves(&dir);
    assert_eq!(
        ceiling_of("derivations", 100, &moves),
        (101, "100 +2 fz-a -1 fz-b".to_string())
    );
    assert_eq!(ceiling_of("total requests", 25, &moves), (26, "25 +1 fz-b".to_string()));
    assert_eq!(ceiling_of("reads handed", 7, &moves), (7, "7".to_string()));
}

/// Each build has one drive. A ceiling adjustment cannot allow a second.
#[test]
#[should_panic(expected = "which is not a ceiling")]
fn a_move_cannot_raise_the_number_of_drives_allowed() {
    let dir = ceiling_moves_dir(&[("fz-c.moves", "drives +1\n")]);
    read_ceiling_moves(&dir);
}

/// A trace's drive span says how long the drive took and its cpu event how much of
/// that the thread ran; the report puts both beside the work the same trace counts, so the job summary of a slow runner can be told
/// from that of a heavier compile.
#[test]
fn the_drive_time_report_reads_the_drive_span_of_a_trace() {
    let trace = ScratchPath::new("fz2_drive_time_trace", ".jsonl");
    write(
        &*trace,
        concat!(
            r#"{"name":["fz","compiler2","drive"],"time_ns":10,"kind":"span_start","span_id":1,"parent_span_id":0,"measurements":{},"metadata":{}}"#, "\n",
            r#"{"name":["fz","compiler2","pull","product","requested"],"time_ns":20,"kind":"event","span_id":0,"parent_span_id":0,"measurements":{},"metadata":{}}"#, "\n",
            r#"{"name":["fz","compiler2","drive","cpu"],"time_ns":12500000025,"kind":"event","span_id":1,"parent_span_id":0,"measurements":{},"metadata":{"cpu":{"opaque_type":"fz::compiler2::product_drive::cpu_spend::DriveCpu","cpu_ns":11250000000}}}"#, "\n",
            r#"{"name":["fz","compiler2","drive"],"time_ns":12500000030,"kind":"span_stop","span_id":1,"parent_span_id":0,"elapsed_ns":12500000020,"measurements":{"elapsed_ns":12500000020},"metadata":{"outcome":{"opaque_type":"fz_engine::scheduler::DriveOutcome","status":"resolved"}}}"#, "\n",
        ),
    )
    .expect("write a trace");
    assert_eq!(
        drive_time_report(&read_compile_spend(&trace)),
        "- the distiller's compile (`fz2 interp`): drive wall time 12.50 s, CPU time 11.25 s; 1 requests, 0 derivations, 0 reads handed\n"
    );
}

/// A compile that stops at its drive limit still reports its drive: the trace is a
/// real `fz2 interp` run whose limit was set to zero, so the span stops `timed_out`.
#[test]
fn the_drive_time_report_says_when_the_drive_hit_its_limit() {
    let spend = read_compile_spend(Path::new(DRIVE_TIMED_OUT_TRACE));
    let report = drive_time_report(&spend);
    assert!(
        report.starts_with("- the distiller's compile (`fz2 interp`): drive TIMED OUT at 0.00 s CPU (0.00 s wall) of its 0 ms CPU limit; 0 jobs ran, 2 pending;"),
        "the report names the stop, the limit and the jobs: {report}"
    );
}
