//! Observe whole-build scheduling through the public compiler trace.

use std::fs::{File, read_dir};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::Command;

mod support;
use support::ScratchPath;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");
const FIXTURE_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/fixtures");

/// Includes both directions of the macro and schema dependency.
const FIXTURES: [&str; 9] = [
    "00592", "00593", "00708", "00870", "00871", "00877", "00882", "01148", "01312",
];

fn fixture_source(number: &str) -> PathBuf {
    let prefix = format!("{number}_");
    read_dir(FIXTURE_DIR)
        .expect("list fixtures")
        .map(|entry| entry.expect("fixture entry").path())
        .find(|path| {
            path.extension().is_some_and(|extension| extension == "fz")
                && path
                    .file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(|name| name.starts_with(&prefix))
        })
        .unwrap_or_else(|| panic!("no fixture numbered {number}"))
}

/// Every telemetry event of one interpreted compile of the fixture. A fixture
/// may end in the compile error it exists to show; the trace is read either way.
fn compile_events(number: &str) -> Vec<serde_json::Value> {
    let trace = ScratchPath::new(&format!("fz2_whole_stack_{number}"), ".jsonl");
    Command::new(FZ2_BIN)
        .arg("--log-telemetry")
        .arg(&trace)
        .arg("interp")
        .arg(fixture_source(number))
        .output()
        .expect("invoke fz2 interp with telemetry");
    read_events(&trace)
}

fn read_events(trace: &Path) -> Vec<serde_json::Value> {
    BufReader::new(File::open(trace).expect("open telemetry trace"))
        .lines()
        .map(|line| serde_json::from_str(&line.expect("telemetry line is UTF-8")).expect("telemetry line is JSON"))
        .collect()
}

fn named<'a>(events: &'a [serde_json::Value], suffix: &[&str]) -> Vec<&'a serde_json::Value> {
    let full = ["fz", "compiler2"]
        .into_iter()
        .chain(suffix.iter().copied())
        .collect::<Vec<_>>();
    events
        .iter()
        .filter(|event| event["name"] == serde_json::json!(full))
        .collect()
}

#[test]
fn every_quiescence_step_belongs_to_the_one_drive_that_services_the_build() {
    for number in FIXTURES {
        let events = compile_events(number);
        let starts = named(&events, &["drive"])
            .into_iter()
            .filter(|e| e["kind"] == "span_start")
            .collect::<Vec<_>>();
        assert_eq!(starts.len(), 1, "drive starts in fixture {number}");
        let steps = named(&events, &["work_graph", "quiesced"]);
        assert!(!steps.is_empty(), "fixture {number} must need settlement");
        assert!(
            steps.iter().all(|e| e["span_id"] == starts[0]["span_id"]),
            "an arbiter ran outside the drive in fixture {number}"
        );
        assert_eq!(named(&events, &["pull", "drive", "finished"]).len(), 1);
    }
}

#[test]
fn building_a_macro_that_calls_a_helper_runs_one_product_drive() {
    let source = ScratchPath::new("one_drive", ".fz");
    let trace = ScratchPath::new("one_drive", ".jsonl");
    let executable = ScratchPath::new("one_drive", ".exe");
    std::fs::write(&*source, "defp value(), do: 1\ndefmacro m(), do: value()\nm()\n").unwrap();
    let build = Command::new(FZ2_BIN)
        .arg("--log-telemetry")
        .arg(&*trace)
        .arg("build")
        .arg(&*source)
        .arg("-o")
        .arg(&*executable)
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    let events = read_events(&trace);
    assert_eq!(named(&events, &["pull", "drive", "finished"]).len(), 1);
    let macro_id = &named(&events, &["canon", "function"])
        .into_iter()
        .find(|e| e["metadata"]["canon"] == "m/0")
        .expect("the program compiles m/0")["metadata"]["function_id"];
    let evaluations = named(&events, &["pull", "product", "evaluated"])
        .into_iter()
        .filter(|e| {
            let p = &e["metadata"]["product"];
            p["kind"] == "materialized_executable" && &p["function_id"] == macro_id
        })
        .collect::<Vec<_>>();
    let first = evaluations.first().expect("the macro needs a materialized body");
    let next = evaluations.get(1).expect("the waiting macro body resumes");
    let position = |event: &serde_json::Value| events.iter().position(|e| std::ptr::eq(e, event)).unwrap();
    let entry = &first["metadata"]["product"];
    let waits = first["metadata"]["outcome"]["wait_kinds"].as_array().unwrap();
    assert!(waits.iter().any(|kind| kind == "ExecutableFacts"));
    assert!(!waits.iter().any(|kind| kind == "ReturnType"));
    let before_resume = &events[position(first) + 1..position(next)];
    assert!(
        named(before_resume, &["work_graph", "quiesced"])
            .iter()
            .flat_map(|event| event["metadata"]["step"]["wakes"].as_array().unwrap())
            .any(|wake| {
                let job = &wake["job"];
                wake["cause"]["kind"] == "ActivationAnalyzed"
                    && wake["cause"]["use"] == "settled"
                    && job["kind"] == "DeriveExecutableFacts"
                    && ["root_id", "function_id", "arrow", "need"]
                        .iter()
                        .all(|field| job[*field] == entry[*field])
            }),
        "settling the macro's analysis must wake its facts producer before the body resumes"
    );
    assert!(Command::new(&*executable).status().unwrap().success());
}
