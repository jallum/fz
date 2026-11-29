//! A passing `cargo test -q` prints progress and summary lines and nothing else.
//! `.github/scripts/quiet-output` is the check CI pipes the run through; these
//! tests pin what it lets by and what it refuses.

use std::io::Write as _;
use std::process::{Command, Stdio};

const SCRIPT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/.github/scripts/quiet-output");

fn check(output: &str) -> (bool, String) {
    let mut child = Command::new(SCRIPT)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn quiet-output");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(output.as_bytes())
        .expect("write the run's output");
    let done = child.wait_with_output().expect("quiet-output finishes");
    (
        done.status.success(),
        String::from_utf8_lossy(&done.stderr).into_owned(),
    )
}

#[test]
fn progress_and_summary_lines_are_quiet() {
    let run = "\nrunning 3074 tests\n\
               ....................................................................... 87/3074\n\
               ....i..F.\n\
               test result: ok. 3073 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 24.67s\n\n\
               running 0 tests\n\n\
               all doctests ran in 0.15s; merged doctests compilation took 0.14s\n";
    assert_eq!(check(run), (true, String::new()));
}

#[test]
fn a_line_a_program_printed_is_listed_and_fails_the_run() {
    let (quiet, report) = check("running 2 tests\n..\n** (RuntimeError) boom\ntest result: ok. 2 passed\n");
    assert!(!quiet, "a stray failure line fails the check");
    assert!(
        report.contains("| ** (RuntimeError) boom"),
        "the stray line is named: {report}"
    );
}

#[test]
fn a_dot_run_with_output_glued_to_it_is_not_progress() {
    let (quiet, report) = check("running 2 tests\n..105\ntest result: ok. 2 passed\n");
    assert!(!quiet, "a program's output on a progress line fails the check");
    assert!(report.contains("..105"), "{report}");
}

#[test]
fn the_slow_test_notice_is_output() {
    let (quiet, report) = check("running 1 test\ntest some_test has been running for over 60 seconds\n.\n");
    assert!(!quiet, "a test past 60 seconds is a finding, so it is not filtered");
    assert!(report.contains("has been running for over 60 seconds"), "{report}");
}

#[test]
fn a_panic_message_and_backtrace_note_are_output() {
    let (quiet, report) = check(
        "thread 't' panicked at x.rs:1:1:\ninjected\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n",
    );
    assert!(!quiet);
    assert!(report.contains("RUST_BACKTRACE"), "{report}");
}
