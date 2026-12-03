//! Reading the CLIF a program compiles to: run it with a dump requested, and
//! pick functions out of the dump by name.

use super::support::ScratchPath;
use std::fs::{read_to_string, write};
use std::process::Command;

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

/// The CLIF dump of `program` run with the argument `go`, after requiring that
/// it succeeds and prints `expected`.
pub fn dump_of(name: &str, program: &str, expected: &str) -> String {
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
pub fn functions(dump: &str, is_wanted: impl Fn(&str) -> bool) -> Vec<(&str, &str)> {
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
