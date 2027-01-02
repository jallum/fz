//! A passing run leaves no temp entries. `.github/scripts/no-temp-leftovers` is
//! the check CI runs on the directory it gave the test run as its `TMPDIR`; this
//! target pins what it accepts and refuses, and that `ScratchPath` is what
//! leaves such a directory empty.

use std::fs;
use std::process::Command;

mod support;
use support::ScratchPath;

const SCRIPT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/.github/scripts/no-temp-leftovers");

fn check(dir: &std::path::Path) -> (bool, String) {
    let done = Command::new(SCRIPT).arg(dir).output().expect("run no-temp-leftovers");
    (
        done.status.success(),
        String::from_utf8_lossy(&done.stderr).into_owned(),
    )
}

#[test]
fn an_empty_directory_is_clean() {
    let dir = ScratchPath::new("fz2_no_leftovers_empty", "");
    fs::create_dir(&dir).expect("create the directory");
    assert_eq!(check(&dir), (true, String::new()));
}

#[test]
fn an_entry_a_test_left_is_listed_and_fails_the_check() {
    let dir = ScratchPath::new("fz2_no_leftovers_dirty", "");
    fs::create_dir(&dir).expect("create the directory");
    fs::write(dir.join("fz2_quiesced_1_2.jsonl"), "").expect("leave an entry");
    let (clean, report) = check(&dir);
    assert!(!clean, "a leftover fails the check");
    assert!(
        report.contains("| fz2_quiesced_1_2.jsonl"),
        "the entry is named: {report}"
    );
}

#[test]
fn scratch_paths_leave_the_directory_clean_however_they_are_used() {
    let dir = ScratchPath::new("fz2_no_leftovers_scratch", "");
    fs::create_dir(&dir).expect("create the directory");
    let left_alone = Command::new(std::env::current_exe().expect("this test binary"))
        .args(["--exact", "scratch_paths_are_made_and_dropped"])
        .env("TMPDIR", &*dir)
        .output()
        .expect("rerun this binary with a TMPDIR of its own");
    assert!(left_alone.status.success(), "{left_alone:?}");
    assert_eq!(check(&dir), (true, String::new()), "the child's scratch paths are gone");
}

/// A name made from the process id would be taken already when a process that
/// was killed left its files behind and the system gave its id out again.
#[test]
fn a_scratch_path_is_alone_in_a_directory_of_its_own() {
    let [one, other] = ["", ""].map(|suffix| ScratchPath::new("fz2_alone", suffix));
    for path in [&one, &other] {
        let directory = path.parent().expect("a scratch path has a parent");
        assert_eq!(fs::read_dir(directory).expect("read it").count(), 0, "{directory:?}");
    }
    assert_ne!(one.parent(), other.parent());
}

#[test]
fn scratch_paths_are_made_and_dropped() {
    let file = ScratchPath::new("fz2_made", ".jsonl");
    fs::write(&file, "x").expect("write a file");
    let tree = ScratchPath::new("fz2_made", "");
    fs::create_dir(&tree).expect("create a tree");
    fs::write(tree.join("inner"), "x").expect("write inside it");
    let binary = ScratchPath::new("fz2_made", ".bin");
    fs::write(&binary, "x").expect("write a binary");
    fs::write(format!("{}.o", binary.display()), "x").expect("write its object file");
}
