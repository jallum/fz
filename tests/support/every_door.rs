//! Running one program on every door: `run`, `interp` and a built binary.

use std::env::temp_dir;
use std::ffi::OsStr;
use std::fs::{remove_file, write};
use std::path::PathBuf;
use std::process::{Command, Output, id};
use std::sync::atomic::{AtomicU64, Ordering};

pub const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

pub fn unique_temp_path(prefix: &str, suffix: &str) -> PathBuf {
    let nonce = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    temp_dir().join(format!("{prefix}_{}_{nonce}{suffix}", id()))
}

fn run_fz2(args: &[&OsStr]) -> Output {
    Command::new(FZ2_BIN).args(args).output().expect("invoke fz2 binary")
}

/// The three doors' outputs for one program: `run`, `interp` and a built
/// binary.
pub fn on_every_door(source: &str, telemetry: Option<&[PathBuf; 2]>) -> Vec<(&'static str, Output)> {
    let path = unique_temp_path("fz2_every_door", ".fz");
    write(&path, source).expect("write program");
    let binary = unique_temp_path("fz2_every_door", ".bin");
    let built = run_fz2(&[
        OsStr::new("build"),
        path.as_os_str(),
        OsStr::new("-o"),
        binary.as_os_str(),
    ]);
    assert!(
        built.status.success(),
        "build: {}{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    let door = |command: &str, log: Option<&PathBuf>| {
        let mut args: Vec<&OsStr> = Vec::new();
        if let Some(log) = log {
            args.push(OsStr::new("--log-telemetry"));
            args.push(log.as_os_str());
        }
        args.push(OsStr::new(command));
        args.push(path.as_os_str());
        run_fz2(&args)
    };
    let outs = vec![
        ("run", door("run", telemetry.map(|logs| &logs[0]))),
        ("interp", door("interp", telemetry.map(|logs| &logs[1]))),
        ("build", Command::new(&binary).output().expect("run the built program")),
    ];
    let _ = remove_file(&path);
    let _ = remove_file(&binary);
    outs
}
