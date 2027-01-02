//! Running one program on every door: `run`, `interp` and a built binary.

use super::support::ScratchPath;
use std::ffi::OsStr;
use std::fs::write;
use std::process::{Command, Output};

pub const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

fn run_fz2(args: &[&OsStr]) -> Output {
    Command::new(FZ2_BIN).args(args).output().expect("invoke fz2 binary")
}

/// The three doors' outputs for one program: `run`, `interp` and a built
/// binary.
pub fn on_every_door(source: &str, telemetry: Option<&[ScratchPath; 2]>) -> Vec<(&'static str, Output)> {
    let path = ScratchPath::new("fz2_every_door", ".fz");
    write(&path, source).expect("write program");
    let binary = ScratchPath::new("fz2_every_door", ".bin");
    let built = run_fz2(&[OsStr::new("build"), path.as_ref(), OsStr::new("-o"), binary.as_ref()]);
    assert!(
        built.status.success(),
        "build: {}{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    let door = |command: &str, log: Option<&ScratchPath>| {
        let mut args: Vec<&OsStr> = Vec::new();
        if let Some(log) = log {
            args.push(OsStr::new("--log-telemetry"));
            args.push(log.as_ref());
        }
        args.push(OsStr::new(command));
        args.push(path.as_ref());
        run_fz2(&args)
    };
    vec![
        ("run", door("run", telemetry.map(|logs| &logs[0]))),
        ("interp", door("interp", telemetry.map(|logs| &logs[1]))),
        ("build", Command::new(&*binary).output().expect("run the built program")),
    ]
}
