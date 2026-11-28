//! How a process ends: the reason it ends with, and what the program prints.
//!
//! Every ending goes through one path. The program here is the observer: it
//! runs on each door (`run`, `interp` and a built binary), and `--log-telemetry`
//! says what class of ending each process had.

use std::env::temp_dir;
use std::ffi::OsStr;
use std::fs::{read_to_string, remove_file, write};
use std::path::PathBuf;
use std::process::{Command, Output, id};
use std::sync::atomic::{AtomicU64, Ordering};

const FZ2_BIN: &str = env!("CARGO_BIN_EXE_fz2");

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn unique_temp_path(prefix: &str, suffix: &str) -> PathBuf {
    let nonce = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    temp_dir().join(format!("{prefix}_{}_{nonce}{suffix}", id()))
}

fn run_fz2(args: &[&OsStr]) -> Output {
    Command::new(FZ2_BIN).args(args).output().expect("invoke fz2 binary")
}

/// A program whose main waits for a spawned process that runs `body` to end,
/// then carries on.
fn spawned(body: &str) -> String {
    format!(
        "def wait(pid), do: if Process.alive?(pid), do: wait(pid), else: :ok\n\
         def main() do\n  me = self()\n  pid = spawn(fn ->\n    send(me, :ending)\n    {body}\n  end)\n  \
         receive do\n    :ending -> wait(pid)\n  end\n  dbg(:parent_continues)\nend\n"
    )
}

fn main_runs(body: &str) -> String {
    format!("def main() do\n  dbg(:before)\n  {body}\nend\n")
}

/// The three doors' outputs for one program: `run`, `interp` and a built
/// binary.
fn on_every_door(source: &str, telemetry: Option<&[PathBuf; 2]>) -> Vec<(&'static str, Output)> {
    let path = unique_temp_path("fz2_process_exit", ".fz");
    write(&path, source).expect("write program");
    let binary = unique_temp_path("fz2_process_exit", ".bin");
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

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// A line the logger prints when a spawned process dies of an error:
/// `HH:MM:SS.mmm [error] Process #PID<0.N.0> raised an exception`.
fn is_logger_line(line: &str) -> bool {
    let Some((time, rest)) = line.split_once(" [error] Process #PID<0.") else {
        return false;
    };
    let clock = time.as_bytes();
    let shaped = clock.len() == 12
        && clock.iter().enumerate().all(|(index, byte)| match index {
            2 | 5 => *byte == b':',
            8 => *byte == b'.',
            _ => byte.is_ascii_digit(),
        });
    shaped && rest.ends_with(".0> raised an exception")
}

/// What a process that dies of an error that nothing took prints, when it is
/// not the main process: Elixir's logger line, then the error line, and nothing
/// else. A process that ends any other way prints nothing.
#[test]
fn a_spawned_process_reports_an_error_nothing_took_as_the_logger_does_and_ends_quietly_otherwise() {
    let cases: [(&str, &str, Option<&str>); 8] = [
        ("a return", ":done", None),
        ("a raise", "raise \"boom\"", Some("** (RuntimeError) boom")),
        (
            "a failed match",
            ":a = String.to_atom(\"b\")",
            Some("** (MatchError) no match of right hand side value:"),
        ),
        (
            "a throw",
            "throw(:t)",
            Some("** (ErlangError) Erlang error: {:nocatch, :t}"),
        ),
        ("an exit with a reason", "exit(:boom)", None),
        ("exit(:normal)", "exit(:normal)", None),
        ("exit(:shutdown)", "exit(:shutdown)", None),
        ("exit({:shutdown, 1})", "exit({:shutdown, 1})", None),
    ];
    for (name, body, reported) in cases {
        for (door, out) in on_every_door(&spawned(body), None) {
            let context = format!("{door}, spawned process ending by {name}");
            assert_eq!(
                out.status.code(),
                Some(0),
                "{context}: the program goes on: {}",
                text(&out.stderr)
            );
            assert_eq!(text(&out.stdout), ":parent_continues\n", "{context}");
            let stderr = text(&out.stderr);
            let lines: Vec<&str> = stderr.lines().collect();
            match reported {
                None => assert_eq!(stderr, "", "{context}: nothing is printed"),
                Some(error_line) => {
                    assert!(
                        lines.len() >= 3,
                        "{context}: a blank line, the logger line, the error: {stderr:?}"
                    );
                    assert_eq!(lines[0], "", "{context}");
                    assert!(is_logger_line(lines[1]), "{context}: the logger line: {:?}", lines[1]);
                    assert!(
                        lines[2].starts_with(error_line),
                        "{context}: the error line: {:?} should start with {error_line:?}",
                        lines[2]
                    );
                }
            }
        }
    }
}

/// How the main process ends sets the program's status and its line, as
/// Elixir's command line does, and the reason's class is on the exit event.
#[test]
fn the_exit_event_names_the_class_of_every_ending_and_the_status_follows_the_reason() {
    // (the body of the process, status, class)
    let cases: [(&str, i32, &str); 6] = [
        (":done", 0, "normal"),
        ("exit(:normal)", 0, "normal"),
        ("exit(:shutdown)", 0, "shutdown"),
        ("exit({:shutdown, 7})", 7, "shutdown"),
        ("exit(:boom)", 1, "exit"),
        ("raise \"boom\"", 1, "error"),
    ];
    for (body, status, class) in cases {
        let logs = [
            unique_temp_path("fz2_process_exit_run", ".jsonl"),
            unique_temp_path("fz2_process_exit_interp", ".jsonl"),
        ];
        for (door, out) in on_every_door(&main_runs(body), Some(&logs)) {
            assert_eq!(
                out.status.code(),
                Some(status),
                "{door} main {body}: {}",
                text(&out.stderr)
            );
        }
        for (door, log) in ["run", "interp"].into_iter().zip(&logs) {
            assert_eq!(exit_classes(log), vec![(0, class.to_string())], "{door} main {body}");
            let _ = remove_file(log);
        }
    }
    let thrown = [
        unique_temp_path("fz2_process_exit_run", ".jsonl"),
        unique_temp_path("fz2_process_exit_interp", ".jsonl"),
    ];
    on_every_door(&main_runs("throw(:ball)"), Some(&thrown));
    for log in &thrown {
        assert_eq!(exit_classes(log), vec![(0, "throw".to_string())], "main throw");
        let _ = remove_file(log);
    }
}

/// A spawned process's class is its own, whatever its parent goes on to do.
#[test]
fn a_spawned_process_exit_event_names_its_own_class() {
    let cases: [(&str, &str); 7] = [
        (":done", "normal"),
        ("exit(:normal)", "normal"),
        ("exit(:shutdown)", "shutdown"),
        ("exit({:shutdown, 1})", "shutdown"),
        ("exit(:boom)", "exit"),
        ("raise \"boom\"", "error"),
        ("throw(:t)", "throw"),
    ];
    for (body, class) in cases {
        let logs = [
            unique_temp_path("fz2_process_exit_run", ".jsonl"),
            unique_temp_path("fz2_process_exit_interp", ".jsonl"),
        ];
        on_every_door(&spawned(body), Some(&logs));
        for (door, log) in ["run", "interp"].into_iter().zip(&logs) {
            let classes = exit_classes(log);
            assert_eq!(
                classes.len(),
                2,
                "{door} spawned {body}: main and the child both exit: {classes:?}"
            );
            assert_eq!(
                classes[0],
                (0, "normal".to_string()),
                "{door} spawned {body}: main goes on"
            );
            assert_eq!(classes[1].1, class, "{door} spawned {body}");
            let _ = remove_file(log);
        }
    }
}

/// `(pid index, class)` for each `process_exited` event in the log, by pid;
/// the index counts from the main process, so main is 0 and the first child 1.
fn exit_classes(log: &PathBuf) -> Vec<(u64, String)> {
    let text = read_to_string(log).unwrap_or_else(|error| panic!("read {}: {error}", log.display()));
    let mut exits = Vec::new();
    for line in text.lines().filter(|line| line.contains("\"process_exited\"")) {
        let event: serde_json::Value = serde_json::from_str(line).expect("a telemetry line is JSON");
        let pid = event["metadata"]["pid"]
            .as_u64()
            .expect("process_exited carries the pid");
        let class = event["metadata"]["process"]["exit"]
            .as_str()
            .unwrap_or_else(|| panic!("process_exited carries the exit class: {line}"))
            .to_string();
        exits.push((pid, class));
    }
    let main = exits.iter().map(|(pid, _)| *pid).min().expect("a process exits");
    exits.sort();
    exits.into_iter().map(|(pid, class)| (pid - main, class)).collect()
}

const UNWORDABLE: &str = "** (Bad) got RuntimeError with message \"from message\" while retrieving \
                          Exception.message/1 for %Bad{x: 1}. Stacktrace:";

const BAD_EXCEPTION: &str =
    "defmodule Bad do\n  defexception [:x]\n  def message(_), do: raise(\"from message\")\nend\n";

/// An exception whose own words cannot be had says so, once, as Elixir does,
/// and the process ends there: the handler that words errors is not run again
/// for the error it raised. The line is Elixir 1.19's; the stacktrace after it
/// is not carried.
#[test]
fn an_exception_whose_message_raises_is_reported_once_in_a_spawned_process_and_in_main() {
    let spawned_source = format!("{BAD_EXCEPTION}{}", spawned("raise Bad, x: 1"));
    for (door, out) in on_every_door(&spawned_source, None) {
        let stderr = text(&out.stderr);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{door} spawned: the program goes on: {stderr}"
        );
        assert_eq!(text(&out.stdout), ":parent_continues\n", "{door} spawned");
        assert_eq!(stderr.matches(UNWORDABLE).count(), 1, "{door} spawned: {stderr:?}");
        assert!(
            is_logger_line(stderr.lines().nth(1).unwrap_or("")),
            "{door} spawned: {stderr:?}"
        );
    }
    let main_source = format!("{BAD_EXCEPTION}{}", main_runs("raise Bad, x: 1"));
    for (door, out) in on_every_door(&main_source, None) {
        let stderr = text(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{door} main: {stderr}");
        assert_eq!(stderr.matches(UNWORDABLE).count(), 1, "{door} main: {stderr:?}");
        assert!(
            stderr.starts_with(UNWORDABLE),
            "{door} main: no logger line in main: {stderr:?}"
        );
    }
}

/// A process ending by an error runs the handler that words it on its own
/// heap, and that code allocates: here a message that builds a long list, so
/// collections happen while the handler runs. The handler survives them
/// (its closure was materialised with no continuation to return to), on every
/// door. The interpreter never yields, so only the compiled door has
/// collections to observe.
#[test]
fn the_handler_that_words_an_uncaught_error_survives_collections_in_a_spawned_process() {
    let exception = "defmodule BigError do\n  defexception [:count]\n  \
                     def message(error), do: \"big \" <> Integer.to_string(length(Enum.to_list(1..error.count)))\nend\n";
    let source = format!("{exception}{}", spawned("raise BigError, count: 200000"));
    let logs = [
        unique_temp_path("fz2_process_exit_run", ".jsonl"),
        unique_temp_path("fz2_process_exit_interp", ".jsonl"),
    ];
    for (door, out) in on_every_door(&source, Some(&logs)) {
        let stderr = text(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{door}: {stderr}");
        assert_eq!(text(&out.stdout), ":parent_continues\n", "{door}");
        assert!(stderr.ends_with("** (BigError) big 200000\n"), "{door}: {stderr:?}");
    }
    let collections = |log: &PathBuf| {
        read_to_string(log)
            .expect("telemetry log")
            .lines()
            .filter(|line| line.contains("[\"fz\",\"runtime\",\"gc\"]") && line.contains("\"pid\":2,"))
            .count()
    };
    assert!(
        collections(&logs[0]) > 0,
        "the compiled door collected while the handler ran"
    );
    for log in &logs {
        let _ = remove_file(log);
    }
}
