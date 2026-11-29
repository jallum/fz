//! What an exit signal puts on the telemetry bus: it is seen to be sent, and
//! then handled by its target with an outcome, `ended`, `message` or
//! `ignored`; a target that traps exits is sent the message directly. The
//! program's own output is pinned by fixtures 02223-02231; this observes the
//! signals under them, on the two doors that write a telemetry log.

use std::ffi::OsStr;
use std::fs::{read_to_string, remove_file, write};
use std::process::Command;

#[path = "support/every_door.rs"]
mod every_door;
use every_door::{FZ2_BIN, on_every_door, unique_temp_path};

/// One exit signal event: its phase, who sent it to whom, and what its target
/// did with it, once it did.
#[derive(Debug, PartialEq, Eq)]
struct Exit {
    phase: &'static str,
    from: u64,
    to: u64,
    outcome: Option<&'static str>,
}

fn sent(from: u64, to: u64) -> Exit {
    Exit {
        phase: "sent",
        from,
        to,
        outcome: None,
    }
}

fn handled(from: u64, to: u64, outcome: &'static str) -> Exit {
    Exit {
        phase: "handled",
        from,
        to,
        outcome: Some(outcome),
    }
}

/// The telemetry events `door` (`run` or `interp`) logs for `source`.
fn events_of(door: &str, source: &str) -> Vec<serde_json::Value> {
    let path = unique_temp_path("fz2_exit_signal", ".fz");
    let log = unique_temp_path("fz2_exit_signal", ".jsonl");
    write(&path, source).expect("write program");
    let out = Command::new(FZ2_BIN)
        .args([
            OsStr::new("--log-telemetry"),
            log.as_os_str(),
            OsStr::new(door),
            path.as_os_str(),
        ])
        .output()
        .expect("invoke fz2");
    assert!(out.status.success(), "{door}: {}", String::from_utf8_lossy(&out.stderr));
    let text = read_to_string(&log).expect("the telemetry log");
    let _ = remove_file(&path);
    let _ = remove_file(&log);
    text.lines()
        .map(|line| serde_json::from_str(line).expect("a telemetry line is JSON"))
        .collect()
}

/// The exit signal events of `door`, with pids counted from the main process
/// as 0.
fn exits_of(door: &str, source: &str) -> Vec<Exit> {
    let events = events_of(door, source);
    let signals: Vec<_> = events
        .iter()
        .filter(|event| event["metadata"]["kind"] == "exit" && event["metadata"]["phase"].is_string())
        .collect();
    let main = events
        .iter()
        .filter(|event| event["metadata"]["phase"].is_string())
        .map(|event| event["metadata"]["from"].as_u64().unwrap())
        .min()
        .map_or(0, |lowest| lowest.min(1));
    signals
        .iter()
        .map(|event| {
            let meta = &event["metadata"];
            Exit {
                phase: if meta["phase"] == "sent" { "sent" } else { "handled" },
                from: meta["from"].as_u64().unwrap() - main,
                to: meta["to"].as_u64().unwrap() - main,
                outcome: meta["outcome"].as_str().map(|name| match name {
                    "ended" => "ended",
                    "message" => "message",
                    "ignored" => "ignored",
                    other => panic!("an unknown outcome {other}"),
                }),
            }
        })
        .collect()
}

const NORMAL_THEN_BOOM: &str = "def main() do\n  \
    me = self()\n  \
    pid = spawn(fn ->\n    receive do\n      {:ping, from} -> send(from, :pong)\n    end\n    \
      receive do\n      :never -> :ok\n    end\n  end)\n  \
    Process.exit(pid, :normal)\n  \
    send(pid, {:ping, me})\n  \
    receive do\n    :pong -> :ok\n  end\n  \
    ref = Process.monitor(pid)\n  \
    Process.exit(pid, :boom)\n  \
    receive do\n    {:DOWN, ^ref, :process, ^pid, _} -> :ok\n  end\nend\n";

/// Intent: `:normal` to a process that does not trap is handled as ignored and
/// leaves it running; any other reason is handled as ended.
#[test]
fn an_exit_signal_is_handled_as_ignored_or_ended() {
    for door in ["run", "interp"] {
        assert_eq!(
            exits_of(door, NORMAL_THEN_BOOM),
            [sent(0, 1), handled(0, 1, "ignored"), sent(0, 1), handled(0, 1, "ended"),],
            "{door}"
        );
    }
}

const TRAPPING_TARGET: &str = "def main() do\n  \
    me = self()\n  \
    pid = spawn(fn ->\n    Process.flag(:trap_exit, true)\n    send(me, :trapping)\n    \
      receive do\n      {:EXIT, _, _} -> send(me, :got)\n    end\n  end)\n  \
    receive do\n    :trapping -> :ok\n  end\n  \
    Process.exit(pid, :boom)\n  \
    receive do\n    :got -> :ok\n  end\nend\n";

/// Intent: a process that traps exits is sent the message at once, so its
/// signal is handled as a message and never queued as a signal.
#[test]
fn an_exit_signal_to_a_trapping_process_is_handled_as_a_message() {
    for door in ["run", "interp"] {
        assert_eq!(exits_of(door, TRAPPING_TARGET), [handled(0, 1, "message")], "{door}");
    }
}

const SELF_EXIT_TRAPPING: &str = "def main() do\n  \
    Process.flag(:trap_exit, true)\n  \
    Process.exit(self(), :boom)\n  \
    receive do\n    {:EXIT, _, _} -> :ok\n  end\nend\n";

/// Intent: a process that exits itself answers the signal at once, and
/// trapping turns it into a message.
#[test]
fn an_exit_signal_a_process_sends_itself_is_handled_at_once() {
    for door in ["run", "interp"] {
        assert_eq!(exits_of(door, SELF_EXIT_TRAPPING), [handled(0, 0, "message")], "{door}");
    }
}

const KILL_PARKED_WITH_AFTER: &str = "def main() do\n  \
    me = self()\n  \
    {pid, ref} = spawn_monitor(fn ->\n    send(me, :ready)\n    receive do\n      :never -> :ok\n      after 60_000 -> :late\n    end\n  end)\n  \
    receive do\n    :ready -> :ok\n  end\n  \
    Process.exit(pid, :kill)\n  \
    receive do\n    {:DOWN, ^ref, :process, ^pid, _} -> :ok\n  end\nend\n";

/// Intent: a process ended while parked in a receive with an `after` gives up
/// the timer, so nothing waits for a deadline of a process that is gone.
#[test]
fn a_process_killed_in_a_receive_after_cancels_its_timer() {
    for door in ["run", "interp"] {
        let events = events_of(door, KILL_PARKED_WITH_AFTER);
        let cancelled = events
            .iter()
            .filter(|event| event["name"].to_string().contains("cancelled"))
            .count();
        let armed = events
            .iter()
            .filter(|event| event["name"].to_string().contains("armed"))
            .count();
        assert_eq!((armed, cancelled), (1, 1), "{door}");
    }
}

const UNKNOWN_FLAG: &str = "def main() do\n  \
    try do\n    Process.flag(String.to_atom(\"foo\"), true)\n  rescue\n    e -> IO.write(Exception.message(e))\n  end\n  \
    try do\n    send(self(), 1)\n    Process.flag(:trap_exit, receive do\n      value -> value\n    end)\n  rescue\n    e -> IO.write(Exception.message(e))\n  end\nend\n";

/// Intent: only `:trap_exit` is a flag a process can set, and only to a
/// boolean; a flag or value the compiler cannot rule out raises the
/// `ArgumentError` Elixir 1.19 raises for it, on every door.
#[test]
fn a_flag_other_than_trap_exit_with_a_boolean_raises() {
    for (door, out) in on_every_door(UNKNOWN_FLAG, None) {
        assert!(out.status.success(), "{door}: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "errors were found at the given arguments:\n\n  * 1st argument: invalid process flag\n\
             errors were found at the given arguments:\n\n  * 2nd argument: invalid value for this process flag\n",
            "{door}"
        );
    }
}
