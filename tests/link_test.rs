//! What a link puts on the telemetry bus: a link, an unlink and the ending of
//! a linked process are signals, each seen to be sent and then handled by the
//! process it reaches, and a linked ending that a process traps is handled as a
//! message. The program's own output is pinned by fixtures 02232-02239; this
//! observes the signals under them, on the two doors that write a telemetry
//! log, and pins one behavior Elixir cannot promise.

use std::ffi::OsStr;
use std::fs::{read_to_string, remove_file, write};
use std::process::Command;

#[path = "support/every_door.rs"]
mod every_door;
use every_door::{FZ2_BIN, on_every_door, unique_temp_path};

/// One signal event: its kind and phase, who sent it to whom, and what the
/// receiver did with an exit, once it did.
#[derive(Debug, PartialEq, Eq)]
struct Signal {
    kind: String,
    phase: String,
    from: u64,
    to: u64,
    outcome: Option<String>,
}

fn signal(kind: &str, phase: &str, from: u64, to: u64, outcome: Option<&str>) -> Signal {
    Signal {
        kind: kind.to_string(),
        phase: phase.to_string(),
        from,
        to,
        outcome: outcome.map(str::to_string),
    }
}

/// The signal events `door` (`run` or `interp`) logs for `source`, with pids
/// counted from the main process as 0.
fn signals_of(door: &str, source: &str) -> Vec<Signal> {
    let path = unique_temp_path("fz2_link", ".fz");
    let log = unique_temp_path("fz2_link", ".jsonl");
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
    let events: Vec<serde_json::Value> = text
        .lines()
        .filter(|line| line.contains("\"signal\""))
        .map(|line| serde_json::from_str(line).expect("a telemetry line is JSON"))
        .collect();
    let _ = remove_file(&path);
    let _ = remove_file(&log);
    let main = events
        .iter()
        .map(|event| event["metadata"]["from"].as_u64().unwrap())
        .min()
        .map_or(0, |lowest| lowest.min(1));
    events
        .iter()
        .map(|event| {
            let meta = &event["metadata"];
            signal(
                meta["kind"].as_str().unwrap(),
                meta["phase"].as_str().unwrap(),
                meta["from"].as_u64().unwrap() - main,
                meta["to"].as_u64().unwrap() - main,
                meta["outcome"].as_str(),
            )
        })
        .collect()
}

const LINK_THEN_UNLINK: &str = "def main() do\n  \
    me = self()\n  \
    pid = spawn(fn ->\n    receive do\n      :go -> send(me, :ended)\n    end\n  end)\n  \
    Process.link(pid)\n  \
    Process.unlink(pid)\n  \
    send(pid, :go)\n  \
    receive do\n    :ended -> dbg(:ended)\n  end\nend\n";

/// Intent: a link and an unlink are signals the other process handles, and
/// when the other process ends afterwards it has no one to tell.
#[test]
fn a_link_and_an_unlink_are_each_sent_and_then_handled() {
    for door in ["run", "interp"] {
        assert_eq!(
            signals_of(door, LINK_THEN_UNLINK),
            [
                signal("link", "sent", 0, 1, None),
                signal("unlink", "sent", 0, 1, None),
                signal("link", "handled", 0, 1, None),
                signal("unlink", "handled", 0, 1, None),
            ],
            "{door}"
        );
    }
}

const TRAPPED_ENDING: &str = "def main() do\n  \
    Process.flag(:trap_exit, true)\n  \
    pid = spawn_link(fn -> exit(:bye) end)\n  \
    receive do\n    {:EXIT, ^pid, reason} -> dbg(reason)\n  end\nend\n";

/// Intent: the ending of a linked process that a process traps is handled as a
/// message at the moment it is sent, and the unlink that follows it is the last
/// the dying process says.
#[test]
fn a_linked_ending_that_is_trapped_is_handled_as_a_message_and_the_link_is_given_up() {
    for door in ["run", "interp"] {
        assert_eq!(
            signals_of(door, TRAPPED_ENDING),
            [
                signal("link", "sent", 0, 1, None),
                signal("link", "handled", 0, 1, None),
                signal("link_exit", "handled", 1, 0, Some("message")),
                signal("unlink", "sent", 1, 0, None),
                signal("unlink", "handled", 1, 0, None),
            ],
            "{door}"
        );
    }
}

const NORMAL_THEN_BOOM: &str = "def main() do\n  \
    me = self()\n  \
    {middle, ref} = spawn_monitor(fn ->\n    \
      child = spawn_link(fn -> exit(:normal) end)\n    \
      send(me, {:child, child})\n    \
      receive do\n      :never -> :ok\n    end\n  end)\n  \
    receive do\n    {:child, _} -> :ok\n  end\n  \
    Process.exit(middle, :kill)\n  \
    receive do\n    {:DOWN, ^ref, :process, ^middle, reason} -> dbg(reason)\n  end\nend\n";

/// Intent: a linked ending of `:normal` reaches a process that does not trap as
/// a signal it ignores, and the process goes on until something else ends it.
#[test]
fn a_normal_linked_ending_is_handled_as_ignored() {
    for door in ["run", "interp"] {
        let ignored: Vec<_> = signals_of(door, NORMAL_THEN_BOOM)
            .into_iter()
            .filter(|event| event.kind == "link_exit")
            .collect();
        assert_eq!(
            ignored,
            [
                signal("link_exit", "sent", 2, 1, None),
                signal("link_exit", "handled", 2, 1, Some("ignored")),
            ],
            "{door}"
        );
    }
}

const UNLINK_AFTER_EXIT_ARRIVED: &str = "def main() do\n  \
    me = self()\n  \
    Process.flag(:trap_exit, true)\n  \
    child = spawn_link(fn -> send(me, :ending)\n    exit(:bye) end)\n  \
    receive do\n    :ending -> :ok\n  end\n  \
    ref = Process.monitor(child)\n  \
    receive do\n    {:DOWN, ^ref, :process, ^child, _} -> :ok\n  end\n  \
    Process.unlink(child)\n  \
    receive do\n    {:EXIT, ^child, reason} -> dbg({:kept, reason})\n    after 0 -> dbg(:lost)\n  end\nend\n";

/// Intent: an `{:EXIT, pid, reason}` that arrived before `Process.unlink/1` is
/// still in the mailbox afterwards.
///
/// This is a fz test and no oracle fixture because Elixir cannot promise it:
/// on BEAM, receiving the child's `:DOWN` does not mean its exit signal to this
/// process has been placed in the queue, and `unlink` then discards it, so a
/// slow child makes Elixir print `:lost`. fz runs one scheduler, and the child
/// has ended, and sent both, before the parent runs again.
#[test]
fn unlink_leaves_an_exit_message_that_already_arrived() {
    for (door, out) in on_every_door(UNLINK_AFTER_EXIT_ARRIVED, None) {
        assert!(out.status.success(), "{door}: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "{:kept, :bye}\n", "{door}");
    }
}
