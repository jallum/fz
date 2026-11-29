//! What a monitor puts on the telemetry bus: a request and an end are signals,
//! and each one is seen to be sent and then handled by the process it reaches.
//! The program's own output is pinned by the numbered fixtures; this observes
//! the signals under them, on the two doors that write a telemetry log.

use std::ffi::OsStr;
use std::fs::{read_to_string, remove_file, write};
use std::process::Command;

#[path = "support/every_door.rs"]
mod every_door;
use every_door::{FZ2_BIN, on_every_door, unique_temp_path};

/// One signal event: its kind, its phase, and who sent it to whom.
#[derive(Debug, PartialEq, Eq)]
struct Signal {
    kind: String,
    phase: String,
    from: u64,
    to: u64,
}

fn signal(kind: &str, phase: &str, from: u64, to: u64) -> Signal {
    Signal {
        kind: kind.to_string(),
        phase: phase.to_string(),
        from,
        to,
    }
}

/// The signal events `door` (`run` or `interp`) logs for `source`, with pids
/// counted from the main process as 0.
fn signals_of(door: &str, source: &str) -> Vec<Signal> {
    let path = unique_temp_path("fz2_monitor", ".fz");
    let log = unique_temp_path("fz2_monitor", ".jsonl");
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
        .min();
    let main = main.map_or(0, |lowest| lowest.min(1));
    events
        .iter()
        .map(|event| {
            let meta = &event["metadata"];
            signal(
                meta["kind"].as_str().unwrap(),
                meta["phase"].as_str().unwrap(),
                meta["from"].as_u64().unwrap() - main,
                meta["to"].as_u64().unwrap() - main,
            )
        })
        .collect()
}

const MONITOR_THEN_END: &str = "def main() do\n  \
    pid = spawn(fn -> exit(:bye) end)\n  \
    ref = Process.monitor(pid)\n  \
    receive do\n    {:DOWN, ^ref, :process, ^pid, reason} -> dbg(reason)\n  end\nend\n";

const MONITOR_THEN_GIVE_UP: &str = "def main() do\n  \
    me = self()\n  \
    pid = spawn(fn -> receive do\n      :go -> send(me, :ended)\n    end\n  end)\n  \
    ref = Process.monitor(pid)\n  \
    Process.demonitor(ref)\n  \
    send(pid, :go)\n  \
    receive do\n    :ended -> dbg(:ended)\n  end\nend\n";

const MONITOR_OF_ENDED: &str = "def wait(pid), do: if Process.alive?(pid), do: wait(pid), else: :ok\n\
    def main() do\n  \
    me = self()\n  \
    pid = spawn(fn ->\n    send(me, :ending)\n    :ok\n  end)\n  \
    receive do\n    :ending -> wait(pid)\n  end\n  \
    ref = Process.monitor(pid)\n  \
    receive do\n    {:DOWN, ^ref, :process, ^pid, reason} -> dbg(reason)\n  end\nend\n";

/// Intent: a monitor is a signal the target handles, and the end of the target
/// is a down signal the watcher handles, after the `:DOWN` message was sent.
#[test]
fn a_monitor_and_the_end_it_waits_for_are_each_sent_and_then_handled() {
    for door in ["run", "interp"] {
        assert_eq!(
            signals_of(door, MONITOR_THEN_END),
            [
                signal("monitor", "sent", 0, 1),
                signal("monitor", "handled", 0, 1),
                signal("down", "sent", 1, 0),
                signal("down", "handled", 1, 0),
            ],
            "{door}"
        );
    }
}

/// Intent: giving a monitor up reaches the target as a signal, and the
/// target's end then has no one to tell.
#[test]
fn a_demonitor_reaches_the_target_and_its_end_tells_no_one() {
    for door in ["run", "interp"] {
        let events = signals_of(door, MONITOR_THEN_GIVE_UP);
        assert_eq!(
            events,
            [
                signal("monitor", "sent", 0, 1),
                signal("demonitor", "sent", 0, 1),
                signal("monitor", "handled", 0, 1),
                signal("demonitor", "handled", 0, 1),
            ],
            "{door}"
        );
    }
}

/// Intent: a monitor of a process that is gone is answered by the watcher's
/// own mailbox, with no signal to anyone.
#[test]
fn a_monitor_of_an_ended_process_sends_no_signal() {
    for door in ["run", "interp"] {
        assert_eq!(signals_of(door, MONITOR_OF_ENDED), [], "{door}");
    }
}

const DEMONITOR_AFTER_DOWN: &str = "def main() do\n  \
    me = self()\n  \
    {pid, ref} = spawn_monitor(fn ->\n    send(me, :ending)\n    exit(:bye)\n  end)\n  \
    receive do\n    :ending -> :ok\n  end\n  \
    dbg(Process.demonitor(ref))\n  \
    receive do\n    {:DOWN, ^ref, :process, ^pid, why} -> dbg({:kept, why})\n    after 0 -> dbg(:lost)\n  end\nend\n";

/// Intent: `Process.demonitor/1` without `:flush` leaves in the mailbox a
/// `:DOWN` that had already arrived.
///
/// This is a fz test and no oracle fixture because Elixir cannot promise it:
/// on BEAM, receiving `:ending` does not mean the child has exited, and once
/// `demonitor` returns no `:DOWN` for that reference is placed in the queue, so
/// a slow child makes Elixir print `:lost`. fz runs one scheduler, and the
/// child has ended before the parent runs again, so here the `:DOWN` is always
/// already in the mailbox.
#[test]
fn demonitor_without_flush_leaves_a_down_that_already_arrived() {
    for (door, out) in on_every_door(DEMONITOR_AFTER_DOWN, None) {
        assert!(out.status.success(), "{door}: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "true\n{:kept, :bye}\n", "{door}");
    }
}
