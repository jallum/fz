# Process exit

Every way a process ends goes through one path. The process ends with an exit
reason, the uncaught report is made once, and the process is released. This
page is the map; [exceptions](exceptions.md) holds the line wording and the
handler stack, [runtime-telemetry](runtime-telemetry.md) the `process_exited`
event.

## The exit reason

`Process.exit_reason` (`runtime/src/process.rs`) is `None` while the process
runs and the reason it ended with afterwards. `Process::end_with(class, reason)`
sets it with an `ExitClass` (`Normal`, `Shutdown`, `Error`, `Throw`, `Exit`, `Killed`),
the one place a process ends.

| way the process ends | reason | class |
|---|---|---|
| the function returns | `:normal` (`Node::normal_atom`, interned by `Node::new`) | `Normal` |
| an error nothing rescued | `{reason, []}` | `Error` |
| a throw nothing caught | `{{:nocatch, value}, []}` | `Throw` |
| `exit(reason)` | `reason` | `Shutdown` for `:shutdown` and `{:shutdown, _}`, `Normal` for `:normal`, else `Exit` |
| an exit signal | the signal's reason, or `:killed` for `:kill` | `Killed` for `:kill`, else as `exit(reason)`; the main process is never `Normal` or `Shutdown` (see below) |
| the end of a linked process | the other process's reason, `:kill` included | as `exit(reason)`, or `Normal` ignored by a process that does not trap |
| `System.halt/1` | `:normal`, with the halt recorded by the scheduler | `Normal` |

fz keeps no stacktrace, so the second element of an error or throw reason is
`[]`. `settle_exit_reason` (`sched_core.rs`, in `end_exited`) gives a process
whose function returned `:normal`, so no ending has two spellings.

## The status

`Process::exit_status` is a function of the exit reason, as Elixir's command
line makes it (`failure::exit_status`): `:normal` and `:shutdown` give 0,
`{:shutdown, n}` gives `n`, anything else 1. `SchedulingCore::process_ended`
records it as the program's halt when the process is main (`MAIN_PID`).
`Process::ended_in_failure` is `exit_status() != 0`; the telemetry `failed`
field is derived from it, and the event names the class (`exit`).

## The uncaught report

An error nothing rescued is worded by the program's bottom handler, the
`try ... rescue` in `__entry__` (see [exceptions](exceptions.md), "The line"):

- In the first process the handler stack delivers it, as for any `try`.
- In another process the handler stack is empty. `raise` (`failure::uncaught`)
  delivers the same compiled handler: `fz_register_fallback_handler` keeps a
  copy of the record the entry pushed, with capture 0 (the continuation, which
  lives on the first process's heap) cleared to null, and `uncaught`
  materializes a closure from it for the raising process. The interpreter
  registers the entry's executable and builds the handler frame when a raise
  finds none (`register_bottom_handler`, `bottom_handler_frame` in
  `src/ir_interp/backend.rs`). `Kernel.spawn` wraps nothing.
- The compiler says which `try` that is: `Try.bottom`, set where the entry's
  body is lowered (`World::is_program_entry`) and carried through
  `LoweredTail::Try`, `BackendTail::Try` and `Term::Try`. Codegen registers the
  pushed record after a `bottom` try, and the interpreter registers its
  handler at one.
- A program that raises nothing compiles no handler and registers none.

The handler calls `Exception.__uncaught__/1`, which words the line from the
exception's own module and ends the process through `fz_end_uncaught`, with
the reason above. A throw, an exit and a raised value that is no exception are
worded in Rust (`failure_line`).

While the handler words the error, the error's `{reason, []}` waits as
`exit_reason` with class `Error`, and `Process.fallback_running` is set
(`Process::pend_error`): the process has not ended (`has_ended`), and a
collection forwards `exit_reason`. `fz_end_uncaught` ends the process with that
reason. A raise while `fallback_running` (a `message/1` that raises) ends the
process at once with Elixir's line, `** (Name) got Nested with message "..."
while retrieving Exception.message/1 for <exception>. Stacktrace:`, and the
pending reason.

## What is printed

| process | ends by | prints |
|---|---|---|
| main | error, throw, exit not a shutdown | the `** (...)` line, status 1 |
| main | return, `:shutdown`, `{:shutdown, 0}` | nothing, status 0 |
| other | error, throw | a blank line, `HH:MM:SS.mmm [error] Process #PID<0.N.G> raised an exception`, then the line |
| other | return, any `exit` | nothing |
| main | ended by an exit signal or a link | `** (EXIT from #PID<0.1.0>) ` and the reason as `Exception.format_exit/1` words it, status 1 |

`HH:MM:SS.mmm` is the local time; `tests/fixture_matrix.rs` normalizes it
before comparing a fixture's diagnostics.

## Exit signals

`Process.exit(pid, reason)` (`lib/process.fz`) calls `fz_process_exit`, which
reaches `exit_signal::exit` through the `ExecCtx::exit` hook (`exit_hook::<S>()`,
installed by the JIT, AOT and interpreter schedulers). The reason is copied into
a gift segment on the sender's heap and queued on the target as
`SignalKind::Exit(reason)`, through the same `in_queue` as a message. The target
answers it in `drain_in_queue`, in arrival order, with `Process::apply_exit`:

| reason | target traps exits (`Process::trap_exit`) | target does not |
|---|---|---|
| `:kill` | ends with `:killed`, class `Killed` | same |
| `:normal` | message `{:EXIT, from, :normal}` | ignored, unless `from` is the target itself, which ends it with `:normal` |
| any other | message `{:EXIT, from, reason}` | ends with the reason, class by the reason as for `exit/1` |

`Process.flag(:trap_exit, bool)` sets `Process::trap_exit` and returns the old
value (`fz_process_flag_trap_exit`); the flag is a `bool` in the fixed part of
`Process`, so a process that never traps pays nothing for it.

The sender's only decision is whether to wake the target, which on one scheduler
reads the target's flag exactly (it cannot run between the send and its drain):
`:kill` and any reason that ends the target wake it; `:normal` to a process that
does not trap wakes no one; a target that traps exits is not sent a signal but
the message, through `Scheduler::send`, so it wakes exactly when that message
completes its parked receive (fixture 02230).

The main process ended by a signal, `Process.exit(main, _)` from another process
or from itself and the end of a linked process alike, fails the program whatever
the reason, as Elixir's command line does (it reports that the evaluating
process died without a result): `Process::end_by_signal` gives it the class
`Exit` (`Killed` for `:kill`), so `:normal` and a shutdown are not clean
endings there, and reports `failure::signalled_main_line` through the fault
sink. The words follow `Exception.format_exit/1` for `:normal`, `:shutdown`,
`{:shutdown, detail}`, `:killed`, `:noproc`, an error `{exception, []}`, a throw
`{{:nocatch, value}, []}`, and render any other reason as a value.

A process ended by `apply_exit` runs no fz code: no handler, no `after`, no
fallback report. `drain_in_queue` stops at the signal that ended the process;
the dispatcher (`Runtime`, `aot_shim::dispatch_quantum`, the interpreter loop)
skips the quantum when `Process::has_ended()` and calls `end_quantum`, which
(`quantum_end` reads `has_ended` first) takes the stage 3 path below. The receive
the process was parked in is given up with the timer of its `after`
(`end_by_signal`; the interpreter keeps its own park record and drops it in
`abandon_receive`). Exit signals still queued behind the one that ended it are
answered as `ignored` by `end_signals`.

A process that exits itself (`pid == self()`) answers at once, with
`apply_exit` on its own heap. When that ends it, `Process.exit/2` calls
`fz_process_unwind`, a `none` extern, and the frames above unwind to the quantum
entry as they do for `System.halt/1`, before the next expression. `tests/exit_signal_test.rs`
and fixtures 02223-02231 pin the behavior.

## Where signals go

`end_exited`, the path `end_quantum` takes for a process that ended, runs stage 3: `settle_exit_reason`, then
`monitor::end_signals`, then `release_resources_at_exit`. The order is the
point: the `:DOWN` copies the reason into a gift on the dying process's heap, and
the release drops the off-heap binaries the reason may name.

`end_signals` (`runtime/src/monitor.rs`) does four things, and nothing at all
for a process whose `relations` is `None`:

1. It answers the signals still queued on the process (a monitor that arrived
   after its last dispatch).
2. For each watcher it sends `{:DOWN, ref, :process, pid, reason}` through
   `Scheduler::send`, the path `send/2` takes, so the `:DOWN` follows every
   message the process sent that watcher earlier, and a parked watcher that
   matches it is woken. It then queues a `down` signal on the watcher, which
   releases the watcher's hold on the monitor; a signal never wakes anyone.
3. For each process it is linked to (`link::end_link`) it signals the reason
   (`exit_signal::link_exit`) and then queues an `unlink` signal, so the other
   end forgets the link whether or not it was ended.
4. For each monitor the process itself holds it queues a `demonitor` signal on
   the target, so a long-lived target keeps no record of a dead watcher.

A signal (`relations::Signal`: a `SignalKind` and the sender) travels as
`GiftPayload::Signal` through the same `in_queue` a message does. A relation
signal (`Monitor`, `Demonitor` or `Down`, each with a reference, and `Link`
and `Unlink`) has an empty segment; an exit signal's segment (`Exit` and
`LinkExit`) holds its reason. The receiver applies it to its
own `Process::relations` when it drains the queue (`sched::drain_in_queue`), so
a record is written only by its owner. `Process::relations` is
`Option<Box<Relations>>`: null until a process first monitors, links, or is
monitored or linked to.
`Process.monitor/1` on a pid that names no live process, or that has ended,
makes the caller send itself `{:DOWN, ref, :process, pid, :noproc}`; a process
that monitors itself holds nothing and is never sent a `:DOWN`.

`Process.demonitor/1,2` (`monitor::demonitor`) releases the caller's hold and
queues a `demonitor` signal on the target; the `:flush` option removes a
matching `:DOWN` from the caller's own mailbox (`monitor::flush_down`). References
come from the counter `make_ref/0` draws from.

A `:DOWN` is an ordinary message in the watcher's gift queue, copied before the
sender's heap goes: it outlives the sender's heap and the reuse of its slot in
the process table (fixture 02220).

Fixtures name the pairs: 02210-02222; exit signals: 02223-02231; links: 02232-02239. See
[runtime telemetry](runtime-telemetry.md#fzruntimesignal) for the `signal`
event.

## Links

A link is recorded in `Relations::links` at both ends, once each, in the order
made. `Process.link/1` (`link::link`, the `ExecCtx::link` hook) records the
caller's end and queues a `link` signal on the other process, which records its
end when it drains its queue. `Process.unlink/1` (`link::unlink`) forgets the
caller's end and queues an `unlink` signal. Neither wakes anyone. Linking to
oneself, or again to a process already linked, changes nothing, and
unlinking a process one is not linked to changes nothing. `spawn_link/1`
(`lib/kernel.fz`) is `spawn` followed by `Process.link`.

Linking to a pid that names no live process is answered at once. A caller that
traps exits is sent `{:EXIT, pid, :noproc}` in its own mailbox and the call
returns `true`; otherwise `link::link` answers `false` and `Process.link/1`
raises `ErlangError` with `original: :noproc`.

When a process ends, `end_link` sends each linked process the reason as
`SignalKind::LinkExit`, the signal of an exit that is not a request. It takes
the route of `Process.exit/2` (`exit_signal.rs`): a target that traps exits is
sent `{:EXIT, pid, reason}` through `Scheduler::send`, so it follows every
message the ended process sent that target and wakes exactly when that message
completes a parked receive; any other target is queued the signal, which wakes
it unless the reason is `:normal`. The target answers it in `drain_in_queue`
with `Process::apply_link_exit`, which differs from `apply_exit` in two ways:
`:kill` is an ordinary reason (the target traps it as `{:EXIT, pid, :kill}`, or
ends with `:kill`), and `:normal` is ignored by a target that does not trap
whoever sent it. `:killed`, the reason of a process ended by `Process.exit(pid,
:kill)`, passes along links unchanged. The `unlink` that follows the exit makes
the other end drop its record of the ended process; a process the signal ended
applies it in `apply_pending_signals`.

A process ends only in its own quantum, so on one scheduler no exit signal can
reach a running process after the process drained its queue: a
`Process.unlink/1` is never overtaken by the ending it was meant to hide. An
`{:EXIT, ..}` message already in the mailbox stays after `Process.unlink/1`.

## Tests

`tests/monitor_test.rs` (the signal events of a monitor, a demonitor and a
monitor of an ended process), `tests/link_test.rs` (the signal events of a link,
an unlink and a linked ending, and an `{:EXIT, ..}` that survives
`Process.unlink/1`), `runtime/src/monitor_test.rs`, `runtime/src/link_test.rs` and
`runtime/src/relations_test.rs`, and `tests/process_exit_test.rs` (reasons through `Process.alive?`, a raising
`message/1`, collections while the handler runs) and fixtures 02200-02209.
