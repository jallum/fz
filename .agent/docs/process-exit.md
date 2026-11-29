# Process exit

Every way a process ends goes through one path. The process ends with an exit
reason, the uncaught report is made once, and the process is released. This
page is the map; [exceptions](exceptions.md) holds the line wording and the
handler stack, [runtime-telemetry](runtime-telemetry.md) the `process_exited`
event.

## The exit reason

`Process.exit_reason` (`runtime/src/process.rs`) is `None` while the process
runs and the reason it ended with afterwards. `Process::end_with(class, reason)`
sets it with an `ExitClass` (`Normal`, `Shutdown`, `Error`, `Throw`, `Exit`),
the one place a process ends.

| way the process ends | reason | class |
|---|---|---|
| the function returns | `:normal` (`Node::normal_atom`, interned by `Node::new`) | `Normal` |
| an error nothing rescued | `{reason, []}` | `Error` |
| a throw nothing caught | `{{:nocatch, value}, []}` | `Throw` |
| `exit(reason)` | `reason` | `Shutdown` for `:shutdown` and `{:shutdown, _}`, `Normal` for `:normal`, else `Exit` |
| `System.halt/1` | `:normal`, with the halt recorded by the scheduler | `Normal` |

fz keeps no stacktrace, so the second element of an error or throw reason is
`[]`. `settle_exit_reason` (`sched_core.rs`, in `end_quantum`) gives a process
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

`HH:MM:SS.mmm` is the local time; `tests/fixture_matrix.rs` normalizes it
before comparing a fixture's diagnostics.

## Where signals go

`end_quantum` marks the place a process's exit signals to links and monitors
will go, between settling the reason and releasing the process. Nothing
sends signals yet.

## Tests

`tests/process_exit_test.rs` (reasons through `Process.alive?`, a raising
`message/1`, collections while the handler runs) and fixtures 02200-02209.
