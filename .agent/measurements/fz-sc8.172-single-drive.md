# One drive per build

## Decision

A request for a macro body or a shared schema adds work to the running build.
The request retains its selected product, wait frames and position in the fact
list while another job runs. Once the queue runs dry the drive considers the
facts needed by all suspended requests before concluding that a fact cannot
be produced. This gives the compiler one place to decide when it is stuck.

A session still owns its memo and subscriptions. Queuing a second request for
an active scope preserves exclusive access to that session. A blocked
auxiliary traversal releases the session, which makes parked requests eligible.
This matters when several schemas share the program session. The former drive
stack, deferral passes, saved deferral facts and global movement counter go away.

## Experiment

Use the debug compiler from the branch root (`ef2c55a70`) and the changed
compiler. Compile this file with `fz2 --log-telemetry trace.jsonl build file.fz`.

```elixir
defp value(), do: 1
defmacro m(), do: value()
m()
```

The macro must be compiled to run during expansion. The old request server
started a drive to do that work and could return to it with its prerequisite
still outstanding. The same program now runs 1 drive instead of 7, makes 82
product requests instead of 91 and runs the same 93 jobs.

Build `tools/distill-telemetry.exs` the same way. Run each executable on
`tests/distill_telemetry/main_returns_one.jsonl` and compare it with the
golden. Run `elixir tools/distill-telemetry.exs trace.jsonl` on each build's
own trace. Count product requests, drive completions and job applications in
the public JSONL.

| Distiller AOT build | Drives | Product requests | Jobs | Derivations | Reads handed |
|---|---:|---:|---:|---:|---:|
| Branch root | 26 | 12,473 | 15,816 | 19,721 | 144,031 |
| Single drive | 1 | 12,459 | 15,816 | 19,721 | 144,031 |

Both executable reports matched the golden. Interpreting the distiller took
12,471 and 12,457 requests respectively. With one drive its largest request
count equals the total request count.

## Fixture comparison

These 18 interpreted fixtures cover the seven original quiescence regressions,
the two historical stall shapes (01148 and 01312), the recursive reach case
(00420), and additional macro, error and budget paths. Each produced one drive
on the branch. Exit status, stdout, stderr and the number of jobs matched
the branch root for each fixture. The two status-1 cases exercise diagnostics.

| Fixture | Previous drives | Previous requests | Single-drive requests | Jobs | Exit |
|---|---:|---:|---:|---:|---:|
| 00592 | 24 | 327 | 268 | 497 | 0 |
| 00593 | 25 | 440 | 376 | 825 | 0 |
| 00708 | 20 | 174 | 116 | 171 | 1 |
| 00870 | 28 | 1035 | 976 | 1850 | 0 |
| 00871 | 21 | 187 | 129 | 183 | 1 |
| 00877 | 42 | 438 | 300 | 472 | 0 |
| 00882 | 17 | 726 | 712 | 1312 | 0 |
| 01148 | 21 | 756 | 726 | 1522 | 0 |
| 01312 | 22 | 750 | 720 | 1509 | 0 |
| 00420 | 16 | 2611 | 2597 | 3940 | 0 |
| 01290 | 10 | 279 | 265 | 549 | 0 |
| 02170 | 70 | 6138 | 5987 | 8312 | 0 |
| 01868 | 14 | 11337 | 11323 | 10402 | 0 |
| 00276 | 11 | 340 | 326 | 753 | 0 |
| 00181 | 10 | 237 | 223 | 436 | 0 |
| 01817 | 11 | 329 | 315 | 643 | 0 |
| 01088 | 12 | 307 | 293 | 537 | 0 |
| 00111 | 24 | 318 | 259 | 482 | 0 |

The historical static-reach evaluation count on 00420 predates the move of
static reach to a fact. The current coverage is in `src/compiler2/reach_test.rs`.
