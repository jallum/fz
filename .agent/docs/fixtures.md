# Fixtures

A fixture is a small `.fz` program that proves one thing about the language
and proves it on every execution path that applies. `fixtures/` is its home: a
flat directory of `NNNNN_name.fz` files, each numbered, each carrying a
`purpose:` in its frontmatter, each discovered by both the behavioural matrix
and, by number, the compiler2 test harness. `fixtures2/` is the directory
`fixtures/` is draining: its top level still holds numbered compiler-contract
fixtures, moved into `fixtures/` as the tests that use them are touched.

`tests/fixture_matrix.rs` is the behavioural harness: it discovers every `.fz`
under `fixtures/`, reads the source-frontmatter block
at the top, and runs the file through the compiler2 matrix (`run`, `interp`,
`build`) unless the filename narrows that set. It scores each run against
sibling sidecars. The same file also holds a set of static trials (the Elixir
oracle, compiler2 metrics, CLIF-shape proofs, the fixture self-description
check) that don't fit the per-path mould.

A compiler2 unit test reaches a fixture by number, never by an inline source
string: `Drive::fixture(559)` (in `src/compiler2/drive_harness.rs`) finds
`fixtures/00559_*.fz`, falling back to `fixtures2/00559_*.fz` while a fixture
that number's tests still use has not yet moved. `.settle()` drives it to
`DriveOutcome::Resolved` and returns a `Settled` exposing the settled
`Compiler2`, its telemetry captures, and lookup methods (`function`, `module`,
`lowered_body`, `backend_program`, and more) for whatever the test needs to
read back.

## Anatomy

```text
fixtures/<NNNNN>_<name>.fz
fixtures/<NNNNN>_<name>.expected.txt
fixtures/<NNNNN>_<name>.expected.<path>.txt
fixtures/<NNNNN>_<name>.expected.diagnostics
fixtures/<NNNNN>_<name>.expected.<path>.diagnostics
fixtures/<NNNNN>_<name>.expected.stderr
fixtures/<NNNNN>_<name>.expected.<path>.stderr
fixtures/<NNNNN>_<name>.oracle.exs
```

A `.oracle.exs` exists only for a fixture whose program is not Elixir: one
that tests fz-only syntax or library (see the oracle section).

`discover()` returns every `.fz` under `fixtures/`, sorted by name. The matrix
derives every sidecar path from the file stem.

### Frontmatter

The source file opens with a `#---`-delimited comment block parsed by
`parse_fixture_metadata` and the matrix harness. It is a tiny keyed grammar,
only the keys below:

- `purpose:` — the one-line description (required). Single source of truth for
  the fixture's headline.
- `kind:` — `run` or `test`. Defaults to `run` when the source defines a `main`,
  otherwise `test`. A script fixture (top-level expressions, no `def main`)
  declares `kind: run`, since the default is a text search for `def main(`. Decides which compiler2 front-door subcommand runs (see the
  matrix).
- `expect:` — `success` (default), `abort`, or `diagnostic` (the pass/fail
  contract; see below).
- `diagnostic.code:` — for `expect: diagnostic` fixtures, the telemetry code to
  assert (e.g. `spec/violation`).
- `defer:` — a rationale for whole-fixture deferral. The fixture then runs
  nowhere and surfaces as an ignored trial carrying the rationale.
- `defer.<path>:` — optional per-path deferral, where `<path>` is `run`,
  `interp`, or `build`.
- `oracle:` — `self` when the fixture's source is an Elixir program: Elixir
  runs the fixture file itself, and its output owns `expected.txt`. Otherwise
  the relative path to a sibling Elixir twin, for a fixture whose program is
  not Elixir.
- `oracle.stamp:` — 16 lowercase hex digits, only with `oracle`: the stamp of
  the pair Elixir last confirmed (see the oracle section). Written by
  `ORACLE=regen`, never by hand.
- `args:` — the program's command line. The tokens are split on whitespace
  outside double quotes; a quoted token keeps its spaces and may be empty
  (`args: -- "" "a b"` is three arguments). The matrix passes them after the
  source path to `fz2 run|interp`, to the built binary, and to the `elixir`
  oracle, so `System.argv()` is checked against Elixir on every path. A
  `kind: test` fixture takes none.
- `timeout.<path>_secs:` — per-path CPU-limit override (the wall ceiling stays the fixed hang backstop).

Every `fixtures/*.fz` file's stem matches `NNNNN_name` and its number is
unique across `fixtures/` and `fixtures2/`, checked by the static trial
`fixtures_describe_themselves`. `fixtures2/` predates both rules and is not
held to them.

A fixture renamed to `NNNNN_name.fz.disabled` waits on a ticket: it is that
ticket's acceptance program, and the ticket renames it back to `.fz`. The
matrix discovers only `.fz` files, so it does not run, and its golden stays
beside it.

Fixtures already live in that comment-frontmatter form:

```text
#---
# purpose: closure call stays indirect
# root: main/0
# assert.metric.semantic.callsites: 2
# assert.edge: main/0[] | @66-71 | closure | main/0#lambda@0/1
# snapshot.call_edges: call_edges
#---
```

### Reserved ranges

Fixture numbers are allocated in blocks of 100 per stack. A new fixture takes
the next free number inside its own block, and nobody takes a number outside
their block. A new epic claims the next free block and adds a row here; the
table changes only then. Fixtures numbered before `00600` predate blocks.
`fixtures_lie_in_claimed_blocks` in `tests/fixture_matrix.rs` reads the rows
and fails for a fixture whose number lies in no claimed block, and
`fixtures_describe_themselves` fails when two fixtures share a number.

The next free number in a block is one past the highest existing
`fixtures/<number>_*` file in it, skipping numbers that open PRs have taken:

```sh
ls fixtures | grep -o '^[0-9]\{5\}' | sort -u | awk '$1 >= 1780 && $1 <= 1819' | tail -1
gh pr list --state open --limit 200 --json files --jq '.[].files[].path' | grep -o '^fixtures/[0-9]\{5\}' | sort -u
```

| Block | Owner |
| ----- | ----- |
| `00001-00599` | none; they predate blocks |
| `00600-00799` | fz-sc8 |
| `00800-00899` | fz-3ul |
| `00900-00999` | fz-a9y |
| `01000-01039` | fz-sc8 (stack #274) |
| `01040-01059` | fz-sc8 (session fz-38: .77, .105) |
| `01060-01079` | fz-sc8 (stack #274) |
| `01080-01099` | fz-348 / fz-rs7 |
| `01100-01119` | fz-rs7 |
| `01120-01199` | fz-sc8 |
| `01200-01229` | fz-iqp |
| `01230-01249` | fz-rba |
| `01250-01259` | fz-75e / fz-d7w / fz-9x7 |
| `01260-01279` | fz-xxd |
| `01280-01289` | fz-968 |
| `01290-01299` | fz-t93 (`01293-01296`: fz-9x7.1) |
| `01300-01319` | fz-3sy |
| `01320-01339` | fz-nml |
| `01340-01359` | fz-9zq |
| `01360-01379` | fz-sc8 |
| `01380-01399` | fz-nhb |
| `01400-01699` | fz-p8p |
| `01700-01719` | fz-nml |
| `01720-01739` | fz-3sy |
| `01740-01759` | fz-9x7 |
| `01760-01779` | fz-sc8 |
| `01780-01819` | fz-mue |
| `01820-01859` | fz-9e2 |
| `01860-01879` | fz-mue integration (OTP json.erl) |
| `01880-01899` | fz-yh5 |
| `01900-01959` | fz-mue |
| `01960-01979` | fz-9zq |
| `01980-01999` | fz-sc8 |
| `02000-02019` | fz-yh5 |
| `02020-02039` | fz-yh5 |
| `02040-02079` | fz-mue |
| `02100-02119` | fz-sc8 (the `01980-01999` block is full) |
| `02120-02139` | fz-9x7 (the `01740-01759` block is full) |
| `02140-02159` | fz-sc8 (the `02100-02119` block is full; `02120-02139` is fz-9x7) |
| `02160-02179` | fz-sc8 (the `02140-02159` block is full) |
| `02180-02199` | fz-5bq |
| `02200-02239` | fz-wgn |
| `02240-02259` | fz-ep5 |
| `02260-02279` | fz-sc8 (the `02140-02159` and `02160-02179` blocks are full) |

A fixture orders its processes with messages and never by a timing margin: an
`after` timeout is `0` when mail is already in the mailbox or nothing is
expected, a single `after` that is meant to fire is the smallest positive value,
and a receive whose message must beat its timeout carries a bound no healthy run
reaches (60000 ms) so a lost message is a hang the guard names, not a different
output. Where the fact under test is the order of the runtime's own timers, the
fixture fixes its output with messages and the order is read from
`fz.runtime.timer.*` telemetry (see [runtime telemetry](runtime-telemetry.md#fzruntimetimer)).

Behavioural routing lives in the filename when a fixture is path-specific.
Ordinary fixtures run on all three compiler2 paths by default. A prefix before
the first `-` narrows that set: `j` means `run`, `i` means `interp`, and `a`
means `build`. Examples:

- `a-resource_dtor.fz` runs only on `build`.
- `00001_ja-some_fixture.fz` runs on `run` and `build`.

This is raw source metadata, not language syntax. The parser sees ordinary
comments; fixtures2 metadata readers parse the leading block directly from the
fixture text so one file owns the program, its behavioural matrix metadata, its
compiler-shape claims, and any explanatory prose that follows.

Optional prose lives immediately below the frontmatter as ordinary `#` comments.
It is a plain statement of present-tense facts about what the fixture proves.
Most fixtures are frontmatter-only.

## The compiler2 matrix

The custom `libtest-mimic` harness defaults to terse output, matching the
repository's `.cargo/config.toml` default for standard Rust tests. Cargo does
not forward its quiet setting to `harness = false` targets, so the fixture
harness sets its own default. Pass `-- --format pretty` to show individual trial
names again. Failures retain their names and diagnostics in either format.

Each applicable path becomes its own `cargo test` trial named
`matrix::<fixture>::<path>`. `cargo test add1` filters to one fixture;
`cargo test ::build` filters to one leg across all fixtures. `run_path` drives
each path:

| path     | driver                                                                            |
|----------|------------------------------------------------------------------------------------|
| `run`    | `fz2 run <fixture.fz>` (or `fz2 test <fixture.fz>` when `kind: test`)              |
| `interp` | `fz2 interp <fixture.fz>` (or `fz2 test --interp <fixture.fz>` when `kind: test`)  |
| `build`  | `fz2 build <fixture.fz> -o <tmp>` then run the binary                              |

`fz2 test` discovers every `test(:name) do ... end` item in the source — at
top level or nested inside a `defmodule` — and runs each as its own root, one
subprocess per test (a check that raises aborts its process on the JIT backend,
so sibling tests must not share one). `--interp` runs each discovered test
through the backend interpreter instead of the JIT. A test nested in a
`defmodule` is qualified by its enclosing module's dotted alias in both its
display name and its root (e.g. `MathTest.test_helper`); a top-level test is
unqualified.

The `build` leg only runs `kind: run` fixtures; a `kind: test` fixture declares
that leg deferred (an ignored trial) because compiler2 does not run `test`
fixtures through an AOT-built binary — there is no single `main/0` to build
against, since each discovered test is its own root.

Each runner captures a `Ran { status, stdout, diagnostics }` with *no* verdict
applied. `check()` then applies the fixture's `expect:` policy in one place, so
the pass/fail rule is not re-derived per path.

### Pass/fail rules

`expect: success` (the default): the path passes when the process exits 0 **and**
stdout matches its golden **and** diagnostics match their golden. Goldens resolve
per-path-first: `expected.<path>.txt` if present else `expected.txt`, likewise
for `.diagnostics`. An absent golden means "expect empty" — the path must produce
no stdout (or no diagnostics). Any nonzero exit fails before output is compared.

A fixture flips that contract to pin a *negative* claim:

- `expect: abort` — a run-time abort: the main process fails. The path passes
  when the process exits *1* and its stderr **contains** the `expected.stderr`
  golden as a substring. A substring (not exact match) keeps per-path prefixes
  and absolute source paths out of the pin. An abort fixture with an oracle
  also compares its stdout with `expected.txt`, the stdout Elixir printed
  before the same failure; Elixir's stderr must contain the same
  `expected.stderr` line.
- `expect: diagnostic` — a compile-time rejection. Same nonzero-exit
  requirement, but when the fixture declares `diagnostic.code`, the matrix
  reruns the path with telemetry and asserts a `["fz","diag","error"]` event
  carrying that code; rendered stderr is free to change. Without
  `diagnostic.code` it falls back to the `expected.stderr` substring check.

For `build`, compile and run are distinct steps. `expect: success`/`abort` require
the build to succeed first, then judge the binary's exit. `expect: diagnostic`
expects the *build itself* to fail, so the build outcome is what `check()` judges
— there is no binary to run.

A deferral, whether `defer:`, `defer.<path>:` or the `kind: test` build leg, is an
ignored trial whose kind is the reason (`--list --ignored` names each); forced to
run with `--include-ignored` it fails, so no trial passes without checking. The
default per-fixture limit is `DEFAULT_FIXTURE_CPU_LIMIT` = 20s **of CPU** (40s when the
test binary is built under `cargo llvm-cov`, which sets `cfg(coverage)`; instrumented
code runs several times slower): the user
plus system time of the child and every member of its process group, read about
every 200 ms while it runs (`/proc/<pid>/stat` on Linux, `proc_pid_rusage` on
macOS; `tests/fixture_matrix/child_limit.rs`). A child waiting for a core under
machine load is not charged for the wait, so the limit measures the program, not
the machine. It is deliberately generous: it detects nontermination, not
compiler performance. Performance regressions require deterministic work
counters from telemetry. A hung child spends no CPU, so every limit also has a
wall-clock ceiling, a fixed 200s hang backstop independent of its CPU limit,
so a child that runs always meets its CPU limit first. Every failure names
both numbers: `<label> exceeded 20s of CPU (wall 31.2s)` (40s in a coverage build) or `<label> exceeded the
200s wall ceiling (CPU 0.3s)`. A descendant that leaves the process group
(`setsid`) is not charged. `run`/`interp` have two phases: a setup limit starts at
spawn, then each execution-ready byte opens a new window for the execution limit
(charged from the CPU the group had spent at that byte),
so every program a command starts gets its own window. The byte is written by `signal_execution_ready` immediately before the
root process starts — after parsing, the fixpoint drive, the backend product and
Cranelift — so the setup guard covers the whole compile and the execution guard
covers only the running program. The same seam emits
`fz.runtime.execution_ready`, which is how a test orders the boundary against
compiler work (see [runtime telemetry](runtime-telemetry.md)).
`execution_guard_covers_the_program_not_the_compile` pins the byte's position
end to end: a compile-heavy fixture runs under a two-second execution CPU limit,
which only a byte written ahead of the compile can blow.

`kind: test` announces once per test, from inside the child process that runs
it, so each test's program gets its own execution window. The residual is
exact: the compile of test N+1 happens inside test N's execution window, under
the same CPU limit, and only the first test's compile is covered by the setup
guard. The parent `fz2 test` runs no program and writes no byte, so a `kind:
test` command that starts no program at all is caught the same way any other is.
Ending without starting a program, or holding the pipe open past the setup guard
without starting one, is a harness failure; the runner terminates the command
group and reports the missing boundary.
The readiness descriptor is opaque: commands that need to control it must use
descriptor syscalls rather than shell redirection grammar, which does not cover
every valid descriptor number.

`FixtureCommandState` owns the readiness verdict, and the fixture's own
`expect:` decides it — `ExecutionBoundary::Announced` for `expect: success` and
`expect: abort`, `ExecutionBoundary::Refused` for `expect: diagnostic`. An
announced command that ends with zero bytes is `MissingExecutionReady`,
reported as `<label> never started a program (0 readiness bytes); stderr:
<stderr>`; the exit status does not stand in for the boundary, because an
`expect: abort` program exits nonzero after running. A refused command that
announces a program is `UnexpectedExecutionReady`, reported as `<label> started
a program (<n> readiness bytes) though the fixture declares the compiler must
refuse it` — the compiler accepted a source it was told to reject. A refused
command that starts nothing hands its status and stderr to the fixture's own
diagnostic comparison. Both verdicts are reported after group teardown and
leader reaping. Pipe EOF is not a verdict on its own; it only ends the drain,
and a leader that closed the descriptor without starting a program is still
bounded by the setup guard. The runner samples process status before draining
readiness so a final byte from an exited child is counted before classification.
An inherited writer cannot conceal a leader that starts no program, and
capturing stderr never waits for inherited writers.

`build` compilation, including an `expect: diagnostic` build, starts the default
CPU limit (20s; 40s in a coverage build) at spawn. A successful build's binary then gets its own execution
limit, also starting at spawn; an Elixir oracle does likewise. A
`timeout.<path>_secs` entry replaces the default execution CPU limit for that path
(its wall ceiling stays the 200s hang backstop); the setup and compilation limits stay at the
central default policy. Output is captured
in anonymous temporary regular files, so output collection does not wait for
inherited descriptors to close. On expiry or a lifecycle error, the runner
signals its process group, falls back to signaling its owned child directly if
needed, and does not return until the child is reaped. That teardown contract
owns delegated roots that remain in the command's group; detached daemons are
outside fixture-runner ownership.

`reserve_temp_file` reserves each telemetry path with exclusive file creation
before spawning its writer. It shares that ownership mechanism with anonymous
stdout/stderr captures; timestamps do not establish uniqueness. The logged
invocation keeps the reservation through child completion and the final read,
then drops it, which removes the file. Errors and unwinding release the
reservation too. The CLI owns
its telemetry bus inside dispatch, so diagnostic returns drop and flush the
JSONL writer before process exit. A missing or unreadable completed log is a
hard failure, not an empty observation.

### Temp paths

Every integration-test target takes its temp paths from `tests/support`:
`ScratchPath::new(prefix, suffix)` is a path under the temp dir named by prefix,
pid and a per-process counter, and dropping it removes the file, the directory
tree and the `<path>.o` a link leaves beside its output. A test that panics or
returns early therefore leaves nothing for a recycled pid to collide with. CI
gives the test run a `TMPDIR` of its own and runs
`.github/scripts/no-temp-leftovers` on it afterwards; `tests/no_temp_leftovers_test.rs`
pins what the script refuses.

### BLESS

`BLESS=1 cargo test fixture_matrix` rewrites `expected.txt` /
`expected.<path>.txt` and `.diagnostics` from current output, and seeds a
missing `expected.stderr` with full captured stderr (the author then trims it to
the stable line). On a non-bless failure the actual output is dropped at
`<name>.actual.txt`, `.actual.diagnostics`, or `.actual.stderr` for diffing.
These `actual.*` files are gitignored.

### The Elixir oracle

A fixture that declares an `oracle` makes "matches Elixir" mechanical. The
single static trial `oracle_goldens_match_elixir` runs each oracle fixture's
Elixir program under the real `elixir` binary, with Elixir's logger silenced
(`--erl "-logger level none"`): the report the logger prints on stdout when a
spawned process crashes races the program's exit and is not program output.

**`oracle: self`** is the form for every fixture whose source is an Elixir
program: Elixir runs the very file fz runs, with the same `args:`. Such a
fixture keeps its functions inside modules, as Elixir requires: a program with
a `main` writes `defmodule Main do ... def main() ... end` followed by
`Main.main()`, or writes its top-level statements in script form. It prints
with `IO.inspect`, not `dbg` (Elixir's `dbg` also prints the source and its
location), and raises a plain value with `:erlang.error/1`.

**A twin** (`oracle: <file>.exs`) is kept only for a fixture whose source is
not valid Elixir or whose output Elixir does not share: `extern`, the `%` operator, a guard that calls a `def` or a `defp` helper that is not a `defguard` shape (several clauses, a pattern), a top-level call to a later `def`,
fz-only library functions (`range/3`, `compare/2`, `Utf8`, ...),
`__MODULE__` outside a module, an `Enumerable` that implements fz's
`reduce_while`, a macro that unquotes a map, or `dbg`'s own rendering. The twin is the Elixir program whose output the fixture
must match; for an `expect: abort` fixture it also fails uncaught.

**A successful fixture**: Elixir exits 0 and its normalized stdout equals
`expected.txt`. The per-path matrix trials independently reproduce that same
golden, so `fz == Elixir` holds transitively.

**An `expect: abort` fixture**: Elixir's own uncaught failure is the oracle,
whichever form the oracle takes. Elixir exits 1, its stderr contains `expected.stderr`
(for an uncaught throw, Elixir's first stderr line is fz's banner,
`** (throw) {:ball, 1}`), and its stdout equals `expected.txt`. The fz paths
compare their stdout with the same `expected.txt`, so an aborting program's
output is checked against Elixir as a successful one's is.

**The stamp.** The header's `oracle.stamp` is a 64-bit FNV-1a, written as 16
lowercase hex digits (`fz_fixture_metadata::oracle_stamp`), over the oracle
program bytes, a 0 byte, the `expected.txt` bytes on disk (empty when the file
is absent), a 0 byte, and each `args:` token followed by a 0 byte. For `oracle: self` the program
bytes are the fixture source with its `oracle.stamp` line removed, since a
stamp cannot hash itself. It detects
that a pair changed since Elixir last confirmed it; it is not a security
boundary.

**Default run.** A pair whose header stamp equals the stamp of what is on disk
does not start Elixir. A pair with a different or missing stamp is run and
compared; if Elixir agrees but the stamp is stale or missing, the trial fails
and names the regen command, so the tree never carries a wrong stamp. The
tests `oracle_stamps_in_the_tree_are_current_so_no_elixir_starts` and
`oracle_unchanged_pair_does_not_start_elixir` observe the spawn through
`OracleVerdict::spawned_elixir`, set on the production path.

**Modes**, selected by environment variables on that trial:

- `ORACLE=regen` runs Elixir for each pair, rewrites `expected.txt` only when
  its normalized text differs from Elixir's normalized output (a matching
  golden stays byte for byte; empty output removes the file), and writes the
  pair's `oracle.stamp` after the `oracle:` line. It runs Elixir twice per
  pair and, when the two outputs differ, writes nothing and fails naming the
  fixture with both outputs. It requires `ORACLE_FIXTURE`; a bare
  `ORACLE=regen` panics with a message saying to name the fixture.
- `ORACLE=check` runs Elixir for every pair, ignoring stamps, and fails on any
  difference from the golden. Stamps do not hash the Elixir version, so CI
  runs it on every pull request whose `.github/workflows/ci.yml` changes an
  `otp-version` or `elixir-version` line (`.github/scripts/beam-pins` decides).
- `ORACLE_FIXTURE=<stem>` narrows either mode to one fixture.

**One defined output.** An oracle fixture prints what Elixir defines, so a
result Elixir leaves unordered is normalized in the source: a map printed with
`IO.inspect(x, custom_options: [sort_maps: true])`, or a map's enumeration
passed through `Enum.sort`. A small atom-keyed map otherwise iterates in
atom-creation order, which varies per VM start.

```
ORACLE=regen cargo test --test fixture_matrix oracle_goldens_match_elixir
ORACLE=regen ORACLE_FIXTURE=<stem> cargo test --test fixture_matrix oracle_goldens_match_elixir
ORACLE=check cargo test --test fixture_matrix oracle_goldens_match_elixir
```

Per-path bless never rewrites an oracle fixture's `expected.txt`. The oracle is
a hard prerequisite, not an optional skip: a missing or failing `elixir` is a
loud failure whenever Elixir is needed. CI installs Elixir 1.19.5 (OTP 28.5.0.1)
through `erlef/setup-beam`.

## The media

A fixture pins its claim in the most direct medium for what it tests.

1. **In-language check** — `expr == expected || raise("why")`, or
   `expr && raise("why")` for a claim that must not hold. The program checks
   itself and raises on failure, so the claim is verified on every path with no
   golden file, and the check is plain Elixir. The default for behavioural
   claims.
2. **Rendering golden** — `IO.inspect(x)` + `expected.txt`, when the rendered string
   itself is the artifact (how a value prints). The matrix canonicalizes a
   closure's process-local numeric denotation to `id` (`#fn<id/arity>`), so a
   golden can pin its stable form and declared arity without depending on
   unrelated function allocation order.
3. **Memory-floor stats** — `System.alloc_stats()` + a per-path golden.
   Allocation counts are cross-run and path-variant: native reuses cons cells,
   `interp` is the direct-IR baseline, and `run` equals `build`. No single in-program
   assertion expresses a cross-run relationship, so these stay golden. The
   matrix has no cross-leg check — each leg resolves its own golden per-path-first
   (`expected.<path>.txt` else `expected.txt`) and matches that. So where native
   parity is expected (`enum_sort`, `process_heap_stats`, `quicksort`) `run` and
   `build` each ship their own path-specific golden when needed; equality between
   those two files is a property of the maintained artifacts, not something the
   harness enforces.
   When only a handful of counters matter, print or check those scalars directly
   rather than goldening the whole stats map.
4. **Compiler-shape signal** — compiler2 telemetry and metric assertions.
5. **Expect-failure** — `expect: abort` / `expect: diagnostic`. The only medium
   that pins what the language must *refuse*: the program must abort (run-time)
   or be rejected (compile-time). Positive media (checks, goldens) can only
   say what it must accept.
6. **Compiler2 contract** — `fixtures2` comment-frontmatter plus optional
   sidecars. Use when the point is compiler2's own semantic/codegen surface:
   metrics, canonical call-edge facts, or a dense snapshot of those facts.

### Choosing rule

> Pin in the medium your *purpose* requires. One fixture, one job.

- Purpose is "this feature computes / dispatches / matches correctly" →
  **in-language check**, no golden.
- Purpose is "this value renders as exactly this string" → **rendering golden**.
- Purpose is "this allocates exactly this much" → **memory-floor stats**.
- Purpose is "this lowers to this shape" → a **compiler2 contract**.
- Purpose is "this is rejected / aborts" → **expect-failure** (`expect:` +
  `expected.stderr`).

Behavioural correctness is path-invariant, so a check runs all three paths
for free. Compiler-shape and memory facts are not the program's behaviour, so
they do not belong in the program; they stay as contract metrics and stats
goldens respectively. Do **not** add a check to a shape-primary fixture: the
check adds IR (an `==`, the `case` that `||` expands to, a raise branch) and
pollutes the very shape it pins.

### Source comment convention

A fixture's source comments are a plain statement of facts about the current
state: what the fixture proves, in present tense, no adornment and no
chronology. They do not contain duplicated code — the code is the `.fz` file
itself. State the fact instead.

The `purpose:` frontmatter line is the single source of the one-line
description. The prose comments below the frontmatter are **optional**:
include them only when they say something `purpose:` does not — a mechanism, a
rationale, an allocation target. When `purpose:` is the whole story, the file
should just keep the frontmatter and the program.

## Compiler-Shape Signals

Compiler-shape claims are compiler2 contracts: `assert.metric.*` and
`assert.edge:` frontmatter, checked from compiler2 telemetry and canonical
call-edge facts (see below).

## Fixtures2 Frontmatter

The frontmatter parser is the `fz-fixture-metadata` crate, a dev-dependency of
`fz`. It depends only on `std`, so it is shared by the lib's unit tests and by
the `tests/fixture_matrix` harness, which compiles against `fz` as an external
crate. It is deliberately not part of the compiler: nothing in a production
build can reach it.

Compiler2 fixtures live under `fixtures2/`. Their source-frontmatter can carry
two independent kinds of intent:

- behavioural matrix metadata (`kind`, `expect`, `defer`, `timeout.*`, etc.)
- compiler contract metadata (`root`, `assert.metric.*`, `assert.edge`, snapshots)

The shared grammar is intentionally small:

- `purpose:` — one-line reason the contract exists.
- `kind:` / `expect:` / `diagnostic.code:` / `defer:` / `oracle:` / `oracle.stamp:` / `args:` —
  behavioural matrix policy knobs, using the same meanings as the old
  directory-shaped fixtures.
- `timeout.<path>_secs:` — behavioural matrix CPU-limit overrides.
- `root:` — compiler2 root to drive, written as `name/arity`.
- `assert.metric.<name>:` — a numeric invariant. The current built-in names are
  `semantic.activations`, `semantic.executables`, `semantic.callsites`,
  `call_edges.count`, `type.clash_folded` (how many
  `fz.compiler2.type.clash_folded` events the compile dispatched),
  `pull.product.requested` (how many `fz.compiler2.pull.product.requested`
  events the compile emitted, the count a drive's request budget is charged
  against; the harness counts one `product_executable_inventory` drive of the
  fixture's root), and
  `backend.construction_wrappers` (how many first-class callable constructions
  the root's backend program holds; a callable that is only applied builds none).
- `assert.edge:` — one semantic edge claim, written
  `caller | callsite | dispatch | target`. `target` matches the canonical target
  label, while the optional snapshot carries full input/return type detail.
- `snapshot.call_edges:` — opt into a dense canonical call-edge snapshot sidecar.

The source block is the authority. Optional sidecars exist only for dense
snapshots that would be noisy inline.

A fixture participates in the behavioural matrix when it lives under
`fixtures/`; frontmatter then contributes policy (`defer:`,
`expect:`, timeouts, etc.) and the filename may narrow the default
route set. It participates in the compiler-contract
harness when it declares compiler keys such as `root:` or `assert.metric.*`.
One file may do either or both.

Fixture-facing identity is provenance-based rather than allocator-order based:

- caller labels are canonical function labels plus the activation input surface
- callsites identify source spans as `@start-end`
- generated lambdas render as `owner#lambda@<source-occurrence>/arity`, directly
  from their typed owner and structural source occurrence

Raw function mint IDs are not the fixture contract surface. Source spans
describe callsite locations, never lambda identity.

This harness replaces the old `fixtures/*/expected.outcomes` sweep. New
compiler-shape pins belong here instead of in the fixture matrix.

`cargo test compiler2_contracts` runs the harness. Set
`FIXTURE2_CONTRACT_FILTER=<substring>` to narrow the run to matching fixture
stems. `BLESS=1` rewrites declared snapshot sidecars only; metric and edge
assertions never auto-bless.

## Rescue forms

Fixtures `00815` through `00831` are the `try`/`rescue` set. Each `expect:
success` fixture has an Elixir oracle, so the rescued value and the
`e.message`/`e.original` reads are Elixir's answers; `00822` and `00828` are
`expect: abort` with an `.expected.stderr` carrying the `** (Name) message`
line of the uncaught raise; `00829` and `00830` are `expect: diagnostic`
pinning the refused `try` forms (`parse/invalid-try`).
`00819` compares `{e.__struct__, e.original}` rather than the exception itself,
because Elixir prints a `%ErlangError{}` struct with a `reason` field that fz
does not carry. The raising loop (`00826`) and the allocating try body
(`00831`) are also read through exit telemetry in `exec/runtime_test.rs`. See
[exceptions](exceptions.md).

Fixtures `00832` through `00840`, with `00800` through `00806`, are the `after` and `else` set, with the same
oracle discipline: `after` on success, on a raise, masked by its own raise, and
beside `rescue` (`00832` through `00835`, `00803`, `00804`, `00840`); `else`
matching, missing (`00837` is caught by the enclosing `rescue`, `00800` is an
`expect: abort` whose `.expected.stderr` holds Elixir's banner, the lead and the value), raising from an arm, and bypassed by
rescue arms (`00836`, `00801`, `00802`); all four sections together (`00806`);
`00838` is an `else`-only `try`, a success fixture whose
`.expected.diagnostics` holds Elixir's warning; `00839` is `expect: diagnostic`
(`lower/unbound`) for a binding that does not outlive the `try`. The raise
sequence through an `after` (`00833`) is also read through telemetry in
`exec/runtime_test.rs`.

Fixtures `00895` through `00897` are function bodies that carry `try` sections:
`00895` is a guarded multi-clause `def`, a `defp` and a `defmacro` using
`rescue`, `catch`, `else` and `after` (oracle `self`); `00896` is `expect: diagnostic`
(`parse/invalid-try`) for a `catch` section that is not clauses, refused naming
`defp`; `00897` is an `else`-only body, whose `.expected.diagnostics` holds
Elixir's warning naming `def`.

Fixture `00898` (oracle `self`) uses a `try`'s value after the `try`, where its
body hands back an atom and its `rescue` arm an integer, once with the body
ending in a value and once with both arms ending in calls. The entry after the
`try` is one boxed payload that both arms convert into.

Fixtures `00841` through `00847` and `00807` through `00814` are the `throw`, `exit` and `catch` set, with
the same oracle discipline. `catch` matching: one head (`00841`), `catch :throw,
v` (`00842`), a guard on the kind (`00843`), `catch :exit, r` and the one-head
catch that does not take an exit (`00844`), `catch :error, r` binding the raw
value (`00846`), a rescue-only `try` that lets a throw and an exit through
(`00845`), a miss that re-raises with its original kind (`00847`), and
`reraise/2` (`00807`). The fixtures print atoms, integers and tuples of them,
whose rendering is Elixir's `inspect`. Uncaught: `00808` (throw) and `00809`
(exit) are `expect: abort` whose `.expected.stderr` is the `** (throw)` or
`** (exit)` line, which Elixir's uncaught failure also prints first on its
stderr; `00810` and `00811` are success fixtures that
`exit(:normal)` and `exit(:shutdown)` from main, pinning status 0 with nothing
printed (the matrix pins exit 0 and an empty stderr), and `00812` throws in a
spawned process, whose `.expected.diagnostics` holds the line fz prints on
stderr (Elixir logs an `ErlangError` wrapping `{:nocatch, ...}`, which the oracle
silences). `00813` and `00814` are `expect: diagnostic`
(`parse/invalid-try`) for a `catch` clause of three heads and a `catch` section
that is not clauses. The statuses the matrix cannot pin, such as
`exit({:shutdown, 7})`, are pinned in `exec/runtime_test.rs` and
`tests/fz2_cli.rs`. See [exceptions](exceptions.md).

Fixtures `00885` through `00889` are `__STACKTRACE__`. Elixir's value holds
frames and fz's is the empty list, so the oracle fixtures read only what both
agree on: `00885` asks `is_list/1` of it in a rescue clause, a catch clause and
a closure inside a clause, and passes it to `reraise/2`; `00889` reads it
through a macro's quote. `00886` has no oracle and pins the empty list. `00887`
(`lower/unbound`, read in a `try` body) and `00888` (`parse/stacktrace-pattern`,
written as a pattern) are `expect: diagnostic` with Elixir's text.

## Relationship to the runtime library

Behavioural fixtures call the same runtime library that user programs do
(`Kernel.raise`/`panic`, `Enum`, `Enumerable`, `Process`), so the
checking machinery a fixture uses is itself fz source under `lib/`.
`raise("why")` expands to `panic(%RuntimeError{message: "why"})`, and
`Kernel.panic`'s private `fz_panic` foreign declaration prints the failure
line through the execution context and has a `none` return contract; that is
why a failed check exits 1 on every path without requiring the interpreter
to abort its host (see [exceptions](exceptions.md)). A fixture that exercises a runtime-library
function both proves the function and (via allocation goldens) pins its
allocation floor.
