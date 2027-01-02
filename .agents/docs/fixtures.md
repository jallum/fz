# Fixtures

A fixture is a small `.fz` program that proves one thing about the language
and proves it on every execution path that applies. `fixtures/` is its home: a
flat directory of `NNNNN_name.fz` files, each numbered, each carrying a
`purpose:` in its frontmatter. The behavioural matrix runs every file in it, and
compiler2 unit tests reach any of them by number. `fixtures2/` holds numbered
compiler-contract fixtures that have not yet moved into `fixtures/`.

A source that only a Rust test uses (one with no root of its own, or one that
exists only as a test's input) is not a fixture. The test writes it inline, or,
when it is long, keeps it in `src/compiler2/test_sources/`, unnumbered, and
`include_str!`s it. `00069`, `00575` and `00576` are holes for that reason, and
the numbers are not reused.

`tests/fixture_matrix.rs` is the behavioural harness. It discovers every `.fz`
under `fixtures/`, reads the frontmatter block at the top, and runs the file
through the compiler2 matrix (`run`, `interp`, `build`) unless the filename
narrows that set. It scores each run against sibling sidecars. The same file
also holds static trials (the Elixir oracle, compiler2 metrics, CLIF-shape
proofs, the fixture self-description check) that do not fit the per-path mould.

A compiler2 unit test reaches a fixture by number, never by an inline source
string: `Drive::fixture(559)` (in `src/compiler2/drive_harness.rs`) finds
`fixtures/00559_*.fz`, falling back to `fixtures2/00559_*.fz`. `.settle()`
drives it to `DriveOutcome::Resolved` and returns a `Settled` exposing the
settled `Compiler2`, its telemetry captures, and lookup methods (`function`,
`module`, `lowered_body`, `backend_program`, and more) for whatever the test
needs to read back.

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

The matrix derives every sidecar path from the file stem. A `.oracle.exs`
exists only for a fixture whose program is not Elixir: one that tests fz-only
syntax or library (see [The Elixir oracle](#the-elixir-oracle)).

Every `fixtures/*.fz` stem matches `NNNNN_name` and its number is unique across
`fixtures/` and `fixtures2/`; the static trial `fixtures_describe_themselves`
checks both, plus a `purpose:` in each `fixtures/` file. `fixtures2/` is held to
number uniqueness only.

A fixture renamed to `NNNNN_name.fz.disabled` waits on a ticket: it is that
ticket's acceptance program, and the ticket renames it back to `.fz`. The
matrix discovers only `.fz` files, so it does not run, and its golden stays
beside it.

### Frontmatter

The source file opens with a `#---`-delimited comment block parsed by
`parse_fixture_metadata` (crate `fz-fixture-metadata`). The grammar is keyed
and closed: only the keys below exist.

```text
#---
# purpose: closure call stays indirect
# root: main/0
# assert.metric.semantic.callsites: 2
# assert.edge: main/0[] | @66-71 | closure | main/0#lambda@0/1
# snapshot.call_edges: call_edges
#---
```

Behavioural keys, read by the matrix:

- `purpose:` — the one-line description (required). The single source of the
  fixture's headline.
- `kind:` — `test` for a file of tests; it picks the compiler2 front-door
  subcommand (see [The compiler2 matrix](#the-compiler2-matrix)). A fixture
  without it is a program, however its `main/0` is written or made from
  top-level expressions. A file of tests that omits it fails as a program
  with no `main/0`, never as an empty run of tests.
- `expect:` — `success` (default), `abort`, or `diagnostic`; the pass/fail
  contract (see [Pass/fail rules](#passfail-rules)).
- `diagnostic.code:` — for `expect: diagnostic`, the telemetry code to assert
  (e.g. `spec/violation`).
- `oracle:` — `self` when the fixture's source is an Elixir program (Elixir
  runs the fixture file itself and its output owns `expected.txt`), otherwise
  the relative path to a sibling Elixir twin.
- `oracle.stamp:` — 16 lowercase hex digits, only with `oracle`: the stamp of
  the pair Elixir last confirmed. Written by `ORACLE=regen`, never by hand.
- `args:` — the program's command line, split on whitespace outside double
  quotes; a quoted token keeps its spaces and may be empty (`args: -- "" "a b"`
  is three arguments). The matrix passes the tokens after the source path to
  `fz2 run|interp`, to the built binary, and to the `elixir` oracle, so
  `System.argv()` is checked against Elixir on every path. A `kind: test`
  fixture takes none.
- `count:` — a counter the fixture reads, today `memory` or `all`. The matrix
  passes `--count <name>` to `fz2 run`, `interp`, `test` and `build` for the
  fixture. Without it every memory figure of `System.alloc_stats()` reads
  `:disabled`, so a fixture that reads or prints one names `count: memory`. An
  unknown name fails the matrix header. The key may appear once.
- `timeout.<path>_secs:` — per-path CPU-limit override.

Compiler-contract keys, read by the compiler2 contract harness (see
[Compiler-shape signals](#compiler-shape-signals)): `root:`,
`assert.metric.<name>:`, `assert.edge:`, `snapshot.call_edges:`.

Each program invocation (every `fz2` command, built binary and Elixir oracle)
starts in its own empty working directory that the harness creates and removes,
so a fixture that writes a relative file name never shares it with another path
or run. Paths handed to programs are absolute.

### Reserved ranges

Fixture numbers are allocated per epic, in blocks of 20 or more. A new fixture
takes the next free number inside its own block, and nobody takes a number
outside their block. A new epic claims the next free block and adds a row here;
the table changes only then. Fixtures numbered before `00600` predate blocks.
`fixtures_lie_in_claimed_blocks` in `tests/fixture_matrix.rs` reads the rows
(lines shaped `` | `NNNNN-NNNNN` | owner | ``) and fails for a fixture whose
number lies in no claimed block.

The next free number in a block is one past the highest existing
`fixtures/<number>_*` file in it, skipping numbers that open PRs have taken:

```sh
ls fixtures | grep -o '^[0-9]\{5\}' | sort -u | awk -v lo=1780 -v hi=1819 '$1 >= lo && $1 <= hi' | tail -1
gh pr list --state open --limit 200 --json files --jq '.[].files[].path' | grep -o '^fixtures/[0-9]\{5\}' | sort -u
```

| Block | Owner |
| ----- | ----- |
| `00001-00599` | none; they predate blocks |
| `00600-00799` | fz-sc8 |
| `00800-00899` | fz-3ul |
| `00900-00999` | fz-a9y |
| `01000-01079` | fz-sc8 |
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
| `02000-02039` | fz-yh5 |
| `02040-02079` | fz-mue |
| `02080-02099` | fz-80m (README samples) |
| `02100-02119` | fz-sc8 (the `01980-01999` block is full) |
| `02120-02139` | fz-9x7 (the `01740-01759` block is full) |
| `02140-02159` | fz-sc8 (the `02100-02119` block is full; `02120-02139` is fz-9x7) |
| `02160-02179` | fz-sc8 (the `02140-02159` block is full) |
| `02180-02199` | fz-5bq |
| `02200-02239` | fz-wgn |
| `02240-02259` | fz-ep5 |
| `02260-02279` | fz-sc8 (the `02140-02159` and `02160-02179` blocks are full) |
| `02280-02299` | fz-sc8 (`02280-02289` receive dispatch, `02290-02299` binaries; Binary Handling fz-sc8.351 and fz-sc8.353 use `02290-02299`) |
| `02300-02319` | fz-sc8 |
| `02320-02339` | fz-9x7 |
| `02340-02359` | fz-mue |
| `02360-02379` | fz-5bq (the `02180-02199` block is full) |
| `02380-02399` | fz-5bq (the `02360-02379` block is full) |
| `02400-02419` | fz-sc8 (the `02300-02319` block is full; in use through `02411`; `02400`-`02402` are fz-sc8.403's, `02403` is fz-sc8.404's, `02404` is fz-sc8.413's, `02407` is fz-sc8.406's, `02409` is fz-sc8.411's and `02410` and `02411` are fz-sc8.288.2's) |
| `02420-02439` | fz-9zq (the `01340-01359` and `01960-01979` blocks are full; in use through `02428`) |
| `02440-02449` | fz-5bq (`02380-02399` is full) |
| `02450-02469` | fz-sm4 / fz-75p |
| `02470-02489` | Elixir Parity (fz-i89, fz-sc8.418) |
| `02490-02509` | fz-jxo (fz-xfu.6.9 holds `02498` and fz-xfu.6.10 holds `02499`) |
| `02510-02539` | Elixir Parity (fz-ugf; fz-sc8.309 holds `02514` and `02515`, fz-xfu.19 holds `02535` and `02536`) |
| `02540-02549` | fz-xfu.10 |
| `02550-02559` | Bugs and Cleanup (fz-9zq.125 holds `02550`-`02552`, fz-t93.76 holds `02553`) |
| `02560-02569` | fz-ub4.39 (spawn callback arity) |
| `02570-02589` | Bugs and Cleanup (the `02550-02559` block is full) |
| `02590-02599` | Remediation (fz-xfu.24) |
| `02600-02609` | fz-mue.177 (spawn monitor and link callback parity) |
| `02610-02619` | fz-ub4.15 (bitstring integer match range, `02610-02611`), fz-q5m (wide integer construction, `02612-02613`), fz-q5m.1 (runtime width transport, `02614`) |
| `02620-02639` | Bugs and Cleanup (the `02570-02589` block is full) |
| `02640-02649` | fz-9zq.62.127 (a closure that captures its own kind settles) |
| `02650-02669` | Bugs and Cleanup (the `02620-02639` block is full) |
| `02670-02689` | Bugs and Cleanup (the `02650-02669` block is full) |
| `02700-02709` | fz-xxd.19.4 (a caller splits on a call's outcomes) |


### Routing and ordering

Ordinary fixtures run on all three compiler2 paths. A route prefix between the
number's underscore and the first `-` narrows that set: `j` means `run`, `i`
means `interp`, and `a` means `build`. `01252_i-a_tuple_of_a_thousand_computed_elements_reports_its_size.fz`
runs on `interp` only; `01257_ja-a_receive_builds_one_frame_however_many_clauses_it_has.fz`
runs on `run` and `build`. The prefix is read from the filename by
`fixture_matrix_paths_from_filename`; the parser sees only ordinary comments.

A fixture orders its processes with messages and never by a timing margin. An
`after` timeout is `0` when mail is already in the mailbox or nothing is
expected, and the smallest positive value when it is meant to fire. A receive
whose message must beat its timeout carries a bound no healthy run reaches
(`60000` ms), so a lost message is a hang the guard names, not a different
output. Where the fact under test is the order of the runtime's own timers, the
fixture fixes its output with messages and the order is read from
`fz.runtime.timer.*` telemetry (see
[runtime telemetry](runtime-telemetry.md#fzruntimetimer)).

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
| `build`  | `fz2 build <fixture.fz> -o <tmp>` then run the binary (or `fz2 test --build <fixture.fz>` when `kind: test`) |

`fz2 test` discovers every `test(:name) do ... end` item in the source, at top
level or nested inside a `defmodule`, and runs each as its own root in its own
subprocess, because a check that raises aborts its process on the JIT backend.
`--interp` runs each discovered test through the backend interpreter instead of
the JIT, and `--build` compiles each discovered test root ahead of time into a
temporary binary, runs it and exits with its status (the binary keeps its pathname
until it has exited, because macOS checks a running image's signature by
pathname); the parent prints the same
report on every backend. A test nested in a `defmodule` is qualified by its enclosing module's
dotted alias in both its display name and its root (e.g. `MathTest.test_helper`);
a top-level test is unqualified.

A `kind: test` fixture has no `main/0` for `fz2 build` to seed, so its `build`
leg is `fz2 test --build`: each discovered test is its own root, built and run
as its own binary, and its stdout, stderr and exit status are those of the `run`
and `interp` legs.

Each runner captures a `Ran { status, stdout, diagnostics }` with no verdict
applied. `check()` then applies the fixture's `expect:` policy in one place, so
the pass/fail rule is not re-derived per path.

### Pass/fail rules

`expect: success` (the default): the path passes when the process exits 0 **and**
stdout matches its golden **and** diagnostics match their golden. Goldens resolve
per-path-first: `expected.<path>.txt` if present else `expected.txt`, likewise
for `.diagnostics`. An absent golden means "expect empty". Any nonzero exit
fails before output is compared.

Two values of `expect:` pin a negative claim:

- `expect: abort` — a run-time abort: the main process fails. The path passes
  when the process exits *1* and its stderr **contains** the `expected.stderr`
  golden as a substring, which keeps per-path prefixes and absolute source paths
  out of the pin. An abort fixture with an oracle also compares its stdout with
  `expected.txt`, the stdout Elixir printed before the same failure.
- `expect: diagnostic` — a compile-time rejection. Same nonzero-exit
  requirement. When the fixture declares `diagnostic.code`, the matrix reruns the
  path with telemetry and asserts a `["fz","diag","error"]` event carrying that
  code, and rendered stderr is free to change. Without `diagnostic.code` it falls
  back to the `expected.stderr` substring check.

For `build`, compile and run are distinct steps. `expect: success` and `abort`
require the build to succeed first, then judge the binary's exit. `expect:
diagnostic` expects the build itself to fail, so the build outcome is what
`check()` judges.

### CPU limits

A fixture child is limited by the CPU it spends, not by wall time, so a child
waiting for a core under machine load is not charged and the limit measures the
program, not the machine. It is deliberately generous: it detects
nontermination, not compiler performance. Performance regressions require
deterministic work counters from telemetry.

| limit | value |
|-------|-------|
| default CPU limit (`DEFAULT_FIXTURE_CPU_LIMIT`) | 20s; 40s when the test binary is built under `cargo llvm-cov` (`cfg(coverage)`), where instrumented code runs several times slower |
| wall ceiling | a fixed 200s hang backstop, independent of the CPU limit |
| sample interval | 200 ms |

CPU is the user plus system time of the child and every member of its process
group (`/proc/<pid>/stat` on Linux, `proc_pid_rusage` on macOS;
`tests/fixture_matrix/child_limit.rs`). A descendant that leaves the process
group (`setsid`) is not charged. A hung child spends no CPU, so the wall ceiling
stops it; a running child always meets its CPU limit first. Every failure names
both numbers: `<label> exceeded 20s of CPU (wall 31.2s)` or `<label> exceeded the
200s wall ceiling (CPU 0.3s)`.

`timeout.<path>_secs` replaces the CPU limit that bounds the program on that
path; the wall ceiling stays at 200s.

| command | setup limit (compilation) | execution limit (the program) |
|---------|---------------------------|-------------------------------|
| `run`, `interp` | the default, from spawn until the execution-ready byte | `timeout.<path>_secs` or the default; a new window opens at each execution-ready byte, charged from the CPU the group had spent at that byte |
| `build` (including an `expect: diagnostic` build) | the default, from spawn | the built binary: `timeout.build_secs` or the default, from its own spawn |
| Elixir oracle | none | the default, from spawn; `timeout.<path>_secs` does not apply |

### The execution-ready boundary

`signal_execution_ready` (`src/execution_ready.rs`) is called by both engines
immediately before the root process starts: after parsing, the fixpoint drive,
the backend product and Cranelift. It writes one byte to the descriptor named by
`FZ_EXEC_READY_FD`, which the harness opens at descriptor number 10 or above,
and emits `fz.runtime.execution_ready`. The setup window therefore covers the
whole compile and each execution window covers only the running program. A test
orders the boundary against compiler work with the telemetry event (see
[runtime telemetry](runtime-telemetry.md)). A built binary does not write the
byte. `execution_guard_covers_the_program_not_the_compile` pins its position end
to end: a compile-heavy fixture runs under a two-second execution CPU limit,
which only a byte written ahead of the compile can blow.

`fz2 test` announces once per test, from inside the child process that runs it
(for `--build`, after the test's binary is linked and just before it runs), so
each test's program gets its own execution window. The parent `fz2 test`
runs no program and writes no byte. The residual is exact: the compile of test
N+1 happens inside test N's execution window, under the same CPU limit, and only
the first test's compile is covered by the setup guard.

The fixture's own `expect:` decides what the boundary must show
(`ExecutionBoundary`, `execution_boundary()` on the header), and
`fixture_command_state` turns that and the byte count into a
`FixtureCommandState`:

| `expect:` | boundary | bytes at exit | verdict |
|-----------|----------|---------------|---------|
| `success`, `abort` | `Announced` | 0 | `BoundaryFailed`: `<label> never started a program (0 readiness bytes); stderr: <stderr>` |
| `diagnostic` | `Refused` | at least 1 | `BoundaryFailed`: `<label> started a program (<n> readiness bytes) though the fixture declares the compiler must refuse it` |
| `diagnostic` | `Refused` | 0 | the status and stderr go to the fixture's own diagnostic comparison |

The exit status never stands in for the boundary, because an `expect: abort`
program exits nonzero after running. A boundary failure is reported after group
teardown and leader reaping. Pipe EOF only ends the drain and is not a verdict:
a leader that closes the descriptor without starting a program is still bounded
by the setup guard, and an inherited writer cannot conceal it. The runner
samples process status before draining readiness, so a final byte from an
exited child is counted before classification.

### Child lifecycle and captures

Output is captured in anonymous temporary regular files, so collection never
waits for inherited descriptors to close. On expiry or a lifecycle error, the
runner signals the child's process group, falls back to signaling the owned
child directly if needed, and does not return until the child is reaped. That
teardown covers delegated roots that remain in the command's group; detached
daemons are outside fixture-runner ownership.

`reserve_temp_file` reserves each telemetry path, and each stdout/stderr
capture, with exclusive file creation before spawning its writer; timestamps do
not establish uniqueness. The logged invocation keeps the reservation through
child completion and the final read, then drops it, which removes the file.
Errors and unwinding release the reservation too. The CLI owns its telemetry bus
inside dispatch, so diagnostic returns drop and flush the JSONL writer before
process exit. A missing or unreadable completed log is a hard failure, not an
empty observation.

### Temp paths

Every integration-test target takes its temp paths from `tests/support`:
`ScratchPath::new(name, suffix)` is the path `<name><suffix>` in a directory of
its own. The system picks a free name as it makes that directory (`mkdtemp`),
so what a killed run left behind never collides with it.
Dropping it removes that directory and all it holds, including the `<path>.o` a
link leaves beside its output, however the test ends. The path starts from the
physical temp dir, so a test may compare it with the name
fz shows for a source, which has every `..` resolved (`absolute_path`,
`src/compiler2/cli.rs`). CI
gives the test run a `TMPDIR` of its own and runs
`.github/scripts/no-temp-leftovers` on it afterwards; `tests/no_temp_leftovers_test.rs`
pins what the script refuses.

### BLESS

`BLESS=1 cargo test fixture_matrix` rewrites `expected.txt` /
`expected.<path>.txt` and `.diagnostics` from current output, and seeds a
missing `expected.stderr` with full captured stderr (the author then trims it to
the stable line). On a non-bless failure the actual output is dropped at
`<name>.actual.txt`, `.actual.diagnostics`, or `.actual.stderr` for diffing;
these `actual.*` files are gitignored.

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
3. **Memory-floor stats** — `System.alloc_stats()` (with `count: memory`) + a per-path golden.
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
6. **Compiler2 contract** — `root:` / `assert.*` frontmatter plus optional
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

A fixture's source comments are a plain statement of present-tense facts about
what the fixture proves, with no adornment and no chronology. They do not
duplicate code; the code is the `.fz` file itself.

The `purpose:` line is the single source of the one-line description. Prose
comments below the frontmatter are optional: include them only when they say
something `purpose:` does not (a mechanism, a rationale, an allocation target).
Most fixtures are frontmatter-only.

## Compiler-shape signals

Compiler-shape claims are compiler2 contracts, checked by `cargo test
compiler2_contracts` (`src/compiler2/fixture_contract_harness_test.rs`). The
harness walks `fixtures2/` and `fixtures/` and takes every file whose
frontmatter declares a compiler key (`root:`, `assert.*` or `snapshot.call_edges:`); one file may be both
a behavioural fixture and a contract. Set `FIXTURE2_CONTRACT_FILTER=<substring>`
to narrow the run to matching fixture stems. `BLESS=1` rewrites declared
snapshot sidecars only; metric and edge assertions never auto-bless.

The source block is the authority. A sidecar exists only for a dense snapshot
that would be noisy inline. The parser is the `fz-fixture-metadata` crate, a
dev-dependency of `fz` that depends only on `std`, so the lib's unit tests and
the `tests/fixture_matrix` harness share it, and nothing in a production build
can reach it.

- `root:` — compiler2 root to drive, written as `name/arity`.
- `assert.metric.<name>:` — a numeric invariant. The names are:

  | name | counts |
  |------|--------|
  | `semantic.activations` | activations owned by the root's code |
  | `semantic.executables` | executables owned by the root's code |
  | `semantic.callsites` | canonical call-edge facts |
  | `call_edges.count` | canonical call-edge facts |
  | `type.clash_folded` | `fz.compiler2.type.clash_folded` events the compile dispatched |
  | `pull.product.requested` | `fz.compiler2.pull.product.requested` events the compile emitted, the count a drive's request budget is charged against; the harness counts one `product_executable_inventory` drive of the fixture's root |
  | `backend.construction_wrappers` | first-class callable constructions the root's backend program holds; a callable that is only applied builds none |

- `assert.edge:` — one semantic edge claim, written
  `caller | callsite | dispatch | target`. `target` matches the canonical target
  label, while the optional snapshot carries full input/return type detail.
- `snapshot.call_edges:` — opt into a dense canonical call-edge snapshot sidecar.

Fixture-facing identity is provenance-based rather than allocator-order based:

- caller labels are canonical function labels plus the activation input surface
- callsites identify source spans as `@start-end`
- generated lambdas render as `owner#lambda@<source-occurrence>/arity`, directly
  from their typed owner and structural source occurrence

Raw function mint IDs are not the fixture contract surface, and source spans
describe callsite locations, never lambda identity.

## Exception fixtures

The `try`/`rescue`/`catch`/`after`/`else` fixtures are numbered `00800` through
`00849` and `00885` through `00898`. Each fixture's
`purpose:` says what it pins; the conventions they share:

- A success fixture has `oracle: self`, so the rescued value and the
  `e.message`/`e.original` reads are Elixir's answers.
- An uncaught raise, throw or exit is `expect: abort`, with an `expected.stderr`
  carrying the `** (Name) message`, `** (throw)` or `** (exit)` line Elixir
  also prints first on its stderr.
- A refused form is `expect: diagnostic` with the diagnostic code and Elixir's
  words (`parse/invalid-try`, `lower/unbound`, `parse/stacktrace-pattern`).
- A form for which Elixir prints a warning carries it in `expected.diagnostics`.
- `__STACKTRACE__` holds frames in Elixir and is the empty list in fz, so the
  oracle fixtures read only what both agree on (`is_list/1`, `reraise/2`, a
  macro's quote); `00886` has no oracle and pins the empty list.
- `00819` compares `{e.__struct__, e.original}` rather than the exception,
  because Elixir prints a `%ErlangError{}` struct with a `reason` field that fz
  does not carry.
- The raising loop (`00826`), the allocating try body (`00831`) and the raise
  sequence through an `after` (`00833`) are also read through telemetry in
  `src/exec/runtime_test.rs`.
- Exit statuses the matrix cannot pin, such as `exit({:shutdown, 7})`, are
  pinned in `src/exec/runtime_test.rs` and `tests/fz2_cli.rs`.

See [exceptions](exceptions.md).

## Relationship to the runtime library

Behavioural fixtures call the same runtime library that user programs do
(`Kernel.raise`/`panic`, `Enum`, `Enumerable`, `Process`), so the checking
machinery a fixture uses is itself fz source under `lib/`. `raise("why")`
expands to `panic(%RuntimeError{message: "why"})`, and `Kernel.panic`'s private
`fz_panic` foreign declaration prints the failure line through the execution
context and has a `none` return contract. That is why a failed check exits 1 on
every path without requiring the interpreter to abort its host (see
[exceptions](exceptions.md)). A fixture that exercises a runtime-library
function both proves the function and, via allocation goldens, pins its
allocation floor.
