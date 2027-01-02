# Standing corpus

`tools/corpus` judges the compiler on 400 generated valid programs, each against Elixir's own
output. It exists for the fold design (fz-9zq.93): fixtures were written to pass and prove little
about how recursion through data is folded, while these programs were generated without looking at
the compiler.

## What is in it

- `gen.py SEED` prints one program: a module whose `f` walks a binary and threads a mode and one to
  three stacks, pushing through wrappers and helpers, with optional `g` and `up`. The docstring
  lists what it cannot produce.
- `elixir.jsonl` has one row per seed 1-400: the sha256 of the program `gen.py` makes, the Elixir
  version that ran it (1.20.4-otp-29), its exit status (0 for every seed) and its stdout. A run
  checks every hash first and stops if the generator has drifted, because the counts would then be
  about other programs. Changing `gen.py` means running `corpus.py record` and committing both.

## Running it

    python3 tools/corpus/corpus.py run --fz2 target/debug/fz2

Each program is compiled and run with `fz2 interp` under a CPU cap (`--cap`, 10 CPU-seconds by
default, whole seconds), `--jobs` at a time (4 by default). The cap is `ulimit -t` on the
child: the kernel stops it once it has spent that much CPU of its own, so a compile waiting for
a core under host load is not charged. `fz2 interp` runs on one thread, so a CPU-second is at
most a second of wall clock. A wall ceiling (`--wall-ceiling`, 20 times the cap by default) stops
a compile that spends no CPU and never ends. The rows go to `target/corpus/run.tsv`
(`seed`, `outcome`, first error line). The summary prints one line per kind of ending:

    unfinished U (capped C, hung H, limit L, budget B, crashed K)
    not Elixir's output N (refused R, differs D)
    same as Elixir S
    same but for Elixir's line wrapping W (fz-mue.49)

- **unfinished**: the compile did not end with a program run. `capped` is the CPU cap, `hung` the
  wall ceiling (a compile blocked without spending CPU), `limit` the compiler's own drive limit,
  `budget` an exhausted request budget, `crashed` a panic or another signal (a stack overflow
  aborts).
- **not Elixir's output**: the compile ended but not with Elixir's answer. `refused` is a
  compile error on a program Elixir runs; `differs` is a run that printed something else.
- **same but for Elixir's line wrapping**: Elixir's pretty printer breaks a value longer than 80
  columns across lines and fz prints it on one line (fz-mue.49, open). The run printed Elixir's
  text with those breaks joined. It is counted apart so a printing gap does not pass for a type
  fault, and the count reaches 0 when fz-mue.49 lands.

## How to read it

- Both numbers must fall as fold work lands and must never rise. A rise blocks the change that
  causes it. A seed that moves from `differs` or `refused` to `unfinished`, or back, is named in the
  PR from the two `run.tsv` files.
- The cap is CPU the compile spends, so a loaded host does not turn slow compiles into
  `capped`: the test `test_each_way_a_compile_ends_is_counted_under_its_own_name` passes 20 of 20
  at load above 50, where the earlier wall-clock cap counted every compile as capped. `fz2`'s own
  drive limit counts the drive thread's CPU too (15 s, `FZ2_COMPILER_DRIVE_TIMEOUT`), and the drive's
  CPU cannot pass the process's, so the default 10 CPU-second cap ends a compile first: `limit`
  appears only when `--cap` is raised above 15, and the load the summary prints moves neither
  `capped` nor `limit`.
  Make no timing claim from the corpus: cycles come from the bench host.
- Compare the debug build (`CARGO_PROFILE_DEV_OPT_LEVEL=1`), the profile the baseline was taken
  with; a release build ends more programs within the cap.
- The unfinished programs are not individually explained. A count says how many, not why.

## Baselines

| develop | build | instrument | jobs | load | unfinished | not Elixir's output | same |
|---|---|---|---|---|---|---|---|
| ad0bc4491 | debug (opt-level 1), `fz2 interp` | CPU cap 10 CPU-s, wall ceiling 200 s | 4 | 85.6-97.9 over four ranges | 151 (capped 148, hung 0, limit 0, budget 1, crashed 2) | 0 | 224, and 25 wrapped |
| 17922aabc | debug (opt-level 1), `fz2 interp` | wall-clock cap 10 s, loaded host | 4 | 9.7 -> 13.9 | 154 (capped 151, budget 1, crashed 2) | 0 | 224, and 22 wrapped |

Compare a change only with a row taken with the CPU cap. The 17922aabc row was taken with the
earlier wall-clock cap and is kept as history, not as a baseline.

The two instruments were run once each on the same `fz2` (ad0bc4491), seeds 1-400 in four ranges of
100, at loads from 51 to 105: every seed had the same outcome under both. So the three seeds that
moved from `capped` to `wrapped` since 17922aabc moved with develop, not with the instrument.

The two crashes are seed 199 (the panic at `kernel/mod.rs:695`, fz-9zq.108) and seed 206 (a stack
overflow); the budget is seed 242 (the fact-wait budget of 50,000 jobs).
