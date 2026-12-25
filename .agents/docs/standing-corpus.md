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

Each program is compiled and run with `fz2 interp` under a wall-clock cap (`--cap`, 10 s by
default), `--jobs` at a time (4 by default). The rows go to `target/corpus/run.tsv`
(`seed`, `outcome`, first error line). The summary prints one line per kind of ending:

    unfinished U (capped C, limit L, budget B, crashed K)
    not Elixir's output N (refused R, differs D)
    same as Elixir S
    same but for Elixir's line wrapping W (fz-mue.49)

- **unfinished**: the compile did not end with a program run. `capped` is the wall-clock cap,
  `limit` the compiler's own drive limit, `budget` an exhausted request budget, `crashed` a panic or
  a signal (a stack overflow aborts).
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
- The cap is 10 s of wall clock, not the 15 s drive limit the fixture matrix uses, and it is wall
  clock on the local host: a loaded host turns slow compiles into `capped`. Quote the load the
  summary prints, compare a change only with a baseline taken at a similar load on the same host,
  and make no timing claim from it. Cycles come from the bench host.
- Compare the debug build (`CARGO_PROFILE_DEV_OPT_LEVEL=1`), the profile the baseline was taken
  with; a release build ends more programs within the cap.
- The unfinished programs are not individually explained. A count says how many, not why.

## Baselines

| develop | build | cap | jobs | load | unfinished | not Elixir's output | same |
|---|---|---|---|---|---|---|---|
| 17922aabc | debug (opt-level 1), `fz2 interp` | 10 s | 4 | 9.7 -> 13.9 | 154 (capped 151, budget 1, crashed 2) | 0 | 224, and 22 wrapped |

The 154 are the same seeds an earlier run on the same commit at a higher load left unfinished. The
two crashes are seed 199 (the panic at `kernel/mod.rs:695`, fz-9zq.108) and seed 206 (a stack
overflow); the budget is seed 242 (the fact-wait budget of 50,000 jobs).
