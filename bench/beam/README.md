# fz against BEAM

Four small programs, each one Elixir module that fz compiles and Elixir runs unchanged. Only the
entry line differs: `def main(), do: Spin.main()` for fz, `Spin.main()` for Elixir.

```
python3 bench/beam/compare.py build --fz2 target/release/fz2 --out /some/dir
python3 bench/beam/compare.py measure --out /some/dir
```

`build` needs the fz release binary. `measure` needs `python3`, `/usr/bin/time -l` (macOS) and
`elixir` on the path. The directory `build` fills can be copied to another host and measured there.

| Workload | One unit of work |
|---|---|
| `spin` | one step of `spin(n - 1, acc + n)`, a tail-recursive integer loop |
| `qsort` | one sort of 200,000 pseudo-random integers with the README's quicksort |
| `spawn` | one process spawned, parked in `receive` and woken with a message |
| `parked` | one process parked in `receive`, while every process is parked |

## What a figure is

A cycle figure is CPU cycles per unit of work, taken as a slope between a small run and a large
one, so start-up cancels on both sides. `/usr/bin/time -l` counts the cycles of every thread in
the process. A `parked` figure is the same slope over resident memory, sampled while every process
waits.

fz runs every process on one scheduler thread, so the BEAM column runs one scheduler too, with one
of each helper thread: `+S 1:1 +SDcpu 1:1 +SDio 1 +A 1`. A default BEAM has a scheduler per core,
and its idle schedulers spend cycles of their own.

`measure` runs every binary once before timing, then five rounds that alternate fz and Elixir. It
prints the median with the range across rounds in brackets. Each round checks that fz and Elixir
printed the same answers, and `measure` stops if they differ.

Cycles, not instructions, are the measure of time. A modern core retires several register
instructions per cycle and waits on memory, so two programs with the same instruction count can
take very different times.

## Figures

Measured on an idle Apple M5 Pro (macOS), with fz at develop 1579312af, and Elixir 1.19.4 on
OTP 28.3 (JIT), on 2026-12-04:

| Workload | fz cycles | BEAM cycles | fz ÷ BEAM |
|---|---|---|---|
| `spin`, per iteration | 2.15 [2.10–2.26] | 3.43 [3.17–3.69] | 0.63 |
| `qsort`, per sort | 78.9 M [78.6–78.9 M] | 81.3 M [81.1–81.9 M] | 0.97 |
| `spawn`, per process | 1,719 [1,694–1,753] | 4,186 [4,147–4,235] | 0.41 |

| Workload | fz bytes | BEAM bytes | fz ÷ BEAM |
|---|---|---|---|
| `parked`, live bytes per process | 1,694 [1,694–1,694] | 2,690 [2,688–2,690] | 0.63 |

These figures change as the compiler and runtime do. Re-run `measure` before quoting them.
