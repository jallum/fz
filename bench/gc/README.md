# Collector workloads

Sixteen small programs that each lean on one part of the collector, the heap pool or message
passing. Every one prints a single answer, and the same answer on Elixir and on each fz path:

```
elixir bench/gc/survive.exs
target/release/fz2 interp bench/gc/survive.exs
target/release/fz2 run bench/gc/survive.exs
target/release/fz2 build -o /some/dir/survive.bin bench/gc/survive.exs && /some/dir/survive.bin
```

| Program | What it exercises | Answer |
|---|---|---|
| `survive` | 20 rounds, each building 10,000 live 1 KiB binaries, beside a 200,000-element list kept for the whole run | `{204800000, 200000}` |
| `quantum` | 20,000 binaries of 64 KiB, each dead as soon as it is measured | `1310720000` |
| `deadbin` | 100,000 binaries of 1 KiB, each dead as soon as it is measured | `102400000` |
| `deadbinlive` | `deadbin` beside a 200,000-element list kept for the whole run | `{102400000, 200000}` |
| `giftbin` | one process sends 100,000 binaries of 1 KiB to another, which measures them | `102400000` |
| `fanin` | eight processes each send 100,000 small tuples to one receiver | `40000400000` |
| `ring` | a token passed 300,000 times around a ring of 16 processes | `:ok` |
| `reqrep` | 20,000 round trips of a 256-element list to a process that maps over it | `40000` |
| `msg` | 200,000 round trips of a four-element list to a process that prepends its length | `1000000` |
| `enum` | `Enum.map` and `Enum.filter` over a 640,000-element list | `320000` |
| `qsort` | quicksort of 85,000 pseudo-random integers | `85000` |
| `json` | `JSON.decode` of a 6,100-object array | `6100` |
| `maps` | 640,000 `:maps.put` calls into a map of at most 5,003 keys | `5003` |
| `spin` | a counting loop of 8,500,000 steps that allocates nothing | `36125004250000` |
| `trickle` | `spin` with a four-element list built on every 64th step | `8898436` |
| `rhythm` | 24 rounds, each building a 100,000-element list and summing it; the length is its one optional argument | `120001200000` |

The binaries in `survive`, `quantum`, `deadbin`, `deadbinlive` and `giftbin` are larger than
`SHARED_BIN_THRESHOLD_BYTES` (64, `runtime/src/heap/mod.rs`), so each lives off the heap and its bytes stay in use until a collection sweeps
its last reference.

## What a figure is

A built program run under `/usr/bin/time -l` (macOS) reports cycles elapsed, instructions retired
and page reclaims. Named by `FZ_LOG_TELEMETRY`, it also writes its runtime events to a file: every
`fz.runtime.gc` event carries `in_use_bytes` and `idle_bytes` when that collection finished, and
`fz.runtime.run_ended` carries `peak_in_use_bytes`. In-use bytes, not peak resident memory, are
the memory figure; `guides/memory.html` defines them.

```
FZ_LOG_TELEMETRY=/some/dir/survive.jsonl /usr/bin/time -l /some/dir/survive.bin
```

To compare two builds, build each workload with each build's `fz2` to the same `-o` file name and
copy it away: the linker derives the image's UUID and code signature identifier from that file
name, so different names give different executables. The directory, and where the runtime
archive lives, do not reach the executable. Alternate the builds run by run and compare medians.

Each build must link its own runtime archive. When `FZ_AOT_RUNTIME_STATICLIB` names the archive,
take its path from the `fz_runtime` artifact that `cargo build --release -p fz-runtime
--message-format=json` reports for that checkout. `target/release/libfz_runtime.a` is not that
path: `cargo build -p fz-runtime -p fz` writes the fresh archive under `target/release/deps/` and
leaves the top-level file as it was. Before running, `cmp` the archives: two builds whose
`runtime/` sources differ must link different archives.

`deadbin`, `deadbinlive` and `survive` retire one of two instruction counts, a few million apart,
from the same executable, depending on whether libmalloc hands back the 1 KiB block just freed.
`MallocMaxMagazines=1` in the environment of every run settles them on one count.

## How the schedule answers a workload's rhythm

A collection is due once the young bytes reach the young budget, and it runs at the next yield.
In a loop that builds and drops one list, where that yield falls in the loop decides what the
collection keeps, and what it keeps sets the next budget. So a change of a few bytes per round
can settle the schedule into a different repeating cycle, with a different footprint and
different copying. `rhythm` is that loop, and `rhythm_sweep.py` runs a built `rhythm` at list
lengths 90,000 to 110,000 in steps of 1,000:

```
target/release/fz2 build -o /some/dir/rhythm.bin bench/gc/rhythm.exs
python3 bench/gc/rhythm_sweep.py /some/dir/rhythm.bin
```

One list is P = 16 × length bytes. Each row gives a length's collections, its major collections,
its peak in-use bytes over the later half of its collections over P, and every byte its
collections copied over P. The figures are collector counts: every run of one binary prints the
same ones, so no bench slot is needed. A schedule that ignored the rhythm would give each ratio
one value at every length.

Measured at develop 16b81ea5a:

| Length | Collections | Majors | Peak / P | Copied / P |
|---:|---:|---:|---:|---:|
| 90,000 | 25 | 9 | 5.93 | 11.51 |
| 91,000 | 32 | 12 | 5.07 | 12.77 |
| 92,000 | 40 | 16 | 3.40 | 11.95 |
| 93,000 | 27 | 10 | 4.42 | 12.56 |
| 94,000 | 27 | 10 | 6.54 | 12.34 |
| 95,000 | 20 | 7 | 6.47 | 11.66 |
| 96,000 | 27 | 6 | 3.22 | 6.96 |
| 97,000 | 30 | 11 | 4.80 | 11.88 |
| 98,000 | 27 | 6 | 3.16 | 6.81 |
| 99,000 | 28 | 11 | 5.49 | 12.08 |
| 100,000 | 27 | 9 | 3.71 | 13.12 |
| 101,000 | 25 | 9 | 6.12 | 12.75 |
| 102,000 | 30 | 12 | 5.24 | 13.21 |
| 103,000 | 22 | 8 | 6.23 | 12.89 |
| 104,000 | 22 | 8 | 6.17 | 12.85 |
| 105,000 | 24 | 8 | 5.88 | 11.58 |
| 106,000 | 26 | 10 | 5.19 | 12.98 |
| 107,000 | 32 | 10 | 3.47 | 11.08 |
| 108,000 | 34 | 13 | 3.65 | 12.85 |
| 109,000 | 34 | 13 | 4.09 | 12.99 |
| 110,000 | 50 | 24 | 1.36 | 15.49 |
| all | | | 1.36 to 6.54 | 6.81 to 15.49 |
