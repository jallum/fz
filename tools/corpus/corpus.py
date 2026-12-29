#!/usr/bin/env python3
"""The standing corpus: generated valid programs, each judged against Elixir's own output.

    corpus.py record [--elixir VERSION] [--jobs N]
        Runs every seed's program under Elixir and writes elixir.jsonl: the seed, the sha256 of
        the program the generator made, Elixir's exit status and its stdout.

    corpus.py run --fz2 PATH [--cap CPU_SECONDS] [--wall-ceiling SECONDS] [--jobs N] [--seeds A-B] [--out FILE]
        Runs every recorded program with `fz2 interp` under a CPU cap and prints the two
        numbers the corpus exists for: how many do not finish, and how many finish without
        printing what Elixir printed. A value Elixir broke across lines and fz printed on one
        is counted apart, as `wrapped`. One row per seed goes to FILE.

A run stops before it starts if the generator no longer makes the program a seed was recorded
for: its counts would be about other programs.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

import gen

HERE = Path(__file__).resolve().parent
WALL_CEILING_PER_CPU_SECOND = 20
RECORDED = HERE / "elixir.jsonl"
SEEDS = range(1, 401)
ELIXIR = "1.20.4-otp-29"

UNFINISHED = ("capped", "hung", "limit", "budget", "crashed")
NOT_ELIXIRS = ("refused", "differs")


def joined(elixir_stdout):
    """Elixir's output with the line breaks its pretty printer puts in a value longer than 80
    columns taken out: a break after `,` or `|` stands for one space, and a break beside a
    bracket for none. fz prints a value on one line (fz-mue.49)."""
    return re.sub(r"\n +", "", re.sub(r"([,|])\n +", r"\1 ", elixir_stdout))


def program_sha256(program):
    return hashlib.sha256(program.encode()).hexdigest()


def write_programs(seeds, directory):
    paths = {}
    for seed in seeds:
        paths[seed] = Path(directory) / f"{seed}.exs"
        paths[seed].write_text(gen.make(seed))
    return paths


def record(args):
    env = dict(os.environ, ASDF_ELIXIR_VERSION=args.elixir)
    with tempfile.TemporaryDirectory() as directory:
        paths = write_programs(SEEDS, directory)

        def run(seed):
            done = subprocess.run(["elixir", paths[seed]], capture_output=True, text=True,
                                  stdin=subprocess.DEVNULL, env=env)
            return {"seed": seed, "program_sha256": program_sha256(paths[seed].read_text()),
                    "elixir": args.elixir, "exit": done.returncode, "stdout": done.stdout}

        with ThreadPoolExecutor(args.jobs) as pool:
            rows = list(pool.map(run, SEEDS))
    RECORDED.write_text("".join(json.dumps(row) + "\n" for row in rows))
    failed = [row["seed"] for row in rows if row["exit"] != 0]
    print(f"recorded {len(rows)} programs under Elixir {args.elixir}; Elixir failed on {failed or 'none'}")
    return 1 if failed else 0


# The kernel stops a process that has spent its CPU limit: SIGXCPU at the soft
# limit, SIGKILL at the hard one.
CPU_LIMIT_SIGNALS = (-signal.SIGXCPU, -signal.SIGKILL)


def outcome(done, expected):
    """How one compile ended. `done` is None when the wall ceiling stopped it."""
    if done is None:
        return "hung"
    if done.returncode in CPU_LIMIT_SIGNALS:
        return "capped"
    if "drive limit" in done.stderr:
        return "limit"
    if re.search(r"exhausted its [\w-]* ?budget", done.stderr):
        return "budget"
    if done.returncode not in (0, 1):
        return "crashed"
    if done.returncode == 1:
        return "refused"
    if done.stdout == expected:
        return "same"
    return "wrapped" if done.stdout == joined(expected) else "differs"


def load_recorded(path, seeds):
    rows = {r["seed"]: r for r in map(json.loads, Path(path).read_text().splitlines())}
    if seeds:
        first, last = map(int, seeds.split("-"))
        rows = {seed: rows[seed] for seed in range(first, last + 1)}
    drifted = [seed for seed, r in rows.items() if program_sha256(gen.make(seed)) != r["program_sha256"]]
    if drifted:
        sys.exit(f"the generator no longer makes the recorded program for seed {', seed '.join(map(str, drifted))}; "
                 f"run `corpus.py record` and commit elixir.jsonl with the generator change")
    return rows


def under_cpu_limit(cpu_seconds, command):
    """`command` limited to `cpu_seconds` of its own CPU. A process waiting for a
    core spends none, so the limit measures the compile, not the host."""
    return ["/bin/sh", "-c", f'ulimit -t {cpu_seconds} && exec "$@"', "sh", *map(str, command)]


def wall_ceiling(args):
    """How long a compile may take while spending no CPU, a backstop that only a
    blocked compile reaches."""
    return args.wall_ceiling if args.wall_ceiling is not None else WALL_CEILING_PER_CPU_SECOND * args.cap


def load_average():
    return f"{os.getloadavg()[0]:.1f}"


def run(args):
    recorded = load_recorded(args.recorded, args.seeds)
    load_before = load_average()
    with tempfile.TemporaryDirectory() as directory:
        paths = write_programs(recorded, directory)

        def compile_one(seed):
            try:
                done = subprocess.run(under_cpu_limit(args.cap, [args.fz2, "interp", paths[seed]]),
                                      capture_output=True, text=True, stdin=subprocess.DEVNULL,
                                      timeout=wall_ceiling(args))
            except subprocess.TimeoutExpired:
                done = None
            first_error = "" if done is None else (done.stderr.strip().splitlines() or [""])[0][:160]
            return seed, outcome(done, recorded[seed]["stdout"]), first_error

        with ThreadPoolExecutor(args.jobs) as pool:
            rows = list(pool.map(compile_one, sorted(recorded)))
    counts = {name: sum(1 for _, o, _ in rows if o == name) for name in UNFINISHED + NOT_ELIXIRS + ("same", "wrapped")}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text("seed\toutcome\tfirst error line\n" + "".join(f"{s}\t{o}\t{e}\n" for s, o, e in rows))

    def tally(names):
        return f"{sum(counts[n] for n in names)} ({', '.join(f'{n} {counts[n]}' for n in names)})"

    print(f"standing corpus: {len(rows)} programs; fz2 {args.fz2}; cap {args.cap} CPU-s; "
          f"wall ceiling {wall_ceiling(args)} s; jobs {args.jobs}; "
          f"load {load_before} -> {load_average()}")
    print(f"unfinished {tally(UNFINISHED)}")
    print(f"not Elixir's output {tally(NOT_ELIXIRS)}")
    print(f"same as Elixir {counts['same']}")
    print(f"same but for Elixir's line wrapping {counts['wrapped']} (fz-mue.49)")
    print(f"rows: {args.out}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    recording = commands.add_parser("record")
    recording.add_argument("--elixir", default=ELIXIR)
    recording.add_argument("--jobs", type=int, default=8)
    running = commands.add_parser("run")
    running.add_argument("--fz2", type=Path, required=True)
    running.add_argument("--cap", type=int, default=10, help="CPU seconds a compile may spend")
    running.add_argument("--wall-ceiling", type=float,
                         help=f"seconds a compile may take in all (default {WALL_CEILING_PER_CPU_SECOND} x the cap)")
    running.add_argument("--jobs", type=int, default=4)
    running.add_argument("--seeds")
    running.add_argument("--recorded", type=Path, default=RECORDED)
    running.add_argument("--out", type=Path, default=HERE.parents[1] / "target" / "corpus" / "run.tsv")
    args = parser.parse_args()
    return record(args) if args.command == "record" else run(args)


if __name__ == "__main__":
    sys.exit(main())
