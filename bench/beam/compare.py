#!/usr/bin/env python3
"""fz against BEAM: the same Elixir module, compiled by fz and run by Elixir.

  compare.py build --fz2 target/release/fz2 --out DIR    write the programs, build the fz binaries
  compare.py measure --out DIR                           run both sides, print cycles and bytes per unit

Each workload in workloads/ is one module, byte-identical on both sides; only the entry line differs.
A cycle figure is a slope, (cycles of the large run - cycles of the small run) / extra work, so start-up
cancels on both sides. A memory figure is the same slope over live RSS, sampled while every process is
parked. Every run's printed result must match between fz and Elixir, or measure stops.
`measure` needs python3, /usr/bin/time -l (macOS) and elixir on the path; DIR can be built on one host
and measured on another.
"""
import argparse, os, re, shutil, statistics, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
# (workload, module, small n, large n, units of work between them, unit)
CYCLES = [("spin", "Spin", 1, 6, 5 * 20_000_000, "iteration"),
          ("qsort", "Qsort", 1, 6, 5 * 2, "sort of 200,000 integers"),
          ("spawn", "Spawn", 10_000, 110_000, 100_000, "process spawned, parked and woken")]
PARKED = ("parked", "Parked", 10_000, 110_000, 100_000, "parked process")
ROUNDS = 5
# One scheduler and one of each helper thread: the BEAM shape that matches fz's one scheduler thread.
BEAM_1 = "+S 1:1 +SDcpu 1:1 +SDio 1 +A 1"


def build(fz2, out):
    os.makedirs(out, exist_ok=True)
    for name, module, *_ in CYCLES + [PARKED]:
        body = open(os.path.join(HERE, "workloads", f"{name}.ex")).read()
        with open(os.path.join(out, f"{name}.fz"), "w") as f:
            f.write(f"{body}\ndef main(), do: {module}.main()\n")
        with open(os.path.join(out, f"{name}.exs"), "w") as f:
            f.write(f"{body}\n{module}.main()\n")
        subprocess.run([fz2, "build", f"{name}.fz", "-o", f"{name}.bin"], cwd=out, check=True)


def timed(cmd, out, env):
    r = subprocess.run(["/usr/bin/time", "-l"] + cmd, cwd=out, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"{' '.join(cmd)} exited {r.returncode}:\n{r.stderr}")
    cycles = int(re.search(r"(\d+)\s+cycles elapsed", r.stderr).group(1))
    return cycles, r.stdout


def sides(name):
    return {"fz": ([f"./{name}.bin"], {}),
            "beam1": (["elixir", f"{name}.exs"], {"ELIXIR_ERL_OPTIONS": BEAM_1})}


def measure_cycles(out):
    rows = []
    for name, _, small, large, work, unit in CYCLES:
        slopes = {side: [] for side in sides(name)}
        for _ in range(ROUNDS):
            answers = {}
            for side, (cmd, extra) in sides(name).items():
                env = dict(os.environ, **extra)
                (c0, a0), (c1, a1) = timed(cmd + [str(small)], out, env), timed(cmd + [str(large)], out, env)
                answers[side] = (a0, a1)
                slopes[side].append((c1 - c0) / work)
            if answers["fz"] != answers["beam1"]:
                sys.exit(f"{name}: fz printed {answers['fz']}, Elixir printed {answers['beam1']}")
        rows.append((name, unit, slopes))
    return rows


def parked_rss(cmd, out, env):
    p = subprocess.Popen(cmd, cwd=out, env=env, stdout=subprocess.PIPE, text=True)
    if p.stdout.readline().strip() != "parked":
        sys.exit(f"{' '.join(cmd)} did not park")
    time.sleep(0.5)
    # `elixir` execs erl, which execs beam.smp, so the child's pid is the VM's.
    kb = int(subprocess.run(["ps", "-o", "rss=", "-p", str(p.pid)], capture_output=True, text=True).stdout)
    rest = p.communicate()[0]
    if p.returncode != 0 or rest.strip() != "done":
        sys.exit(f"{' '.join(cmd)} exited {p.returncode} after parking")
    return kb * 1024


def measure_parked(out):
    name, _, small, large, count, unit = PARKED
    per = {side: [] for side in sides(name)}
    for _ in range(ROUNDS):
        for side, (cmd, extra) in sides(name).items():
            env = dict(os.environ, **extra)
            per[side].append((parked_rss(cmd + [str(large)], out, env) - parked_rss(cmd + [str(small)], out, env)) / count)
    return name, unit, per


def show(values):
    m = statistics.median(values)
    return f"{m:,.2f} [{min(values):,.2f}-{max(values):,.2f}]" if m < 100 else f"{m:,.0f} [{min(values):,.0f}-{max(values):,.0f}]"


def measure(out):
    for name, *_ in CYCLES + [PARKED]:  # warm the binaries and the BEAM once, unrecorded
        for cmd, extra in sides(name).values():
            subprocess.run(cmd + ["1"], cwd=out, env=dict(os.environ, **extra), capture_output=True)
    print("| workload | per | fz cycles | BEAM-1 cycles | fz / BEAM-1 |\n|---|---|---|---|---|")
    for name, unit, s in measure_cycles(out):
        ratio = statistics.median(s["fz"]) / statistics.median(s["beam1"])
        print(f"| {name} | {unit} | {show(s['fz'])} | {show(s['beam1'])} | {ratio:.2f} |")
    name, unit, s = measure_parked(out)
    ratio = statistics.median(s["fz"]) / statistics.median(s["beam1"])
    print(f"| {name} | {unit}, live bytes | {show(s['fz'])} | {show(s['beam1'])} | {ratio:.2f} |")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("step", choices=["build", "measure"])
    ap.add_argument("--fz2")
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    if a.step == "build":
        if not a.fz2:
            ap.error("build needs --fz2")
        build(os.path.abspath(a.fz2), a.out)
    else:
        if not shutil.which("elixir"):
            sys.exit("measure needs elixir on the path")
        measure(a.out)


if __name__ == "__main__":
    main()
