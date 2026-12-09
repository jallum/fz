#!/usr/bin/env python3
"""How a built rhythm program's collection schedule answers small changes in its list length.

  rhythm_sweep.py BIN [--from 90000] [--to 110000] [--step 1000]

BIN is `bench/gc/rhythm.exs` built with `fz2 build`. It runs once per list length L, with its
runtime events written to a temporary file through FZ_LOG_TELEMETRY. One list is P = 16 * L
bytes. Each row gives the length, its collections, its major collections, its peak (the largest
`in_use_bytes` over the later half of its collections, where the schedule has settled) over P,
and every byte its collections copied over P. The last line gives the range of both ratios over
all lengths. The figures are collector counts, so every run of one binary gives the same ones.
"""
import argparse, json, os, subprocess, sys, tempfile

CELL_BYTES = 16


def collections(telemetry_path):
    with open(telemetry_path) as log:
        events = (json.loads(line) for line in log)
        return [event["metadata"] for event in events if event["name"] == ["fz", "runtime", "gc"]]


def measure(program, length):
    with tempfile.TemporaryDirectory() as directory:
        telemetry = os.path.join(directory, "telemetry.jsonl")
        env = {**os.environ, "FZ_LOG_TELEMETRY": telemetry}
        subprocess.run([program, str(length)], env=env, stdout=subprocess.DEVNULL, check=True)
        gcs = collections(telemetry)
    if not gcs:
        sys.exit(f"length {length}: the run recorded no collection")
    list_bytes = CELL_BYTES * length
    settled = gcs[len(gcs) // 2:]
    peak = max(gc["in_use_bytes"] for gc in settled) / list_bytes
    copied = sum(gc["copied_bytes"] for gc in gcs) / list_bytes
    majors = sum(gc["generation"] == "major" for gc in gcs)
    return len(gcs), majors, peak, copied


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("program")
    parser.add_argument("--from", dest="first", type=int, default=90_000)
    parser.add_argument("--to", dest="last", type=int, default=110_000)
    parser.add_argument("--step", type=int, default=1_000)
    args = parser.parse_args()
    print("length collections majors peak/P copied/P")
    peaks, copies = [], []
    for length in range(args.first, args.last + 1, args.step):
        count, majors, peak, copied = measure(args.program, length)
        peaks.append(peak)
        copies.append(copied)
        print(f"{length} {count} {majors} {peak:.2f} {copied:.2f}")
    print(f"peak/P {min(peaks):.2f}..{max(peaks):.2f}  copied/P {min(copies):.2f}..{max(copies):.2f}")


if __name__ == "__main__":
    main()
