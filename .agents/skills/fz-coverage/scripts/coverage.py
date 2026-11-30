#!/usr/bin/env python3
"""Rank LLVM file coverage or print the uncovered line ranges for one file."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import groupby
import json
from pathlib import Path


@dataclass
class FileCoverage:
    path: Path
    covered: int
    total: int
    missed_lines: list | None = None

    def summary(self):
        return f"{self.total - self.covered}\t{self.covered}/{self.total}\t{self.path}"


def read_report(stream):
    first = next((line for line in stream if line.strip()), "")
    stream.seek(0)
    if first.lstrip().startswith("{"):
        report = json.load(stream)
        if report.get("type") != "llvm.coverage.json.export":
            raise ValueError("expected an LLVM coverage JSON export")
        for unit in report["data"]:
            for file in unit["files"]:
                lines = file["summary"]["lines"]
                yield FileCoverage(Path(file["filename"]), lines["covered"], lines["count"])
        return

    path = None
    for line in stream:
        line = line.rstrip("\r\n")
        if line.startswith("SF:"):
            if path is not None:
                raise ValueError("unterminated LCOV record")
            path = Path(line[3:])
            counts = {}
        elif line.startswith("DA:") and path is not None:
            number, count, *_ = line[3:].split(",")
            counts[int(number)] = counts.get(int(number), 0) + int(count)
        elif line == "end_of_record" and path is not None:
            missed = sorted(number for number, count in counts.items() if count == 0)
            yield FileCoverage(path, len(counts) - len(missed), len(counts), missed)
            path = None
    if path is not None:
        raise ValueError("unterminated LCOV record")


def ranges(numbers):
    for _, group in groupby(enumerate(numbers), lambda item: item[1] - item[0]):
        lines = [number for _, number in group]
        yield str(lines[0]) if len(lines) == 1 else f"{lines[0]}-{lines[-1]}"


def ends_with(path, suffix):
    return not suffix.parts or path.parts[-len(suffix.parts):] == suffix.parts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="LLVM summary JSON or LCOV trace")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--under", type=Path, help="rank files under this directory")
    mode.add_argument("--file", type=Path, help="show missed ranges for a file (LCOV)")
    parser.add_argument("--limit", type=int, default=20, help="maximum ranked files")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    try:
        with args.report.open() as stream:
            files = list(read_report(stream))
        if not files:
            raise ValueError("report contains no source file records")
        if args.file:
            matches = [f for f in files if ends_with(f.path, args.file)]
            if not matches:
                raise ValueError(f"no coverage for {args.file}")
            if len(matches) > 1:
                raise ValueError("ambiguous file: " + ", ".join(str(f.path) for f in matches))
            file = matches[0]
            if file.missed_lines is None:
                raise ValueError("use the LCOV export for line ranges")
            print("MISSED\tHIT/TOTAL\tFILE")
            print(file.summary())
            print("uncovered:", ", ".join(ranges(file.missed_lines)) or "none")
        else:
            if args.under:
                files = [f for f in files if any(ends_with(p, args.under) for p in f.path.parents)]
                if not files:
                    raise ValueError(f"no coverage under {args.under}")
            files.sort(key=lambda f: (f.covered - f.total, f.path))
            print("MISSED\tHIT/TOTAL\tFILE")
            for file in files[:args.limit]:
                print(file.summary())
    except (OSError, KeyError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
