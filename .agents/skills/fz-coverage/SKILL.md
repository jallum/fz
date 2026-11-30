---
name: fz-coverage
description: Inspect Fz test coverage from LLVM reports. Use when asked which Rust files have the most missed lines, which source ranges a suite missed, or where coverage suggests a behavioral test.
---

# Inspect Fz test coverage

Use the push workflow’s `coverage-json` artifact for the commit being reviewed.
Use `coverage.json` for its file summary and `coverage.lcov` for line records.
For older artifacts with only the summary, generate a trace at the matching
revision. To measure just the type crate’s tests locally, run
`cargo llvm-cov -p fz-types --tests --lcov --skip-functions --output-path /tmp/fz-types.lcov`.
That trace supports both queries below.

From the repository root, rank files within the requested scope by missed lines:

```sh
python3 .agents/skills/fz-coverage/scripts/coverage.py coverage.json --under crates/fz-types/src --limit 10
```

For a question about one file, go directly to its uncovered ranges:

```sh
python3 .agents/skills/fz-coverage/scripts/coverage.py coverage.lcov --file kernel/clash.rs
```

A unique path suffix works across local and CI checkout paths. A hit or an
uninstrumented line separates two ranges. JSON counts come from LLVM’s file
summary; LCOV counts distinct source lines with execution records. Compare
results from the same format and test suite.

Report the revision and suite alongside the counts. For a test-gap review, read
the enclosing function at that revision and the assertions that exercise it.
Give a concrete input and the observable result a test should check. A reader
can execute every line and still drop a value that its input type admits.
