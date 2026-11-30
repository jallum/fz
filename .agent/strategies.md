# Strategies

Strategies are reusable ways of attacking a class of problems.

Docs in [docs.md](docs.md) explain how subsystems work. Strategies explain how
to work a problem when the subsystem is not yet doing the right thing.

Use this index when you need a concrete debugging and repair loop rather than a
subsystem model.

- [Paper First](strategies/paper-first.md)
  **Use when** a problem is too noisy to reason about directly: a wrong
  result, more work than the input warrants, or many symptoms at once. Shrink
  it to one question you can answer by hand, answer it from first
  principles, watch the system answer it, and fix the first place the two
  differ. Then return to the original and take the next question.

- [Red-Test Worklist](strategies/red-test-worklist.md)
  **Use when** a branch carries many failing or hanging tests at once.
  Disable them all behind a greppable marker so the suite is green, then
  re-enable one at a time -- judging each test's intent against its
  assertions -- so every new red is caused by the change in front of you.

- [Profile a Compilation](strategies/profile-a-compilation.md)
  **Use when** a door is slow on a program that should be cheap, or a fixture
  lane trips the matrix's wall-clock guard. Capture a `--log-telemetry`
  stream, distill it with `tools/distill-telemetry.exs` into where the work
  went (by kind, by subject, by re-run and by the fact that woke each
  re-run), corroborate the magnitude with a sample of the plain binary, then
  name the mechanism and take it to Paper First.

- [Ownership Shape](strategies/ownership-shape.md)
  **Use when** a copy exists only so the code compiles: a `.clone()`, a
  `.to_vec()`, a `collect`, a placeholder value or a hand-placed `drop` whose
  one job is to get past the borrow checker. Change the signature so the
  compiler lists the dependents, sort them into pure appeasement and real
  read/write interleaving, and resolve each knot by reordering, splitting the
  borrow or, last, sharing by handle.

- **Inspect test coverage** when choosing a source range for a semantic test.
  Download the push workflow's `coverage-json` artifact for the revision you
  are reading. Rank files by missed lines with
  `python3 tools/coverage.py coverage.json --under crates/fz-types/src`.
  Read exact ranges with
  `python3 tools/coverage.py coverage.lcov --file crates/fz-types/src/kernel/clash.rs`.
  Paths can be unique suffixes, so a CI checkout path works locally.
  The JSON view uses LLVM's file summary. The LCOV view counts distinct source
  lines with execution records and groups adjacent zero-hit lines. Use the same
  report and suite for comparisons. To isolate the crate's own tests, run
  `cargo llvm-cov -p fz-types --tests --lcov --skip-functions --output-path /tmp/fz-types.lcov`.
  Check a proposed behavioral law with an independently derived answer even
  when the implementation lines already have hits.
