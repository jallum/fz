import hashlib
import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

CORPUS = Path(__file__).resolve().parents[1] / "corpus"
TOOL = CORPUS / "corpus.py"
sys.path.insert(0, str(CORPUS))
import gen  # noqa: E402

# A stand-in for fz2: `interp PROGRAM` behaves as the program's seed says, so
# each way a compile can end is reached directly. Each ending is decided by
# what the process does, never by how long the host takes to do it: seed 3
# spends CPU until the cap stops it, seed 9 spends none and waits for a
# signal that never comes, and every other seed exits at once.
FZ2 = """#!{python}
import pathlib, signal, sys
seed = int(pathlib.Path(sys.argv[2]).stem)
if seed == 1:
    print("same")
elif seed == 2:
    print("not what elixir printed")
elif seed == 3:
    while True:
        pass
elif seed == 4:
    sys.stderr.write("error: compiler2 exceeded 15000 ms drive limit after 900 jobs\\n")
    sys.exit(1)
elif seed == 5:
    sys.stderr.write("fz2 interp: compiler2 root 0 product path exhausted its fact-wait budget of 50000 jobs\\n")
    sys.exit(1)
elif seed == 6:
    sys.stderr.write("thread 'main' panicked at src/kernel/mod.rs:695\\n")
    sys.exit(101)
elif seed == 7:
    sys.stderr.write("error[spec/violation]: call to `M.f/3` violates its @spec\\n")
    sys.exit(1)
elif seed == 8:
    print("{{:a, [[1], [2] | 3]}}")
elif seed == 9:
    signal.pause()
"""


class CorpusTest(unittest.TestCase):
    def test_the_recorded_corpus_is_what_the_generator_makes(self):
        # The counts mean something only while every seed names the program
        # Elixir's output was recorded for.
        recorded = [json.loads(line) for line in (CORPUS / "elixir.jsonl").read_text().splitlines()]
        self.assertEqual([r["seed"] for r in recorded], list(range(1, 401)))
        for r in recorded:
            program = gen.make(r["seed"])
            self.assertEqual(hashlib.sha256(program.encode()).hexdigest(), r["program_sha256"], r["seed"])

    def test_every_recorded_program_ran_to_a_value_under_elixir(self):
        # A program Elixir does not run is not a valid program, and no fz
        # outcome on it could be judged.
        for line in (CORPUS / "elixir.jsonl").read_text().splitlines():
            r = json.loads(line)
            self.assertEqual(r["exit"], 0, r["seed"])
            self.assertTrue(r["stdout"], r["seed"])

    def run_corpus(self, directory, seeds, *options):
        """Runs the corpus over `seeds` with the stand-in fz2, each recorded as
        printing what seed 1 prints (seed 8: Elixir's wrapped form of seed 8's)."""
        fz2 = directory / "fz2"
        fz2.write_text(FZ2.format(python=sys.executable))
        fz2.chmod(fz2.stat().st_mode | stat.S_IEXEC)
        recorded = directory / "elixir.jsonl"
        recorded.write_text("".join(
            json.dumps({"seed": seed, "program_sha256": hashlib.sha256(gen.make(seed).encode()).hexdigest(),
                        "exit": 0, "stdout": "{:a,\n [\n   [1],\n   [2] |\n   3\n ]}\n" if seed == 8 else "same\n"}) + "\n"
            for seed in seeds))
        table = directory / "run.tsv"
        result = subprocess.run(
            [sys.executable, TOOL, "run", "--fz2", fz2, "--recorded", recorded, "--out", table, *options],
            capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = [line.split("\t")[:2] for line in table.read_text().splitlines()[1:]]
        return result.stdout, rows

    def test_each_way_a_compile_ends_is_counted_under_its_own_name(self):
        # Eight compiles at once on a host under any load: the cap is CPU the
        # compile spends, so only the one that keeps computing reaches it, and
        # one waiting for a core is never counted as capped.
        with tempfile.TemporaryDirectory() as directory:
            stdout, rows = self.run_corpus(Path(directory), range(1, 9), "--cap", "2", "--jobs", "8")
            self.assertIn("unfinished 4 (capped 1, hung 0, limit 1, budget 1, crashed 1)", stdout)
            self.assertIn("not Elixir's output 2 (refused 1, differs 1)", stdout)
            self.assertIn("same as Elixir 1", stdout)
            # Elixir breaks a long value across lines at 80 columns and fz does not yet
            # (fz-mue.49): the same text once Elixir's lines are joined is its own count.
            self.assertIn("same but for Elixir's line wrapping 1", stdout)
            self.assertEqual(rows, [["1", "same"], ["2", "differs"], ["3", "capped"], ["4", "limit"],
                                    ["5", "budget"], ["6", "crashed"], ["7", "refused"], ["8", "wrapped"]])

    def test_a_compile_that_spends_no_cpu_and_never_ends_is_hung(self):
        # A blocked compile never reaches a CPU cap, so the wall ceiling is
        # what stops it, and it is counted apart from a capped one.
        with tempfile.TemporaryDirectory() as directory:
            stdout, rows = self.run_corpus(Path(directory), [9], "--cap", "2", "--wall-ceiling", "1")
            self.assertIn("unfinished 1 (capped 0, hung 1, limit 0, budget 0, crashed 0)", stdout)
            self.assertEqual(rows, [["9", "hung"]])

    def test_a_program_the_generator_no_longer_makes_stops_the_run(self):
        with tempfile.TemporaryDirectory() as directory:
            recorded = Path(directory) / "elixir.jsonl"
            recorded.write_text(json.dumps({"seed": 1, "program_sha256": "0" * 64, "exit": 0, "stdout": "x\n"}) + "\n")
            result = subprocess.run(
                [sys.executable, TOOL, "run", "--fz2", "/bin/false", "--recorded", recorded,
                 "--out", Path(directory) / "run.tsv"],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("seed 1", result.stderr)


if __name__ == "__main__":
    unittest.main()
