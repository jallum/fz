import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

TOOL = Path(__file__).resolve().parents[2] / "bench" / "gc" / "rhythm_sweep.py"

# A stand-in for a built rhythm.bin: it writes one gc event per entry of
# COLLECTIONS[length] to the file FZ_LOG_TELEMETRY names, as the runtime does.
PROGRAM = """#!{python}
import json, os, sys
COLLECTIONS = {collections!r}
length = sys.argv[1]
with open(os.environ["FZ_LOG_TELEMETRY"], "w") as log:
    for generation, copied, in_use in COLLECTIONS[length]:
        log.write(json.dumps({{"name": ["fz", "runtime", "gc"], "metadata": {{
            "generation": generation, "copied_bytes": copied, "in_use_bytes": in_use}}}}) + "\\n")
    log.write(json.dumps({{"name": ["fz", "runtime", "run_ended"], "metadata": {{}}}}) + "\\n")
print(42)
"""


class RhythmSweepTest(unittest.TestCase):
    def sweep(self, collections, *args):
        with tempfile.TemporaryDirectory() as directory:
            program = Path(directory) / "rhythm.bin"
            program.write_text(PROGRAM.format(python=sys.executable, collections=collections))
            program.chmod(program.stat().st_mode | stat.S_IXUSR)
            return subprocess.run([sys.executable, TOOL, program, *args], capture_output=True, text=True)

    def test_each_length_reports_its_later_half_peak_and_its_copying_in_lists(self):
        # One list of 100 cells is 1,600 bytes. The peak counts only the later
        # half of the run, where a schedule has settled: the early 9,600 is not it.
        collections = {
            "100": [("minor", 800, 9600), ("major", 1600, 1000), ("minor", 1600, 3200), ("minor", 0, 2400)],
            "200": [("minor", 3200, 3200), ("minor", 3200, 6400)],
        }
        result = self.sweep(collections, "--from", "100", "--to", "200", "--step", "100")
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = result.stdout.splitlines()
        self.assertEqual(rows[1].split(), ["100", "4", "1", "2.00", "2.50"])
        self.assertEqual(rows[2].split(), ["200", "2", "0", "2.00", "2.00"])
        self.assertIn("peak/P 2.00..2.00  copied/P 2.00..2.50", result.stdout)

    def test_a_run_without_collections_is_an_error(self):
        result = self.sweep({"100": []}, "--from", "100", "--to", "100", "--step", "100")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("length 100: the run recorded no collection", result.stderr)


if __name__ == "__main__":
    unittest.main()
