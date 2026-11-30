import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

TOOL = Path(__file__).resolve().parents[1] / "coverage.py"


class CoverageTest(unittest.TestCase):
    def run_tool(self, report, *args):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "coverage"
            path.write_text(report)
            return subprocess.run([sys.executable, TOOL, path, *args], capture_output=True, text=True)

    def test_ranges_split_at_hits_and_uninstrumented_lines(self):
        report = "SF:/ci/fz/src/a.rs\nDA:2,0\nDA:3,0\nDA:4,1\nDA:5,0\nDA:7,0\nend_of_record\n"
        result = self.run_tool(report, "--file", "src/a.rs")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("1/5", result.stdout)
        self.assertIn("2-3, 5, 7", result.stdout)

    def test_summary_ranks_by_missed_lines_and_explains_missing_detail(self):
        files = [{"filename": name, "summary": {"lines": {"count": 20, "covered": hits}}}
                 for name, hits in [("other.rs", 5), ("src/a.rs", 19), ("src/b.rs", 10)]]
        report = json.dumps({"type": "llvm.coverage.json.export", "data": [{"files": files}]})
        result = self.run_tool(report, "--under", "src")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertLess(result.stdout.index("b.rs"), result.stdout.index("a.rs"))
        self.assertNotIn("other.rs", result.stdout)
        result = self.run_tool(report, "--file", "src/a.rs")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("LCOV", result.stderr)

    def test_ambiguous_filename_reports_both_choices(self):
        report = "".join(f"SF:{path}/mod.rs\nDA:1,0\nend_of_record\n" for path in ["x", "y"])
        result = self.run_tool(report, "--file", "mod.rs")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("x/mod.rs", result.stderr)
        self.assertIn("y/mod.rs", result.stderr)
