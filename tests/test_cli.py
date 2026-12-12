import tempfile
import unittest
from pathlib import Path

import yaml
from support import CATALOG, ROOT, check_lean, run_flame, write


class CliTests(unittest.TestCase):
    def test_help_and_usage_exit_codes(self):
        for flags in (("-h",), ("bright", "-h"), ("catalog", "--help")):
            with self.subTest(flags=flags):
                result = run_flame(ROOT, *flags)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("Usage:", result.stdout)
                self.assertEqual(result.stderr, "")

        for flags in (
            (),
            ("bright",),
            ("catalog", "--module", "Bad._"),
            ("status", "--unknown"),
        ):
            with self.subTest(flags=flags):
                result = run_flame(ROOT, *flags)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertIn("Usage:", result.stderr)

    def test_bright_translates_sql(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            write(root, "flame.toml", 'name = "demo"\n')
            write(root, "catalog.yaml", yaml.safe_dump(CATALOG))
            write(
                root, "report.sql", "SELECT id FROM flame_fixture.orders WHERE active"
            )
            bright = run_flame(
                root, "bright", "--query-namespace", "Report", "report.sql"
            )
            self.assertEqual(bright.returncode, 0, bright.stderr)
            check_lean(
                self,
                bright.stdout
                + """
example : Report.columnNames = ["id"] := rfl
""",
            )
