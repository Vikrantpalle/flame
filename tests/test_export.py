import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from pglast import parse_sql

from flame.catalog import parse_catalog
from flame.config import ProjectError
from flame.sql_export import (
    ExportBundle,
    _publish_sql_snapshot,
    refresh_script,
    table_scripts,
    view_script,
)


class ExportTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.artifact = self.root / ".flame"
        self.artifact.mkdir()
        self.output = self.root / "export"
        self.bundle = ExportBundle(project="warehouse", order=[], resources={})

    def test_failed_publish_restores_previous_bundle(self):
        old_path = "queries/analytics/old.sql"
        new_path = "queries/analytics/new.sql"
        manifest = _publish_sql_snapshot(
            self.artifact,
            self.output,
            self.bundle,
            {old_path: "SELECT 0\n"},
        )
        previous_manifest = manifest.read_bytes()
        rename = Path.rename

        def interrupted(path: Path, target: Path):
            if path.name != "export" or not path.is_relative_to(self.artifact):
                return rename(path, target)
            self.assertEqual(target, self.output)
            self.assertEqual((path / new_path).read_bytes(), b"SELECT 1\n")
            self.assertEqual(
                json.loads((path / "manifest.json").read_bytes()),
                self.bundle.model_dump(),
            )
            raise OSError("interrupted publication")

        files = {new_path: "SELECT 1\n"}
        with (
            patch.object(Path, "rename", autospec=True, side_effect=interrupted),
            self.assertRaisesRegex(OSError, "interrupted publication"),
        ):
            _publish_sql_snapshot(self.artifact, self.output, self.bundle, files)

        self.assertEqual(manifest.read_bytes(), previous_manifest)
        self.assertEqual((self.output / old_path).read_bytes(), b"SELECT 0\n")
        self.assertEqual(list(self.artifact.iterdir()), [])

        _publish_sql_snapshot(self.artifact, self.output, self.bundle, files)
        self.assertFalse((self.output / old_path).exists())
        self.assertEqual((self.output / new_path).read_bytes(), b"SELECT 1\n")

    def test_export_preserves_unmanaged_destination(self):
        self.output.mkdir()
        source = self.output / "authored.sql"
        source.write_bytes(b"SELECT 2\n")
        (self.output / "manifest.json").write_text(
            '{"project":"warehouse"}', encoding="utf-8"
        )
        with self.assertRaisesRegex(ProjectError, "must be empty or a Flame export"):
            _publish_sql_snapshot(self.artifact, self.output, self.bundle, {})
        self.assertEqual(source.read_bytes(), b"SELECT 2\n")

    def test_postgresql_script_shapes(self):
        entry = parse_catalog("""\
models:
  - schema: analytics
    name: orders
    columns:
      - {name: id, data_type: int4, nullable: false}
      - {name: total, data_type: int4, nullable: true}
""").models[0]
        select = "SELECT 1 AS id, NULL::int4 AS total"
        scripts = {
            "view": (view_script(entry, select), ["ViewStmt"]),
            "table": (
                table_scripts(entry, select)["create"],
                ["TransactionStmt", "CreateStmt", "InsertStmt", "TransactionStmt"],
            ),
            "rebuild": (
                table_scripts(entry, select)["rebuild"],
                [
                    "TransactionStmt",
                    "LockStmt",
                    "CreateTableAsStmt",
                    "DeleteStmt",
                    "InsertStmt",
                    "TransactionStmt",
                ],
            ),
        }
        for strategy, keys, writes in (
            ("append", (), ["InsertStmt"]),
            ("delete+insert", ("id",), ["DeleteStmt", "InsertStmt"]),
            ("merge", ("id",), ["MergeStmt"]),
        ):
            scripts[strategy] = (
                refresh_script(entry, select, strategy, keys),
                [
                    "TransactionStmt",
                    "LockStmt",
                    "CreateTableAsStmt",
                    *writes,
                    "TransactionStmt",
                ],
            )
        for action, (sql, expected) in scripts.items():
            with self.subTest(action=action):
                self.assertEqual(
                    [type(item.stmt).__name__ for item in parse_sql(sql)], expected
                )
