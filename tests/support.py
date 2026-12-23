import os
import subprocess
import sys
import tempfile
from functools import cache
from pathlib import Path

from flame.config import ProjectConfig
from flame.translate import Workspace, discover_workspace

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = Path(__file__).parent / "fixtures" / "lean"
LAKE = os.environ.get("LAKE", "lake")

CATALOG = {
    "sources": [
        {
            "name": "flame_fixture",
            "tables": [
                {
                    "name": "orders",
                    "primary_key": ["id"],
                    "columns": [
                        {"name": "id", "data_type": "int4", "nullable": False},
                        {"name": "customer_id", "data_type": "int4", "nullable": True},
                        {"name": "active", "data_type": "bool", "nullable": True},
                    ],
                },
            ],
        },
    ],
}


def write(root: Path, name: str, text: str) -> Path:
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
    return path


def run_flame(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-m", "flame", *args],
        check=False,
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )


def workspace(root: Path) -> Workspace:
    return discover_workspace(ProjectConfig.find(root))


def configure_lake(root: Path) -> None:
    write(root, "lean-toolchain", (ROOT / "lean-toolchain").read_text(encoding="utf-8"))
    write(
        root,
        "lakefile.toml",
        f"""\
name = "warehouse"

[[require]]
name = "flame"
path = "{ROOT.as_posix()}"

[[lean_lib]]
name = "Warehouse"
globs = ["proofs.+"]

[[lean_lib]]
name = "Generated"
srcDir = ".flame"
globs = ["Catalog", "Queries.+", "Specs.+", "Goals.+"]
""",
    )


@cache
def build_core() -> None:
    result = subprocess.run(
        [LAKE, "build", "FlameCore"],
        check=False,
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise RuntimeError(result.stdout)


def check_lean(test, source: str) -> None:
    build_core()
    with tempfile.TemporaryDirectory() as directory:
        path = write(Path(directory), "Check.lean", source)
        result = subprocess.run(
            [LAKE, "env", "lean", path],
            check=False,
            cwd=ROOT,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        test.assertEqual(result.returncode, 0, result.stdout)
