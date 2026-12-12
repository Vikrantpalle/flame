"""Project root discovery, flame.toml configuration, and shared helpers."""

from __future__ import annotations

import hashlib
import json
import os
import re
import tomllib
from collections.abc import Iterable
from dataclasses import dataclass
from fnmatch import fnmatch
from pathlib import Path, PurePosixPath
from typing import Annotated, Self

from pydantic import AfterValidator, Field, PrivateAttr, StringConstraints, ValidationError, model_validator

from flame.utils.lean import lean_name
from flame.utils.validation import InputModel, Omittable, validation_message

PROJECT_FILE = "flame.toml"
CATALOG_FILE = "catalog.yaml"
BUILTIN_EXCLUDES = {".git", ".lake", ".venv", "__pycache__"}
LEAN_COMPONENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


class ProjectError(ValueError):
    pass


@dataclass(frozen=True, order=True)
class ModelId:
    schema: str
    name: str

    def __str__(self) -> str:
        return f"{self.schema}.{self.name}"

    @property
    def key(self) -> tuple[str, str]:
        return (self.schema, self.name)

    @property
    def lean_parts(self) -> tuple[str, str]:
        return (lean_name(self.schema), lean_name(self.name))


def parse_model_id(value: str, origin: str | Path) -> ModelId:
    parts = value.split(".")
    if len(parts) != 2 or not all(parts):
        raise ProjectError(f"{origin}: expected model identity schema.name")
    for part in parts:
        if "\0" in part or len(part.encode("utf-8")) > 63:
            raise ProjectError(f"{origin}: invalid model identifier {value!r}")
    return ModelId(parts[0], parts[1])


def has_glob(value: str) -> bool:
    return any(char in value for char in "*?[")


def _relative_path(value: str, *, label: str) -> str:
    if not value or has_glob(value):
        raise ValueError(f"must be a relative {label}")
    path = Path(value)
    if path.is_absolute() or ".." in path.parts or path == Path("."):
        raise ValueError("must stay within the project")
    return value.replace("\\", "/")


def _directory(value: str) -> str:
    return _relative_path(value, label="directory")


def _relative_file(value: str) -> str:
    return _relative_path(value, label="file path")


def _pattern(value: str) -> str:
    path = Path(value)
    if not value or path.is_absolute() or ".." in path.parts:
        raise ValueError("must be a project-relative path or glob")
    return value.replace("\\", "/")


def _model_string(value: str) -> str:
    parts = value.split(".")
    if len(parts) != 2 or not all(parts):
        raise ValueError("expected model identity schema.name")
    for part in parts:
        if "\0" in part or len(part.encode("utf-8")) > 63:
            raise ValueError(f"invalid model identifier {value!r}")
    return value


Directory = Annotated[str, AfterValidator(_directory)]
RelativeFile = Annotated[str, AfterValidator(_relative_file)]
Pattern = Annotated[str, AfterValidator(_pattern)]
Patterns = Annotated[list[Pattern], Field(min_length=1)]
ModelName = Annotated[str, AfterValidator(_model_string)]
ProjectName = Annotated[str, StringConstraints(pattern=r"\A[A-Za-z_][A-Za-z0-9_-]*\z")]


class PathsConfig(InputModel):
    queries: Patterns = Field(default_factory=lambda: ["queries"])
    specs: Patterns = Field(default_factory=lambda: ["specs"])
    proofs: Patterns = Field(default_factory=lambda: ["proofs"])
    catalogs: Omittable[Patterns] = None
    exclude: list[Pattern] = Field(default_factory=list)


class BoundaryConfig(InputModel):
    path: Omittable[RelativeFile] = None
    sources: bool = True
    models: list[ModelName] = Field(default_factory=list)

    @model_validator(mode="after")
    def unique_models(self) -> Self:
        if len(set(self.models)) != len(self.models):
            raise ValueError("duplicate model in boundary.models")
        return self


class VerifyConfig(InputModel):
    models: list[ModelName] = Field(default_factory=list)
    lake: Omittable[str] = None

    @model_validator(mode="after")
    def unique_models(self) -> Self:
        if len(set(self.models)) != len(self.models):
            raise ValueError("duplicate model in verify.models")
        return self


class ProjectConfig(InputModel):
    name: ProjectName
    artifact_path: Directory = Field(default=".flame", alias="artifact-path")
    export_path: Omittable[Directory] = Field(default=None, alias="export-path")
    lock_path: RelativeFile = Field(default="flame.lock", alias="lock-path")
    paths: PathsConfig = Field(default_factory=PathsConfig)
    boundary: BoundaryConfig = Field(default_factory=BoundaryConfig)
    verify: VerifyConfig = Field(default_factory=VerifyConfig)

    _root: Path = PrivateAttr()
    _config_path: Path = PrivateAttr()
    _checksum: str = PrivateAttr()

    @classmethod
    def find(cls, start: Path | None = None) -> ProjectConfig:
        root = find_project_root(start)
        return cls.load(root / PROJECT_FILE)

    @classmethod
    def load(cls, path: Path) -> ProjectConfig:
        path = path.resolve()
        try:
            raw = path.read_bytes()
            data = tomllib.loads(raw.decode("utf-8"))
        except (OSError, UnicodeError, tomllib.TOMLDecodeError) as error:
            raise ProjectError(f"{path}: {error}") from None
        try:
            config = cls.model_validate(data)
        except ValidationError as error:
            raise ProjectError(f"{path}: {validation_message(error)}") from None
        config._root = path.parent
        config._config_path = path
        config._checksum = sha256_bytes(raw)
        return config

    @property
    def root(self) -> Path:
        return self._root

    @property
    def config_path(self) -> Path:
        return self._config_path

    @property
    def checksum(self) -> str:
        return self._checksum

    @property
    def artifact_dir(self) -> Path:
        return self._root / self.artifact_path

    @property
    def export_dir(self) -> Path:
        if self.export_path is not None:
            return self._root / self.export_path
        return self.artifact_dir / "export"

    @property
    def lock_file(self) -> Path:
        return self._root / self.lock_path

    @property
    def boundary_file(self) -> Path | None:
        return self._root / self.boundary.path if self.boundary.path is not None else None

    @property
    def boundary_models(self) -> tuple[ModelId, ...] | None:
        if "models" not in self.boundary.model_fields_set:
            return None
        return tuple(parse_model_id(value, self._config_path) for value in self.boundary.models)

    @property
    def default_models(self) -> tuple[str, ...]:
        return tuple(self.verify.models)

    @property
    def lake_bin(self) -> str:
        return self.verify.lake or os.environ.get("LAKE", "lake")


def locate_project_root(start: Path | None = None) -> Path | None:
    current = (start or Path.cwd()).resolve()
    for directory in (current, *current.parents):
        if (directory / PROJECT_FILE).is_file():
            return directory
    return None


def find_project_root(project_dir: Path | None = None) -> Path:
    """Find the nearest project root, or require flame.toml in an explicit directory."""
    if project_dir is not None:
        root = project_dir.resolve()
        marker = root / PROJECT_FILE
        if not marker.is_file():
            raise ProjectError(f"project directory must contain {marker}")
        return root

    root = locate_project_root()
    if root is None:
        raise ProjectError(f"could not find {PROJECT_FILE} in {Path.cwd()} or its parents")
    return root


def _matches_exclusion(relative: str, pattern: str) -> bool:
    if has_glob(pattern):
        return fnmatch(relative, pattern) or PurePosixPath(relative).match(pattern)
    clean = pattern.rstrip("/")
    return relative == clean or relative.startswith(clean + "/")


def is_excluded(config: ProjectConfig, path: Path) -> bool:
    resolved = path.resolve()
    try:
        relative_path = resolved.relative_to(config.root)
    except ValueError:
        return True
    if any(part in BUILTIN_EXCLUDES for part in relative_path.parts):
        return True
    artifact_rel = Path(config.artifact_path)
    export_rel = Path(config.export_path) if config.export_path else artifact_rel / "export"
    if relative_path.is_relative_to(artifact_rel) or relative_path.is_relative_to(export_rel):
        return True
    for parent in resolved.parents:
        if parent == config.root:
            break
        if (parent / PROJECT_FILE).is_file():
            return True
    relative = relative_path.as_posix()
    return any(_matches_exclusion(relative, pattern) for pattern in config.paths.exclude)


def discover_files(
    config: ProjectConfig,
    patterns: Iterable[str],
    suffix: str | None,
) -> list[Path]:
    candidates: list[Path] = []
    for pattern in patterns:
        target = config.root / pattern
        if not has_glob(pattern) and target.exists():
            if target.is_dir():
                glob_expr = f"*{suffix}" if suffix else CATALOG_FILE
                candidates.extend(target.rglob(glob_expr))
            else:
                candidates.append(target)
        else:
            candidates.extend(config.root.glob(pattern))

    found: list[Path] = []
    for path in candidates:
        resolved = path.resolve()
        try:
            resolved.relative_to(config.root)
        except ValueError:
            raise ProjectError(f"path pattern selected a file outside the project: {path}") from None
        if not is_excluded(config, resolved):
            found.append(resolved)
    return sorted(set(found), key=lambda p: relative_posix(config.root, p))


def sha256_bytes(contents: bytes) -> str:
    return "sha256:" + hashlib.sha256(contents).hexdigest()


def file_hash(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def hash_json(value: object) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return sha256_bytes(payload.encode("utf-8"))


def relative_posix(root: Path, path: Path) -> str:
    return path.resolve().relative_to(root.resolve()).as_posix()


def module_for_path(root: Path, path: Path) -> str:
    try:
        relative = path.resolve().relative_to(root.resolve()).with_suffix("")
    except ValueError:
        raise ProjectError(f"Lean file is outside the project: {path}") from None
    for part in relative.parts:
        if not LEAN_COMPONENT.fullmatch(part) or part == "_":
            raise ProjectError(f"{relative}: Lean module path component {part!r} is invalid")
    return ".".join(relative.parts)


def namespace_for_model(kind: str, model: ModelId) -> str:
    return ".".join((kind, *model.lean_parts))


def ensure_ignored_directory(path: Path) -> None:
    path.mkdir(parents=True, exist_ok=True)
    ignore = path / ".gitignore"
    if not ignore.exists():
        ignore.write_text("*\n", encoding="utf-8", newline="\n")
