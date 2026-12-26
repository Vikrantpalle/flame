"""Flame build package (.flm) format, verification, and reader."""

from __future__ import annotations

import os
import tempfile
import zipfile
from collections.abc import Mapping
from pathlib import Path, PurePosixPath
from typing import Annotated, Literal

from pydantic import BaseModel, Field, ValidationError

from .config import ProjectError, sha256_bytes

PACKAGE_EXTENSION = ".flm"
MANIFEST_ENTRY = "manifest.json"
_ZIP_TIMESTAMP = (2020, 1, 1, 0, 0, 0)
ActionName = Literal["full", "incremental"]


class PackageError(ProjectError):
    """Raised when a .flm package is missing, malformed, or fails integrity checks."""


class PackageColumn(BaseModel):
    name: str
    data_type: str
    nullable: bool


class PackageChange(BaseModel):
    kind: Literal["append_only", "arbitrary", "watermark", "scoped"]
    columns: list[str] = Field(default_factory=list)


class PackageSource(BaseModel):
    schema_name: str = Field(alias="schema")
    name: str
    columns: list[PackageColumn]
    primary_key: list[str] = Field(default_factory=list)
    unique: list[list[str]] = Field(default_factory=list)
    change: PackageChange | None = None

    model_config = {"populate_by_name": True}


class PackageFile(BaseModel):
    path: str
    sha256: str


class PackageIndex(BaseModel):
    name: str
    sql: str


class PackageIncremental(BaseModel):
    strategy: Literal["append", "merge", "delete+insert"]
    keys: list[str] = Field(default_factory=list)
    model_inputs: list[str] = Field(default_factory=list)
    source_inputs: list[str] = Field(default_factory=list)
    sql: PackageFile


class PackageProvenance(BaseModel):
    schema_fingerprint: str
    proof_status: str
    proof_hash: str | None = None
    spec_hash: str | None = None
    query_hash: str
    incremental_hash: str | None = None


class ModelResource(BaseModel):
    kind: Literal["model"] = "model"
    materialized: Literal["view", "table", "incremental"]
    columns: list[PackageColumn] = Field(default_factory=list)
    indexes: list[PackageIndex] = Field(default_factory=list)
    model_inputs: list[str] = Field(default_factory=list)
    source_inputs: list[str] = Field(default_factory=list)
    incremental: PackageIncremental | None = None
    provenance: PackageProvenance
    full: PackageFile


class QueryResource(BaseModel):
    kind: Literal["query"] = "query"
    parameters: list[PackageColumn] = Field(default_factory=list)
    columns: list[PackageColumn] = Field(default_factory=list)
    model_inputs: list[str] = Field(default_factory=list)
    source_inputs: list[str] = Field(default_factory=list)
    provenance: PackageProvenance
    query: PackageFile


PackageResource = Annotated[ModelResource | QueryResource, Field(discriminator="kind")]


class PackageManifest(BaseModel):
    dialect: Literal["postgresql"] = "postgresql"
    project: str
    sources_fingerprint: str
    sources: dict[str, PackageSource] = Field(default_factory=dict)
    order: list[str]
    resources: dict[str, PackageResource]


def _validate_archive_path(rel_path: str) -> str:
    posix = PurePosixPath(rel_path)
    if not rel_path or posix.is_absolute() or ".." in posix.parts or "\\" in rel_path:
        raise PackageError(f"invalid archive path: {rel_path!r}")
    return posix.as_posix()


def _expected_digests(manifest: PackageManifest) -> dict[str, str]:
    digests: dict[str, str] = {}

    def _register(file: PackageFile, owner: str) -> None:
        path = _validate_archive_path(file.path)
        previous = digests.get(path)
        if previous is not None and previous != file.sha256:
            raise PackageError(f"conflicting digest for {path} in {owner}")
        digests[path] = file.sha256

    for resource_id, resource in manifest.resources.items():
        if isinstance(resource, QueryResource):
            _register(resource.query, resource_id)
        else:
            _register(resource.full, f"{resource_id}.full")
            if resource.incremental is not None:
                _register(resource.incremental.sql, f"{resource_id}.incremental")
    return digests


class FlamePackage:
    """In-memory representation of a .flm build package."""

    def __init__(
        self,
        path: Path,
        manifest: PackageManifest,
        files: dict[str, str],
        package_sha256: str,
    ) -> None:
        self.path = path
        self.manifest = manifest
        self._files = files
        self.sha256 = package_sha256

    @classmethod
    def open(cls, path: str | Path) -> FlamePackage:
        package_path = Path(path).resolve()
        try:
            raw_archive = package_path.read_bytes()
        except OSError as error:
            raise PackageError(f"could not read Flame package {package_path}: {error}") from None

        package_sha256 = sha256_bytes(raw_archive)
        try:
            with zipfile.ZipFile(package_path, "r") as archive:
                names = archive.namelist()
                if MANIFEST_ENTRY not in names:
                    raise PackageError(f"{package_path}: missing {MANIFEST_ENTRY}")
                try:
                    manifest = PackageManifest.model_validate_json(
                        archive.read(MANIFEST_ENTRY).decode("utf-8")
                    )
                except (UnicodeError, ValidationError) as error:
                    raise PackageError(
                        f"{package_path}: invalid {MANIFEST_ENTRY}: {error}"
                    ) from None

                expected = _expected_digests(manifest)
                actual_files = {name for name in names if name != MANIFEST_ENTRY}
                unexpected = sorted(actual_files - expected.keys())
                if unexpected:
                    raise PackageError(
                        f"{package_path}: unexpected unreferenced archive entries: {unexpected}"
                    )
                missing = sorted(expected.keys() - actual_files)
                if missing:
                    raise PackageError(
                        f"{package_path}: missing referenced archive entries: {missing}"
                    )

                files: dict[str, str] = {}
                for rel_path, expected_digest in sorted(expected.items()):
                    data = archive.read(rel_path)
                    actual_digest = sha256_bytes(data)
                    if actual_digest != expected_digest:
                        raise PackageError(
                            f"{package_path}: digest mismatch for {rel_path} "
                            f"(expected {expected_digest}, got {actual_digest})"
                        )
                    try:
                        files[rel_path] = data.decode("utf-8")
                    except UnicodeError as error:
                        raise PackageError(
                            f"{package_path}: invalid UTF-8 in {rel_path}: {error}"
                        ) from None
        except zipfile.BadZipFile as error:
            raise PackageError(f"{package_path}: not a valid Flame package: {error}") from None

        return cls(package_path, manifest, files, package_sha256)

    @property
    def models(self) -> list[str]:
        return [
            rid
            for rid in self.manifest.order
            if isinstance(self.manifest.resources[rid], ModelResource)
        ]

    @property
    def queries(self) -> list[str]:
        return [
            rid
            for rid in self.manifest.order
            if isinstance(self.manifest.resources[rid], QueryResource)
        ]

    def read_sql(self, rel_path: str) -> str:
        try:
            return self._files[rel_path]
        except KeyError:
            raise PackageError(f"{self.path}: missing SQL entry {rel_path!r}") from None

    def query_sql(self, query_id: str) -> str:
        resource = self.manifest.resources.get(query_id)
        if not isinstance(resource, QueryResource):
            raise PackageError(f"{self.path}: unknown query {query_id!r}")
        return self.read_sql(resource.query.path)

    def model_sql(self, model_id: str, action: ActionName) -> str:
        resource = self.manifest.resources.get(model_id)
        if not isinstance(resource, ModelResource):
            raise PackageError(f"{self.path}: unknown model {model_id!r}")
        if action == "full":
            return self.read_sql(resource.full.path)
        if action == "incremental":
            if resource.incremental is None:
                raise PackageError(f"{self.path}: model {model_id!r} has no incremental SQL")
            return self.read_sql(resource.incremental.sql.path)
        raise PackageError(f"{self.path}: unknown action {action!r} for model {model_id!r}")


def write_package(
    artifact_dir: Path,
    output: Path,
    manifest: PackageManifest,
    files: Mapping[str, str],
) -> Path:
    """Atomically write a deterministic .flm build package."""
    output = output.resolve()
    artifact_dir.mkdir(parents=True, exist_ok=True)
    output.parent.mkdir(parents=True, exist_ok=True)

    manifest_bytes = (
        manifest.model_dump_json(indent=2, by_alias=True, exclude_none=True) + "\n"
    ).encode("utf-8")

    fd, temp_name = tempfile.mkstemp(dir=output.parent, prefix=".build-", suffix=PACKAGE_EXTENSION)
    os.close(fd)
    temp_path = Path(temp_name)
    try:
        with zipfile.ZipFile(temp_path, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            entries: list[tuple[str, bytes]] = [(MANIFEST_ENTRY, manifest_bytes)]
            for rel_path in sorted(files):
                validated = _validate_archive_path(rel_path)
                entries.append((validated, files[rel_path].encode("utf-8")))
            for name, payload in entries:
                info = zipfile.ZipInfo(filename=name, date_time=_ZIP_TIMESTAMP)
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o644 << 16
                archive.writestr(info, payload)
        os.replace(temp_path, output)
    except BaseException:
        if temp_path.exists():
            temp_path.unlink()
        raise
    return output
