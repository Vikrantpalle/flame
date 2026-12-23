"""Verify SQL projects and generate Lean artifacts."""

from __future__ import annotations

import re
import sys
from pathlib import Path

import click

from .bright import (
    TranslationError,
    bind_query,
    lower_query,
    parse_sql_text,
    relations_from_catalog,
)
from .bright.emit import emit_queries
from .build import build_package, package_status
from .catalog import CatalogError, load_project_catalog
from .catalog_emit import emit_catalog_lean
from .config import PROJECT_FILE, ProjectConfig, ProjectError
from .package import PackageError
from .runtime.cli import run_group
from .translate import discover_workspace, parse_sql_header, select_models
from .verify import verify_project


def _module_name(
    _ctx: click.Context, _param: click.Parameter, value: str | None
) -> str | None:
    if value is not None and not all(
        re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", part) and part != "_"
        for part in value.split(".")
    ):
        raise click.BadParameter("expected a dot-separated Lean module name")
    return value


_PATH = click.Path(path_type=Path)
_PROJECT_DIR_HELP = f"directory containing {PROJECT_FILE}"


@click.group(context_settings={"help_option_names": ["-h", "--help"]})
def cli() -> None:
    """Verify SQL projects and generate Lean artifacts."""


def main() -> int:
    try:
        return cli.main(standalone_mode=False, windows_expand_args=False) or 0
    except click.ClickException as error:
        error.show()
        return error.exit_code
    except click.Abort:
        click.echo("Aborted!", err=True)
        return 1
    except (
        OSError,
        UnicodeError,
        CatalogError,
        PackageError,
        ProjectError,
        RuntimeError,
        TranslationError,
    ) as error:
        print(error, file=sys.stderr)
        return 1


def _write_source(source: str, output: Path | None) -> None:
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(source, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(source)


@cli.command(help="validate and check project queries, specs, goals, and existing proofs")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def check(
    project_dir: Path | None,
    models: tuple[str, ...],
) -> None:
    config = ProjectConfig.find(project_dir)
    workspace = discover_workspace(config)
    verification = verify_project(
        workspace,
        selected=models,
        require_proofs=False,
        fail_on_error=True,
    )
    selected = {str(m) for m in select_models(workspace, models)}
    for name, entry in verification.models.items():
        if name in selected:
            click.echo(f"{name}: {entry.status}")


@cli.command(help="verify proofs and create a .flm build package")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option(
    "--target-dir",
    type=_PATH,
    help="directory to write <project>.flm (defaults to target-dir in flame.toml)",
)
@click.option(
    "--output",
    "-o",
    type=_PATH,
    help="explicit output .flm package path or directory",
)
@click.option(
    "--allow-unverified",
    is_flag=True,
    help="build a .flm package even if proofs are missing or invalid",
)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def build(
    project_dir: Path | None,
    target_dir: Path | None,
    output: Path | None,
    allow_unverified: bool,
    models: tuple[str, ...],
) -> None:
    if target_dir is not None and output is not None:
        raise click.UsageError("cannot combine --target-dir with --output")
    config = ProjectConfig.find(project_dir)
    workspace = discover_workspace(config)
    pkg_path, verification = build_package(
        workspace,
        output,
        target_dir=target_dir,
        selected=models,
        allow_unverified=allow_unverified,
    )
    selected = {str(m) for m in select_models(workspace, models)}
    for name, entry in verification.models.items():
        if name in selected:
            click.echo(f"{name}: {entry.status}")
    click.echo(f"built: {pkg_path}")


@cli.command(help="report proof status and workspace drift against a built .flm package")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option(
    "--target-dir",
    type=_PATH,
    help="directory containing <project>.flm (defaults to target-dir in flame.toml)",
)
@click.option(
    "--package",
    "-p",
    "package_path",
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
    help="explicit path to a .flm package",
)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def status(
    project_dir: Path | None,
    target_dir: Path | None,
    package_path: Path | None,
    models: tuple[str, ...],
) -> None:
    if target_dir is not None and package_path is not None:
        raise click.UsageError("cannot combine --target-dir with --package")
    config = ProjectConfig.find(project_dir)
    workspace = discover_workspace(config)
    for item in package_status(
        workspace, package_path, target_dir=target_dir, selected=models
    ):
        click.echo(item.format_line())


@cli.command(help="generate a Lean catalog module for the project")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option("--output", "-o", type=_PATH)
@click.option("--module", callback=_module_name, default="Catalog", metavar="MODULE")
def catalog(
    project_dir: Path | None,
    output: Path | None,
    module: str,
) -> None:
    config = ProjectConfig.find(project_dir)
    _, merged = load_project_catalog(config)
    _write_source(emit_catalog_lean(merged, module=module), output)


@cli.command(help="translate PostgreSQL files to Lean with Bright")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option("--output", "-o", type=_PATH)
@click.option(
    "--catalog-module",
    callback=_module_name,
    metavar="MODULE",
    help="import a previously generated catalog module",
)
@click.option(
    "--query-namespace",
    callback=_module_name,
    default="GeneratedSQL",
    metavar="MODULE",
    help="namespace for the generated queries",
)
@click.argument("sql", type=_PATH, nargs=-1, required=True)
def bright(
    project_dir: Path | None,
    output: Path | None,
    catalog_module: str | None,
    query_namespace: str,
    sql: tuple[Path, ...],
) -> None:
    config = ProjectConfig.find(project_dir)
    _, merged = load_project_catalog(config)
    entries = {(entry.schema, entry.name): entry for entry in merged.entries}
    tables = relations_from_catalog(merged)
    trees = []
    for path in sql:
        contents = path.read_text(encoding="utf-8")
        parsed_header = parse_sql_header(contents, path, required=False)
        model_id = parsed_header[0] if parsed_header is not None else None
        declaration = entries.get(model_id.key) if model_id is not None else None
        parameters = declaration.parameters if declaration else ()
        tree = bind_query(parse_sql_text(contents, path), tables, parameters=parameters)
        trees.append(lower_query(tree))
    source = emit_queries(
        trees,
        merged,
        catalog_module=catalog_module,
        namespace=query_namespace,
        numbered=len(trees) > 1,
    )
    _write_source(source, output)


cli.add_command(run_group, name="run")
