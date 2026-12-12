"""Verify SQL projects and generate Lean artifacts."""

from __future__ import annotations

import re
import sys
from pathlib import Path

import click

from .bright import TranslationError, bind_query, lower_query, parse_sql_text
from .bright.emit import emit_queries
from .catalog import CatalogError, load_project_catalog
from .catalog_emit import emit_catalog_lean
from .config import PROJECT_FILE, ProjectConfig, ProjectError
from .sql_export import export_project_sql
from .translate import discover_workspace, parse_model_header, select_models
from .verify import create_boundary, verify_project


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
    except (OSError, UnicodeError, CatalogError, ProjectError, TranslationError) as error:
        print(error, file=sys.stderr)
        return 1


def _write_source(source: str, output: Path | None) -> None:
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(source, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(source)


def _run_verify(
    project_dir: Path | None,
    models: tuple[str, ...],
    *,
    require_proofs: bool,
    boundary_path: Path | None,
) -> None:
    config = ProjectConfig.find(project_dir)
    workspace = discover_workspace(config)
    effective_boundary = boundary_path or config.boundary_file
    _, lock = verify_project(
        workspace,
        selected=models,
        require_proofs=require_proofs,
        fail_on_error=True,
        boundary_path=effective_boundary,
    )
    selected = {str(m) for m in select_models(workspace, models)}
    for name, entry in lock.models.items():
        if name in selected:
            click.echo(f"{name}: {entry.status}")


@cli.command(help="validate and check project queries, specs, goals, and existing proofs")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option(
    "--boundary",
    "boundary_path",
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
    help="verify sources and locked models against a boundary JSON snapshot",
)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def check(
    project_dir: Path | None,
    boundary_path: Path | None,
    models: tuple[str, ...],
) -> None:
    _run_verify(project_dir, models, require_proofs=False, boundary_path=boundary_path)


@cli.command(help="check a project and require verified proofs")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option(
    "--boundary",
    "boundary_path",
    type=click.Path(exists=True, dir_okay=False, path_type=Path),
    help="verify sources and locked models against a boundary JSON snapshot",
)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def build(
    project_dir: Path | None,
    boundary_path: Path | None,
    models: tuple[str, ...],
) -> None:
    _run_verify(project_dir, models, require_proofs=True, boundary_path=boundary_path)


@cli.command(help="emit a JSON boundary snapshot for locked sources and models")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option(
    "--output",
    "-o",
    type=click.Path(dir_okay=False, path_type=Path),
    help="write the boundary snapshot to a JSON file",
)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def boundary(
    project_dir: Path | None,
    output: Path | None,
    models: tuple[str, ...],
) -> None:
    config = ProjectConfig.find(project_dir)
    workspace = discover_workspace(config)
    snapshot = create_boundary(workspace, models)
    payload = snapshot.model_dump_json(indent=2, exclude_none=True) + "\n"
    target = output or config.boundary_file
    if target is not None:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(payload, encoding="utf-8", newline="\n")
        click.echo(target)
    else:
        click.echo(payload, nl=False)


@cli.command(help="check current proofs and report their status")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def status(project_dir: Path | None, models: tuple[str, ...]) -> None:
    config = ProjectConfig.find(project_dir)
    workspace = discover_workspace(config)
    _, lock = verify_project(
        workspace,
        selected=models,
        require_proofs=False,
        fail_on_error=False,
    )
    selected = {str(m) for m in select_models(workspace, models)}
    for name, entry in lock.models.items():
        if name in selected:
            click.echo(f"{name}: {entry.status}")


@cli.command("export", help="export verified warehouse SQL to a directory")
@click.option("--project-dir", type=_PATH, help=_PROJECT_DIR_HELP)
@click.option(
    "--output",
    "-o",
    type=click.Path(file_okay=False, path_type=Path),
    help="override the export-path configured in flame.toml",
)
@click.argument("models", nargs=-1, metavar="[SCHEMA.NAME ...]")
def export_sql(
    project_dir: Path | None,
    output: Path | None,
    models: tuple[str, ...],
) -> None:
    config = ProjectConfig.find(project_dir)
    workspace = discover_workspace(config)
    click.echo(export_project_sql(workspace, output, selected=models))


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
    trees = []
    for path in sql:
        contents = path.read_text(encoding="utf-8")
        model_id = parse_model_header(contents, path, required=False)
        declaration = entries.get(model_id.key) if model_id is not None else None
        parameters = declaration.parameters if declaration else ()
        tree = bind_query(parse_sql_text(contents, path), merged, parameters=parameters)
        trees.append(lower_query(tree))
    source = emit_queries(
        trees,
        merged,
        catalog_module=catalog_module,
        namespace=query_namespace,
        numbered=len(trees) > 1,
    )
    _write_source(source, output)
