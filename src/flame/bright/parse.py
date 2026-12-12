"""Read SQL into the raw PostgreSQL syntax tree."""

from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path

from pglast import ast, parse_sql
from pglast.parser import ParseError

from flame.catalog import CatalogEntry

from .errors import TranslationError


@dataclass(frozen=True)
class ParsedQuery:
    path: Path
    statement: ast.SelectStmt


@dataclass
class SqlBindings:
    relations: list[tuple[ast.RangeVar, CatalogEntry]] = field(default_factory=list)
    qualifiers: list[tuple[ast.ColumnRef, ast.RangeVar]] = field(default_factory=list)


def parse_sql_file(path: Path) -> ParsedQuery:
    """Read a UTF-8 SQL file and retain its single SELECT syntax tree."""
    try:
        sql = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as error:
        raise TranslationError(f"{path}: {error}") from None

    return parse_sql_text(sql, path)


def parse_sql_text(sql: str, path: Path) -> ParsedQuery:
    """Parse a captured SQL source with its original path for diagnostics."""
    nul = sql.find("\0")
    if nul != -1:
        raise _syntax_error(path, sql, "SQL contains a NUL character", nul)

    try:
        statements = parse_sql(sql)
    except ParseError as error:
        message, offset = error.args
        location = len(sql) if offset is None else offset
        raise _syntax_error(path, sql, message, location) from None

    if len(statements) != 1:
        offset = statements[1].stmt_location if len(statements) > 1 else 0
        raise _syntax_error(path, sql, "expected exactly one SELECT statement", offset)

    raw = statements[0]
    if not isinstance(raw.stmt, ast.SelectStmt):
        raise _syntax_error(path, sql, "expected a SELECT statement", raw.stmt_location)
    return ParsedQuery(path, raw.stmt)


def _syntax_error(path: Path, sql: str, message: str, offset: int) -> TranslationError:
    line = sql.count("\n", 0, offset) + 1
    column = offset - sql.rfind("\n", 0, offset)
    return TranslationError(f"{path}:{line}:{column}: {message}", offset)


def syntax_children(expr: object) -> Iterable[object]:
    if isinstance(expr, ast.Node):
        return (getattr(expr, key) for key in expr)
    return expr if isinstance(expr, tuple) else ()
