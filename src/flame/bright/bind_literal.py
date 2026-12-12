"""Decode PostgreSQL typed constants and track numeric scales."""

import re
from collections.abc import Sequence
from datetime import date, datetime, timezone
from decimal import ROUND_HALF_UP, Decimal, InvalidOperation, localcontext

from pglast import ast

from flame.catalog import ColumnType, SqlType

from .errors import reject
from .expressions import Binary, Expr, Literal, Operator, Unary


def numeric_literal(raw: str, mods: Sequence[ast.A_Const], node: ast.Node):
    try:
        raw = raw.strip()
        if not re.fullmatch(
            r"(?:[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?|[+-]?(?:Inf|Infinity)|NaN)",
            raw,
            re.IGNORECASE,
        ):
            raise ValueError
        value = Decimal(raw)
        if not value.is_finite():
            if value.is_snan() or (value.is_infinite() and mods):
                raise ValueError
            tag = (
                "nan" if value.is_nan() else "negInf" if value.is_signed() else "posInf"
            )
            return Literal(ColumnType(SqlType.NUMERIC), tag)
        if len(value.as_tuple().digits) > 1000 or abs(value.as_tuple().exponent) > 1000:
            reject("decimal literal exceeds the supported 1000-digit subset", node)
        if mods:
            if len(mods) > 2 or any(
                not isinstance(m, ast.A_Const) or not isinstance(m.val, ast.Integer)
                for m in mods
            ):
                raise ValueError
            precision = mods[0].val.ival
            scale = mods[1].val.ival if len(mods) == 2 else 0
            if not 1 <= precision <= 1000 or not -1000 <= scale <= 1000:
                raise ValueError
            with localcontext() as ctx:
                ctx.prec = 3100
                value = value.quantize(
                    Decimal(1).scaleb(-scale), rounding=ROUND_HALF_UP
                )
                if value and value.adjusted() >= precision - scale:
                    reject(
                        "numeric literal exceeds declared precision after rounding",
                        node,
                    )
        sign, digits, exponent = value.as_tuple()
        coeff = (
            int("".join(map(str, digits)))
            * (-1 if sign else 1)
            * 10 ** max(exponent, 0)
        )
        scale = max(-exponent, 0)
        while scale and coeff % 10 == 0:
            coeff //= 10
            scale -= 1
        return Literal(ColumnType(SqlType.NUMERIC), (coeff, scale), max(-exponent, 0))
    except (InvalidOperation, ValueError):
        reject("invalid numeric literal or type modifier", node)


def numeric_scale(expr: Expr, node: ast.Node):
    if (
        expr.type.dtype in (SqlType.INT4, SqlType.INT8)
        or isinstance(expr, Unary)
        and expr.op == Operator.TO_NUMERIC
    ):
        return 0
    if isinstance(expr, Literal):
        return expr.display_scale
    if isinstance(expr, Unary) and expr.op == Operator.ROUND_NUMERIC:
        return max(expr.parameter, 0)
    if isinstance(expr, Unary) and expr.op == Operator.NULLABLE:
        return numeric_scale(expr.operand, node)
    if isinstance(expr, Binary) and expr.op in (
        Operator.ADD_NUMERIC,
        Operator.SUB_NUMERIC,
        Operator.MUL_NUMERIC,
    ):
        a, b = numeric_scale(expr.left, node), numeric_scale(expr.right, node)
        return a + b if expr.op == Operator.MUL_NUMERIC else max(a, b)
    reject(
        "decimal division/AVG needs a known display scale; use an explicit numeric(p,s) cast",
        node,
    )


def typed_literal(node: ast.TypeCast):
    typ = node.typeName
    path = tuple(n.sval for n in typ.names or ())
    if (
        isinstance(node.arg, ast.A_Const)
        and node.arg.isnull
        and not typ.typmods
        and not typ.arrayBounds
        and path
        and path[:-1] in ((), ("pg_catalog",))
        and path[-1] in {t.value for t in SqlType}
    ):
        return Literal(ColumnType(SqlType(path[-1]), True), None)
    if path and path[:-1] in ((), ("pg_catalog",)) and path[-1] in ("int4", "int8"):
        if typ.typmods or typ.arrayBounds or not isinstance(node.arg, ast.A_Const):
            reject("expected an integer literal cast", node)
        raw = node.arg.val
        value = (
            raw.ival
            if isinstance(raw, ast.Integer)
            else raw.fval
            if isinstance(raw, ast.Float)
            else (raw.sval.strip() if isinstance(raw, ast.String) else "")
        )
        if not re.fullmatch(r"[+-]?[0-9]{1,30}", str(value)):
            reject("expected a decimal integer literal", node)
        bits = 32 if path[-1] == "int4" else 64
        if not -(1 << (bits - 1)) <= int(value) < (1 << (bits - 1)):
            reject("integer cast is outside the signed range", node)
        return Literal(ColumnType(SqlType(path[-1])), int(value))
    if (
        path in (("numeric",), ("pg_catalog", "numeric"))
        and not typ.arrayBounds
        and isinstance(node.arg, ast.A_Const)
    ):
        raw = node.arg.val
        if isinstance(raw, (ast.String, ast.Float, ast.Integer)):
            return numeric_literal(
                str(
                    raw.sval
                    if isinstance(raw, ast.String)
                    else raw.fval
                    if isinstance(raw, ast.Float)
                    else raw.ival
                ),
                typ.typmods,
                node,
            )
    if (
        not path
        or path[:-1] not in ((), ("pg_catalog",))
        or path[-1] not in ("date", "timestamp", "timestamptz")
        or typ.typmods
        or typ.arrayBounds
        or not isinstance(node.arg, ast.A_Const)
        or not isinstance(node.arg.val, ast.String)
    ):
        reject("expected a supported ISO temporal literal", node)
    dtype = SqlType(path[-1])
    raw = node.arg.val.sval
    if raw in ("infinity", "-infinity"):
        end = 2147483494 if dtype == SqlType.DATE else 109203528 * 86400000000
        code = end + 1 if raw == "infinity" else 0
    else:
        try:
            if dtype == SqlType.DATE and re.fullmatch(
                r"[0-9]{4}-[0-9]{2}-[0-9]{2}", raw
            ):
                code = date.fromisoformat(raw).toordinal() + 1721425 + 1
            elif dtype != SqlType.DATE and re.fullmatch(
                r"[0-9]{4}-[0-9]{2}-[0-9]{2}[ T][0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?(?:Z|[+-](?:0[0-9]|1[0-5]):[0-5][0-9])?",
                raw,
            ):
                ts = datetime.fromisoformat(raw)
                if (dtype == SqlType.TIMESTAMPTZ) != (ts.tzinfo is not None):
                    raise ValueError
                if ts.tzinfo:
                    ts = ts.astimezone(timezone.utc).replace(tzinfo=None)
                delta = ts - datetime(2000, 1, 1)
                code = (
                    ((delta.days + 2451545) * 86400 + delta.seconds) * 1000000
                    + delta.microseconds
                    + 1
                )
            else:
                raise ValueError
        except (OverflowError, ValueError):
            reject(
                "expected an ISO literal, with an explicit offset for timestamptz", node
            )
    return Literal(ColumnType(dtype), code)
