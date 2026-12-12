"""Typed scalar terms shared by binding and lowering.

Each stage supplies its own column reference type.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Generic, TypeVar

from flame.catalog import ColumnType, SqlType

Reference = TypeVar("Reference")


@dataclass(frozen=True)
class Literal:
    type: ColumnType
    value: int | bool | str | tuple[int, int] | None
    display_scale: int = 0


@dataclass(frozen=True)
class Parameter:
    type: ColumnType
    slot: int


class Operator(Enum):
    DIV_NUMERIC = "divNumeric"
    ROUND_NUMERIC = "roundNumeric"
    DATE_KEY = "dateKey"
    TIMESTAMP_KEY = "timestampKey"
    TIMESTAMPTZ_KEY = "timestamptzKey"
    ADD_INT4 = "addInt4"
    SUB_INT4 = "subInt4"
    MUL_INT4 = "mulInt4"
    DIV_INT4 = "divInt4"
    ADD_INT8 = "addInt8"
    SUB_INT8 = "subInt8"
    MUL_INT8 = "mulInt8"
    DIV_INT8 = "divInt8"
    ADD_NUMERIC = "addNumeric"
    SUB_NUMERIC = "subNumeric"
    MUL_NUMERIC = "mulNumeric"
    DATE_COMPARE_KEY = "dateCompareKey"
    TIMESTAMP_COMPARE_KEY = "timestampCompareKey"
    DATE_MIDNIGHT = "dateMidnight"
    TRUNC_TS = "truncTs"
    TRUNC_UTC = "truncUtc"
    SHIFT_TS = "shiftTs"
    SHIFT_UTC = "shiftUtc"
    CONCAT_TEXT = "concatText"
    LIKE_TEXT = "likeText"
    TRIM = "trimSpace"
    LOWER = "lowerC"
    TO_NUMERIC = "toNumeric"
    GT_NUMERIC = "gtNumeric"
    GT_TEXT_C = "gtTextC"
    GT_BOOL = "gtBool"
    COLLATE_C = "collateC"
    GT_BIG = "gtBig"
    NULLABLE = "nullable"
    COALESCE = "coalesce"
    WIDEN = "widen"
    GT_INT = "gtInt"
    IS_NULL = "isNull"
    EQ_BOOL = "eqBool"
    EQ_NUMERIC = "eqNumeric"
    EQ_TEXT = "eqText"
    EQ_BIG = "eqBig"
    EQ_INT = "eqInt"
    AND = "and"
    OR = "or"
    NOT = "not"


@dataclass(frozen=True)
class Unary(Generic[Reference]):
    type: ColumnType
    op: Operator
    operand: Expr[Reference]
    parameter: str | int | None = None


@dataclass(frozen=True)
class Binary(Generic[Reference]):
    type: ColumnType
    op: Operator
    left: Expr[Reference]
    right: Expr[Reference]
    parameter: int | None = None


@dataclass(frozen=True)
class Choice(Generic[Reference]):
    type: ColumnType
    condition: Expr[Reference]
    yes: Expr[Reference]
    no: Expr[Reference]


Expr = (
    Reference
    | Parameter
    | Literal
    | Unary[Reference]
    | Binary[Reference]
    | Choice[Reference]
)

TEMPORAL_KEYS = {
    SqlType.DATE: Operator.DATE_KEY,
    SqlType.TIMESTAMP: Operator.TIMESTAMP_KEY,
    SqlType.TIMESTAMPTZ: Operator.TIMESTAMPTZ_KEY,
}


def temporal_key(expr: Expr[Reference]) -> Unary[Reference]:
    return Unary(
        ColumnType(SqlType.INT8, expr.type.nullable),
        TEMPORAL_KEYS[expr.type.dtype],
        expr,
    )


@dataclass(frozen=True)
class Aggregate(Generic[Reference]):
    op: str
    argument: Expr[Reference]
    type: ColumnType
    predicate: Expr[Reference] | None = None
    distinct_arg: Expr[Reference] | None = None
    scale: int | None = None


@dataclass(frozen=True)
class SortKey(Generic[Reference]):
    expr: Expr[Reference]
    descending: bool
    nulls_first: bool
