"""Lean source literals used by both emitters."""

from __future__ import annotations

import re
from collections.abc import Iterable
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from flame.catalog import Column, ColumnType


def lean_name(value: str) -> str:
    words = [word for word in re.split(r"[^A-Za-z0-9]+|_+", value) if word]
    name = "".join(word[:1].upper() + word[1:] for word in words) or "Model"
    return "M" + name if name[0].isdigit() else name


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def lean_string(value: str) -> str:
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in value):
        chars = ", ".join(f"Char.ofNat {ord(ch)}" for ch in value)
        return f"(String.mk [{chars}])"
    escaped = value.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"'


def lean_type(column_type: ColumnType) -> str:
    return f"⟨.{column_type.dtype.value}, {lean_bool(column_type.nullable)}⟩"


def lean_schema(columns: Iterable[Column]) -> str:
    return "[" + ", ".join(lean_type(column.type) for column in columns) + "]"
