"""Flame runtime: execute .flm build packages."""

from __future__ import annotations

from typing import Any

from .executor import ExecutionMetrics, execute_model


def load_package(*args: Any, **kwargs: Any) -> Any:
    """Load a verified .flm package into Dagster Definitions."""
    from .loader import load_package as _load_package

    return _load_package(*args, **kwargs)


__all__ = [
    "ExecutionMetrics",
    "execute_model",
    "load_package",
]
