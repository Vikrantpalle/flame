"""Strict validation for project file inputs."""

from typing import Annotated, TypeVar

from pydantic import BaseModel, BeforeValidator, ConfigDict, ValidationError


class InputModel(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid")


T = TypeVar("T")


def _reject_null(value: object) -> object:
    if value is None:
        raise ValueError("omit the field instead of supplying null")
    return value


# With a default of None, Pydantic calls this validator only for supplied values.
Omittable = Annotated[T | None, BeforeValidator(_reject_null)]


def validation_message(error: ValidationError) -> str:
    lines = []
    for issue in error.errors(include_url=False, include_context=False, include_input=False):
        location = ".".join(map(str, issue["loc"])) or "document"
        lines.append(f"{location}: {issue['msg']}")
    return "\n".join(lines)
