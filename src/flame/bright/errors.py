"""Translation errors and source locations."""

from pathlib import Path


class TranslationError(ValueError):
    def __init__(
        self, message: str, offset: int | None = None, *, path: Path | None = None
    ):
        self.offset = offset
        self.path = path
        super().__init__(message)


def binding_error(path: Path, node: object, message: str) -> TranslationError:
    offset = node if isinstance(node, int) else getattr(node, "location", None)
    if offset is not None and offset >= 0:
        return TranslationError(
            f"{path} (offset {offset}): {message}", offset, path=path
        )
    return TranslationError(f"{path}: {message}", path=path)


def reject(message: str, node: object) -> None:
    raise TranslationError(message, getattr(node, "location", None))
