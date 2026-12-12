# flame

The Python package behind the `flame` command. It loads a project, generates
Lean from its SQL, verifies the result with Lake, and exports deployable SQL.

## Capabilities

- **Project config**: project settings come from `flame.toml`, with CLI overrides.
- **Catalog**: merges and validates schema catalogs, and emits them as Lean for downstream code to consume.
- **Translation**: binds SQL to Lean query plans and proof goals through [Bright](bright/README.md).
- **Verification**: compiles specs and checks proofs through Lake.
- **Lock file**: writes verification results to `flame.lock`.
- **Boundary snapshots**: creates and checks snapshots of the trusted inputs.
- **SQL export**: renders `view`, `table`, and `incremental` scripts.

## Modules

- `config.py`: project root and `flame.toml`.
- `catalog.py`: catalog types, validation, and merging.
- `catalog_emit.py`: Lean `Catalog` module generation.
- `translate.py`: SQL, spec, and proof discovery; Lean generation.
- `verify.py`: Lake verification, `flame.lock`, and boundary checks.
- `sql_export.py`: SQL script rendering and export.
- `cli.py`: the `flame` command.
- `utils/`: Lean formatting and Pydantic input helpers.
