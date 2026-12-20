# flame

The Python package behind the `flame` command. It loads a project, generates
Lean from its SQL, verifies the result with Lake, outputs self-contained build
packages, and runs them via the runtime.

## Capabilities

- **Project config**: project settings come from `flame.toml`, with CLI overrides.
- **Catalog**: merges and validates schema catalogs, and emits them as Lean for downstream code to consume.
- **Translation**: binds SQL to Lean query plans and proof goals through [Bright](bright/README.md).
- **Verification**: compiles specs and checks proofs through Lake.
- **Build package & status**: packages SQL, catalog metadata, and proof status into `<target-dir>/<project>.flm` (default `target/`), and checks workspace status against it.
- **Runtime (`flame[runtime]`)**: executes pre-compiled model SQL with latency and row metrics.

## Modules

- `config.py`: project root and `flame.toml`.
- `catalog.py`: catalog types, validation, and merging.
- `catalog_emit.py`: Lean `Catalog` module generation.
- `translate.py`: SQL, spec, and proof discovery; Lean generation.
- `verify.py`: Lake verification.
- `package.py`: build package schema, reader, and writer.
- `build.py`: build package creation and workspace status.
- `runtime/`: Dagster-backed executor and `flame run` CLI.
- `cli.py`: the `flame` command.
- `utils/`: Lean formatting and Pydantic input helpers.
