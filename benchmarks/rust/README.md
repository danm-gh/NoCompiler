# NoCompiler Rust-100

The [manifest](manifest.json) lists 100 crate candidates and a curated
benchmark of 40 RV64 function targets from 14 OSS crates and local controls.

## Run the benchmark

Install the [Rust and Lean toolchains](../../examples/rust-typed/README.md),
then run from the repository root with GNU `timeout` available.

```sh
cargo build --locked --release -p cargo-nocompiler -p nocompiler-typed
target/release/nocompiler-rust-bench --jobs 3 --artifacts /var/tmp/rust100-mir
target/release/nocompiler-rust-bench --jobs 3 --llvm-hints --artifacts /var/tmp/rust100-llvm
```

Use a fresh artifact directory for each run. Repeat `--run ID` to select
specific runs. The runner saves `coverage.json`, checker logs, and the linked
ELFs. Proof rates use all requested targets. Every proof is conditional on
its entry contract, and `proved_assuming` also relies on external callee
contracts.

## Results

The [40-target report](results/full-40-timing.json) recorded identical
verdicts with and without LLVM hints. Lean proved 17 targets without
external assumptions and two with them. Fifteen were rejected and six were
unsupported. With three workers, one run per setting took 156.67 s with
MIR and 157.03 s with MIR plus LLVM. The report includes per-run build
and checker timings.

The [candidate screening](results/screening-2026-11-28.json) found 78 crates
with both an explicit `unsafe` block in their source and a successful RV64
library build. To repeat the screening with the recorded crate versions:

```sh
cargo build --locked -p cargo-nocompiler --bin nocompiler-rust-screen
target/debug/nocompiler-rust-screen \
  --versions benchmarks/rust/results/screening-2026-11-28.json \
  --feature-overrides benchmarks/rust/screening-features.json \
  --artifacts /var/tmp/rust100-screen
```

Earlier reports cover the [initial baseline](results/608c193.json),
the [34-target cohort](results/function-cohort-2026-11-28.json), and
[type and capacity variants](results/type-capacity-variants.json).
