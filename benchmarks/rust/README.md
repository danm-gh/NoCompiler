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

| Metric | MIR | MIR + LLVM |
| --- | ---: | ---: |
| Lean proved without external assumptions | 17 / 40 (42.5%) | 17 / 40 (42.5%) |
| Lean proved with external assumptions | 2 / 40 | 2 / 40 |
| Rejected | 15 / 40 | 15 / 40 |
| Unsupported | 6 / 40 | 6 / 40 |
| Suite wall time (3 workers) | 156.67 s | 157.03 s |
| Median checker pipeline per run | 2.41 s | 2.40 s |

The two settings agreed on every verdict. Of the 34 OSS targets, 13
(38.2%) were proved without external assumptions. The [full report](results/full-40-timing.json)
records one run per setting and includes per-target verdicts and timings.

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
