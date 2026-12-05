# NoCompiler Rust-100

The [manifest](manifest.json) lists 100 crate candidates and a curated
benchmark of 40 RV64 function targets from 14 OSS crates and local controls.

## Run the benchmark

Install the [Rust and Lean toolchains](../../../examples/rust-typed/README.md),
then run from the repository root with GNU `timeout` available.

```sh
cargo build --locked --release -p nocompiler-cli -p nocompiler-typed -p nocompiler-rust-bench-tools
target/release/rust-bench --jobs 3 --artifacts /var/tmp/rust100-mir
target/release/rust-bench --jobs 3 --llvm-hints --artifacts /var/tmp/rust100-llvm
```

`rust-bench` and `rust-screen` are developer tools in `benchmarks/memory-safety/rust-crates/tools/`, not part of
`nocompiler`; `rust-bench` runs `nocompiler compile --prove` on each selected binary.
Use a fresh artifact directory for each run. Repeat `--run ID` to select
specific runs. The runner saves `coverage.json`, checker logs, and the linked
ELFs. Proof rates use all requested targets. Every proof is conditional on
its entry contract, and `proved_assuming` also relies on external callee
contracts.

## Results

| Metric | MIR | MIR + `--infer-type-invariants` |
| --- | ---: | ---: |
| Lean proved without external assumptions | 22 / 40 (55.0%) | 26 / 40 (65.0%) |
| Lean proved with external assumptions | 5 / 40 | 5 / 40 |
| Rejected | 10 / 40 | 6 / 40 |
| Unsupported | 3 / 40 | 3 / 40 |
| Suite wall time (3 workers, both settings at once) | 212.85 s | 223.41 s |
| Median checker pipeline per run | 9.05 s | 10.81 s |

Of the 34 OSS targets, 18 (52.9%) and 22 (64.7%) were proved without external
assumptions. The [full report](results/full-40-2026-11-29.json) records one run
per setting with per-target verdicts, failure classes and timings. The
[previous report](results/full-40-timing.json) is the baseline before these rules.

The [candidate screening](results/screening-2026-11-28.json) found 78 crates
with both an explicit `unsafe` block in their source and a successful RV64
library build. To repeat the screening with the recorded crate versions:

```sh
cargo build --locked --release -p nocompiler-rust-bench-tools --bin rust-screen
target/release/rust-screen \
  --versions benchmarks/memory-safety/rust-crates/results/screening-2026-11-28.json \
  --feature-overrides benchmarks/memory-safety/rust-crates/screening-features.json \
  --artifacts /var/tmp/rust100-screen
```

Earlier reports cover the [initial baseline](results/608c193.json),
the [34-target cohort](results/function-cohort-2026-11-28.json), and
[type and capacity variants](results/type-capacity-variants.json).
