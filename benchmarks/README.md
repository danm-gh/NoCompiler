# Benchmarks

Benchmarks are grouped by what they measure. Run them from the repository root.

## Memory safety

The Rust checker checks typed-assembly contracts on compiled code, and Lean proves them.

| Directory | What it checks |
| --- | --- |
| [memory-safety/c-toy](memory-safety/c-toy/README.md) | freestanding C functions and the clang/typed trial scripts |
| [memory-safety/rust-toy](memory-safety/rust-toy) | Rust fixture functions with generated contracts (`check*.sh`, `measure.py`) |
| [memory-safety/rust-crates](memory-safety/rust-crates/README.md) | Rust-100: pinned functions from crates.io |
| [memory-safety/musl-rv64](memory-safety/musl-rv64) | musl 1.2.5 on RV64, with the Lean examples in `lean/` |
| [memory-safety/musl-a64](memory-safety/musl-a64) | the same musl functions on AArch64 |
| [memory-safety/relibc-rv64](memory-safety/relibc-rv64/README.md) | the musl contracts on Redox relibc (Rust) RV64 code |

## Optimization

These benchmarks measure the speed of equivalence-checked rewrites.

| Directory | What it measures |
| --- | --- |
| [optimization/tflm](optimization/tflm/measure.py) | modeled cycles of the TFLite Micro kernels in [examples/rel/tflm](../examples/rel/tflm/README.md) |

## Reverse engineering

These benchmarks compare the binary analysis toolkit with other tools.

| Directory | What it measures |
| --- | --- |
| [reverse-engineering/toolkit](reverse-engineering/toolkit) | recall and timing against other tools, the decompiler benchmark, and the CI budget ([results](reverse-engineering/toolkit/results.md)) |
