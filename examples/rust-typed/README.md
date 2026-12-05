# Verify Rust functions on RV64

`nocompiler compile` builds a Cargo binary for RV64, generates the entry contracts and
annotations from the compiler, and type-checks the linked code; `--prove` adds the Lean
kernel proof. The Rust frontend is experimental.

## Setup

From the repository root:

```sh
rustup toolchain install nightly-2026-09-17 --component rustc-dev,llvm-tools
rustup target add --toolchain nightly-2026-09-17 riscv64imac-unknown-none-elf
cargo build --release -p nocompiler-cli -p nocompiler-typed
(cd lean && lake build NoCompiler)        # for --prove
export PATH="$PWD/target/release:$PATH"
```

`llvm-symbolizer` must also be on `PATH`. `nocompiler` itself builds with stable Rust; the
pinned nightly is only for compiling your code.

## Run

```sh
nocompiler compile \
    --manifest-path examples/rust-typed/fixtures/buffer_ops/Cargo.toml \
    --bin buffer_ops \
    --function buffer_ops::read_at \
    --function buffer_ops::copy_byte \
    -o /tmp/buffer_ops --prove
```

It prints one line per function (`checked`, or `REJECTED` with the rule and the line), then
the `prove:` line. Without `--prove` it stops after the type check, which takes seconds.
Exit code 0 means every selected function was checked (proved, with `--prove`).

`/tmp/buffer_ops/current` then holds:

- `linked.elf`: the linked binary the result is about (its SHA-256 is in the report);
- `annotated.s`: the annotated assembly the checker read
  (`nocompiler safe check annotated.s --image linked.elf` checks it again);
- `report.json`: the verdict and the reason for each function;
- `entry-contracts.json`: the entry contract generated for each function.

## What a result means

A proof covers the compiled function in `linked.elf` under its entry contract, which states
what the caller must provide (for example the bytes a pointer may access). For a public
function, read `entry-contracts.json`, and pass it back with `--entry-contracts FILE` on later
runs: the command then fails if the generated contract changes.

Supported arguments: integers in one register, thin raw pointers, references to integers and
integer arrays, and slices of those. Loops over slices with a constant stride and fixed stack
frames are handled automatically.

## More

- [fixtures/borrowck_uaf](fixtures/borrowck_uaf/README.md): a use after free that rustc accepts ([rust-lang/rust#160525](https://github.com/rust-lang/rust/issues/160525)) and NoCompiler rejects.
- [docs/typed/frontend.md](../../docs/typed/frontend.md): every flag, the output directory,
  exit codes.
- [docs/typed/frontend.md#rust](../../docs/typed/frontend.md#rust): how the build is set up,
  where the contracts come from (MIR, LLVM, dataflow), loops, raw pointers, collections and
  allocation, and the regression scripts in `benchmarks/memory-safety/rust-toy/`.
- [benchmarks/memory-safety/rust-crates/README.md](../../benchmarks/memory-safety/rust-crates/README.md): coverage on 40 functions from 14 open-source crates.
