# NoCompiler C benchmark

The [manifest](manifest.json) lists freestanding C functions in [src](src): loops over
word and byte buffers, fixed-capacity containers, and table-driven codecs. Entry
conditions come from source annotations (`nocompiler.borrow`, `nocompiler.align`), C
struct types, compiler metadata, or the accesses of the code; each target's
`provenance` in `coverage.json` says which. `unchecked_get` indexes without a check
and must be rejected.

Build nocompiler and the checker as for the
[Rust integration guide](../../../examples/rust-typed/README.md), then run:

```sh
cargo build --release -p nocompiler-cli -p nocompiler-typed
python3 benchmarks/memory-safety/c-toy/measure.py --artifacts /var/tmp/c-bench
```

`coverage.json` records each target's verdict, failure class and provenance, and
lists targets not proved. The runner exits with 1 only when a target that must be
rejected is not.
