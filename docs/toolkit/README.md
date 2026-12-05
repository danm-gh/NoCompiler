# Binary analysis toolkit

The toolkit commands of `nocompiler`: ELF, PE/COFF and Mach-O loaders, x86-64 and AArch64
decoders, a SLEIGH runtime, an IR with lifters, function and CFG recovery, a decompiler to C, a
binary differ and an annotation log that merges in git. It is a development aid; nothing it
computes is an input to a proof.

```bash
cargo build --release -p nocompiler-cli     # target/release/nocompiler
scripts/toolkit/build-fixtures.sh           # the corpus the oracle-backed tests need
```

| Document | What |
| --- | --- |
| [MANUAL.md](MANUAL.md) | installing, every command, project workspaces |
| [design.md](design.md) | how each crate works and the rules they share |
| [results.md](../../benchmarks/reverse-engineering/toolkit/results.md) | measured accuracy and speed, and how to rerun each measurement |
| [sla-format.md](sla-format.md) | the layout of Ghidra's compiled `.sla` files |

| Path | What |
| --- | --- |
| `crates/nocompiler-*` | the toolkit crates (all but `nocompiler-typed` and `nocompiler-rel`); `nocompiler-cli` is the binary |
| `fixtures/` | test corpus sources; `scripts/toolkit/build-fixtures.sh` builds them into `fixtures/build/` |
| `scripts/toolkit/` | fixture generation, regression checks and release scripts |
| `benchmarks/reverse-engineering/toolkit/` | benchmark, profiling and comparison scripts; run them from the repository root |
| `skills/` | an agent skill for the toolkit commands |
