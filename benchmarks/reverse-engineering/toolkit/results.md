# Toolkit results

Every number comes from a script in this repository. Losing numbers are included.

Machine: 10-core aarch64 (WSL2), 7.5 GB RAM, release build, measured 2026-09. Not measured: real PE
and Mach-O images, cold page cache, and any architecture except aarch64 and x86-64 ELF.

## Correctness

Wrong answers must be zero. Coverage is a floor that may only rise.

| Area | Oracle | Measured | Wrong | Coverage |
| --- | --- | --- | --- | --- |
| AArch64 decoder | `objdump -d` | 395,142 insns | 0 | 99.67% decoded |
| x86-64 decoder | `llvm-objdump` | 4,760 insns | 0 | 100% |
| ARM32 / Thumb-2 decoder | `llvm-objdump` | 3,568 insns | 0 | 100% |
| i386 decoder | `llvm-mc` sweep | 235,357 encodings | 0 | 99.71% |
| SLEIGH decoder (AArch64, x86-64, RISC-V 64) | as above | 27,965 insns | 0 | 100% |
| AArch64 lifter | | 617,824 insns | | 99.64% lifted |
| x86-64 lifter | | 13,842 insns | | 99.95% lifted |
| Lifter execution | hardware (AArch64 native, x86-64 qemu) | 590 executions | 0 | |
| Decompiler | runs its C against the interpreter | pure functions × 36 inputs | 0 | |
| Demangler | `c++filt` on libstdc++ | 5,953 names | 2.4% differ | 94.0% exact, 3.6% declined |

- AArch64 decoder gaps: single-structure SIMD loads/stores, by-element multiplies, memory tagging,
  SVE.
- AArch64 lifter gaps: mostly `mrs`, then byte/bit reversals, load-acquire/store-release forms and
  SVE.
- SLEIGH lifting covers RISC-V 100%, AArch64 99.8% and x86-64 98.5%. The gaps are SLEIGH
  user-defined ops, which are reported rather than approximated.
- Demangler differences come from substitution-table corner cases in deeply nested templates.
  Demangled names are display only.

Decompiler output: the whole fixture corpus compiles with `clang -c` and no basic block is dropped.
Over 7,898 complete functions in 188 fixtures there are 7,284 gotos, and 12.3% of functions need a
label. The `quality.rs` ceiling on the share needing a label is 0.07.

Fuzzing (in `cargo test`): about 340K mutated loader inputs, 1.5M random inputs and 4.5M decoder
inputs, with no panics. Determinism (`scripts/toolkit/check-determinism.sh`): 35 fixtures at 1, 4
and 10 threads give identical output.

## Function recovery

### Against the symbol table, compared with rizin

`benchmarks/reverse-engineering/toolkit/compare-tools.sh`, rizin 0.8.2 (`rizin -A`). Recall counts exact entry addresses.

| Binary | nocompiler | rizin |
| --- | --- | --- |
| hello.static.a64 | 99.6% | 96.5% |
| hello.static.a64 stripped | 99.5% | 78.9% |
| hello.go stripped | 99.9% | 98.7% |
| panicky (Rust) | 100% | 99.7% |
| cpp-hierarchy stripped | 100% | 5.1% |

Most rizin misses on aarch64 start one instruction late, after the leading `nop` of `_init`. On
stripped C++, nocompiler reads the `.eh_frame` FDEs and rizin does not. nocompiler reports 0
functions outside executable sections on every binary.

Against Ghidra 12.1.3 headless (`benchmarks/reverse-engineering/toolkit/compare-ghidra.sh`) the two tools agree on the
`driver` fixtures (38/38). On `hello`, Ghidra additionally reports the PLT stub and a padding `nop`,
and nocompiler additionally reports `__wrap_main`.

Completeness (every function fully walked): libc 95.3%, libcrypto 95.6%, bash 90.3%, libstdc++
52.1%. libstdc++ is held back by exception paths and virtual dispatch.

### Boundaries against DWARF

`scripts/toolkit/boundary-gate.sh` compares against DWARF `DW_TAG_subprogram` ranges, reading
them from the unstripped twin of each binary. The corpus is 95,697 functions in 592 binaries: 16
DecBench projects at O0, O2 and O2-noinline, plus `fixtures/build`. **stripped** keeps
`.eh_frame`; **blind** removes it too. Precision only counts functions inside ranges DWARF
covers, and starts must match exactly.

| | Recall | Precision | Exact start+size |
| --- | --- | --- | --- |
| stripped, all | 1.000 | 1.000 | 0.953 |
| blind, O0 | 0.985 | 0.990 | 0.982 |
| blind, O2 | 0.683 | 0.887 | 0.600 |
| blind, O2-noinline | 0.599 | 0.899 | 0.528 |
| **blind, all** | **0.766** | **0.937** | **0.706** |

Without unwind tables, optimized code loses about a third of recall. Inlining is not the cause.
coreutils makes up 49% of the ground truth; the per-project breakdown is in the script output.

The gate fails below these floors: stripped recall 0.99, stripped exact 0.70, blind recall 0.75,
blind precision 0.90. Set `BOUNDARY_FLOOR=0` for partial-corpus runs.

## Speed and memory

Full analysis (`nocompiler analyze stats`) against `rizin -A` (`aaa`), fastest of three runs:

| Binary | Size | nocompiler | rizin -A | nocompiler peak | rizin peak |
| --- | --- | --- | --- | --- | --- |
| ls | 194K | 0.02s | 0.91s | 12 MB | 35 MB |
| bash | 1.5M | 0.11s | 9.81s | 33 MB | 142 MB |
| libc.so.6 | 1.7M | 0.14s | 12.25s | 43 MB | 153 MB |
| libstdc++.so.6 | 2.5M | 0.23s | 756.84s | 48 MB | 239 MB |
| libcrypto.so.3 | 4.5M | 0.24s | 65.55s | 53 MB | 452 MB |
| panicky (Rust) | 4.5M | 0.14s | 5.12s | 56 MB | 136 MB |

- `aaa` does more work (autonaming, variables, signatures). Against `aa`, nocompiler is 1.3× to 54×
  faster.
- rizin's libstdc++ time is an outlier: `aaa` reports 13,260 "functions" in non-executable
  sections.
- `objdump -d` streams, so it uses about 10× less memory than nocompiler.
- **Known loss:** `info` parses DWARF it does not need. On `panicky` it takes 0.08s and 56 MB,
  compared with 0.02s and 19 MB for `rz-bin -I`.

### Regression budget

`benchmarks/reverse-engineering/toolkit/bench-budget.json`, checked by `benchmarks/reverse-engineering/toolkit/check-bench-budget.py`.

- Recall and unnamed counts are deterministic, and any change fails. CI checks them on every push.
- Time and memory ceilings are checked only on the recording machine (`--no-timing` elsewhere),
  with 2× headroom on time and 1.15× on memory.
- `--update` moves the recorded values. Commit the result.

```bash
benchmarks/reverse-engineering/toolkit/compare-tools.sh                                      # set GHIDRA_INSTALL_DIR to add Ghidra
benchmarks/reverse-engineering/toolkit/compare_tools.py --markdown target/bench-tools.json   # full tables
benchmarks/reverse-engineering/toolkit/compare_tools.py --explain  target/bench-tools.json   # per-address differences
benchmarks/reverse-engineering/toolkit/check-bench-budget.py target/bench-tools.json
```

## Decompiler quality: DecBench

[DecBench](https://decbench.com) is an external benchmark. It strips real projects, decompiles them
and scores the C against the source. The run used zlib 1.2.13 at O0 on aarch64: 779 functions in 7
binaries, DecBench `5818d67`. Scores are the percentage of functions that are perfect on each metric.

| | Union | Structure (GED) | Types | Recompile | Functions returned | Time |
| --- | --- | --- | --- | --- | --- | --- |
| angr 9.3.4 | **37.0** | **34.6** | **10.2** | 0.66 | 760 / 780 | 278s |
| nocompiler | 23.4 | 22.9 | 5.6 | 0.64 | 780 / 780 | 21s |

The published leaderboard uses x86-64, so these numbers are not comparable to it (angr scores 45.7
union there). Ghidra's decompiler does not run on aarch64 hosts.

Where nocompiler loses points:

1. **Gotos:** 1.98 per function, against 0.57 for angr. Goto-free functions are 36.2% GED-perfect;
   functions with three or more gotos score 0%.
2. **Local variables** had no name, offset or type in the JSON. They now do, but this run predates
   that change.
3. **PLT calls** lost their arguments and return value. They now use the callee's signature, but
   this run predates that change.

Recompile (`byte_match`) measures how similar the assembly looks. It does not measure correctness.

```bash
python3 -m venv /tmp/decbench-venv && /tmp/decbench-venv/bin/pip install -e "$DECBENCH_REPO"
cargo build --release
DECBENCH_REPO=... DECBENCH_VENV=/tmp/decbench-venv \
  benchmarks/reverse-engineering/toolkit/decbench.sh /tmp/decbench-out zlib O0 nocompiler,angr
```

The backend is `benchmarks/reverse-engineering/toolkit/decbench_nocompiler.py`. The first run downloads Joern (1.8 GB).
Allow about one hour per project per optimization level. `DECBENCH_REDO=nocompiler` re-decompiles
after a rebuild.

`benchmarks/reverse-engineering/toolkit/decbench-fixtures.sh [--list | --all | PROJECT...]` builds the DecBench corpus with
gcc alone (DWARF kept) into `~/.cache/nocompiler/decbench`. It writes
`fixtures/build/decbench/manifest.tsv`, which the boundary gate reads.
