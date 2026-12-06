# Equivalence checker evaluation (plan v4, P1-F)

- [F1-audit.md](F1-audit.md): what the relational checker proves, how, and its limits; existing
  corpora and reruns.
- [F1-related-work.md](F1-related-work.md): other translation validators and equivalence checkers.
- `corpus/`: the F2 corpus of function pairs (this file describes it).
- `tools/`: generators, reference emulators and the label validator. They do not run the
  checker; the F3 runner does.

## Corpus layout

```
corpus/src/            C sources of generated pairs
corpus/<isa>/<group>/  assembly files and pairs.json (isa: rv64, a64)
```

Classes (plan v4 §6.2): **C0** identity, **C1** controlled transformations (one known
transformation per pair, basic to advanced), **C2** compiler pairs, **C3** AI-generated
optimizations. Assembly files are checked in, so the corpus does not change when a compiler
does; generated groups name their generator in `source`.

## `pairs.json`

```json
{"isa": "rv64", "group": "c0", "pairs": [{
  "id": "rv64-c0-ident-sum",
  "class": "C0", "transformation": "identity/ident", "level": "basic",
  "left": "kernels_O2.s:k_sum", "right": "kernels_O2.s:k_sum",
  "label": "equivalent",
  "args": [{"reg": "a0", "type": "ptr:p"}, {"reg": "a1", "type": "count:64"}],
  "buffers": [{"name": "p", "bytes": "8*a1", "access": "ro", "align": 8}],
  "where": [], "may_alias": [],
  "outs": ["a0"],
  "pre": {"abi": "…", "ub": "…", "fp": "none"},
  "source": "…", "notes": "…",
  "witness": {"args": {"a1": "0x3"}, "regs": {…}, "buffers": […]}
}]}
```

| Field | Meaning |
|---|---|
| `left`, `right` | `FILE.s:FUNCTION`, files relative to the manifest; the left side is the original |
| `label` | `equivalent` (must never be rejected with a valid counterexample; may be unsupported) or `semantic-negative` (must always be rejected) |
| `args` | argument registers and their C types: `u64 i64 u32 i32 u16 i16 u8 i8 bool`, `count:N` (0..N), `range:LO:HI` (signed), `ptr:NAME` (address of buffer NAME) |
| `buffers` | memory the function may read (`ro`) or read and write (`rw`); `bytes` is an expression over argument registers; buffers are disjoint unless listed in `may_alias` |
| `where` | further entry facts, Python expressions over the C values of the argument registers |
| `outs` | observed result registers; `x0:32` compares the low 32 bits only (an AArch64 `int` result). Buffers, the callee-saved registers and `sp` are always observed; the stack below the entry `sp` is not |
| `stack` | bytes below the entry `sp` the functions may use (the checker's `--zone`); the validator maps only these (16 KiB if absent), so a deeper access fails the label |
| `pre` | the precondition in words: ABI (how 32-bit arguments sit in registers), undefined-behaviour freedom assumed from the C source, FP mode |
| `witness` | for a semantic negative: an input that distinguishes the sides (every register and buffer, so it does not depend on the input generator) |

ABI conventions used by the label validator: RV64 LP64 sign-extends 32-bit arguments (signed
or not) to 64 bits; AAPCS64 leaves the bits above an argument's width unspecified, so the
validator randomizes them, as it does every register that is not an argument. Each side reads
its own `.rodata`. The entry `sp` is 16-aligned. The AArch64 emulator is unicorn's `max` CPU
(dotprod, CRC32 and the other v8.x extensions).

## Labels and how they are validated

`tools/labels.py` runs both sides on inputs drawn from the precondition with reference
emulators that are independent of the checker (`tools/refemu.py`: a small RV64IM+Zba+Zbb
interpreter written for this corpus, and unicorn for AArch64; `tools/selftest.py` tests both
against host-compiled C). An `equivalent` label needs N agreeing runs (default 1000, a third of
them on boundary values); this is testing evidence, not a proof. A `semantic-negative` label
needs a distinguishing input, stored as `witness`.

```sh
python3 -m venv ~/.local/opt/nc-eval-venv && ~/.local/opt/nc-eval-venv/bin/pip install unicorn==2.1.1
PY=~/.local/opt/nc-eval-venv/bin/python
$PY benchmarks/equivalence/tools/selftest.py rv64 && $PY benchmarks/equivalence/tools/selftest.py a64
python3 benchmarks/equivalence/tools/gen_c0.py         # regenerate C0 (clang 15)
python3 benchmarks/equivalence/tools/gen_isel.py       # write c1-isel/isel.s (tables computed)
python3 benchmarks/equivalence/tools/gen_c1.py         # rewrite the C1 manifests from their spec
python3 benchmarks/equivalence/tools/gen_c2.py         # regenerate C2 (clang 15, GCC 15)
$PY benchmarks/equivalence/tools/labels.py [-n N] [--write-witness] [ID-FILTER…]
```

Tools: clang 15.0.7, ld.lld, llvm-objcopy/readelf/nm (the checker's driver uses the same
assembler flags: `tools/build.py`). C2 also uses GCC 15 from the xPack bare-metal toolchains
(`riscv-none-elf-gcc` 15.2.0, `aarch64-none-elf-gcc` 15.2.1, unpacked under `~/.local/opt`, or
`GCC_RV64` / `GCC_A64`); its output is assembled by clang like everything else.

## Groups

| Group | Class | Pairs | Content |
|---|---|---|---|
| `rv64/c0`, `a64/c0` | C0 | 36 + 36 | 16 kernels of `corpus/src/kernels.c` (clang -O2) against themselves (`ident`), against the same code linked at another address (`moved`), and 4 one-instruction mutants each (`mutant`, semantic negatives) |
| `rv64/c1-arith`, `a64/c1-arith` | C1 | 17 + 17 | constant folding, strength reduction, reassociation, a bit identity, division by constants (unsigned magic multiply, signed bias), branchless abs, 32-bit against 64-bit operations, signed high product from the unsigned one; 7 semantic negatives each |
| `rv64/c1-regalloc`, `a64/c1-regalloc` | C1 | 8 + 8 | renaming, spills, a callee-saved register saved and restored (and one clobbered: ABI negative), loop register choice, loop state in stack slots (-O0 style) |
| `rv64/c1-memory`, `a64/c1-memory` | C1 | 14 + 14 | store reordering (with and without disjointness), store-to-load forwarding, redundant load elimination, load reuse across a store, store merging, load widening, stack layout, byte against word copy loop (n multiple of 8, and without that precondition) |
| `rv64/c1-control`, `a64/c1-control` | C1 | 9 + 9 | if-conversion, block reordering, tail duplication, branchless sign, switch as a jump table (indirect jump) and as a value table in `.rodata` |
| `rv64/c1-loops`, `a64/c1-loops` | C1 | 12 + 12 | rotation, pointer increment, unrolling by 2 (n even, and without it) and by 4 with a remainder loop, invariant code motion, induction-variable strength reduction, closed form of a sum, fusion and fission |
| `rv64/c1-calls`, `a64/c1-calls` | C1 | 6 + 6 | inlining and outlining of a leaf helper in the same image, a tail call, two calls, frame-pointer setup. Calls to functions outside the image are not in the corpus yet: the checker's driver links undefined symbols to `ret` stubs, so such a pair is not the program that runs |
| `rv64/c1-isel`, `a64/c1-isel` | C1 | 12 + 18 | address arithmetic (`sh3add`, scaled offsets), rotates, byte swap, zero extension, popcount (loop, instruction, byte table), count leading zeros, CRC-32 byte update (bitwise, 256-entry table, AArch64 `crc32b`), int32 saturating add (branches, min/max, flags, AArch64 `sqadd`); AArch64 SIMD: vector add, `sdot` dot product, vector-accumulator sum loop. Tables generated by `tools/gen_isel.py` |
| `rv64/c2-kernels`, `a64/c2-kernels` | C2 | 192 + 192 | the 16 kernels of `corpus/src/kernels.c` built by clang 15 and GCC 15 at -O0/-O1/-O2/-O3/-Os and with a target variant (RV64: `-march=rv64im`, no Zba/Zbb; AArch64: clang `-mcpu=cortex-a53`, GCC -O3 `-mtune=neoverse-n1`); each kernel's clang -O0 build against every other build, and GCC -O2 against clang -O2. All equivalent |
| `rv64/c3-ai`, `a64/c3-ai` | C3 | 14 + 14 | assembly rewrites of C0 kernels written by an AI assistant (Claude), against the clang -O2 build: unrolling, min/max and csel forms, SWAR popcount, `mulhu`/`umulh`, CRC by a nibble table (RV64) or `crc32b` (AArch64); 5 semantic negatives each (overflowing `abs(a-b)`, unsigned max, byte difference from memcmp, wrong return extension, CRC32C on AArch64, wrong saturation). One RV64 rewrite written as equivalent was found wrong by `labels.py` and is labelled as a negative (`satadd-w`) |
