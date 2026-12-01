# Scorecard

Every number comes from a command in this repository; unfavourable ones stay in.

Machine: 10-core aarch64 (WSL2), 7.5 GB RAM, Rust 1.98, release profile.
Date: 2026-09-13. Reproduce with `scripts/toolkit/bench.sh` and `cargo test --release`.

## Speed and memory

`scripts/toolkit/bench.sh`, best of three runs.

| binary | size | nocompiler (full analysis) | objdump (disassembly only) | functions / complete |
| --- | --- | --- | --- | --- |
| hello.a64.O2 | 71K | 0.00s, 3.3 MB | 0.00s, 4.9 MB | 15 / 8 |
| wide.a64.O2.o | 22K | 0.00s, 3.6 MB | 0.00s, 5.0 MB | 32 / 30 |
| ls | 194K | 0.01s, 12 MB | 0.02s, 5.1 MB | 304 / 183 |
| bash | 1.5M | 0.05s, 42 MB | 0.22s, 6.3 MB | 2,528 / 2,282 |
| objdump | 393K | 0.03s, 19 MB | 0.05s, 5.2 MB | 472 / 304 |
| libc.so.6 | 1.7M | 0.10s, 58 MB | 0.26s, 6.4 MB | 3,517 / 3,350 |
| libstdc++.so.6 | 2.5M | 0.14s, 56 MB | 0.34s, 7.5 MB | 5,610 / 2,920 |
| libcrypto.so.3 | 4.5M | 0.12s, 61 MB | aborted (SIGABRT) | 10,835 / 10,355 |

- Not like for like: nocompiler also recovers functions, control flow, jump
  tables, xrefs and strings; objdump disassembles linearly.
- Memory is ~10x worse (nocompiler holds the analysis, objdump streams).
  Incremental analysis is planned, not built.
- IDA and Binary Ninja are not installed.

### Against rizin

`scripts/toolkit/compare-tools.sh`, measured 2026-09-14 against **rizin 0.8.2-1 arm64**
(Ubuntu repository). Commands: `rizin -N -q -A -c aflj <file>` vs.
`nocompiler stats <file> --json`; the scoring function list comes from an untimed
`nocompiler funcs`. Fastest of three runs, except the two largest libraries
(measured once; `rizin -A` on `libstdc++` takes over twelve minutes). Full method
and recall breakdown: [`benchmarks.md`](benchmarks.md).

| binary | nocompiler | rizin -A | faster by | nocompiler peak | rizin peak |
| --- | --- | --- | --- | --- | --- |
| ls | 0.02s | 0.91s | 45x | 12 MB | 35 MB |
| objdump | 0.03s | 0.62s | 21x | 16 MB | 52 MB |
| bash | 0.11s | 9.81s | 89x | 33 MB | 142 MB |
| libc.so.6 | 0.14s | 12.25s | 88x | 43 MB | 153 MB |
| libstdc++.so.6 | 0.23s | 756.84s | 3,291x | 48 MB | 239 MB |
| libcrypto.so.3 | 0.24s | 65.55s | 273x | 53 MB | 452 MB |
| hello.static.a64 | 0.05s | 7.13s | 143x | 17 MB | 58 MB |
| panicky (Rust) | 0.14s | 5.12s | 37x | 56 MB | 136 MB |

- **`rizin -A` runs `aaa`, which does more** (autonaming, variables, signatures,
  value search). Against `aa` alone, nocompiler is 1.3x to 54x faster.
- **`libstdc++` is an outlier:** `aaa` reports 18,392 functions, 13,260 in
  non-executable sections; `aa` takes 5.55s and reports 4,274, none outside
  executable memory.
- **Memory:** nocompiler uses 2.4x to 8.6x less than rizin on every binary.

Function recovery against a complete `.symtab` (so recall and false positives
are separable):

| fixture | nocompiler recall | rizin recall | nocompiler unnamed | rizin unnamed |
| --- | --- | --- | --- | --- |
| hello.static.a64 | 99.6% | 96.5% | 8 | 89 |
| hello.static.a64.stripped | 99.5% | 78.9% | 7 | 102 |
| hello.go.stripped | 99.9% | 98.7% | 12 | 69 |
| panicky | 100% | 99.7% | 0 | 75 |
| cpp-hierarchy.a64.O2.rtti.stripped | 100% | 5.1% | 0 | 0 |

Most rizin misses are boundary disagreements (on `bash`, all 291 put the entry
one instruction in, past aarch64 `_init`'s leading `nop`). On `cpp-hierarchy`,
nocompiler reads `.eh_frame` FDEs; rizin does not and finds two functions.

**One row goes against us:** `nocompiler info` on `panicky` takes 0.08s / 56 MB
vs. `rz-bin -I` at 0.02s / 19 MB, because it parses 2.8 MB of DWARF it doesn't
need. With debug sections stripped: 0.00s / 5.4 MB.

`compare-tools.sh` includes Ghidra when `GHIDRA_INSTALL_DIR` is set; see
[Function recovery](#function-recovery).

Budget: `scripts/toolkit/bench-budget.json`, checked by
`scripts/toolkit/check-bench-budget.py` (time/memory ceilings only fall, recall
floors only rise). CI checks recall on every push; timing is not checked on
shared runners.

## Decoder correctness

Differential comparison against an external disassembler over every corpus
instruction. Wrong answers: zero allowed. Decoded share: a floor that only rises.

| architecture | oracle | instructions | wrong | decoded |
| --- | --- | --- | --- | --- |
| AArch64 | `objdump -d` | 395,142 | 0 | 99.67% |
| x86-64 | `llvm-objdump --x86-asm-syntax=intel` | 4,760 | 0 | 100% |
| ARM32 and Thumb-2 | `llvm-objdump-18 -d` | 3,568 | 0 | 100% |
| i386 | `llvm-mc` and `llvm-objdump`, swept | 235,357 | 0 | 99.71% |

- **AArch64** counts only repo-built fixtures (machine-independent). With the
  installed libc, libstdc++ and libcrypto: 1,820,572 instructions, 99.83%; those
  are compared but not counted in the floor. bash, ls and objdump are also
  compared. Not decoded: single-structure SIMD loads/stores, by-element
  multiplies, memory tagging, SVE (out of scope).
- Adding a static Go binary (1.43M to 1.64M instructions) found five bugs: eight
  wrong hand-written system register entries; nonexistent 64-bit `uxtb`/`uxth`;
  the `MoveWidePreferred` test for `orr Rd, ZR, #imm` vs. `mov`; `sbfm` with
  `imms + 1 == immr` printed as a shift instead of `sbfiz`; and `uaddlv`/`saddlv`
  accumulating into the lane width instead of twice it. The system register
  table is now generated from all 32,768 `MRS` encodings the assembler accepts.
- **i386** is a sweep: one- and two-byte opcodes x prefixes x ModRM shapes, both
  three-byte maps, all 256 ModRM values of the eight x87 escapes, 200,000 random
  byte piles. Found 467 disagreements. Compiled fixtures: 100%.
- **ARM32**: fixtures are the gate; a development sweep of ~260,000 encodings
  through `llvm-objdump` fixed ~15,000 disagreements.
- **x86-64** is small (cross-compiled on this aarch64 host).

### Decoded from a SLEIGH language definition

Same gate, for a decoder that loads its instruction set from a file at run time.

| architecture | oracle | instructions | wrong | decoded |
| --- | --- | --- | --- | --- |
| AArch64 | `objdump -d` | 19,710 | 0 | 100% |
| x86-64 | `llvm-objdump --x86-asm-syntax=intel` | 5,688 | 0 | 100% |
| RISC-V 64 | `llvm-objdump -M no-aliases` | 2,567 | 0 | 100% |

- RISC-V needed no RISC-V code; the definition is data. Sixteen more
  architectures decode noise without panic or hang.
- Three-way check with the hand-written decoders: 19,554 AArch64 instructions
  agree, none disagree; 5,688 x86-64 agree on instruction length.
- Spelling differences are listed per `.sinc` constructor with a reason; any
  unlisted constructor disagreeing fails the gate.

## Lifting

Coverage is the share of instructions in recovered functions that the lifter
models completely; anything else emits an explicit `Unimplemented`.

| architecture | instructions | lifted |
| --- | --- | --- |
| AArch64 | 617,824 | 99.64% |
| x86-64 | 13,842 | 99.95% |

- Not comparable: AArch64 includes libc, bash and ls; x86-64 is fixtures only.
- AArch64 gaps: `mrs` is 1,732 of 2,236 (system register value from the
  processor), then byte/bit reversals, load-acquire/store-release forms, and SVE
  in libc's string routines.
- System calls: register-file effect specified; result and convention-clobbered
  registers undefined; the interpreter still stops. A trap has no operations.
- Lifted from SLEIGH over the same corpora: RISC-V 100%, AArch64 99.8%, x86-64
  98.5%. Every gap is a SLEIGH user-defined operation, which has no IR opcode; it
  is reported, not approximated.

Correctness: one program compiled for both architectures and run (natively and
under qemu); interpreted lifting is compared to the recorded answers. 59 calls x
five optimization levels per architecture, 590 executions, floats bit-exact, no
hand-written expected values. Bugs found: `ldpsw` and `ldnp` lifted as stores;
signed double-width divide composing halves without sign; signed overflow always
false at 64-bit; two-operand conditional-select aliases with inverted condition;
an eight-byte clear at offset four straddling two SSA locations and discarding
the value it should preserve.

SSA and dataflow over the same corpus: 7,726 lifted operations reduce to 915.
Checked on every complete function: one definition per value, one phi input per
predecessor, phis first in their block, every use reaching a definition, and a
second optimization pass finding nothing.

## Decompiler

Two gates:

1. Every recovered function in the fixture corpus is decompiled into one
   translation unit that `clang -c` must accept (well-formedness only).
2. Every pure function (behaviour is its return value) is decompiled, compiled,
   and called on 36 argument vectors; answers are compared against the
   interpreter, which is itself checked against hardware.

| after | functions measured | functions whose C disagrees with the machine |
| --- | --- | --- |
| the gate was first written | 225 | 130 |
| extension widths fixed | 225 | 69 |
| signed arithmetic widths fixed | 225 | 66 |
| byte registers fixed | 224 | 40 |
| blocks stopped being dropped | 229 | 39 |

The ported Ghidra datatests separately found an inverted signed comparison
(`<`/`<=` emitted as their complement everywhere; it compiled). Gate 2 is now at zero: `MAX_DISAGREEING` is 0 in
`crates/nocompiler-decomp/tests/roundtrip.rs` (previously a ratchet at 39).

### Nothing is dropped

**2,389 basic blocks** (whole inner loops included) used to vanish from output.
Now zero, asserted on every run.

### Gotos

Goto count is a ceiling that only comes down. All rows: one binary, one corpus of
7,898 complete functions in 188 fixtures, configurations switched by environment
variable.

| | gotos | functions needing a label | share |
| --- | --- | --- | --- |
| before blocks stopped being dropped | 7,081 | | |
| after, which is the honest baseline | 7,286 | 1,153 | |
| single-place classification and tail copying | 4,489 | 1,001 | |
| ...re-measured on the grown corpus | 8,898 | 1,478 | 0.1871 |
| sinking a shared tail instead of jumping to it | 8,580 | 1,474 | 0.1866 |
| break-sinking and a tail measured as what is written | 7,177 | 973 | 0.1232 |
| a loop exit inside a switch arm named rather than broken | **7,284** | **973** | **0.1232** |

- Row two rises because 2,389 previously dropped blocks are now emitted. Row four
  is the corpus growing from 49 to 188 fixtures; only rows four onward compare.
- **318 removals in the 8,580 row were wrong code.** `exits` folded a hole into
  `Exit::Other`, deleting a goto inside an `if` whose other side continued, so
  code that had jumped over a statement fell into it. Hence the sound baseline is
  8,898, and 7,177 is measured against it.
- The last row fixes a second miscompile (+107 gotos): a loop exit from inside a
  switch arm was written as `break`, which leaves only the switch. Example:
  `__gettextparse` in `hello.static.a64`, a `case` thirty levels deep.

What bought the reduction:

- **A goto out of a switch arm or endless loop becomes its `break`**, tail
  written after. Key guard: no hole deeper than one construct. `while` is refused
  (its test is a second exit).
- **A copied tail is measured as what the walk writes** (`region()` stops at the
  innermost loop header), so one-block tails ending in `continue` are no longer
  refused. Most of the win.

Output text grew 3.4%. Comparing line multisets across the corpus: **146,122
distinct statement lines under each config, zero unique to either side**.
`goto` 8,898 to 7,177, labels 6,247 to 4,887, `continue` 3,555 to 5,417,
`break` 3,637 to 3,997. Worst per-function growth: 1.64x.

The `quality.rs` fixture ceiling (share needing a label) is **0.07** (was 0.13);
its twenty easy fixtures were not moved by this work.

Remaining: 1,654 refusals per translation unit, all jumps into a loop or switch
arm from outside (needs block placement, not sinking). Reaching conditions are
blocked: re-emitting a condition is unsafe for phi outputs (`phi_copies` assigns
a phi's local once per incoming edge) and structuring only sees the graph.

### Types

- On a binary with no debug info, declaring a pointer-to-struct parameter turns
  three anonymous 64-bit arguments into named typed ones, emits the struct, and
  narrows the return.
- The JSON carries each variable's name, type, size, role and storage (it used to
  emit only a count, so type-recovery scorers scored zero).
- A function decompiles byte-identically alone or as part of the whole program,
  gated over 90 functions in three fixtures. Previously, decompiling one left its
  callees anonymous and argument-less.

## Function recovery

Against the symbol table:

| fixture | recall | notes |
| --- | --- | --- |
| hello.a64.O0 | 100% | every named function found |
| hello.a64.O2 stripped | 100% | `.eh_frame` survives stripping and carries the boundaries |

Completeness (walk finished with nothing unresolved): libc 95.3%, libcrypto
95.6%, bash 90.3%, libstdc++ 52.1%. libstdc++ is mostly C++ exception paths and
virtual dispatch; the remainder is largely genuine indirect calls.

Against Ghidra 12.1.3 headless, counting only functions inside the file (Ghidra
puts imports in a synthetic block past the end):

| binary | Ghidra | nocompiler | agreed | Ghidra only | nocompiler only | nocompiler time |
| --- | --- | --- | --- | --- | --- | --- |
| driver.a64.O2 | 38 | 38 | 38 | 0 | 0 | 0.020s |
| driver.x64.O2 | 38 | 38 | 38 | 0 | 0 | 0.019s |
| hello.a64.O2 | 17 | 16 | 15 | 2 | 1 | 0.019s |

On `hello`, Ghidra's extras are the PLT resolver stub and a padding `nop`;
nocompiler's is `__wrap_main`, a real function whose symbol has no type. Ghidra's
analysis takes about ten seconds. Reproduce with `scripts/toolkit/compare-ghidra.sh`.

## Demangling

`c++filt` over every mangled symbol in libstdc++, 5,953 names.

| outcome | share |
| --- | --- |
| demangled exactly as c++filt does | 94.0% |
| declined, mangled name shown instead | 3.6% |
| demangled differently | 2.4% |

The 2.4% is a real defect rate: substitution-table corners in heavily nested
templates. Display-only; demangled names are never acted on.

## Diff

A fifteen-function program with one line changed: one function reported changed,
fourteen identical, nothing added or removed, no false positives. Adding two
functions reports exactly those two. No CVE build-pair corpus yet, which is what
would show patch-diffing works at scale.

## Fuzzing

Mutation fuzzing runs in the ordinary test suite, seeded from the corpus, with a
time budget per target. A recent run: 341,075 mutated loader inputs, 1,521,697
random ones, 2,338,351 AArch64 words and 2,185,050 x86 byte sequences, no panics.
Its first run found one: a five-byte file with the ELF magic whose class byte was
read by slice indexing instead of the bounds-checked reader (the only such place
in the loaders).

## Determinism

`scripts/toolkit/check-determinism.sh`: 35 fixtures, each analyzed at 1, 4 and 10
threads, twice each. All 105 runs produce identical output.

## What is not measured

- Ghidra's decompiler (x86-64-only binary; this host is arm64).
- DecBench beyond one project, one optimization level and one architecture (see below).
- Coverage and mutation scores as numbers: CI reports them, no floor enforced yet.
- Real Mach-O images (no macOS linker here; tests use cross-compiled objects and a
  synthesized fat header).
- Real PE images (no Windows linker here; tests use a synthesized image and real
  COFF objects).

## DecBench

[DecBench](https://decbench.com) is a third-party benchmark, unlike the
self-chosen fixtures above. Full method, caveats and defect analysis:
[`docs/toolkit/decbench.md`](decbench.md).

Measured 2026-09-13 against DecBench `5818d67`: zlib 1.2.13 from its
`projects/sailr` corpus, built by its own pipeline at O0 with DWARF, stripped
before decompilation; 779 functions across 7 binaries, aarch64. Percent of
functions perfect per metric, higher is better.

| | Union | Structure (GED) | Types | Recompile |
| --- | --- | --- | --- | --- |
| angr 9.3.4 | 37.0 | 34.6 | 10.2 | 0.66 |
| nocompiler 0.1.0 | 23.4 | 22.9 | 5.6 | 0.64 |

- **M6's exit criterion is not met:** it requires Ghidra's published 32.2 union and
  29.3 structure. G12 has no previous release, so this run is its baseline.
- Re-run 2026-09-14 after the `roundtrip` gate went from 39 to zero: every
  headline number identical (182 of 779 perfect). GED unchanged in mean and
  median. type_match mean 0.1872 to 0.2055, median 0.0586 to 0.1000 (dereferenced
  arguments now declared as pointers), perfect count unchanged at 43; the
  all-or-nothing metric hides partial improvement.
- Recompile is not a correctness score: byte_match is Jaccard similarity of
  recompiled assembly, so output dropping every call argument still scores. At
  measurement time the `roundtrip` gate disagreed with the machine on over a
  thousand calls; that gate is now at zero, but the caveat about byte_match stands.
- Not scored by DecBench: nocompiler returned C for 780 of 780 requested
  functions in 21s, angr 760 in 278s; 96.1% of nocompiler's functions recompiled
  after DecBench's fixup pass vs. angr's 88.5%. Scoring angr a zero on its twenty
  missing functions (759 vs. 779 denominator) gives 36.1 union instead of 37.0.
- The published leaderboard is x86-64 and not comparable (angr 45.7 union there
  vs. 37.0 here). nocompiler reaches 63% of angr's union here; that is the only
  fair cross-reference until an x86-64 corpus or the 250-function sample set is run.

What costs the score, in order:

1. Goto density: 1.98 per function vs. angr's 0.57. Goto-free nocompiler functions
   score 36.2% GED-perfect (above angr's whole-set 34.6%); three or more gotos
   score 0.0%.
2. Locals with no name, offset or type: `decompile --json` emitted only a count at
   that run (it now emits each variable), making 58% of type ground truth
   unmatchable.
3. PLT call sites with no arguments and the result read from `__clobbered()`, in
   295 of the 780 functions.

Reproduce with `scripts/toolkit/decbench.sh`. Not measured: optimization levels
above O0, other projects, architectures other than aarch64.
