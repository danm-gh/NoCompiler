# Toolkit design

One section per crate, in the order a binary passes through them. The code is the API reference.

## Shared rules

- **Wrong and missing are different.** A wrong answer is a bug, and tests assert zero of them. A
  missing answer is a gap, tracked as a number in [results.md](../../benchmarks/reverse-engineering/toolkit/results.md) that may only improve.
- **Test against an external oracle.** Decoder against `objdump`/`llvm-objdump`, lifter against a
  real processor, demangler against `c++filt`, debug info against `readelf`, merge against
  `git merge`, decompiler against running its own output.
- **Say what is not known.** Unknowns are visible in the types (`Option`, `Unresolved`) and every
  fact has a `Strength`: `Heuristic < Inferred < Proven < Asserted`.

## Loading: `nocompiler-format`

A file becomes an address space with sections, symbols, imports, exports and relocations. Supports
ELF, PE/COFF, Mach-O and raw images; relocations in `.o` files; DWARF 4 and 5; `.eh_frame`; Go
`pclntab`, Rust and Objective-C metadata; PDB.

- `ar` archives and Bun module graphs are listed, never loaded as one program. `load` refuses an
  archive and says what to use instead.
- `overlay` reports facts (entropy, writable+executable sections, appended data). It names a packer
  only when a section carries that packer's signature.
- Nothing is executed.

### Untrusted counts

No count read from a file is used to allocate, size a loop or bound a walk until it is checked:

1. Take the smaller of the declared count and what fits in the rest of the section; a larger
   declared count is a warning.
2. Stop at the `Caps` ceiling for that kind, with a warning.
3. Every loop over variable-length records checks that its cursor advanced.
4. Read through `Reader`, which returns an error past the end; never index slices directly.

The same applies to addresses: a file-supplied size added to an address uses checked arithmetic.

| `Caps` field | default |
| --- | --- |
| `sections` | 65,536 |
| `symbols` | 16,777,216 |
| `relocations` | 16,777,216 |
| `string_len` | 65,536 |
| `function_insns` | 1,048,576 |
| `function_blocks` | 262,144 |
| `jump_table_entries` | 65,536 |

Callers handling hostile samples should lower them. Hitting a function cap marks the function
incomplete.

`crates/nocompiler-ir/tests/nopanic_gate.rs` mutation-fuzzes every entry point that reads outside
bytes (all loaders, archives, DWARF, PDB, Go, Swift, Objective-C, and the decoders) within 12
seconds. It asserts no panic, bounded time, counts under their caps, and that every byte in a
memory segment came from the file. Add new readers there.

### `unsafe`

Every crate is `#![forbid(unsafe_code)]` except `nocompiler`, `nocompiler-sleigh` (no unsafe code)
and `nocompiler-cli`, which has one audited block: `memmap2::Mmap::map` in `map_file`. Mapping
makes `info` on a large binary instant. A concurrent truncation can cause SIGBUS, not a wrong
answer. Library callers can pass their own bytes instead.

## Decoding: `nocompiler-arch`

Bytes become an `Insn`: mnemonic, typed operands, length, and a `Flow` that the CFG is built from.

- Every corpus instruction is compared as text with `objdump -d` (AArch64) or `llvm-objdump`
  (x86-64, ARM32, Thumb-2). The one allowed difference: the decoder reports the encoded offset of an
  unrelocated `R_AARCH64_CALL26`.
- Random and strided encoding sweeps cover what compilers rarely emit.
- `Style::objdump` matches the oracle exactly; the default style is for humans.
- An unallocated encoding decodes to `None`. Forms the shared `Mem` type cannot represent are not
  decoded.

`nocompiler-sleigh` decodes from Ghidra SLEIGH specs at run time (see [sla-format.md](sla-format.md)).

## Lifting: `nocompiler-ir`

An instruction becomes IR operations with no implicit effects: P-code-shaped, with a byte-addressed
register file and spaces `Const`, `Register`, `Ram`, `Unique`, `Stack`. Every effect, flags
included, is an explicit output.

- **Oracle:** snippets run on real hardware (AArch64 natively, x86-64 under `qemu-x86_64`) and the
  interpreter's register and memory state must match.
- **SSA** uses whole registers as locations. A narrow read is a `SubPiece`; a narrow write is a
  masked merge.
- **ABI:** `abi::of(arch)` gives argument, result, caller-saved and callee-saved registers. It seeds
  liveness at calls and returns and drives prototype recovery.
- An unlifted instruction becomes an explicit `Unimplemented`, never a no-op, and is counted.

## Recovery: `nocompiler-analysis`

Finds code, function boundaries, references, jump tables and non-returning calls.

- Evidence comes first: symbols, `.eh_frame`, `.pdata`, call targets and jump tables before prologue
  scanning. Each function records how it was found. `--no-scan` disables the heuristic layer.
- Discovery iterates to a fixed point. Return/no-return information propagates in both directions.
- A jump table is accepted only when the bound, base, entry width and encoding are established and
  every target is executable. Otherwise the branch stays unresolved and the function is marked
  incomplete.
- No emulation and no data-flow-through-memory to decide what is code.

## Decompiling: `nocompiler-decomp`

SSA becomes C that states what the machine does.

- Structuring produces `Seq`, `If`, `While`, `Infinite`, `Switch`, `Break`, `Continue`, and `Goto`
  for anything left. Post-dominators give join points; small tails are duplicated.
- Expressions: `base + index * stride + offset` becomes an element or field access when the
  pointer's shape is known. Flags become comparisons. Division by reciprocal multiplication is not
  reversed.
- No type is guessed without evidence. Missing C forms are named helpers (`__bits`,
  `__clobbered`, `__condition`, `__indirect_branch`), and unmodelled operations are counted.
- Nothing is silently dropped.

Gates: `clang -c` on the whole output; `tests/roundtrip.rs` compiles each pure function, runs it on
36 argument vectors and compares with the interpreter (zero disagreements allowed); a goto ceiling;
a port of Ghidra's datatests, where each known failure is an `#[ignore]` that names the defect.

## Annotations: `nocompiler-db`

Identify by content, store as text, merge with git.

- **Anchor:** exact byte hash, then an instruction-shape fingerprint without branch targets (stable
  across relinks), then the address. `Resolution` reports which one matched. Writes to the binary
  refuse address-only matches by default. Two equal matches give `Resolution::Ambiguous`, never a
  pick.
- **Log** (`src/log.rs`): one assertion per line, sorted by content id so branches add lines in
  different places. The state is a fold where the last assertion per key wins; undo appends.
  `*.nocompiler merge=union` merges branches without conflicts, which is tested with `git merge`.
- It stores only assertions people made, not analysis results.
- Signatures and patch sets use the same anchors. Patch edits keep their length, apply all or
  nothing, and conflict when they overlap.
- Project files record the binary by path and content, plus the load options and attached files.
