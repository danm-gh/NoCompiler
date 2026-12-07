# `nocompiler compile`

`nocompiler compile` builds C, C++ or Rust source for RV64 (`riscv64`), AArch64 (`aarch64`) or
Thumb-2 (`thumb`) and links it into one ELF. It generates annotations for the functions you
select from the compiler output and the machine code. The checker of `nocompiler safe check`
then type-checks that machine code. With `--prove`, the Lean kernel also proves the checked
functions. The result for each function goes to stdout and `report.json`.

A proof covers the selected functions of `linked.elf`, identified by its SHA-256. It assumes:

- **Entry contracts.** The caller supplies what the generated contract states: buffer
  permissions, alignment, ranges, type invariants and the stack budget. The checker validates
  every annotation, but whether a contract matches your intended API is for you to review.
- **External contracts.** Contracts for code outside the selection (`--extern-contracts`,
  allocators, `noreturn` callees) are assumed. A proof that uses any is `proved_assuming`.
- **Type invariants.** An invariant holds on entry and is proved on exit for mutable borrows.
  Constructors outside the selection are not checked.

Compiler facts (MIR, LLVM IR, DWARF) only propose annotations; they are not trusted.

## Usage

```sh
nocompiler compile foo.c --function foo -o out/ --prove
nocompiler compile --target aarch64 foo.c --function foo -o out/ --prove
nocompiler compile --target thumb foo.c --function foo -o out/ --prove
nocompiler compile a.cpp b.cpp --function f --function g
nocompiler compile --bin my_app --function my_app::foo [--target aarch64|thumb] [--manifest-path Cargo.toml] -o out/
```

A `.c` file is C; `.cpp`, `.cc` or `.cxx` is C++; `--bin` selects a Cargo project. Several
C or C++ files are linked into one module. To check assembly or an ELF, use `nocompiler safe
check` instead.

| Option | Effect |
| --- | --- |
| `--target ARCH` | target architecture: `riscv64` (default), `aarch64`, or `thumb` |
| `--function F` | function to check (C name or Rust path); repeatable |
| `-o DIR` | artifact directory (default `nocompiler-out/` next to the source or `Cargo.toml`) |
| `--prove` | also prove the checked functions in Lean |
| `--allow-assumptions` | count `proved_assuming` as success |
| `--extern-contracts FILE` | assumed contracts for linked functions outside the checked code |
| `--entry-contracts FILE` | require each function's contract to match a reviewed one |
| `--deployment-elf FILE` | require a deployed ELF to match `linked.elf` byte for byte |
| `--infer-type-invariants`, `--invariants FILE` | inferred or declared struct length invariants |
| `-I DIR`, `-D MACRO`, `--link FILE` | C/C++ only: passed to clang, or linked into the image |
| `--profile`, `--features`, `--package`, `--locked` | Rust only: passed to Cargo |
| `--checker`, `--lean-dir` | checker binary and Lean project, when not found automatically |

Requirements: `clang` with the target backend (`riscv64`, `aarch64`, or `thumb`) for C/C++,
plus `nightly-2026-09-17` with `rustc-dev` and `llvm-tools`. For Rust, install the matching
bare-metal target on `nightly-2026-09-17`:
- `riscv64`: `riscv64imac-unknown-none-elf`
- `aarch64`: `aarch64-unknown-none-softfloat` (or `aarch64-unknown-none`)
- `thumb`: `thumbv7em-none-eabihf` (or `thumbv7em-none-eabi`)

The static musl release of `nocompiler` cannot run `compile`; build it from source.

## Output

A run writes into its own directory under `DIR/runs/`. Once the checker returns a verdict,
NoCompiler atomically replaces the `DIR/current` symlink. Interrupted runs leave the previous
`current` in place until the next publication. For a consistent view across multiple reads,
use the generation path printed as `Artifacts:` or resolve `current` once.

Previous generations, compiler intermediates and legacy flat output files are retained.
NoCompiler does not collect old or abandoned generations automatically. Keep reviewed contracts
at a separate path, such as `DIR/reviewed.json`. `DIR/current` and `DIR/runs` are reserved for this
layout. On Windows, the process needs permission to create directory symlinks.

| File | Content |
| --- | --- |
| `linked.elf` | the linked ELF (RV64/AArch64 ELF64 or Thumb-2 ELF32); see the report for the function and contract scope |
| `annotated.s` | annotated assembly; `nocompiler safe check [--target ARCH] DIR/current/annotated.s --image DIR/current/linked.elf` rechecks it |
| `report.json` | per-function results, assumptions, failure classes, build record, ELF hash |
| `contracts.json`, `entry-contracts.json` | generated contracts and where each condition comes from |
| `Proof.lean`, `Proof.lean.certs.lean` | with `--prove`: the Lean proof (`Proof.lean.certs.lean` on RV64 and AArch64) |

Stdout has one line per function: `f: checked`, `f: REJECTED FILE:LINE: [rule] ...`, or
`f: not checked [STATUS] (REASON)`. With `--prove`, a `prove:` line follows.

| Exit code | Meaning |
| --- | --- |
| 0 | every function checked (with `--prove`: proved, or `proved_assuming` with `--allow-assumptions`) |
| 1 | a function was rejected, not checked or not proved |
| 2 | bad usage |
| 3 | bad input: unreadable source, failed build, or checker gave no verdict |

A function that fails has a `failure.class` in `report.json`:

| Class | Meaning |
| --- | --- |
| `unsupported/<code>` | the function's signature or linkage is outside the supported subset (`argument`, `result`, `not_found`, `internal_linkage`, ...) |
| `rejected/<rule>` | the checker rejected the machine code under this rule |
| `rejected/call-sig/<kind>` | a callee has no contract: `linked_without_contract`, `not_linked` or `declared` |

## Targets

RV64 is the most complete target. AArch64 and Thumb-2 accept fewer of the benchmark functions
([ISA-PARITY.md](../../benchmarks/memory-safety/ISA-PARITY.md) has the counts per target).

| `--target` | C/C++ profile | Rust target | Entry registers | Checker / Lean notes |
| --- | --- | --- | --- | --- |
| `riscv64` | freestanding RV64IMA / LP64 (`a0`–`a7`, 64-bit) | `riscv64imac-unknown-none-elf` (`-c,-zca`) | up to 8 integer/pointer regs (`a0`–`a7`) | emits `frame` + `stack`; `--prove` uses `--certs` |
| `aarch64` | freestanding AArch64 / AAPCS64 (`x0`–`x7`, 64-bit, `-mgeneral-regs-only`) | `aarch64-unknown-none-softfloat` or `aarch64-unknown-none` (`-neon,-fp-armv8`) | up to 8 integer/pointer regs (`x0`–`x7`) | emits `stack` only (automatic entry-SP slot tracking); `--prove` uses `--certs` |
| `thumb` | freestanding ARMv7E-M / Thumb-2 / AAPCS32 (`r0`–`r3`, 32-bit, Cortex-M4 soft-float) | `thumbv7em-none-eabihf` or `thumbv7em-none-eabi` | up to 4 integer/pointer regs (`r0`–`r3`) | emits `stack` only; `--prove` uses `Armv7em.Fn.check_sound` / `Prog.check_sound` (no `--certs`); `bl` requires safe Thumb callees and plain borrows without fields/heap transfers |

## C and C++

- Code is built freestanding for the chosen `--target` (LP64 on RV64, AAPCS64 on AArch64,
  AAPCS32 on Thumb-2), without jump tables or auto-vectorization.
- An entry takes up to eight integer or pointer parameters on RV64/AArch64 (four on Thumb-2)
  and returns an integer or void.
- Callees defined in the same module are checked with the selection. Other linked functions
  need `--extern-contracts`, for example
  [examples/c-typed/libc.contracts](../../examples/c-typed/libc.contracts).
- A pointer to a complete struct borrows one object of that type, read-only if it is never
  written through.
- You can state entry conditions in the source:
  - `__attribute__((annotate("nocompiler.borrow p 8*n ro")))`: `p` points to `8*n` readable bytes;
  - `annotate("nocompiler.align p 8")`: `p` is 8-byte aligned;
  - `annotate("nocompiler.inband fdt 40 be32@4 total")`: a 40-byte header whose big-endian
    field at offset 4 gives the body length `total`. This length is trusted; check it in a
    wrapper with an ordinary `borrow` contract;
  - `annotate("nocompiler.ensures result = 0 || ...")`: a return condition.

## Rust

- The crate is built with the chosen profile (default `release`), without LTO, and with
  target-specific profile flags (no compressed instructions on RV64, no NEON/FP on AArch64,
  no frame pointer or loop-alignment padding on Thumb-2).
- A selected function must have external linkage in the optimized code.
- Supported entry types: integers, thin raw pointers, references to integers and integer
  arrays, and slices of those. Raw-pointer requirements apply only to `unsafe fn` entries.
- Dependency callees without a contract are checked with the selection when their layout is
  supported (up to 64 functions).
- Struct length invariants come from `--infer-type-invariants` or `--invariants FILE.json`,
  e.g. `{"heapless::vec::VecInner": {"len": "buffer.buffer"}}`.
- Heap allocation uses the global allocator or `--allocator-contracts FILE.json`. `Box<T>` of
  an integer or integer array is supported; use after free and double free are rejected.
  Results are `proved_assuming`.
- Bounds-check panics are `noreturn` calls; they end the path, so the result is
  `proved_assuming`.
- To pin the contracts, review `entry-contracts.json` and pass it back with
  `--entry-contracts`. Any difference is reported as `entry_contract_mismatch`.
- Not supported: other allocator types, dynamically sized or zero-sized `Box` contents,
  indirect calls outside a known finite target set, and loops whose progress is not affine.

See [examples/rust-typed/README.md](../../examples/rust-typed/README.md) for a walkthrough.
