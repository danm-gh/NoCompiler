# `nocompiler compile`

`nocompiler compile` builds C, C++ or Rust for RV64 (`riscv64`), AArch64 (`aarch64`) or Thumb-2 (`thumb`), links it into one ELF, generates annotations for the selected functions from the compiler output and the machine code, and type-checks that machine code with the checker of `safe check`. With `--prove` the checked functions are also proved in Lean. Each function's result goes to stdout and `report.json`.

```mermaid
flowchart LR
  SRC[C / C++ / Rust] -->|clang or cargo| ELF[linked.elf]
  SRC -.->|MIR, LLVM IR, DWARF: proposals only| ANN[annotated.s + contracts]
  ELF --> ANN
  ANN -->|typed checker| CHK[checked / rejected]
  CHK -->|--prove| THM[Lean theorem about linked.elf]
```

## What a proof assumes

A proof covers the selected functions of `linked.elf`, identified by its SHA-256. Compiler facts (MIR, LLVM IR, DWARF) only propose annotations; the checker re-checks every one. What remains assumed:

- **Entry contracts.** The caller supplies what the generated contract states: buffer permissions, alignment, ranges, type invariants and the stack budget. Whether a contract matches your intended API is for you to review (`entry-contracts.json`, pinned with `--entry-contracts`).
- **External contracts.** Contracts for code outside the selection (`--extern-contracts`, allocators, `noreturn` callees) are assumed; a proof that uses one is `proved_assuming`.
- **Type invariants.** An invariant holds on entry and is proved on exit for mutable borrows. Constructors outside the selection are not checked.

## Usage

```sh
nocompiler compile foo.c --function foo -o out/ --prove
nocompiler compile --target aarch64 foo.c --function foo -o out/ --prove
nocompiler compile --target thumb foo.c --function foo -o out/ --prove
nocompiler compile a.cpp b.cpp --function f --function g
nocompiler compile --bin my_app --function my_app::foo [--target aarch64|thumb] [--manifest-path Cargo.toml] -o out/
```

A `.c` file is C; `.cpp`, `.cc` or `.cxx` is C++; `--bin` selects a Cargo project. Several C or C++ files are linked into one module. To check assembly or an ELF, use `nocompiler safe check`.

| Option | Effect |
| --- | --- |
| `--target ARCH` | `riscv64` (default), `aarch64` or `thumb` |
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

Requirements: `clang` with the target backend for C/C++; for Rust, `nightly-2026-09-17` with `rustc-dev` and `llvm-tools` and the bare-metal target: `riscv64imac-unknown-none-elf`, `aarch64-unknown-none-softfloat` (or `aarch64-unknown-none`), `thumbv7em-none-eabihf` (or `thumbv7em-none-eabi`). The static musl release of `nocompiler` cannot run `compile`; build it from source.

## Output

Each run writes its own generation under `DIR/runs/`; once the checker returns a verdict, the `DIR/current` symlink is switched to it atomically, so an interrupted run leaves the previous one in place. For a consistent view across several reads, use the path printed as `Artifacts:`. Old generations are never removed automatically. `DIR/current` and `DIR/runs` are reserved; keep reviewed contracts elsewhere (e.g. `DIR/reviewed.json`).

| File | Content |
| --- | --- |
| `linked.elf` | the linked ELF |
| `annotated.s` | annotated assembly; `nocompiler safe check [--target ARCH] DIR/current/annotated.s --image DIR/current/linked.elf` rechecks it |
| `report.json` | per-function results, assumptions, failure classes, build record, ELF hash |
| `contracts.json`, `entry-contracts.json` | generated contracts and where each condition comes from |
| `Proof.lean`, `Proof.lean.certs.lean` | with `--prove`: the Lean proof |

Stdout has one line per function: `f: checked`, `f: REJECTED FILE:LINE: [rule] ...` or `f: not checked [STATUS] (REASON)`; with `--prove` a `prove:` line follows.

| Exit code | Meaning |
| --- | --- |
| 0 | every function checked (with `--prove`: proved, or `proved_assuming` with `--allow-assumptions`) |
| 1 | a function was rejected, not checked or not proved |
| 2 | bad usage |
| 3 | bad input: unreadable source, failed build, or no verdict from the checker |

A failed function has a `failure.class` in `report.json`: `unsupported/<code>` (signature or linkage outside the supported subset: `argument`, `result`, `not_found`, `internal_linkage`, …), `rejected/<rule>` (the checker rejected the machine code under this rule) or `rejected/call-sig/<kind>` (a callee has no contract: `linked_without_contract`, `not_linked`, `declared`).

## Targets

RV64 is the most complete target; AArch64 and Thumb-2 accept fewer functions.

| `--target` | ABI | Entry parameters | Notes |
| --- | --- | --- | --- |
| `riscv64` | freestanding RV64IMA, LP64 | up to 8 integer/pointer (`a0`–`a7`) | Rust built without compressed instructions |
| `aarch64` | freestanding AAPCS64, general registers only | up to 8 integer/pointer (`x0`–`x7`) | Rust built without NEON/FP |
| `thumb` | freestanding ARMv7E-M, AAPCS32, Cortex-M4 soft-float | up to 4 integer/pointer (`r0`–`r3`) | a `bl` callee must be a safe Thumb function; borrows without fields or heap transfers |

## C and C++

- Built freestanding for the target, without jump tables or auto-vectorization.
- An entry returns an integer or void.
- Callees defined in the same module are checked with the selection; other linked functions need `--extern-contracts` (example: [examples/c-typed/libc.contracts](../../examples/c-typed/libc.contracts)).
- A pointer to a complete struct borrows one object of that type, read-only if it is never written through.
- Entry conditions can be stated in the source:
  - `__attribute__((annotate("nocompiler.borrow p 8*n ro")))`: `p` points to `8*n` readable bytes;
  - `annotate("nocompiler.align p 8")`: `p` is 8-byte aligned;
  - `annotate("nocompiler.inband fdt 40 be32@4 total")`: a 40-byte header whose big-endian field at offset 4 gives the body length `total`. This length is trusted; check it in a wrapper with an ordinary `borrow` contract;
  - `annotate("nocompiler.ensures result = 0 || ...")`: a return condition.

## Rust

- Built with the chosen profile (default `release`), without LTO. A selected function must have external linkage in the optimized code.
- Entry types: integers, thin raw pointers, references to integers and integer arrays, and slices of those. Raw-pointer requirements apply only to `unsafe fn` entries.
- Dependency callees without a contract are checked with the selection when their layout is supported (up to 64 functions).
- Struct length invariants come from `--infer-type-invariants` or `--invariants FILE.json`, e.g. `{"heapless::vec::VecInner": {"len": "buffer.buffer"}}`.
- Heap: the global allocator or `--allocator-contracts FILE.json`; `Box<T>` of an integer or integer array; use after free and double free are rejected. Results are `proved_assuming`.
- Bounds-check panics are `noreturn` calls that end the path, so the result is `proved_assuming`.
- Not supported: other allocator types, dynamically sized or zero-sized `Box` contents, indirect calls outside a known finite target set, loops whose progress is not affine.

Walkthrough: [examples/rust-typed/README.md](../../examples/rust-typed/README.md).
