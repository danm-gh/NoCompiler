# Compiled code as checkable text: `safe skeleton`, `annotate`, `verify-text`

These three commands take a function from a compiler's relocatable object (`.o`) into the type
checker and the equivalence checker, and keep the text tied to the bytes. Use them for code you
compiled yourself; `nocompiler compile` does the whole pipeline for supported C, C++ and Rust.
The musl trials ([RISC-V](musl-trial.md), [AArch64](musl-trial-a64.md)) use them for every file
of `tests/typed/corpus/musl/` and `tests/typed/corpus/musl-a64/`.

```sh
clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -O2 \
      -ffunction-sections -fdata-sections -c memchr.c -o memchr.o
nocompiler safe skeleton memchr.o --function memchr -o memchr.skel.s
nocompiler safe annotate memchr.skel.s memchr.ann -o memchr.s     # add the #: lines
nocompiler safe verify-text memchr.s memchr.o --ann memchr.ann    # still the compiled code?
nocompiler safe check memchr.s --object memchr.o
```

## `safe skeleton OBJ.o --function SYM [--target riscv64|aarch64] [-o OUT.s]`

Writes the function as assembly that clang re-assembles to the same bytes and relocations. The
target defaults to the object's `e_machine`.

- Branch and jump targets inside the function become labels: `.L<sym>_<offset>` on RISC-V,
  `.Lo<offset>` on AArch64.
- Relocated instructions are written with their symbols:
  - RISC-V: an `auipc`+`jalr` pair with `R_RISCV_CALL`/`CALL_PLT` becomes `call sym` or
    `tail sym`; `R_RISCV_PCREL_HI20` becomes `%pcrel_hi(sym)` behind a `.Lpcrel_<offset>`
    label, and `PCREL_LO12_I/S` becomes `%pcrel_lo(.Lpcrel_<offset>)`; `R_RISCV_BRANCH` and
    `R_RISCV_JAL` use the symbol as the target.
  - AArch64: `CALL26`/`JUMP26` become `bl sym`/`b sym`, `ADR_PREL_PG_HI21` becomes
    `adrp xN, sym`, `ADD_ABS_LO12_NC` and `LDST{8,16,32,64,128}_ABS_LO12_NC` become
    `:lo12:sym`.

  Any other relocation is an error (exit 3) that names it.
- Local data the function refers to is copied after it, with the object's section flags and
  bytes. On RISC-V these are the sections of the referenced local symbols (constant pools such
  as `.LCPI0_0`, `static` tables, `.bss`). On AArch64 these are the `.rodata.X`, `.data.X` and
  `.bss.X` sections that a relocation names, each copy defining a label `X` with dots replaced
  by `_`.
- Every instruction line ends in `# <offset>: <word>` (RISC-V; a `call`/`tail` line has both
  words) or `// <offset>: <word>` (AArch64).

The text comes from the repository's own decoders. RISC-V uses `nocompiler-rv`, in
llvm-objdump's `-M no-aliases` spelling. AArch64 uses `nocompiler-arch` in its LLVM spelling
(`Style { llvm: true }`: decimal arithmetic immediates, `hs`/`lo`, `// =N` after
`lsl #12`). Over every object of both musl trials, the text matches llvm-objdump instruction
for instruction (2025 RISC-V and 3108 AArch64 instructions), and the skeletons are
byte-identical to the ones the former scripts (`skeleton.py`, `skeleton.sh`) wrote. An
instruction the decoder does not know is an error (exit 3).

## `safe annotate SKELETON.s SPEC [-o OUT.s]`

Inserts annotation lines from a spec file (the `.ann` format of the trials):

```text
# lines before the first block are the header: put before the skeleton's first line
#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
[at .Lmemchr_1c]
#: inv [p, m] a0: int(p), a2: int(m) where ...
```

`[header]` may start the header explicitly. `[at LABEL]` lines go right after that label,
indented by a tab. Blank lines are dropped. The skeleton's lines are copied unchanged. A block
for a label the skeleton lacks, or a second block for a label, is an error
(`SPEC:LINE: [spec] ...`, exit 3).

## `safe verify-text FILE.s OBJ.o [--function SYM] [--ann SPEC] [--target ...]`

Checks that the annotated file is exactly the function of the object. `SYM` defaults to the
file's first `.globl`. Each difference is printed like a `safe check` rejection,
`FILE:LINE: [rule] message`, and the command exits with 1:

| Rule | Checks |
| --- | --- |
| `text-skeleton` | the file is the skeleton plus lines starting with `#`; with `--ann`, exactly `annotate(skeleton, SPEC)` |
| `text-assemble` | clang (`$CLANG`, default `clang`) assembles it |
| `text-bytes` | the function's bytes equal the object's |
| `text-reloc` | the same relocations: offset, type, symbol and addend. A RISC-V `%pcrel_lo` names its `auipc`, so its symbol is not compared; the byte check covers it |
| `text-data` | every data section the file defines has the object's type, size and bytes |
| `text-encoding` | every `<offset>: <word>` comment is the object's word at that offset |

With no difference it prints `SYM: text matches the object (N bytes, M relocations)` and exits
with 0. Exit codes as for `safe check`: 0 ok, 1 a difference, 2 bad usage, 3 bad input.

`safe check FILE.s --object OBJ.o` compares the checked instructions with the object as well
(decision I15). `verify-text` is the stricter check of the whole text: data, comments and every
line other than annotations.
