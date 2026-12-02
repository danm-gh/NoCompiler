# Typed assembly (RISC-V, AArch64): concrete syntax (v0)

This is the syntax `nocompiler-typed` (crates/nocompiler-typed) parses. It is the note's
provisional syntax (`docs/Tab 1.md`) made concrete; where this file and the note differ,
this file is what the checker reads. Changes are announced in
`nc-briefs/typed/STATUS-U.md` and recorded at the end of this file.

## Targets

The annotation grammar below is the same for RISC-V and AArch64; only register names and the
instructions differ. `nocompiler safe check|prove` picks the target from `--target
riscv64|aarch64`, else from the ELF header of `--image`, else from the file's mnemonics.

AArch64 (profile of 2026-12; the decisions behind it are docs/typed/decisions.md, A64-1 to A64-22):

- Comments are `//` and lines that start with `#`; annotations start with `#:` as on RISC-V
  (an A64 immediate is `#8`, never `#:`). Assemble with `clang --target=aarch64-unknown-elf -c`; link with `ld.lld --no-relax` (ld.lld otherwise
  rewrites `adrp` + `add :lo12:` to `nop` + `adr`, and the image no longer matches the source).
- Registers in annotations: `x0`–`x30`, `sp`, and `lr`/`fp` for `x30`/`x29`. `in`/`out` may not
  type `x30` or `sp` (the calling convention fixes them). AAPCS64: on return `sp`, `x19`–`x29` and
  the low halves of `v8`–`v15` are as on entry, and control is at the entry `x30`.
- Instructions followed exactly: `mov` (register, and every immediate form: `movz`, `movn`,
  `orr` of a bitmask), `movk` onto a known constant, `add`/`sub`/`adds`/`subs`/`cmp`/`cmn`/`neg`
  (immediate and `lsl`-shifted register; 64-bit, and 32-bit on `w` registers), `mul`/`madd`/
  `msub`/`mneg` when one factor is a constant, `cbz`/`cbnz` (`x` or `w`), `tbz`/`tbnz`, `b`,
  `b.<cond>` (`eq`, `ne`, and the unsigned and signed comparisons after `subs`/`cmp` and
  `adds`/`cmn` at either width; `mi`/`pl`/`vs`/`vc` learn nothing), `nop`, loads of every
  width (`ldr`, `ldrb`, `ldrh`, `ldrs{b,h,w}`, `ldur…`; offset, pre-/post-index,
  `[xn, xm, lsl #k]`, `[xn, wm, uxtw #k]`, `[xn, wm, sxtw #k]`), `ret`.
- Followed by facts on a fresh value: a 32-bit result `x` has `0 ≤ x < 2^32` and `2^32 ∣ e − x`
  (`e` the 64-bit value); a `uxtw`/`sxtw` index the same congruence, in `[0, 2^32)` or
  `[−2^31, 2^31)`; `lsl #k` is exact at 64 bits; `lsr #k` gives `y` with `2^k·y ≤ u < 2^k·y + 2^k`
  (`u` the unsigned value); `asr #k` (64-bit) the same on the signed value; `ubfx #0, #w`,
  `uxtb`/`uxth` and `and` with `2^w − 1` give `e` modulo 2^w; `ubfx` at another bit gives a value
  in `[0, 2^w)`; `ubfiz #k, #w` gives `2^k·y` with `y` = `e` modulo 2^w; `and` with a run of ones
  `2^j − 2^k` gives `e` modulo 2^j rounded down to a multiple of 2^k.
- Static data (as RISC-V's I30/I32): `adrp xd, sym` with `add xd, xd, :lo12:sym` or a load
  `[xd, :lo12:sym]`, and `adr xd, sym`, `sym` a label of a data section of the same file (`.rodata`,
  `.data`, `.bss`, `.section …`; `.byte`/`.hword`/`.word`/`.xword`/`.ascii`/… as in the RISC-V
  front end). A read-only symbol is readable everywhere; a writable one needs a capability from the
  signature, written `@sym`: `borrow @counter ↦ bytes[4] ro`. With `--image`, each symbol's linked
  address comes from the symbol table or, for assembler-local labels (`.LCPI0_0`), from the linked
  `adrp` and `:lo12:` instructions.
- Every other general-purpose data-processing instruction (other logical operations and masks,
  register shifts, `sbfx`/`sxt*`, `bfi`, divide, conditional select, `ccmp`) is accepted with an
  unknown result.
- Stores (`str`, `strb`, `strh`, `stur…`; the same addresses as loads): inside a `rw`
  capability, when no capability of the function has fields (the memory is not tracked, so a
  field could not be kept). Read-only capabilities reject stores (`mem-bounds`).
- Pairs through a capability: `ldp`/`stp` of x or w registers (offset, pre-, post-index; not
  `ldpsw`) whose 2·8 or 2·4 bytes lie inside one held capability (`rw` for `stp`). Each word is
  an access of its width; `ldp` gives each register an unknown value below 2^64 or 2^32. Pairs of
  w registers through the stack are not followed (`stack-shape`).
- Frames (audit A-7): `add`/`sub sp, sp, #imm`, accesses through `sp` (sp must be known 16-byte
  aligned) or any register into the stack `[sp₀ − stack, sp₀)` (`stack K` of the signature), and
  `stp`/`ldp` of x registers there (offset, pre-, post-index). An 8-byte store at a known stack
  offset becomes a slot whose value a later 8-byte load or `ldp` gets back (saved registers,
  spilled arguments); other stack stores forget the slots they overlap. `ldp` needs both words
  known (it reloads saved registers). At an `inv`/`join`, registers the annotation does not type
  and the loop does not write keep the values all incoming edges agree on (RISC-V's rule), and so
  do the slots when the loop writes no stack.
- Calls (audit A-8): `bl sym` and the tail call `b sym` to a function with a signature (checked in
  the file, or `unsafe`/`extern`, assumed). The arguments, the entry constraint and the borrowed
  and taken ranges are checked as on RISC-V; sp must be 16-byte aligned at a known offset with the
  callee's `stack` inside ours. After the call x19–x29 and sp keep their values, the `out`
  registers have the callee's types, every other register (x16/x17/x18 included) and the flags
  are unknown, and only the stack slots at or above the call's sp remain. A tail call needs the
  frame given back (x30, x19–x29, sp at their entry values). `partial` functions (loops without
  `decreases`) may call `partial` ones. `take`/`give` without tokens: a given range must lie in a
  taken one; what a callee takes must come from a writable range the caller took.
- Tokens and heap units (`borrow Heap`, `take … heap`, `give … heap`): a function that borrows a
  token or takes a heap unit holds it as an own capability. A call to a callee that borrows one
  token, takes whole heap units and gives `rw` ranges (malloc, free) lends the token and the units
  the call names (a unit by its base and length; free's length is the held unit's); the taken
  units are gone after it (a later access or a second free is rejected), the given ranges are
  held under their guard (`p ≠ 0 ⇒ …`: usable after `cbz`). A borrowed token must be held at the
  return. Not yet: a tail call to such a callee (`b free`), giving back a unit that was
  allocated, borrowing a heap unit.
- Loops (audit A-9): nested or apart intervals; an `inv` sees the variables of the loops it lies
  inside.
- SIMD/FP data processing (audit A-11): vector registers are not typed. An instruction that
  writes a general register (`umov`, `fmov w0, s0`, `fcvtzs`) gives it an unknown value.
  Forms upstream's semantics does not model (vector FP arithmetic, for one) are rejected by the
  Lean checker. Compares (`fcmp`, `fccmp`) forget the flags; every other SIMD/FP instruction
  keeps them. Dot product (`sdot`/`udot`, vector and by-element forms; FEAT_DotProd, from
  nocompiler's extension layer) follows the same rule; assemble with
  `-march=armv8.2-a+dotprod` (`safe prove` does).
- SIMD/FP loads and stores: `ldr`/`str`/`ldur`/`stur` of b/h/s/d/q registers, `ldp`/`stp` of
  them, and `ld1`/`st1` of one to four consecutive whole registers of one arrangement
  (`ld1 { v0.16b, v1.16b }, [x1], #32`: at the base, no write-back or a post-index by their size);
  a load inside a held capability or the stack, a store inside a held `rw` capability or, for d
  registers (`str d8, [sp, #-16]!`, `stp d9, d8, [sp, #16]`), the stack.
- v8 to v15 (AAPCS64 keeps their low halves): a function may write them if it returns them as
  they were. The checker follows which of them may have changed; a d register stored to an
  8-byte stack slot while it still holds its entry value, and loaded back from that slot
  (`ldr d8, [sp], #16`, `ldp d9, d8, [sp, #16]`), holds it again. Nothing is annotated: a loop
  head counts the ones its body writes as changed. A return with one changed is rejected
  (`ret-preserved`).
- Not yet: capabilities with fields across calls, computed jumps (`br`),
  `ld1`/`st1` of single lanes and the post-index by a register, `ld2`–`ld4`, vector stores to the
  stack other than d registers, system instructions other than `svc #0`. These are rejected with the rule
  that names them (`profile`, `stack-shape`, `mem-bounds`).
- System calls (audit A-12): `svc #0` with x8 a known constant, under the Linux AArch64 model
  (read 63, write 64, exit 93, exit_group 94; docs/isa/environment.md). read and write need x1
  and x2 known, `0 ≤ x2 < 2^64` and the buffer `[x1, x1 + x2)` in a held capability (`rw` for
  read); after them x0 is an error −e (1 ≤ e ≤ 4095) or a count 0 ≤ r ≤ min(n, 0x7ffff000), at
  least 1 for a write of n ≥ 1 bytes, and every other register keeps its type. exit and
  exit_group end the run (a function that ends the process needs no exit conditions there).
  Other numbers are rejected (`syscall`).
- A file with no instruction (contracts only) can say `#! target aarch64` (or `riscv64`).

## Files

A typed file is ordinary assembly for `clang --target=riscv64 -c` / `llvm-mc`. Annotations are
assembler comments that start with `#:`, so the same file assembles unchanged (I4).

- Instructions: RV64IM + Zba + Zbb, no C (`lean/NoCompiler/Isa.lean`). Operand syntax as LLVM
  prints it: `ld a3, 0(a0)`, `sd ra, 72(sp)`, `addi a0, a0, -1`, hex immediates allowed.
- Pseudo-instructions accepted (expanded as LLVM does): `nop`, `li` (constants that fit 32
  bits: `addi`, or `lui` [+ `addiw`]), `mv`, `not`, `neg`, `negw`, `sext.w`, `zext.w`,
  `zext.b`, `seqz`, `snez`, `sltz`, `sgtz`, `beqz`, `bnez`, `bltz`, `bgez`, `blez`, `bgtz`,
  `bgt`, `ble`, `bgtu`, `bleu`, `j`, `jal f`, `jr`, `ret`, `call f`, `tail f`.
  `call f` is `auipc ra, %pcrel_hi(f)` + `jalr ra, %pcrel_lo(f)(ra)`; `tail f` uses `t1` and
  `jalr zero`. Both are typed as a call / tail call of `f` (I21). Assemble with `-mno-relax`
  so the pair is what runs.
- Static data: `auipc rd, %pcrel_hi(sym)` with `%pcrel_lo(label)` in the following
  `addi`/load/store, `sym` a label in a data section of the same file. Read-only symbols are
  readable everywhere (I30); a writable symbol needs a capability from the signature, written
  with `@sym` for its address: `borrow @data ↦ bytes[40] rw` (I32). Other relocation operands
  are rejected (`static-data`).
- Not accepted: data directives in a code section, `.option rvc`, any instruction outside
  the profile.
- Directives: `.text`, `.section` (any section whose name starts with `.text` is code),
  `.p2align`/`.align`/`.balign` (padding in code is `nop`s, which run and are checked),
  `.type f,@function`; everything else (`.globl`, `.size`, `.file`, `.cfi_*`, …) is ignored.
- Comments: `#` to end of line. clang's `# %bb.0:` etc. are comments. A comment is an annotation only if it
  starts with `#:`; a `#:` later inside an ordinary comment is text.

### Functions

A function starts at a label that is named by a signature (`#: fn NAME …`, anywhere in the
file) or declared with `.type NAME,@function`. It ends at the next such label, at a section
switch, or at the end of the file. Other labels inside it are its local labels. A function
with a safe signature is checked; `unsafe` and `extern` signatures are contracts and their
bodies (if present) are not checked.

### Annotation blocks

A block starts with a `#:` comment whose first word is `fn`, `unsafe`, `extern`, `partial`,
`inv`, `join` or `with`, and continues over the following lines that contain only a `#:`
comment not starting with one of those words. The lines are joined with spaces.

- **Signature** blocks may be anywhere (before the function is usual).
- **`inv` / `join`** blocks attach to a label: the label on the same line, or the label
  written just before the block (no instruction in between), or the label just after it.
- **`with`** blocks attach to the next instruction.

## Grammar

```
sig      ::= ('unsafe' | 'extern' | 'partial')* 'fn' NAME [ '[' names ']' ] clause*
clause   ::= 'in'     regty (',' regty)*
           | 'out'    regty (',' regty)*
           | 'borrow' cap (',' cap)*
           | 'take'   cap (',' cap)*
           | 'give'   gcap (',' gcap)*
           | 'where'  formula (',' formula)*      -- before the first out/give: entry; after: exit
           | 'stack'  NUM                          -- bytes below the entry sp; default 0
           | 'frame'  NUM ['slots' NUM (',' NUM)*] ['addr' '[' NUM ',' NUM ')' (',' …)*]
           | 'partial'
regty    ::= REG ':' ( 'int' | 'int' '(' expr ')' | 'u64' '(' expr ')' | 'i64' '(' expr ')' )
cap      ::= TOKEN
           | expr '↦' 'bytes' '[' expr ']' ('ro' | 'rw') ['heap'] [fields ['->' fields]]
gcap     ::= [formula '⇒'] cap
fields   ::= '{' [ field (',' field)* ] '}'
field    ::= NUM ':' 'int' '(' expr ')'                -- the 8-byte word at the offset
           | NUM ':' 'u8' '(' expr ')'                 -- the byte at the offset (I43)
inv      ::= 'inv'  [ '[' names ']' ] [regty (',' regty)*] ['where' formula (',' formula)*]
                    ['decreases' expr]
join     ::= 'join' [ '[' names ']' ] [regty (',' regty)*] ['where' formula (',' formula)*]
with     ::= 'with' NAME ':=' expr (',' NAME ':=' expr)*

formula  ::= or ['⇒' formula]
or       ::= and ('∨' and)*
and      ::= unary ('∧' unary)*
unary    ::= '¬' unary | '(' formula ')' | 'true' | 'false' | cmp
cmp      ::= expr (relop expr)+                    -- chains: 1 ≤ m ≤ n
           | NUM '∣' expr                           -- divides
relop    ::= '≤' | '<' | '≥' | '>' | '=' | '≠'
expr     ::= ['-'] term (('+' | '-') term)*         -- must be linear
term     ::= factor ('·' factor)* | NUM factor      -- 8n, 8(n − m)
factor   ::= NUM ['^' NUM] | NAME | '@' SYMBOL | '(' expr ')' | '-' factor
```

ASCII spellings: `|->` for `↦`, `<=` `>=` `!=`, `|` for `∣` (divides), `&&` `||` `!`, `=>` for
`⇒`, `->` for `→`, `-` for `−`, `*` for `·`. Numbers: decimal, `0x…`, `_` separators, and
powers `2^64`. Names: letters (any script, so `ρ`, `β`), digits, `_`, `'`, starting with a
letter or `_`. A TOKEN is a name starting with an upper-case letter and not followed by `↦`
(`Heap`).

Reserved words (cannot be variable names): `in out borrow take give where stack frame partial
decreases fn unsafe extern inv join with`, and `bytes ro rw heap int u64 i64 u8 slots addr true
false` in their positions.

## Meaning of the clauses (summary; the note and decisions.md are authoritative)

- `[x, …]`: universal index variables of the signature. Every name used on the entry side
  (`in`, `borrow`, `take`, entry `where`) must be one of them. Names that first appear on the
  exit side (`out`, `give`, exit `where`) are existential results. `int` without an index is
  a fresh variable (I11).
- `u64(e)` is `int(e)` plus `0 ≤ e < 2^64` in the same side's `where`; `i64(e)` likewise with
  `−2^63 ≤ e < 2^63`.
- `borrow c`: lent for the call and returned as it was (with the `-> {…}` fields on exit, I6).
  `take c`: consumed. `give [ψ ⇒] c`: handed out on exit (only `rw` bytes or tokens).
  Field maps on `give` are available to the caller under the capability's guard. For
  `borrow`, the caller can use returned fields when the borrow has a proven constant offset within the held range and its end
  fits with a constant nonnegative difference (I39).
- Fields: `{k: int(e)}` is the 8-byte word `k` bytes from the capability's start (`e` mod 2^64);
  `{k: u8(e)}` is the byte there, exactly `e` (I43). Byte fields are allowed only on read-only
  entry capabilities and not in exit fields. A big-endian length in a header is written with
  four byte fields and the body's length as their value:
  `borrow p ↦ bytes[40] ro {4: u8(b0), 5: u8(b1), 6: u8(b2), 7: u8(b3)},
  p ↦ bytes[16777216 b0 + 65536 b1 + 256 b2 + b3] ro where 0 ≤ b0 < 256, …`.
- `stack K`: bytes below the entry `sp` the function may use, including its callees.
- `frame F slots k1, … addr [o, o+l), …` (I8): the prologue is `addi sp, sp, -F` (F a multiple
  of 16, F ≤ K); slots are 8-byte save slots at `sp + k`; each `addr` range becomes an `rw`
  capability `sp+o ↦ bytes[l]` after the prologue and must be held, intact, at the epilogue
  `addi sp, sp, F`.
- Loops (I36): a *back edge* is a jump to a label that every path from the entry passes
  first (it dominates the jump); its target needs an `inv`. Without back edges the control-flow
  graph must be acyclic. A loop is the head's natural loop; blocks may lie anywhere in the file.
  (`--loops interval` checks the older rule: backward jumps only to `inv` labels, loops as
  nested address intervals.) An `inv` on a label that heads no loop acts as a `join`.
- `inv` at a loop head: the types of the registers the loop changes, the head's constraint,
  and the measure (required unless the function is `partial`). Registers the loop writes and
  the annotation omits become `int`; the others keep their values. `[m, …]` are new variables
  of the head, instantiated on each incoming edge from the registers typed with a bare
  `int(m)`, else by solving the register equations, else from a `with` hint.
- `join` at a forward join point: the same, without a measure (note decision 2: without it,
  registers whose expressions differ between the incoming edges become `int` and facts not
  shared by all edges are dropped).
- `with x := e`: instantiation of a callee's (or an `inv`'s) variable at the next instruction
  when it cannot be inferred.

## Example

```
#: fn sum [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  0
    .globl sum
sum:
    li   a2, 0
    beqz a1, .LBB0_2
.LBB0_1:                 #: inv [m] a0: int(ρ + 8n − 8m), a1: int(m), a2: int
                         #:     where 1 ≤ m ≤ n   decreases m
    ld   a3, 0(a0)
    add  a2, a3, a2
    addi a1, a1, -1
    addi a0, a0, 8
    bnez a1, .LBB0_1
.LBB0_2:
    mv   a0, a2
    ret
```

## Changes

- 2026-11-23: first version.
- 2026-11-23: relocation operands parse (function rejected, `static-data`) instead of a
  file-level syntax error. A safe `fn` signature without a body in the file is a declaration
  of a function checked elsewhere (ledger status `declared`), not an error.
- 2026-11-23: read-only static data (I30): data sections are parsed; constant pools work.
- 2026-11-23: natural loops are the default (I36); `--loops interval` keeps the old rule.
- 2026-11-23: `@sym` (a data symbol's address) in expressions; writable data via signatures (I32).
- 2026-11-29: byte fields `{k: u8(e)}` on read-only capabilities (I43).
