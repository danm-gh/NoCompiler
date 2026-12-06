# Verification commands

`nocompiler safe --help` and `nocompiler equiv --help` list the commands. The standalone `nocompiler-typed check|link` and `nocompiler-rel` take the same arguments as the unified commands.

## Inputs

`safe check` reads typed assembly for RV64 (`riscv64`) or AArch64 (`aarch64`), and typed assembly or Lean `Armv7em.Fn` modules (`.lean`) for ARMv7E-M / Thumb-2 (`thumb`, aliases `thumbv7em`, `armv7em`, `armv7m`, `cortex-m`). It selects the target from `--target`, a recognizable linked image (ELF64 `EM_RISCV` / `EM_AARCH64` or ELF32 `EM_ARM` with Thumb interworking bit handling), or source detection, with RV64 as the fallback. `--prove` requires both `--image FILE.elf` and `--export-lean OUT.lean` (for Thumb-2, `--image` is an `ET_EXEC` ELF32 and the Lean checker uses `Armv7em.Fn.check_sound` for leaf certificates and `Armv7em.Prog.check_sound` for linked call graphs). `safe link` checks groups of RV64, AArch64, or Thumb assembly files. Use `safe link --target thumb caller.s callee.s` to check cross-file direct calls.

Use `safe link --target thumb caller.s callee.s --image linked.elf
--prove --certs --export-lean Linked.lean` to check a closed group of Thumb
functions against the linked executable. Identical declarations across
files are allowed. The checker writes `Linked.lean.certs.lean` with a
kernel decision per instruction and a closed-program safety theorem.
The linked proof uses the current Thumb Lean certificate profile.

The Thumb assembly route supports affine scalar arithmetic, scalar loads
and stores, aligned immediate SP adjustments, direct `bl` calls to safe
functions in the checked file group, and loops with an `inv` and a `decreases`
measure. Save and restore LR explicitly around calls, for example using
a 4-byte stack slot in an 8-byte aligned frame, or save it with
`push {r4, lr}` and return with `pop {r4, pc}`. Use a linked `--image`
for export or proof. Lean rechecks the assembly-derived point table
against the linked machine code and checks callees in dependency order.

For AArch64, use `safe link --target aarch64 FILE.s OTHER.s`. Each file is
parsed separately, so function-local branch labels retain their scope.
Repeated declarations must agree, each safe declaration needs a definition
in the group, and duplicate function or data definitions and cycles through
safe functions are rejected. Add `--prove --image FILE.elf --export-lean
OUT.lean` to check and export proofs against the linked executable.
Add `--certs` to check recorded point certificates and write `OUT.lean.certs.lean`.

`equiv check` and `equiv infer` accept RV64 linked `FILE:ENTRY:SIZE` ranges, with decimal or `0x` numbers. `equiv prove` takes two `FILE.s[:FUNCTION]` or linked `FILE.elf:FUNCTION` / `FILE.elf:START:END` inputs (ELF64 RV64/AArch64 or ELF32 `EM_ARM` Thumb-2, stripping the Thumb bit from `STT_FUNC` addresses) and accepts `--target riscv64|aarch64|thumb` for ambiguous assembly. Thumb-2 pairs use `--infer lean` (`Armv7em.Rel.infer`) and prove `Armv7em.Rel.PartialEquiv` in `--kernel` (`decide +kernel`) or native mode.

## Exit codes

| Command | 0 | 1 | 3 | Other |
| --- | --- | --- | --- | --- |
| `safe check` | accepted, or the requested proof succeeded | rejected, or the requested proof was not established | invalid input, artifact I/O error | |
| `safe prove` | the selected proofs succeeded | a proof was not established | unreadable source, unknown function, result-file error | |
| `safe verify-text` | `matches` | `differs` | invalid input | |
| `equiv check` | `checker-accepted` | `unknown` | linked-range load error | |
| `equiv infer` | candidates found | no candidates | linked-range load error | |
| `equiv prove` | `proved`, `checker-accepted` (without `--prove`), `sides` | `unknown`, `proof-mode-mismatch` | unreadable or mismatched sources, bad output registers, unsupported AArch64/Thumb options | **5** `resource-limit`, **6** `tool-error` |

Usage errors exit **2**; `--help` exits **0**.

## Output

For `safe check --prove`, `functions[].evidence.kind` is `total` or `partial` when
Lean evidence is present. The RV64 partial leaf path emits `meets_<function>` with
`Typed.MeetsP` and supports `--certs`. AArch64 uses the same theorem naming with
`A64.MeetsFP` for partial leaves and `A64.MeetsFA` for functions with calls. Partial
evidence guarantees safe execution for every finite prefix and the specified
postcondition at a final state. The status `proved` records successful proof checking.
Only total evidence guarantees termination. RV64 partial leaves share a single audit
on the normal path. If the batch fails, each leaf can be checked in a standalone
module. Evidence for a successful retry points to that module, while any failed
leaf keeps the proof attempt failed. RV64 requests involving accepted partial callers or
a mixture of accepted total and partial functions report a blocked proof attempt.
See [the model and its assumptions](../trust.md#rv64-partial-correctness).


**`safe check`**
- `--ledger FILE` writes JSON: `schema_version`, `target`, `checker_status`, `status`
  (`checker-accepted`, `checker-rejected`, `proved`, `unknown`), and `proof_attempt` when a
  proof was requested.
- One rejected function makes the command exit 1, but other functions can still be accepted or
  proved. Check each function's evidence and assumptions.
- An accepted file may rely on assumed contracts, or contain no safe body at all.

**`safe prove`**
- JSON Lines, one row per function; `result` holds the proof or the failure.
- Memory cap per job: 4 GiB by default (`--mem` or `KERNEL_MEM`).
- `--ledger-from` rebuilds a report from existing JSON Lines without re-checking them against
  the source.

**`safe verify-text --json`**
- `matches` or `differs`, with rules and line numbers. It only ties the text to the object; it
  proves nothing about the contract.

**`equiv check --json` / `equiv infer --json`**
- `check` lists its reasons and the lemmas it used. The straight-line checker may rely on
  user-supplied facts and assumed lemmas.
- `infer` reports a sampled divergence when it sees one. Without `--json` it prints
  certificate text.

**`equiv prove`**
- One versioned JSON object. Read `status` first: `proved` means a Lean theorem;
  `checker-accepted` means checker evidence only.
- `--prove` requires a Lean proof for exit 0. `--kernel` additionally requires kernel mode;
  otherwise the result is `proof-mode-mismatch`. `--no-dag` selects the path checker in that
  case.
- Fields include the proof class (`partial`, `total`, `total-left`) and the mode. Default mode
  may use compiled Lean evaluation; check the theorem and its axioms for the trust basis.
- `--sides` reports the linked images and labels only.
- Memory cap per job: 4 GiB by default (`--mem` or `REL_MEM`).
- On AArch64, if the checker accepts but Lean does not establish the theorem,
  `checker_verdict: accept` and `verdict: not-proved` distinguish the two stages.
  `proof_failure` identifies the theorem stage and its failure reason.

**`verify`**
- Its own versioned JSON. It succeeds only when the kernel proves the replacement theorem; see
  [replacement proofs](../specification/equivalence.md#replacement-proofs-verify).

### What `unknown` means

A rejected certificate, an unsupported path or a failed search leaves the claim unknown. A
random sample with differing results is only a candidate counterexample: the input must satisfy
the precondition and both runs must be reproducible. There is no replay-validated
counterexample format yet. See [trust.md](../trust.md) for the trust base.

## Compiled objects: `safe skeleton`, `annotate`, `verify-text`

These take a function from a relocatable object (`.o`) into the checkers and keep the text tied
to the bytes. `nocompiler compile` runs the whole pipeline for supported C, C++ and Rust.

```sh
clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -O2 \
      -ffunction-sections -fdata-sections -c memchr.c -o memchr.o
nocompiler safe skeleton memchr.o --function memchr -o memchr.skel.s
nocompiler safe annotate memchr.skel.s memchr.ann -o memchr.s     # add the #: lines
nocompiler safe verify-text memchr.s memchr.o --ann memchr.ann    # still the compiled code?
nocompiler safe check memchr.s --object memchr.o
```

**`safe skeleton OBJ.o --function SYM [--target riscv64|aarch64] [-o OUT.s]`** writes the
function as assembly that clang re-assembles to the same bytes and relocations (target from
`e_machine` by default).

- Branch targets become labels: `.L<sym>_<offset>` (RISC-V), `.Lo<offset>` (AArch64).
- Relocations are written with their symbols. RISC-V: `call`/`tail`, `%pcrel_hi`/`%pcrel_lo`
  (with a `.Lpcrel_<offset>` label), branch and `jal` targets. AArch64: `bl`/`b`, `adrp`,
  `:lo12:`. Any other relocation is an error (exit 3).
- Local data the function references is copied after it with the object's flags and bytes. On
  AArch64 each copied `.rodata.X`/`.data.X`/`.bss.X` defines a label `X` with dots replaced by
  `_`.
- Every instruction line ends in `# <offset>: <word>` (RISC-V) or `// <offset>: <word>`
  (AArch64), in llvm-objdump's spelling.

**`safe annotate SKELETON.s SPEC [-o OUT.s]`** inserts annotation lines from a `.ann` file:

```text
# lines before the first block are the header
#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
[at .Lmemchr_1c]
#: inv [p, m] a0: int(p), a2: int(m) where ...
```

`[header]` may start the header explicitly; `[at LABEL]` lines go after that label. A block for
a missing label, or a second block for a label, is an error (exit 3).

**`safe verify-text FILE.s OBJ.o [--function SYM] [--ann SPEC]`** checks that the file is
exactly the object's function. Each difference is printed as `FILE:LINE: [rule] message` (exit
1); a match exits 0.

| Rule | Checks |
| --- | --- |
| `text-skeleton` | the file is the skeleton plus `#` lines; with `--ann`, exactly `annotate(skeleton, SPEC)` |
| `text-assemble` | clang (`$CLANG`) assembles it |
| `text-bytes` | the function's bytes equal the object's |
| `text-reloc` | same relocations (offset, type, symbol, addend) |
| `text-data` | every data section has the object's type, size and bytes |
| `text-encoding` | every `<offset>: <word>` comment matches the object |

`safe check FILE.s --object OBJ.o` compares only the checked instructions.

Thumb source-only checking also accepts guarded byte borrows, `int` fields with checked exit values, read-only `u8` fields, and transfers of whole fieldless writable heap
ranges and tokens. These contracts currently require source-only mode
because the Thumb Lean certificate checker uses a smaller signature profile.

A Thumb loop can declare its owned capabilities with `owns [ ... ]` in
the `inv` annotation. Clauses can use the invariant variables and may
have guards. Each incoming edge instantiates the clauses using its
register and stack bindings, then checks the complete owned capability
set. For example, `owns [phase = 0 => Buffer]` requires the `Buffer`
token exactly when the edge's phase is zero. `owns []` requires no
owned capabilities. Omit `owns` to infer the owned set at the loop
entry. Borrowed regions continue to follow the function's borrow
contract. Explicit loop ownership and partial contracts use the
source-only Thumb checker.
