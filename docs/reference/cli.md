# Command line

`nocompiler COMMAND --help` lists the options of each command. The standalone `nocompiler-typed`
and `nocompiler-rel` binaries take the same arguments as the unified commands.

## Layout

| Group | Commands | What it does |
| --- | --- | --- |
| `safe` | `check`, `prove` | memory safety of typed assembly (one file, or several linked together) |
| `equiv` | `check`, `infer`, `prove`, `export` | equivalence or refinement of an original and a candidate, at every scope: two functions, a function replaced in a linked program, two whole programs, launch to exit ([scopes](#equivalence-scopes)); `equiv check --left FILE:ENTRY:SIZE --right …` is the straight-line checker on linked RV64 ranges; `export` writes the generated Lean modules of a program-scope pair without building them (no theorem) |
| `typed` | `skeleton`, `annotate`, `verify-text`, `image-proof` | turn a compiled function into checkable typed assembly tied to the object's bytes; `image-proof` exports a linked address range as a Lean module ([details](../implementation/relational-checker.md#linked-code-ranges-typed-image-proof)) |
| `proof` | `export`, `check`, `inspect` | Lean artifacts: export definitions and open obligations, check a hand proof, show a theorem's statement and axioms |
| `export` | | Lean definitions of a program's region (and a candidate) with their binding to the ELF bytes, for proofs written against the library ([guide](../guides/lean-library.md#2-the-program-as-lean-data)); independent of checker verdicts |
| `compile` | | C, C++ or Rust source → checked RV64, AArch64 or Thumb-2 code ([frontend](../guides/compile.md)) |
| `analyze` | `info`, `funcs`, `disasm`, `decompile`, `diff`, … | the binary analysis toolkit; nothing it computes is an input to a proof |

The verbs mean the same thing in every group:

- **`check`**: the fast Rust checker. Its success is *checker-accepted*: it trusts the checker's
  implementation and never claims a proof.
- **`infer`**: a search (certificates, invariants). Its output is a candidate, checked later.
- **`prove`**: a Lean proof. It exits 0 only when the theorem is established (built, kernel-checked
  in kernel mode, axiom report clean); everything else is a non-zero exit with the reason.
- **`export`**: the Lean definitions and the obligations still open, without proving them.

Where a command has the option, it uses the shared name: `--target`, `--image`, `--kernel`,
`--certificate`, `--timeout`, `--mem`, `--json`. Strategy flags (`--no-dag`, `--infer`, `--bv`, …)
choose how a proof is searched for; the report's `proof.theorem` and its class (`partial`,
`total`, `total-left`) state what was proved.

Old spellings stay as hidden aliases: `verify`, `replace prove` (= `equiv prove` at program scope; with `--no-build` = `equiv export`), `replace export` (= `equiv export`), `safe image-proof` (= `typed image-proof`), `safe skeleton|annotate|verify-text`
(= `typed …`), `safe link` (= `safe check` with several files), `equiv l4` (= `equiv prove --scope deployment`), and `--thumb-l4`,
`--a64-l4` (the ISA comes from the ELF; use `--certificate`).

## Inputs

`safe check` reads typed assembly for RV64 (`riscv64`) or AArch64 (`aarch64`), and typed assembly or Lean `Armv7em.Fn` modules (`.lean`) for ARMv7E-M / Thumb-2 (`thumb`, aliases `thumbv7em`, `armv7em`, `armv7m`, `cortex-m`). It selects the target from `--target`, a recognizable linked image (ELF64 `EM_RISCV` / `EM_AARCH64` or ELF32 `EM_ARM` with Thumb interworking bit handling), or source detection, with RV64 as the fallback. `--prove` requires both `--image FILE.elf` and `--export-lean OUT.lean` (for Thumb-2, `--image` is an `ET_EXEC` ELF32 and the Lean checker uses `Armv7em.Fn.check_sound` for leaf certificates and `Armv7em.Prog.check_sound` for linked call graphs). `safe link` checks groups of RV64, AArch64, or Thumb assembly files. Use `safe link --target thumb caller.s callee.s` to check cross-file direct calls.

Use `safe link --target thumb caller.s callee.s --image linked.elf
--prove --certs --export-lean Linked.lean` to check a closed group of Thumb
functions against the linked executable. Identical declarations across
files are allowed. The checker writes `Linked.lean.certs.lean`: each
function's check by the library tactic `nocompiler_check` (a kernel check
per instruction), each call table by its own kernel decision, and a
closed-program safety theorem.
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
| `safe check` | checker-accepted | rejected | invalid input, artifact I/O error | |
| `safe prove` | the selected proofs succeeded | a proof was not established | unreadable source, unknown function, result-file error | |
| `typed verify-text` | `matches` | `differs` | invalid input | |
| `equiv check` | `checker-accepted` | `unknown` | unreadable sources, linked-range load error | |
| `equiv infer` | candidates found | no candidates | linked-range load error | |
| `equiv prove` | `proved` | `unknown`, `not-established`, `proof-mode-mismatch` | unreadable or mismatched inputs, bad output registers, unsupported AArch64/Thumb options | **4** `unsupported`, **5** `resource-limit`, **6** `tool-error` |
| `equiv export` | `generated` | | invalid input | **4** `unsupported`, **6** `tool-error` |
| `proof check` | `proved` | `not-established` (with `reason`) | invalid input | **5** timeout/memory, **6** tool error |
| `proof inspect` | `inspected` | Lean did not reach the audit | invalid input | |
| `proof export` | `exported` | | invalid input, no candidate | |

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

**`typed verify-text --json`**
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
- `equiv prove` requires a Lean proof for exit 0 (the former `--prove` is implied; `equiv check`
  is the checker-only form). `--kernel` additionally requires kernel mode; otherwise the result is
  `proof-mode-mismatch`.
- Fields include the proof class (`partial`, `total`, `total-left`) and the mode. Default mode
  may use compiled Lean evaluation; check the theorem and its axioms for the trust basis.
- `--sides` reports the linked images and labels only.
- Memory cap per job: 4 GiB by default (`--mem` or `REL_MEM`).
- On AArch64, if the checker accepts but Lean does not establish the theorem,
  `checker_verdict: accept` and `verdict: not-proved` distinguish the two stages.
  `proof_failure` identifies the theorem stage and its failure reason.

- `scope` (`function`, `region`, `program`, `deployment`) and `property` (`equivalence`,
  `refinement`) say what the theorem is about; see [scopes](#equivalence-scopes).

### What `unknown` means

A rejected certificate, an unsupported path or a failed search leaves the claim unknown. A
random sample with differing results is only a candidate counterexample: the input must satisfy
the precondition and both runs must be reproducible. There is no replay-validated
counterexample format yet. See [trust.md](../trust.md) for the trust base.

## Lean proofs: `proof export`, `proof check`, `proof inspect`

    nocompiler proof export ORIG.elf:FUNC CAND.s [--name NAME] [--lean-dir DIR] [--overwrite]
    nocompiler proof check FILE.lean --theorem NAME [--for ORIG.elf:FUNC --candidate CAND.s]
                           [--kernel-only] [--timeout SECONDS] [--mem 8G]
    nocompiler proof inspect FILE.lean --theorem NAME

`proof export` writes the region's Lean definitions (`L4Gen.<NAME>.Region`, `.Obligation`) and
reports the obligation a hand proof must give, whatever the checkers say about the pair (RV64; a
candidate is required). It proves nothing and reports `exported`.

`proof check` compiles FILE as its own module and audits it in a separate Lean process. It reports
`proved` (exit 0) only when NAME is a theorem of FILE, its axioms are `propext`,
`Classical.choice`, `Quot.sound` and the compiler axioms of `native_decide` / `bv_decide` (with
`--kernel-only`: the first three only; [trust.md](../trust.md#proof-modes)), and FILE declares
nothing that changes elaboration. With `--for`, NAME must state —
up to kernel definitional equality — the statement generated for those ELF bytes and that
candidate, and the files must be unchanged when the check ends (their sha256 is in `artifacts`).
Anything else is `not-established` with a `reason` (`audit-failed`, `build-failed`,
`invalid-input`, `timeout`, …).

`proof inspect` runs the same audit and prints its findings (axioms, untrusted modules,
violations) without a verdict.

## Compiled objects: `typed skeleton`, `annotate`, `verify-text`

These take a function from a relocatable object (`.o`) into the checkers and keep the text tied
to the bytes. `nocompiler compile` runs the whole pipeline for supported C, C++ and Rust.

```sh
clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -O2 \
      -ffunction-sections -fdata-sections -c memchr.c -o memchr.o
nocompiler typed skeleton memchr.o --function memchr -o memchr.skel.s
nocompiler typed annotate memchr.skel.s memchr.ann -o memchr.s     # add the #: lines
nocompiler typed verify-text memchr.s memchr.o --ann memchr.ann    # still the compiled code?
nocompiler safe check memchr.s --object memchr.o
```

**`typed skeleton OBJ.o --function SYM [--target riscv64|aarch64] [-o OUT.s]`** writes the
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

**`typed annotate SKELETON.s SPEC [-o OUT.s]`** inserts annotation lines from a `.ann` file:

```text
# lines before the first block are the header
#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
[at .Lmemchr_1c]
#: inv [p, m] a0: int(p), a2: int(m) where ...
```

`[header]` may start the header explicitly; `[at LABEL]` lines go after that label. A block for
a missing label, or a second block for a label, is an error (exit 3).

**`typed verify-text FILE.s OBJ.o [--function SYM] [--ann SPEC]`** checks that the file is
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

## Equivalence: `equiv prove` options


```sh
nocompiler equiv check examples/rel/sum.s examples/rel/sum_endptr.s            # verdict
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s            # theorems
nocompiler equiv prove examples/rel/copysum_l.s examples/rel/copysum_r.s \
    --cert examples/rel/copysum.rel                                           # given certificate
nocompiler equiv check examples/rel/sum.s examples/rel/sum_wrong.s             # why not equal
```

`equiv prove` writes a module stating `partial_equiv`. If both files carry signatures the type
checker accepts, it also states `total_equiv`, and `total_equiv_left` when `sigWeaker` holds.

| option | meaning |
|---|---|
| `LEFT.s[:fn] RIGHT.s[:fn]` | the two functions |
| `--outs a0,a1` | result registers (default `a0`; `''` for `void`) |
| `--zone N` | dead stack bytes (default: the larger signature `stack`) |
| `--entry-zone N` | the right entry memory may differ from the left one in the N bytes below sp (`checkV_soundZ`; with `--kernel`, `total_equiv_left_zone`; example `examples/rel/zone_{l,r}.s`, `lean/RelTests/EntryZone.lean`) |
| `--pre TERM` | extra entry facts |
| `--cert FILE` | use this certificate |
| `--infer rust\|lean` | select the path certificate proposer (RV64 defaults to Rust, AArch64 to Lean) |
| `--kernel` | kernel-only proofs |
| `--dag`, `--no-dag`, `--region REG:OFF:LEN[:ro]`, `--lemmas FILE.lem` | shared-graph checkers: legacy flag / skip; regions; rewrite lemmas |
| `--bv`, `--sext REGS`, `--range r:lo:hi` | loop-free branch checker; C `int` arguments; signed ranges |
| `--target aarch64` | force the target (otherwise from the ELF) |
| `--keep DIR`, `--mem`, `--timeout`, … | keep generated files; limits (`REL_MEM` 4G, …) |

Other subcommands: `nocompiler equiv cert to-text|to-lean|explain FILE` (notation documented in
`crates/nocompiler-rel/src/relcert.rs`) and `nocompiler equiv link FILE.s[:fn] DIR`. Output



## Equivalence scopes

`equiv prove` relates an original and a candidate at one of three input scopes. L1–L4 are not
commands: they are what the report's `scope` field says was proved.

    nocompiler equiv prove ORIG.s[:FN] CAND.s[:FN]                       # two functions
    nocompiler equiv prove ORIG.elf CAND.s --function F[,G…]             # the program with F, G replaced
    nocompiler equiv prove ORIG.elf CAND.elf --function F                # F bound to the two files
    nocompiler equiv prove ORIG.elf CAND.elf --certificate MODULE        # two programs, launch/reset to exit
    nocompiler equiv export ORIG.elf CAND.s --function F                 # the Lean modules, not built

| option | meaning |
| --- | --- |
| `--scope function\|program\|deployment` | the least the statement must cover; by default whatever the inputs give. Inputs that cannot give it are `invalid-input` before any proof runs |
| `--function F[,G…]` | the functions of ORIG the candidate replaces, by symbol or as `0xSTART:0xEND`; one candidate per function, in the same order (`CAND1.s,CAND2.s`). With a candidate ELF the same symbol is taken there, or the one after `=` (`F=G`, `F=0xSTART:0xEND` for a stripped file) |
| `--property equivalence\|refinement` | the relation to prove; default `equivalence` where it is defined. Deployment results are refinement (`TotalRefine`) and are reported as such; `--property equivalence` refuses them |
| `--region-proof F=Module.theorem` | use a hand-written region equivalence for F in place of the checker |
| `--in-place` | two ELF files that differ only inside the replaced code (checked outside it) |
| `--certificate MODULE` | a built Lean module with the replacement certificate (AArch64, Thumb-2) |
| `--name NAME`, `--keep DIR` | name of the generated Lean modules; keep generated files |

`equiv prove` sends two functions (`FILE.s[:FN]`, `FILE.elf:FN`) to the relational checker,
and anything else — `--scope program|deployment`, `--function`, a whole ELF file, or
`--in-place`, `--certificate`, `--region-proof` — to the replacement route, with `--function`
folded into the inputs. The ISA comes from the ORIG ELF header (RISC-V, AArch64, ARM/Thumb).
The checker chooses the route: for replaced functions it composes region theorems with the
unchanged context ([replacement](../specification/replacement.md) is this composition method,
several functions give the [multi-region](../implementation/multi-region.md) instance); for two
functions it uses the path, DAG or bit-vector checker. `equiv export` writes the same generated
modules without building them.

The JSON report has
- `scope`: `function` (two functions, from sources or bound to the bytes of linked ELFs),
  `region` (a replaced region in its unchanged context), `program` (the run of the whole linked
  program) or `deployment` (from launch or reset to exit, under the start-up model);
- `property`: `equivalence` or `refinement`;
- `route` (replacement route): `region-replacement` (one RV64 function, launch to exit),
  `multi-region`, `certificate` (AArch64, Thumb-2), `elf-binding` (two functions bound to the
  files), `in-place`, `typed-replacement` (two typed RV64 functions);
- `assumptions`: what the theorem still assumes, each `{name, kind, statement}` with `kind`
  `input-contract` (H-safe, H-term, H-dyn, H-call, …; the caller's side) or `environment`
  (launch environment, coupling, loading, handoff); `statement` is the Lean hypothesis for
  generated instances;
- `status`: `proved`, `generated` (`equiv export`), or a failure status (`invalid-input`,
  `not-established`, `unsupported`, …). The former `level` (`L4`, `L2`, `region`) is still
  reported.

`nocompiler-rel verify` and `nocompiler-rel l4`, and the flags `--a64-l4`, `--thumb-l4`,
`--thumb-l4-certificate`, remain as hidden aliases.

### Typed functions

For two typed RV64 functions with total signatures, `equiv prove --kernel` at function scope
also states `RelCheck.verified_replacement`. Assuming only the original's entry condition and
signature, it gives:
- the candidate's precondition holds (via `sigWeaker_sound`);
- both runs finish and all finished runs agree (via `equiv_of_typed_left`);
- the candidate runs under the original's permissions and meets the original's postcondition.

The proof is about the decoded words of the selected symbols in the linked ELFs. The CLI hashes
those bytes and re-checks them before reporting success; an ELF changed later must be compared by
digest. Relinking, deployment and the loader are out of scope.

Requirements: two typed RV64 leaf functions with total signatures, and a certificate that
inference finds. The candidate may change input bindings and pure constraints if `sigWeaker`
holds; capabilities, outputs and stack size must match. A larger replacement can fail the
code-range check. `not-established` means either a real difference or a search limit.

