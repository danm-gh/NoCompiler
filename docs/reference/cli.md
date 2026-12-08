# Command line

`nocompiler COMMAND --help` lists the options of each command. The standalone `nocompiler-typed` and `nocompiler-rel` binaries take the same arguments as the unified commands.

## Commands

| Group | Commands | What it does |
| --- | --- | --- |
| `safe` | `check`, `prove` | memory safety of typed assembly (one file, or several linked by direct calls) |
| `equiv` | `check`, `infer`, `prove`, `export` | equivalence or refinement of an original and a candidate at every scope ([scopes](#equivalence-scopes)) |
| `typed` | `skeleton`, `annotate`, `verify-text`, `image-proof` | turn a compiled function into typed assembly tied to the object's bytes; `image-proof` exports a linked address range as a Lean module |
| `proof` | `export`, `check`, `inspect` | Lean artifacts: export definitions and open obligations, check a hand proof, show a theorem's statement and axioms |
| `export` | | Lean definitions of a program's region (and a candidate) bound to the ELF bytes, for proofs written against the library ([guide](../guides/lean-library.md)), whatever the checkers say |
| `compile` | | C, C++ or Rust → checked RV64, AArch64 or Thumb-2 code ([guide](../guides/compile.md)) |
| `analyze` | `info`, `funcs`, `disasm`, `decompile`, `diff`, … | the binary analysis toolkit; nothing it computes is an input to a proof |

The verbs mean the same in every group:

- **`check`**: the fast Rust checker. Success is *checker-accepted*: it trusts the checker's implementation and never claims a proof.
- **`infer`**: a search (certificates, invariants). Its output is a candidate, checked later.
- **`prove`**: a Lean proof. Exit 0 only when the theorem is established (built, checked, axiom report clean); anything else is a non-zero exit with the reason.
- **`export`**: the Lean definitions and the obligations still open, without proving them.

Shared option names: `--target`, `--image`, `--certificate`, `--timeout`, `--mem`, `--json`. Strategy flags (`--no-dag`, `--infer`, `--bv`, …) choose how a proof is searched for; the report's theorem and its class (`partial`, `total`, `total-left`) state what was proved.

## Proof modes

Every `prove` command runs the checker's final evaluation with `native_decide` / `bv_decide` by default; the theorem then also trusts the Lean compiler, and its extra axioms are reported. `--kernel-only`, anywhere on the command line (or `NOCOMPILER_KERNEL_ONLY=1`), selects the high-assurance mode: kernel checking, standard axioms only, much slower on large checks. Both modes refuse `sorry` and user axioms. [trust.md](../trust.md) says what each mode trusts.

## Inputs

- `safe check` and `safe prove` read typed assembly ([syntax](syntax.md)); for Thumb-2 also Lean `Armv7em.Fn` modules (`.lean`). The target comes from `--target riscv64|aarch64|thumb` (aliases `thumbv7em`, `armv7em`, `armv7m`, `cortex-m`), else from the ELF header of `--image`, else from the source; RV64 is the fallback.
- Several files are checked as one group: each file is parsed separately (local labels keep their scope), repeated declarations must agree, each safe declaration needs a definition in the group, and duplicate definitions and cycles through safe functions are rejected.
- Against a linked executable: `--image LINKED.elf --export-lean OUT.lean` (all ISAs). `--certs` also checks recorded per-point certificates and writes `OUT.lean.certs.lean`. Without `--image`, `safe prove FILE.s[:F1,F2]` proves each RV64 function on its own.
- `equiv check` / `equiv prove` take two `FILE.s[:FUNCTION]` or linked `FILE.elf:FUNCTION` / `FILE.elf:START:END` inputs (ELF64 RV64/AArch64, ELF32 Thumb-2; the Thumb bit of a function symbol is dropped). `--target` resolves ambiguous assembly. `equiv check --left FILE:ENTRY:SIZE --right …` and `equiv infer` work on linked RV64 ranges (decimal or `0x` numbers).

```sh
nocompiler safe check a.s b.s                                            # a group of files
nocompiler safe check --target thumb caller.s callee.s --image linked.elf --certs --export-lean Linked.lean
nocompiler safe prove --target aarch64 a.s b.s --image linked.elf --export-lean OUT.lean --certs
```

## Exit codes

| Command | 0 | 1 | 3 | Other |
| --- | --- | --- | --- | --- |
| `safe check` | checker-accepted | rejected | invalid input, artifact I/O error | |
| `safe prove` | the selected proofs succeeded | a proof was not established | unreadable source, unknown function, result-file error | |
| `typed verify-text` | `matches` | `differs` | invalid input | |
| `equiv check` | `checker-accepted` | `unknown` | unreadable sources, linked-range load error | |
| `equiv infer` | candidates found | no candidates | linked-range load error | |
| `equiv prove` | `proved` | `unknown`, `not-established`, `proof-mode-mismatch` | unreadable or mismatched inputs, bad output registers, unsupported options | **4** `unsupported`, **5** `resource-limit`, **6** `tool-error` |
| `equiv export` | `generated` | | invalid input | **4** `unsupported`, **6** `tool-error` |
| `proof check` | `proved` | `not-established` (with `reason`) | invalid input | **5** timeout/memory, **6** tool error |
| `proof inspect` | `inspected` | Lean did not reach the audit | invalid input | |
| `proof export` | `exported` | | invalid input, no candidate | |

Usage errors exit **2**; `--help` exits **0**.

## Output

**`safe check` / `safe prove`**
- `--ledger FILE` writes JSON: `schema_version`, `target`, `checker_status`, `status` (`checker-accepted`, `checker-rejected`, `proved`, `unknown`), and `proof_attempt` when a proof was requested.
- Each function's evidence is `total` or `partial`. Partial evidence (`MeetsP` on RV64, `MeetsFP` on AArch64) gives safe execution for every finite prefix and the postcondition at a final state; only total evidence gives termination ([memory safety](../specification/memory-safety.md)).
- One rejected function makes the command exit 1, but other functions can still be accepted or proved: check each function's evidence and assumptions. An accepted file may rely on assumed contracts, or contain no safe body at all.
- Without `--image`, `safe prove` writes JSON Lines, one row per function (`--out FILE`); `--ledger-from` rebuilds a ledger from such a file without re-checking it. Memory cap per Lean job: 4 GiB (`--mem` or `KERNEL_MEM`).

**`typed verify-text --json`**: `matches` or `differs`, with rules and line numbers. It only ties the text to the object; it proves nothing about the contract.

**`equiv check --json` / `equiv infer --json`**: `check` lists its reasons and the lemmas it used (the straight-line range checker may rely on user-supplied facts and assumed lemmas). `infer` reports a sampled divergence when it sees one; without `--json` it prints certificate text.

**`equiv prove`**: one versioned JSON object.
- Read `status` first: `proved` means a Lean theorem; `checker-accepted` means checker evidence only (that is `equiv check`).
- `scope` (`function`, `region`, `program`, `deployment`) and `property` (`equivalence`, `refinement`) say what the theorem is about ([scopes](#equivalence-scopes)); the proof class (`partial`, `total`, `total-left`) and the `mode` (`native` or `kernel`) say how. `--kernel` on `equiv prove` is `--kernel-only` for that command: a theorem not in kernel mode is then `proof-mode-mismatch`.
- If the checker accepts but Lean does not establish the theorem, `checker_verdict: accept` and `verdict: not-proved` distinguish the two stages, and `proof_failure` names the stage and reason.
- `--sides` reports the linked images and labels only. Memory cap per job: 4 GiB (`--mem` or `REL_MEM`).

### What `unknown` means

A rejected certificate, an unsupported path or a failed search leaves the claim unknown. A random sample with differing results is only a candidate counterexample: the input must satisfy the precondition and both runs must be reproducible.

## Lean proofs: `proof export`, `proof check`, `proof inspect`

```sh
nocompiler proof export ORIG.elf:FUNC CAND.s [--name NAME] [--lean-dir DIR] [--overwrite]
nocompiler proof check FILE.lean --theorem NAME [--for ORIG.elf:FUNC --candidate CAND.s] [--kernel-only] [--timeout SECONDS] [--mem 8G] [--json]
nocompiler proof inspect FILE.lean --theorem NAME [--json]
```

`proof export` writes the region's Lean definitions and the obligation a hand proof must give, whatever the checkers say about the pair (RV64; a candidate is required). It proves nothing and reports `exported`.

`proof check` compiles FILE as its own module and audits it in a separate Lean process. It reports `proved` (exit 0) only when NAME is a theorem of FILE, its axioms are `propext`, `Classical.choice`, `Quot.sound` and the compiler axioms of `native_decide` / `bv_decide` (with `--kernel-only`: the first three only), and FILE declares nothing that changes elaboration. With `--for`, NAME must state — up to definitional equality — the statement generated for those ELF bytes and that candidate, and the files must be unchanged when the check ends (their SHA-256 is in `artifacts`). Anything else is `not-established` with a `reason` (`audit-failed`, `build-failed`, `invalid-input`, `timeout`, …).

`proof inspect` runs the same audit and prints its findings (axioms, untrusted modules, violations) without a verdict.

## Compiled objects: `typed skeleton`, `annotate`, `verify-text`

These take a function from a relocatable object (`.o`) to the checkers and keep the text tied to the bytes. `nocompiler compile` runs the whole pipeline for supported C, C++ and Rust.

```sh
clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -O2 \
      -ffunction-sections -fdata-sections -c memchr.c -o memchr.o
nocompiler typed skeleton memchr.o --function memchr -o memchr.skel.s
nocompiler typed annotate memchr.skel.s memchr.ann -o memchr.s     # add the #: lines
nocompiler typed verify-text memchr.s memchr.o --ann memchr.ann    # still the compiled code?
nocompiler safe check memchr.s --object memchr.o
```

**`typed skeleton OBJ.o --function SYM [--target riscv64|aarch64] [-o OUT.s]`** writes the function as assembly that clang re-assembles to the same bytes and relocations.
- Branch targets become labels: `.L<sym>_<offset>` (RISC-V), `.Lo<offset>` (AArch64).
- Relocations are written with their symbols. RISC-V: `call`/`tail`, `%pcrel_hi`/`%pcrel_lo` (with a `.Lpcrel_<offset>` label), branch and `jal` targets. AArch64: `bl`/`b`, `adrp`, `:lo12:`. Any other relocation is an error (exit 3).
- Local data the function references is copied after it with the object's flags and bytes. On AArch64 each copied `.rodata.X`/`.data.X`/`.bss.X` defines a label `X` with dots replaced by `_`.
- Every instruction line ends in `# <offset>: <word>` (RISC-V) or `// <offset>: <word>` (AArch64), in llvm-objdump's spelling.

**`typed annotate SKELETON.s SPEC [-o OUT.s]`** inserts annotation lines from a `.ann` file:

```text
# lines before the first block are the header
#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
[at .Lmemchr_1c]
#: inv [p, m] a0: int(p), a2: int(m) where ...
```

`[header]` may start the header explicitly; `[at LABEL]` lines go after that label. A block for a missing label, or a second block for a label, is an error (exit 3).

**`typed verify-text FILE.s OBJ.o [--function SYM] [--ann SPEC]`** checks that the file is exactly the object's function. Each difference is printed as `FILE:LINE: [rule] message` (exit 1); a match exits 0.

| Rule | Checks |
| --- | --- |
| `text-skeleton` | the file is the skeleton plus `#` lines; with `--ann`, exactly `annotate(skeleton, SPEC)` |
| `text-assemble` | clang (`$CLANG`) assembles it |
| `text-bytes` | the function's bytes equal the object's |
| `text-reloc` | same relocations (offset, type, symbol, addend) |
| `text-data` | every data section has the object's type, size and bytes |
| `text-encoding` | every `<offset>: <word>` comment matches the object |

`safe check FILE.s --object OBJ.o` compares only the checked instructions.

## Equivalence: `equiv prove` options

```sh
nocompiler equiv check examples/rel/sum.s examples/rel/sum_endptr.s            # verdict
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s            # theorems
nocompiler equiv prove examples/rel/copysum_l.s examples/rel/copysum_r.s --cert examples/rel/copysum.rel
nocompiler equiv check examples/rel/sum.s examples/rel/sum_wrong.s             # why not equal
```

`equiv prove` writes a module stating `partial_equiv`. If both files carry signatures the type checker accepts, it also states `total_equiv`, and `total_equiv_left` when the candidate's signature asks no more than the original's ([equivalence](../specification/equivalence.md)).

| Option | Meaning |
|---|---|
| `LEFT.s[:fn] RIGHT.s[:fn]` | the two functions |
| `--outs a0,a1` | result registers (default `a0` on RV64, `x0` on AArch64; `''` for `void`) |
| `--zone N` | dead stack bytes below the entry `sp` (default: the larger signature `stack`) |
| `--entry-zone N` | the right entry memory may differ from the left one in the N bytes below `sp` (RV64) |
| `--pre TERM` | extra entry fact (repeatable) |
| `--cert FILE` | use this certificate |
| `--infer rust\|lean` | the certificate proposer (RV64 defaults to Rust, AArch64 and Thumb-2 to Lean) |
| `--lemmas FILE.lem` | rewrite lemmas; its `(goal …)` items are path-checker goals proved by hand (`--goal-secs N`, `--goal-rounds N`) |
| `--no-dag`, `--region REG:OFF:LEN[:ro]` | skip the shared-graph checkers; memory regions for them |
| `--bv`, `--sext REGS`, `--range r:lo:hi` | RV64 loop-free bit-vector checker; sign-extended 32-bit arguments; signed entry ranges |
| `--target riscv64\|aarch64\|thumb` | force the target (otherwise from the ELF or the source) |
| `--kernel` | kernel-only proofs for this command |
| `--keep DIR`, `--mem`, `--timeout` | keep generated files; limits |

Other subcommands: `equiv cert to-text|to-lean|explain FILE` (convert or explain a certificate), `equiv link FILE.s[:fn] DIR` (assemble and link, print `ELF:ENTRY:SIZE`), `equiv solvers`, `equiv lemmas`, `equiv sig FILE.s`.

## Equivalence scopes

`equiv prove` relates an original and a candidate at one of several scopes; the report's `scope` field says which was proved.

```sh
nocompiler equiv prove ORIG.s[:FN] CAND.s[:FN]                       # two functions
nocompiler equiv prove ORIG.elf CAND.s --function F[,G…]             # the program with F, G replaced
nocompiler equiv prove ORIG.elf CAND.elf --function F                # F bound to the two files
nocompiler equiv prove ORIG.elf CAND.elf --certificate MODULE        # two programs, launch/reset to exit
nocompiler equiv export ORIG.elf CAND.s --function F                 # the Lean modules, not built
```

| Option | Meaning |
| --- | --- |
| `--scope function\|program\|deployment` | the least the statement must cover; default: whatever the inputs give. Inputs that cannot give it are `invalid-input` before any proof runs |
| `--function F[,G…]` | the functions of ORIG the candidate replaces, by symbol or `0xSTART:0xEND`; one candidate per function, in order (`CAND1.s,CAND2.s`). With a candidate ELF the same symbol is taken there, or the one after `=` (`F=G`, `F=0xSTART:0xEND` for a stripped file) |
| `--property equivalence\|refinement` | the relation; default `equivalence` where it is defined. Deployment results are refinement; `--property equivalence` refuses them |
| `--region-proof F=Module.theorem` | a hand-written region theorem for F in place of the checker |
| `--in-place` | two ELF files that differ only inside the replaced code (checked outside it) |
| `--certificate MODULE` | a built Lean module with the replacement certificate (AArch64, Thumb-2) |
| `--name NAME`, `--keep DIR`, `--overwrite` | name of the generated Lean modules; keep generated files; replace existing ones |
| `--kernel-scans` | also generate the whole-binary image scans as Lean modules and decide them in Lean (default: checked by the tool, kept as `checked-by-tool` hypotheses) |

```mermaid
flowchart TD
  IN[equiv prove ORIG CAND] --> Q{two functions?}
  Q -->|yes| REL[relational checker: path, shared-graph or bit-vector]
  REL --> FN[scope function: PartialEquiv, total if typed]
  Q -->|ELF + --function, --certificate, --in-place, --region-proof| REP[replacement route]
  REP --> R1[region theorems + unchanged context]
  R1 --> DEP[scope program / deployment: refinement under listed assumptions]
```

Two functions go to the relational checker. Anything else goes to the replacement route, which composes a region theorem per replaced function with the unchanged context ([replacement](../specification/replacement.md)). The ISA comes from the ORIG ELF header. `equiv export` writes the same generated modules without building them.

The JSON report has:
- `scope`: `function` (two functions, from sources or bound to linked ELFs), `region` (a replaced region in its unchanged context), `program` (the run of the whole linked program) or `deployment` (from launch or reset to exit, under the start-up model);
- `property`: `equivalence` or `refinement`;
- `route`: `region-replacement` (one RV64 function, launch to exit), `multi-region`, `certificate` (AArch64, Thumb-2), `elf-binding` (two functions bound to the files), `in-place`, `typed-replacement` (two typed RV64 functions);
- `assumptions`: what the theorem still assumes, each `{name, kind, statement}`; `kind` is `input-precondition`, `deployment`, `environment`, `original-program-obligation`, `candidate-obligation` or `checked-by-tool` ([the classes](../specification/replacement.md)), and `statement` is the Lean hypothesis;
- `status`: `proved`, `generated` (`equiv export`), or a failure status (`invalid-input`, `not-established`, `unsupported`, …).

On the `typed-replacement` route (two typed RV64 functions with total signatures) the theorem `RelCheck.verified_replacement` assumes only the original's entry condition and gives: the candidate's precondition holds; both runs finish and all finished runs agree; the candidate runs under the original's permissions and meets the original's postcondition. The proof is about the decoded words of the selected symbols; the CLI hashes those bytes and re-checks them before reporting success. Relinking, deployment and the loader are out of scope.
