# Functional equivalence of two functions (the relational checker)

The relational checker proves that two functions, an original and a rewrite, compute the same
thing. It works on decoded machine code from the linked ELFs and trusts neither the assembler,
the compiler, nor the author of the rewrite. The statement (`Rel/Spec.lean`) is:

```lean
def PartialEquiv cL DL eL cR DR eR pre o : Prop :=
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR
```

Both sides start in the same state (only the pc differs). Finished runs must agree on the return
pc, exit status, trace, the result registers `o.outs`, and all memory except the `o.zone` dead
stack bytes below the entry `sp`. Other registers and the instruction count may differ.

| | |
|---|---|
| Trusted | `Rel/Spec.lean`, the Lean kernel; with the default `native_decide` also the Lean compiler |
| Untrusted | certificates, inference (Lean and Rust), Presburger / linear-algebra searches, SMT solvers, lemma matching. A wrong certificate is rejected. |
| Partial | `Rel.check_sound`: an accepted certificate gives `PartialEquiv` |
| Total | `Rel.equiv_of_typed`: both signatures type-check, so both runs terminate and meet their specs (incl. callee-saved registers) |
| Left-only | `Rel.equiv_of_typed_left`: if the right signature asks no more (`sigWeaker`), only the left one is assumed |

The type checker, not the relational checker, supplies termination and safety. `--kernel` replaces `native_decide` with `decide +kernel` (standard axioms only, much slower).
Each generated module ends with `#print axioms`, and the JSON verdict lists them.

## Usage

```sh
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s            # verdict
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s --prove    # theorems
nocompiler equiv prove examples/rel/copysum_l.s examples/rel/copysum_r.s \
    --cert examples/rel/copysum.rel --prove                                    # given certificate
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_wrong.s             # why not equal
```

With `--prove` the module states `partial_equiv`. If both files carry signatures the type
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
contracts: [cli.md](../guides/cli.md).

## How it works

The driver (`crates/nocompiler-rel/src/prove.rs`) assembles and links both sides and runs `lake`
under the memory cap. Straight-line pairs go to the shared-graph checker (untyped pairs always,
typed ones with `--dag` or above 64 instructions each); `--bv` selects the branch checker;
everything else goes to the general path checker.

### General path checker (`Rel/Check.lean`)

A **certificate** says which program points of the two functions correspond (cuts) and what
holds between their states there. With one, the check is local and takes seconds. A rewriter
should emit it with the rewrite.

```
# excerpt of examples/rel/copysum.rel
cut L .LBB0_1 R .LBB0_1         # label, label+offset, or 0x… address
  vars k sum                    # the cut's variables
  L a0 = a0 + 8*a2 - 8*k        # a0 alone is its entry value
  L a2 = k
  L free a4                     # value does not matter here
  R a0 = a0 + 8*a2 - 8*k        # registers not given keep their entry value
  R a2 = k
  fact k != 0                   # proved on arrival, assumed after
```

Other lines: `pre`, `slot` (a stack slot's value), `uni` (a fact from the type), `k 2 1` (visits
per side, for unrolled loops). On rejection, the reasons come back in the same notation, and
`cert.txt` holds the certificate tried.

The checker runs every left path from the entry or a cut to a return or a cut, then the right
side under that path's conditions. Paired ends must both return with equal results and memory, or
both reach one cut and establish its invariant. Symbolic terms are compared after normalisation
(linear forms mod 2^64, congruence, loads through stores). Path conditions are refuted by the type
checker's Presburger procedure. Searches run beforehand and leave tables the kernel re-checks.
Stack slots in the invariant let `-O0` code meet register-allocated code. With six or more
conditional branches, the driver first tries block-level cuts (`Rel/Refine.lean`) to avoid `2^n`
paths.

### Certificate inference

On the RV64 path, the Rust inferrer runs both functions on random inputs. A sampled
discrepancy is reported as diagnostic evidence. Cuts go at loop heads with visit ratios 1:1, 2:1 or 1:2.
Registers are solved as affine terms mod 2^64, and candidate facts are kept if true in every
sample. Lean (`pickCert`) then drops non-inductive facts and keeps the first certificate the
checker accepts. `--infer lean` uses `Rel/Infer.lean` instead.

### Straight-line code: the shared graph (`Rel/Dag*.lean`)

Loop-free pairs without conditional branches (e.g. Fiat-Crypto field arithmetic) need no cuts.
Both sides run into one graph of linear forms mod 2^64, with carries as atoms (`dag_sound`). The
precondition (regions, separation, input ranges) comes from the left `#:` signature
([syntax.md](typed-assembly.md)). An input range is a `where` fact `0 ≤ f ≤ M` on a field `{k: int(f)}`.
For typed pairs, `dag_equiv_of_typed` gives total equivalence (JSON `"safe": true`); otherwise the
result is partial with `"safe": false`.

Facts the normal forms cannot reach (often products of shifted operands) can be stated as
**rewrite lemmas** (`--lemmas`, example `examples/rel/lemmas/preshift13.lem`):

```
(lemma mul_pre13
  (vars x y) (when (< x 2^58) (< y 2^57))
  (lhs (mul (* 64 x) (* 128 y))) (rhs (* 8192 (mul x y)))
  (proof lean preshift13.lean mul_pre13))
```

Each lemma is proved by the named Lean theorem, else `bv_decide`, else `omega`. If one stays
open, the verdict is `"accept (checker)"` (no theorem) and `NAME.slots.lean` holds the `sorry`
slots to fill. `nocompiler-rel check` is an untrusted Rust version of this checker (with SMT
sweeping via z3 and Bitwuzla) for millisecond verdicts while rewriting.

### Goals proved by hand (`(goal …)` in `--lemmas`)

One lemma file holds both kinds of hand-supplied facts: the rewrite lemmas of the shared graph
(`(lemma …)`, above) and the **goals** of the path checker (`(goal …)`); `--hand FILE` is an
older name for `--lemmas FILE`. Both are proved the same way: by the Lean theorem the file names
(`(proof lean FILE THEOREM)`), else by `bv_decide` (native proofs only), else by `omega`, else
not at all; the JSON reports each under `lemma_proofs` (`"named Lean proof"`, the tactic, or
`"open"`), an open one gets a `sorry` slot (`lemma_slots`), and the verdict is then
`"accept (checker)"`: the checker accepts assuming it, and there is no theorem.

The path checker (RV64, every pair the shared graph does not settle, with or without `--kernel`)
decides each condition it meets (a branch, an output equality, a cut fact, a memory
disjointness) from the path: Presburger arithmetic, the extended query, the case splits. A goal
is a condition it cannot decide, or decides too slowly, as literals that no environment
satisfies: the path, and the condition with the polarity the check needs (`P → c` is
`(c, false) :: P`):

```lean
abbrev HandGoal (e : List (Tm × Bool)) : Prop := ∀ ρ : Env, (∀ q ∈ e, q.1.B ρ = q.2) → False
```

`prove` writes the goals it meets, each with a name:

- on a rejection, the last condition the check left open (`goal_K`);
- each condition still undecided after `--goal-secs N` seconds (default 60, 0 off; `slow_K`),
  printed while the run goes on, so it is reported even if the run is stopped.

It tries the tactics on each; when they prove the rejection's goal it checks again with it (a
few times), and `--goal-rounds N` checks again with an open goal assumed (up to `N` times), so
one run collects the goals. They go to `goals.lem` (the given lemma file, then the new goals,
each with a readable comment and how it was proved) and `goals.slots.lean`, in the run's
directory (`--keep DIR`); the JSON lists them under `open_goals` and `goals_file`. A proof names
its theorem as for rewrite lemmas:

```
(goal goal_2
  (lits [(.br .beq (.rop .add …) (.lit 0#64), false), …])
  (proof lean requant.lean rq_round))
```

`Rel/HandGoal.lean` has `goal_unfold` (introduce `ρ` and the literals `h`, unfold the terms to
words, shifts by a register amount in the form `bv_decide` takes) for such proofs.

With `--lemmas goals.lem` each goal is used before the search, for the whole condition (either
polarity) and inside every query: a goal settles any path or query that contains its literals,
so it may drop literals it does not need. A goal `q :: W` is also a fact: on a path that has
every literal of `W`, `q`'s negation joins the path (`handFacts`), so a hand-proved bound (e.g.
on a product) feeds the checker's own arithmetic. Example: `examples/rel/goals/parity.lem`
(the low bit of `x·x`; `parity.lean` is a standard-axiom proof, so it serves `--kernel`). A named proof is checked against the goal's
statement, `theorem hg_NAME_ok : HandGoal hg_NAME := @PROOF`, which Lean (and the kernel in
`--kernel` runs) accepts only when the theorem states the goal. When every goal is proved the
theorem goes through `checkVH_soundU` (`--kernel`: standard axioms only, so no `bv_decide`) or
`checkH_soundU` (native), with `hand_ok : HandOk hand`. Proofs may be partial or hand-written
for any goal; they may not replace the comparison of the two functions with a specification of
one.

### Loop-free code with branches (`--bv`, `Rel/BvEquiv.lean`)

Example flags: `--outs a0 --bv --sext a0,a1,a2 --range a2:-31:31`. Each side's paths are enumerated symbolically; paths may not store or loop. Every pair of paths
whose conditions can hold together must agree on the outputs; each pair is one `bv_decide`
theorem (`bv_equiv`). `--sext` and `--range` become part of the precondition. RV64 only.

## Replacement proofs (`verify`)

    nocompiler verify ORIG.elf:FUNC[,FUNC…] CANDIDATE[,CANDIDATE…] [--region-proof FUNC=THM]…
                      [--certificate MODULE] [--name NAME] [--keep DIR] [--no-build]

One command for every ISA: the ISA comes from the ORIG ELF header (RISC-V, AArch64, ARM/Thumb)
and the command builds the strongest theorem it can. `CANDIDATE` is typed assembly
(`CAND.s[:FN]`, RV64: the in-place L4 instance of [replacement.md §6](replacement.md#6-cli))
or a linked ELF (the L2 replacement theorem below); several functions give the multi-region
instance ([multi-region.md](../rel/multi-region.md)), one candidate per function in the same
order. `--region-proof FUNC=Module.theorem` uses a hand-written region equivalence for FUNC in
place of the checker (one function or several). On AArch64 and Thumb, `--certificate
MODULE` names a built Lean module with the replacement certificate. The JSON report has
- `level`: `L4` (the whole ELF, from reset/launch to exit), `L2` (the replaced functions in the
  linked ELFs) or `region`;
- `assumptions`: what the theorem still assumes, each `{name, kind, statement}` with `kind`
  `input-contract` (H-safe, H-term, H-dyn, H-call, …; the caller's side) or `environment`
  (launch environment, coupling, loading, handoff); `statement` is the Lean hypothesis for
  generated instances;
- `status`: `verified-l4`, `verified-l2`, `verified-replacement`, `generated` (`--no-build`),
  or a failure status (`invalid-input`, `not-established`, …).

`nocompiler-rel verify` is the same command; `nocompiler-rel l4` and `--a64-l4`, `--thumb-l4`,
`--thumb-l4-certificate` remain as hidden aliases.

`nocompiler verify` asks for a kernel-mode RV64 replacement proof and succeeds only with a
theorem, `RelCheck.verified_replacement`. Assuming only the original's entry condition and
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

## Limits

Rejected on RV64:
- system calls; indirect jumps other than the return; calls out of the region (calls into it are
  followed);
- loads that partially overlap a store, or are at a symbolic distance from it;
- loops needing a ratio other than 1:1, 2:1, 1:2, or an invariant not affine in registers and
  stack slots;
- against `-O0`, loops that read an array between their own stack stores.

## AArch64

The target comes from the ELF or `--target aarch64`; usage is the same. The statement
(`A64/Rel/Spec.lean`) additionally compares the AAPCS64 callee-saved registers (x19–x29, sp). For
typed pairs, every signature output register is added to `outs`, so a promised result cannot be
hidden. `A64.Rel.equiv_of_sig` and `equiv_of_sig_left` give total and left-only equivalence.

The checker is the generic one in `Rel/Gen/`, with the AArch64 symbolic step proved against
upstream's evaluator (`A64/Rel/Sound*.lean`). Inference runs in Lean only. Certificates name
registers `x0`..`x30`, `sp`. Differences from RV64:

- Flags N, Z, C, V are conditions, so `cmp; b.lt` meets `blt`; `csel` is a conditional term. A
  flag the checker cannot express is rejected when read.
- `adc`/`sbc` and flag-setting forms are covered (V unknown after them); 32-bit `extr` is not.
- `bl` into the image is executed inline, so `-O0` with helper calls can meet `-O2`. Calls out of
  the image and `svc` are rejected.
- The default zone is the larger stack frame.
- The shared-graph checker (`A64/Rel/Dag*.lean`) handles straight-line code and in-image calls,
  but no SIMD, FP or one-operand ops (`clz`, `rev`). There is no `--bv`.
- Not expressible: an unrolled loop with a remainder loop; two calls to a callee known only by
  its signature. Kernel proofs of large pairs can exceed 12 GB; use the native proof.

### Vector registers (NEON) and dot product (`A64/Rel/Vec*.lean`)

The symbolic state holds the 32 vector registers as lanes of 8, 16, 32 or 64 bits. Lanes are
recombined to the arrangement each instruction reads, so `ldr q` in 32-bit lanes meets scalar
`ldr w`, and `smull`/`smlal` meet `ldrsh`/`madd`.
Covered: d/q loads and stores, s-register stores, `ld1`/`st1`, `ld1r`; bitwise ops, `add`, `sub`, `mul`, `mla`, `mls`;
widening `saddl`/`smull`/`smlal`-style ops and unsigned forms; `addv`, `saddlv`, `uaddlv`; `dup`,
`ins`, `umov`, `smov`, `fmov`; `shl`, `ushr`, `sshr`, `ushll`/`sshll`; one `movi` form; `SDOT`/`UDOT`
(assembled with `+dotprod`).

Not covered: saturating, rounding, narrowing, pairwise and permute ops, table lookups,
`ld2`–`ld4`, s-register loads. Vector registers are not observed and cuts do not carry
them, so a loop with a vector accumulator is rejected. Straight-line kernels and loops that
rebuild vector state each iteration work. Examples: `examples/rel/a64/neon`.

### Rust candidate inference

AArch64 defaults to Lean's path proposer (`A64.Rel.infer`). Shared-graph eligibility is
independent of `--infer`. Use `--no-dag` to select the path checker for a comparison.

```sh
nocompiler equiv prove examples/rel/a64/pair_sum.s:sumL examples/rel/a64/pair_sum.s:sumR \
  --no-dag --infer rust --kernel --prove
```

The Rust proposer inspects control flow in the linked function words. If both leaf functions
have no detected loops, it submits a cut-free candidate without lifting or executing samples.
For loops, it lifts the words and uses the existing IR interpreter to collect paired states.
It shares RV64's loop-cut search, modular affine fitting, and stack-slot matching. Samples
with mismatching outputs or stores outside the stack zone are discarded, as are incomplete
traces. Lean checks the candidate, the observation, and the signatures for typed proofs.
Sampled discrepancies only affect candidate discovery.

Loop sampling covers small integer leaf functions with direct branches and supported memory
instructions. It caps each function at 256 instructions, each sampled run at 1024 instructions,
and the sampled stack zone at 4096 bytes. It uses short counts and small synthetic buffers.

When Rust proposes no candidate, the CLI returns `status: "unknown"` with exit status 1.
The JSON includes `inference_failure.code` and `inference_failure.message` alongside `why`.
The codes are `unsupported_cfg`, `different_loop_structures` (different detected loop header
counts), `unsupported_sampling`, `sampling_fuel_exhausted` (every attempted pair hit the fuel
limit on at least one side), `insufficient_usable_samples`, and `no_loop_cut_alignment`.
Lean rejection also returns `unknown` with exit status 1 and reports checker diagnostics in
`why`.

The JSON reports `propose_seconds` for Rust candidate generation, `lean_search_seconds` for
Lean candidate search and preparation (including validation and kernel table construction),
and `infer_seconds` for the full first Lean stage. Run
`crates/nocompiler-rel/tests/a64-rust-infer.sh /path/to/nocompiler` to check the routes and
diagnostics and report these timings.

### Floating point (`A64/Rel/SoundFp.lean`)

An FP operation is an uninterpreted function of its operands' bits, interpreted by upstream's
semantics with FPCR 0. The checker only knows that the same operation on equal operands gives
equal results. So pairs with the same FP operations and different integer code are checked bit
for bit. Reordering, contraction (`fmadd` for `fmul` + `fadd`) or swapped operands are rejected.
Covered: scalar single/double arithmetic, fused multiply-add, `fabs`, `fneg`, `fsqrt`, `fcvt`,
`fcmp`/`fcmpe`, `fcsel`, and conversions to and from integers. FPSR is not modelled. Half
precision and vector FP are not covered. Example: `examples/rel/a64/neon/fp.c`.

## Tests

`crates/nocompiler-rel/tests/` (`fiat.sh`, `tflm.sh`, `a64*.sh`, `rust-checks.sh`; `FIAT_LEAN=1`,
`TFLM_LEAN=1` add theorems) and `lean/RelTests/` (RV64 cases from `lean/scripts/relcases.py`,
`A64Basic.lean`).

## Composing verified replacement regions

`NoCompiler.Rel.Compose` provides Lean rules for interleaving common steps and checked
replacement regions. Each region proves that both images safely reach the same complete
machine state. The caller supplies a common derivation, including the legal starting states,
control flow outside the changed regions, and the facts required by each region. The rule
then yields safe reachability on both images. The CLI still checks individual proof targets.

For bounded AArch64 loops, `NoCompiler.A64.Rel.exec_of_loop` accepts an invariant
indexed by the number of iterations remaining. The invariant can relate vector
lanes, general-purpose registers and memory at the two concrete boundaries.
Prove one iteration of each image with its own actual exit state and establish
the invariant with the count decremented. At count zero, the invariant must
establish that both states have left their respective domains. The theorem
then produces permission-checked executions through the complete loop.
`examples/rel/a64/neon/LoopCarry.lean` shows the rule with exact SIMD add
opcodes carrying V0 across a cut, with only V0 and V2 constrained to agree.

### Linked code ranges

Use `safe image-proof` to extract a half-open virtual address range from a
file-backed executable section of an RV64 or AArch64 ELF.

```sh
nocompiler safe image-proof program.elf --start 0x1000 --end 0x1020 \
  --namespace ProgramRange -o ProgramRange.lean
cd lean
lake build NoCompiler
lake env lean ../ProgramRange.lean
```

The generated module contains the literal instruction words, kernel-checked
decoding, and `step_N` lemmas for ordinary execution. `binds` checks the same
words at the same virtual addresses in a larger `Code` image; `bound_N` reuses
that check as the fetch premise for each instruction. The caller supplies the
current PC, permissions and successful execution. RV64 lemmas preserve the
unused registers, syscall trace, exit status and bytes outside any store.
AArch64 lemmas include memory frames for the supported arithmetic and
branch families in `hasMemoryFrame` and memory, GPR and SP frames for dot-product
extensions. SVC and ECALL require their dedicated environment-step proofs.

The export includes `path` for the ordered instructions in the range.
Fill the named `PathConditions` fields using the boundary states. Field names
include the ELF PC, so Lean identifies the instruction when a fetch, permission
or execution condition remains open. The final state is exact and can supply
the next path's entry contract or a `reach_of_call` continuation. A branch
within the range must reach the next listed instruction for this path to apply.
Use separate paths and the branch or call composition rules for other edges.

The export also contains `dom`, the range as a proof domain, and `slice`. Given
`binds c` for a containing image `c` and `dom.sub D`, `slice` returns a
`NoCompiler.Slice c D image dom`. `Slice.a64Reach`/`Slice.a64Exec` (AArch64)
and `Slice.rv64Reach`/`Slice.rv64Exec` (fixed-width RV64) lift a theorem about
the range to `c` and `D` without restating it. The checks are in
`NoCompiler.Rel.RegionSlice`, and the kernel decides them without native
code:

- `Slice.check` handles a small containing image. It checks domain coverage,
  where adjacent ranges may jointly cover a range, and that every word of the
  slice is fetched unchanged from the containing image.
- `Slice.ofSegments` handles a linked image written as ranges and padding.
  It decides from the layout (`Slice.Segment.words`/`fill`), so the kernel
  never builds the concatenation. Use it for images with large gaps.

A modified word, a misplaced range or a domain outside the containing one
makes the check `false`. `lean/RelTests/RegionSlice.lean` has these negative
cases.

`NoCompiler.A64.Rel.Facts` (`A64/Rel/FactTransfer.lean`) moves checked facts
from one AArch64 region to the next.

- **Facts.** A `Fact` states an equality, a 32-bit memory value, a permission
  or `Mapped`. Its symbolic `Term`s are registers, constants, offsets and
  64-bit loads.
- **Frames.** A region's postcondition becomes a `Frame`. A frame gives
  register values in terms of the entry state, SP, and memory: the same,
  changed only in listed write ranges (`MemFrame.writeSized` for a store), or
  unknown.
- **Pulling back.** `report` pulls each needed fact back through the frames.
  A register must be given by the frame. A load must be separated from every
  write by a common symbolic base and disjoint offsets. A permission depends
  only on its address. The pulled-back fact must be one of the checked facts.
- **Results.** `report` lists each fact that does not transfer, with the
  register, memory range, mapping or missing source fact. `transferAll`
  proves all needed facts when the report is empty; `transfer` proves the
  resolved subset regardless. `Chain.eval` and `Chain.mem_eq` carry values
  and unchanged memory to the final postcondition.

`lean/RelTests/RegionFacts.lean` covers a store beside a loaded word, which
keeps it, and an overlapping store, which reports it. Loads through a
pointer are not separated from a store through an unrelated base: separation
facts are not used yet, so these loads are reported unresolved.

RV64 ranges with halfword-aligned entry, compressed instructions, or FLD/FSD
encodings automatically use the mixed-width export. The generated lemmas use the byte-addressed
`NoCompiler.Rel.RV64Mixed` model. It checks load/store permission and alignment,
uses PC+2 for compressed links, and treats double-register transfers as exact
64-bit moves. `ordinaryStep` transports ordinary integer step proofs into that
model. The typed checker and its original RV64 semantics still use the
fixed-width profile. The mixed model covers the RV64C integer subset used by compiled code,
FP loads/stores and register transfers, and LR/SC/AMO. F/D arithmetic, FP CSR accesses and
`fence` run as one deterministic step whose meaning is left unspecified (`Operation.unmodeled`).
Environment steps are outside this model. The choices and their reasons are in
docs/rel/rv64mixed.md.

`NoCompiler.Rel.reach_of_call` and `NoCompiler.A64.Rel.reach_of_call` join
the actual control transfer, a callee checked under a delegated subset of the
caller's permissions, and the continuation. The caller chooses the entry
and return contracts. `NoCompiler.A64.Rel.CallEntry` checks concrete target
and argument values, alignment and the callee's stack and buffer permissions.
For a PLT call, the transfer proof must establish the actual target via the
resolved GOT load before the entry contract applies.
All three compose through one internal interface, `NoCompiler.Core.CallTarget`
(`Core/CallProof.lean`). Each ISA supplies a thin adapter (`Rel.rv64Target`,
`Rel.RV64Mixed.rv64MixedTarget`, `A64.Rel.a64Target`) with its step relation, PC, link
register, stack alignment and link alignment (4 bytes for RV64 and AArch64, 2 for the
mixed-width profile). `Core.CallContract` records the target, return address, callee
domain, argument registers, callee frame size and delegated loans; `check` decides them at
the entry state reached by the actual transfer. `checkedCallReturn` (per ISA as
`checkedCallReturn`) runs the callee proof under the loans alone, requires it to leave the
callee at the checked return address, and passes the entry state, its contract and the
callee's entry/exit relation to the caller continuation. `checkedCall`/`checkedCallWith`
leave the exit point to the callee's postcondition. `safe image-proof` also exports the
range as `domain`. `lean/RelTests/KeywordStateShiftCall.lean` and
`lean/RelTests/SpeechReshapeCall.lean` apply the interface to one measured call in the
Keyword AArch64 and Micro Speech RV64 ELFs; their headers list the remaining entry
hypotheses. `lean/RelTests/CallProofNegative.lean` rejects wrong targets, missing
permissions and wrong returns.
`Core.Reach.branch` dispatches to two continuations
with separate entry conditions. `lean/RelTests/ImageCall.lean` exercises a
decoded RV64 call and return with a separate callee code domain.

### ARMv7E-M Thumb-2 (Cortex-M4/M7)

`safe image-proof` accepts linked (`ET_EXEC`) `EM_ARM` images that the loader classifies as T32 with an
ARMv7-M/ARMv7E-M `.ARM.attributes` architecture and splits the range into 16/32-bit
instructions as the Lean fetch does. `NoCompiler.Armv7em.CallProof.thumbTarget` is the
`Core.CallTarget` adapter (AAPCS 8-byte `sp`, Thumb bit in `lr`, no `EXC_RETURN`, return
target `lr & ~1` outside the callee); everything else is the shared interface. On the
clang/lld Cortex-M4 and Cortex-M7 ELFs in `fixtures/armv7em`:

* `lean/RelTests/Armv7emTyped.lean`: the Thumb-2 typed checker accepts `copy_pair` (base
  profile) and `sat_add`/`mac16` (DSP profile) on both images, `Fn.check_sound` lifts each
  acceptance to `Meets`, and the negative cases are rejected.
* `lean/RelTests/Armv7emLoop.lean`: loops. `sum_words` (read-only borrow) and `fill_words`
  (read-write borrow, IT-block `bxeq lr` return) are checked with a declared loop invariant and
  measure on both images (the M4 build pads the loop head with a `nop`, so its record differs)
  and lifted to `Meets`; negative cases cover short and read-only borrows, missing alignment,
  missing or non-decreasing measures and a too-weak invariant.
* `lean/RelTests/Armv7emCall.lean`: `reset`'s `bl copy_pair` composed with
  `checkedCallReturn`, with the callee proved under its loans; negative contract checks.
* `lean/RelTests/Armv7emEquiv.lean`: the M4 (`ldrd`/`strd`) and M7 (interleaved `ldr`/`str`)
  compilations of `init_pair` end in the same state (`Core.equiv_of_exec`).

Floating-point and system instructions decode to `fpUnsupported`/`sysUnsupported` and are
refused; DSP instructions need `Profile.withDsp`. Open: the typed checker treats `movt` as
producing an unknown word, so `reset`, which builds the global buffer addresses with
`movw`/`movt`, is covered by the call proof above and not by `Prog.check`. Equivalence goes
through the shared relational checker (`Armv7em.Rel.check`, `check_sound`), loops included
(`sum_words` and `fill_words` in `Armv7emEquiv`); `lean/RelTests/Armv7emWrap/` tests the 32-bit
wraparound. The equivalence is ABI-level function equivalence: APSR (N, Z, C, V, Q) and the
access trace are not observed ([what is compared](../isa/armv7em.md#what-relational-equivalence-means-abi-level-function-equivalence)).
The back end is experimental (Lean only; no `safe prove`/`safe verify`, Rust checker or FPU):
see [docs/isa/armv7em.md](../isa/armv7em.md).
