# The relational checker (implementation)

How the relational checker finds and checks equivalence certificates. The statements it proves are in
[specification/equivalence.md](../specification/equivalence.md); the commands in [reference/cli.md](../reference/cli.md).


The driver (`crates/nocompiler-rel/src/prove.rs`) assembles and links both sides and runs `lake`
under the memory cap. Straight-line pairs go to the shared-graph checker (untyped pairs always,
typed ones with `--dag` or above 64 instructions each); `--bv` selects the branch checker;
everything else goes to the general path checker.

## General path checker (`Rel/Check.lean`)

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

Other lines: `pre`, `sep`, `slot` (a stack slot's value), `uni` (a fact from the type), `k 2 1`
(visits per side, for unrolled loops). `sep A, LA, B, LB` is the entry fact that the byte ranges
`[A, A+LA)` and `[B, B+LB)` neither wrap nor overlap (`lean/RelTests/CertSep.lean`). Like every
`pre` line it is a precondition of the theorem and a fact at every cut, and it lets a load pass a
store at a symbolic distance when the ranges show they miss (`resolveP`). On rejection, the reasons come back in the same notation, and
`cert.txt` holds the certificate tried.

### Nonlinear lemma hints (`use`)

The arithmetic is linear: a product of two unknowns is an atom it knows almost nothing about, so
a row-major index bound such as `p·D + oc < P·D` from `p < P` and `oc < D` is out of its reach. A
`use` line names a proved lemma and its terms (`Cert.lemmas`, `Rel/Symbolic/Lemma.lean`):

| line | premises | conclusions |
|---|---|---|
| `use mulLe a, b, c, d, B, D` | `a ≤ b`, `c ≤ d`, `b ≤ B`, `d ≤ D` | `a·c ≤ b·d` |
| `use rowMajor a, b, c, d, B, D` | `a < b`, `c < d`, `b ≤ B`, `d ≤ D` | `a·d + c < b·d`, `a·d ≤ a·d + c` |
| `use mulBound a, b, A, B` | `a ≤ A`, `b ≤ B` | `a·b ≤ A·B` |

All comparisons are unsigned. `B`, `D` (`A`, `B`) are constants whose product is below `2^64`
(checked when the line is read and again by Lean), so no product overflows. When the decision
leaves a condition open and a hint's conclusions mention one of its products, the checker proves
the hint's premises with the same decision under the path and retries with the conclusions as
facts (`decLem`). Each lemma is proved once (`Rel/Symbolic/LemmaSound.lean`), and `decLem`
keeps the decision sound, so the theorem is unchanged: a wrong hint is not used.

A hint may stand anywhere; inside a cut it uses that cut's variable names. The Rust inferrer
proposes `rowMajor` hints at a cut with two strict bounds on its variables (32-bit factor
bounds). Example: `lean/RelTests/CertNonlinear.lean`, a loop whose bounds check needs the
row-major bound, rejected without the hint, with a wrong instantiation, a missing premise and
overflowing or unproved bounds.

The checker runs every left path from the entry or a cut to a return or a cut, then the right
side under that path's conditions. Paired ends must both return with equal results and memory, or
both reach one cut and establish its invariant. Symbolic terms are compared after normalisation
(linear forms mod 2^64, congruence, loads through stores). Path conditions are refuted by the type
checker's Presburger procedure. Searches run beforehand and leave tables the kernel re-checks.
Stack slots in the invariant let `-O0` code meet register-allocated code. With six or more
conditional branches, the driver first tries block-level cuts (`Rel/Refine.lean`) to avoid `2^n`
paths.

## Certificate inference

On the RV64 path, the Rust inferrer runs both functions on random inputs. A sampled
discrepancy is reported as diagnostic evidence. Cuts go at loop heads with visit ratios 1:1, 2:1 or 1:2.
Registers are solved as affine terms mod 2^64, and candidate facts are kept if true in every
sample. Lean (`pickCert`) then drops non-inductive facts and keeps the first certificate the
checker accepts. `--infer lean` uses `Rel/Infer.lean` instead.

## Straight-line code: the shared graph (`Rel/Dag*.lean`)

Loop-free pairs without conditional branches (e.g. Fiat-Crypto field arithmetic) need no cuts.
Both sides run into one graph of linear forms mod 2^64, with carries as atoms (`dag_sound`). The
precondition (regions, separation, input ranges) comes from the left `#:` signature
([typed assembly](../reference/syntax.md)). An input range is a `where` fact `0 ≤ f ≤ M` on a field `{k: int(f)}`.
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

## Goals proved by hand (`(goal …)` in `--lemmas`)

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

## Loop-free code with branches (`--bv`, `Rel/BvEquiv.lean`)

Example flags: `--outs a0 --bv --sext a0,a1,a2 --range a2:-31:31`. Each side's paths are enumerated symbolically; paths may not store or loop. Every pair of paths
whose conditions can hold together must agree on the outputs; each pair is one `bv_decide`
theorem (`bv_equiv`). `--sext` and `--range` become part of the precondition. RV64 only.


## AArch64: Rust candidate inference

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


## Tests

`crates/nocompiler-rel/tests/` (`fiat.sh`, `tflm.sh`, `a64*.sh`, `rust-checks.sh`; `FIAT_LEAN=1`,
`TFLM_LEAN=1` add theorems) and `lean/RelTests/` (RV64 cases from `lean/scripts/relcases.py`,
`A64Basic.lean`).


## Linked code ranges (`typed image-proof`)

Use `typed image-proof` (formerly `safe image-proof`) to extract a half-open virtual address range from a
file-backed executable section of an RV64 or AArch64 ELF.

```sh
nocompiler typed image-proof program.elf --start 0x1000 --end 0x1020 \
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
docs/implementation/isa/rv64.md.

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
