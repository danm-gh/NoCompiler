# Type-guided relational checking (design)

Status: design for review (milestone 1 of stream G). Nothing here changes a definition of memory
safety or of equivalence; it changes how the relational checker builds a proof. Every new input
is an untrusted proposal from the checker that Lean checks, and every soundness argument is proved
once on the shared relational layer (`Rel.Gen`) with one typed-side connection per typed checker.

Brief: `refs/type-guided-proposal.md` (the user's). Evaluation basis: `benchmarks/equivalence/F3.md`.

## 1. What exists (survey of main ca3d3b02)

### 1.1 Typed facts the relational checker already uses

| Where | What | Inferred by | Checked by (Lean) | Soundness | ISAs |
|---|---|---|---|---|---|
| entry | regions, input ranges, separation from the `#:` signatures (`X.pre`) | `sigpre.rs`, `Rel/InferTyped.lean` `sigCapSeps`, A64 `sigBounds` | `sigPreOk2` (`Rel/SigPre.lean`, `A64/Rel/SigPre.lean:45`) | `sigPre2_sound` | RV64, A64 |
| cuts | unary facts `Cut.uniL`/`uniR` over `hv side r` (registers at the cut) and `var r` (entry registers): power-of-two bounds, order between typed registers, alignment, capability no-wrap and disjointness | `Rel/InferTyped.lean` `uniFor` (Lean, untrusted), wired in `prove.rs:2258` | `Cert.uniOkWith` → `uniCheck` → `styEntails` (`Rel/Point.lean:189,323,330`): one Presburger query (`Query.decide`) per fact against the type at that point | `uniCheck_sound`, `uni_sound`, `equiv_of_typed` (`Rel/Point.lean:333,356,381`) from `Fn.PtInv`/`reach_inv` (`Rel/TypedInv.lean`) | RV64 only |
| cut use | `factsPath (C.facts ++ C.uniFacts)` is the path at the start of the cut's segment (`Rel/Check.lean:522`); the facts reach `dec` (branch pruning), `resolveP` (loads through stores) and `eqUnder` | — | — | premise `Cert.UniFrom` (`Rel/Sound.lean:639`) | RV64 only |
| whole run | termination and the signature's postcondition of both runs (total equivalence) | — | `Fn.check` | `equiv_of_meets` / `equiv_of_typed(_left)`, `A64.Rel.equiv_of_sig` | RV64, A64 |
| replacement | `sigWeaker` (candidate asks no more) | — | `sigWeaker` | `sigWeaker_sound` | RV64, A64 |

So the proposal's "P0 pruning" exists in one restricted form: on RV64, at loop cuts, with the
facts chosen from a fixed candidate list. It does not exist on `Rel.Gen` (AArch64, Thumb-2, and
RV64 after C's M8), not at points other than cuts, and the Rust inference does not read types.

### 1.2 The typed per-point information

The typed checkers record the type before every instruction (`Fn.types`, by index):
`STy` (RV64, `Typed/CheckBase.lean:152`: `regs` as `int(e)`, Presburger `facts` over index
variables, held capabilities `caps`, frame `slots`), A64 `Ty` (`A64/Check.lean:54`: also `flags`,
`slots4`, `vdirty`, `own`), Thumb `Ty` (`Armv7em/Check.lean:34`: `regs`, `facts`, `flags`, `it`,
`slots4`; no capabilities). Memory cells have no types; buffer layouts sit in the capabilities.
The user writes only the signature `#: fn` and `#: inv` at loop heads; everything else is inferred
and checked.

Proved per-point invariant: RV64 has `Fn.PtInv`/`Fn.pt_sound`/`reach_inv` (`Rel/TypedInv.lean`,
`Rel/Point.lean:132`, leaf functions: `f.callees = []`). A64 and Thumb have the pieces
(`At`/`Holds`/`point_sound`: `A64/Sound/Main.lean:49,56`, `Armv7em/Sound/Main.lean:339`) but no
packaged `PtInv` and no `styEntails` analogue.

### 1.3 Consequence for the evaluation

Type-guided checking needs typed sides. The F3 corpus is untyped (no `#:` signatures, F3.md §3),
so in the automatic mode of the frozen F3 setting it changes nothing. Section 6 defines a typed
mode (signatures and loop invariants as checked inputs, like an assisted certificate).

## 2. The interface: typed checker result ⇒ per-point invariant for the relational checker

### 2.1 Statement

One per side; `M : Gen.Mach`, `c` the code image, `D` the domain, `s0` the entry state.

```lean
/-- A fact table: at pc `p`, facts over `hv side r` (the registers at that point) and `var r`
    (the entry registers), as Rel terms. Proposed by the checker. -/
abbrev UniTable := Word → List Tm

/-- The facts of `U` hold at every state reachable from `s0` inside `D`. -/
def UniHolds (M : Gen.Mach) (c) (D) (side : Bool) (U : UniTable) (s0 : M.S) : Prop :=
  ∀ u, Core.Steps (M.step c) (M.inD D) s0 u → M.live u →
    ∀ f ∈ U (M.pc u), f.B (uniEnv M side s0 u) = true
```

`Cert.UniFrom` (`Rel/Sound.lean:639`) is this statement restricted to the cut pcs. The
generalisation is only that `U` may name any pc.

Per typed checker, one theorem (the "connection"), with the existing check as the Boolean test:

```lean
theorem uniTable_sound (hc : f.check c = true) (hleaf : f.callees = []) (htot : …)
    (hu : ∀ p, uniCheck side f p (U p) = true) (hpre : f.sig.Pre T a s0) (he : Entry … s0) :
    UniHolds M c D side U s0
```

* RV64: already proved for each cut (`uniCheck_sound` + `reach_inv`); the table version is the
  same proof with the quantifier over the table's pcs (a few lines in `Rel/Point.lean`).
* A64, Thumb: needs `PtInv`/`reach_inv` from `point_sound` and a `styEntails` for their `Ty`
  (§5, M2b). These are connections of each ISA's existing typed checker; they go away when the typed
  checkers move onto `Generic.Transfer` (one per-point theorem there).
* `uniEnv`: the environment in which `var r` is the entry register and `hv side r` the current
  one. Its generic form needs `M.reg`, which every `Gen.Mach` has.

### 2.2 Where it enters the relational checker

**Cut entries** (existing on RV64): D's hook (coord.md 13:00–13:11: `checkWithChecks … (cutFacts := fn)`,
`checkWith_sound_withCutFacts` with the `Core.Steps` prefixes to the cut states). `UniHolds`
discharges it.

**Assume points** (new, P0): `Gen.Cfg` gets `assume : Word → Side → Path → Path`; `explore` replaces
`P` by `K.assume pc σ P` before the symbolic step at `pc`. The default is `fun _ _ P => P`, so every
existing caller and verdict is unchanged. The checker's instance is

```lean
assume U side pc σ P := P ++ factsPath ((U pc).map (substHv side σ))
```

(`substHv` replaces `hv side r` by the symbolic register `get σ r`; RV64 already has it for the
cut facts, A64 needs one without the x0 special case, D's 13:01 note.) Soundness premise of
`explore_sound`, stated once:

```lean
(hassume : ∀ ρ σ s P, Rep M I.ra ρ σ s → Good s → P.Holds ρ → (K.assume (M.pc s) σ P).Holds ρ)
```

with `Good s := Core.Steps … s0 s` (closed under `M.step` by definition; `explore_sound` carries it
along `RunN`). For the instance above, `hassume` is `UniHolds` plus `Rep` (the substituted fact
evaluates under `ρ` to the fact under `uniEnv side s0 s`). Cut-entry facts are the special case
`pc = cut pc`, so one premise serves both. Whether this lands as D's `cutFacts` hook extended to
`explore`, or as a separate `assume` field, is D's decision (request in coord.md, G 13:2x).

### 2.3 What Lean checks, per certificate

`∀ (side, pc, facts) in the certificate's assume table: uniCheck side f pc facts` (one Presburger
query per fact, against the type at that point, by `decide`/`native_decide` like `uniOkWith`
today), then the ordinary relational check with the facts in the path. No per-function proof, no
specification: the facts are a checked input of the standard pipeline.

### 2.4 Per-ISA adapters (as built)

What each instruction set's typed checker contributes is two things; everything else is shared
(`Rel/TypeView.lean`, `Rel/TypeGuided.lean`):

| | AArch64 | RV64 | Thumb-2 |
|---|---|---|---|
| view of a point type (`TyView`, width) | shared point view (D: `A64/Sound/Point`), 64 | `Rel.styView`, 64 | `Armv7em.Rel.tyView` = `TyView.ofTyped 32`, 32 |
| view at a pc | shared point view | (`Rel.uniCheck`, cut pcs) | `Armv7em.Rel.viewAt` |
| the view holds at reachable states (`Gen.PointsHold`) | from `Prog.check` (D, closed table) | `Rel.reach_inv` + `styView_holds` | `Armv7em.Rel.points_of_typed` (H, from `Armv7em.Fn.reach_inv`) |
| total equivalence from the cut facts | `A64.Rel.equiv_of_sigU` | `Rel` typed route | `Armv7em.Rel.equiv_of_sigU` (H) |

Shared: `TyView.entails` and its soundness (one Presburger query), `TyView.ofTyped` and
`ofTyped_holds` (`Rel/TypedPointView.lean`: a shared `Generic.Typed.Ty` as a view, with the ISA's
register numbering and entry bindings), `Gen.viewCheck`/`Gen.uniOkG` (each cut's unary facts
against the views at its two pcs), `Gen.uniFromG_of_points` (the cut-facts premise from both
sides' `PointsHold`), and `Gen.checkWithU` with its soundness.

* `TyView.width`: `int(e)` is `e` modulo `2^width`. Thumb-2 registers are 32-bit and held
  zero-extended by the relational checker, so the Thumb view has width 32.
* RV64's runtime path (`Rel.check`/`checkV` with `Cut.uniFacts`, `Cert.uniOkWith`) is unchanged.
  Its entailment `styEntails` is the shared query on `styView`. C is moving RV64 onto the shared
  `Generic.Typed.Ty` (`refactor/rv64-typed-shared-ty`); then `styView` becomes `ofTyped 64`.
* Thumb-2 (H, `refactor/thumb-generic-transfer`): `checkU`/`checkUV` are sound under `PreU`, and
  `UniFromG` is discharged for checked leaf functions. What remains is the proposer side: no
  inference proposes Thumb cut facts yet (no `inferT` for Thumb, and no Thumb `prove` route in
  `nocompiler-rel`; §8.7).

## 3. Strategies

### 3.1 P0 type-directed path pruning (milestone 2)

At a symbolic branch whose condition the path does not decide, the facts of the type at that pc
are added to the path (assume point), then `dec` is asked again.

What this can add, and what it cannot: inside a segment the symbolic state holds each register as
an exact term over the segment's start, while the type at an inner point is derived by the typed
checker from the type at the segment's start through the same instructions. So an inner-point fact
about registers computed in the segment adds nothing that the start facts plus the terms do not
already imply (it can only save `dec` work, e.g. a divisibility the type states directly). The
information gain is in (i) the facts at segment starts (entry and cuts: the loop invariant), which
the symbolic state cannot derive at all, and (ii) values the symbolic state treats as opaque.
Hence milestone 2 first brings the cut facts to `Rel.Gen` (all ISAs) with richer candidates than
today's fixed list, and uses inner assume points only for opaque values. Typed facts that the
symbolic state cannot derive on its own come from:

* the loop invariant at the cut (index ranges: `1 ≤ k ≤ n`), already present on RV64 cuts;
* loaded values (a capability's element range, a pointer field: `int(e)` after a load), which the
  symbolic state only knows as `ld(M, a)`;
* call results (the callee signature's `out`) when calls are summarized (P1, §3.4);
* `where` facts relating inputs (`n ≤ len`) carried into the loop.

Inference (Rust, untrusted): for each fork the explorer cannot decide, take the type at that pc
(exported per point, `--export-json` or the Lean export), generate the candidate facts that mention
the registers in the condition (bounds, order, alignment, the exact affine value `r = e` when the
type has `int(e)` over entry registers), keep those `styEntails` accepts and that decide the fork,
minimize. Presburger first (`Query.decide`, as now); a bit-vector query only when the condition is
not linear (mask, shift): `styEntails` can only accept linear facts, so a non-linear branch is
decided by the existing `dec` after the linear facts are in the path.

Overflow: typed `int(e)` is a mathematical integer with `0 ≤ e < 2^64` for a register
(`HasInt`), so `r = e` is exact as an unsigned word; facts are emitted as unsigned comparisons
(`bltu`, `beq`), and a signed comparison only when the type bounds `e` inside the signed range
(the encoding `styHyps` already restricts ranges; `encF` encodes `blt` against them).

### 3.2 P0 type-directed alias and memory reasoning (milestone 3)

Today a load through a store at a symbolic distance resolves only if `disjP dec P` proves the two
footprints disjoint (`resolveP`, `Rel/Check.lean:298`); otherwise the term stays
`ld(st(M, b, v), a)` and the comparison usually fails (`rejected-differ` with residual loads). No
case split is made. Typed facts that decide `disjP`:

* capability separation at the current point: two held capabilities, one exclusive, are disjoint
  (`styHyps` `seps`); the address is inside a capability (`base ≤ a`, `a + w ≤ base + len`) from the
  typed access check at that pc. Both are linear facts over `hv side r`, so they go through the
  same assume table: at a load pc, the facts "address in capability i" and "capability i disjoint
  from capability j" for the stores under it.
* stack frame: the typed `slots` say which `sp` offsets hold saved words; the zone check already
  handles constant offsets.

No new separation logic: the facts are the existing capability semantics (`Typed/Sem.lean`),
entailed by the type and checked by `TyView.entails` (`styEntails` for RV64).

**As built (rel/rq-kernel).** The candidates are in the shared view, so A64, RV64 and Thumb get
them, and they are proposed in Lean (`uniFor`/`uniForA`) for both `--infer rust` and
`--infer lean`. `TyView.addrCands` produces three kinds:

* **Address links:** each typed register equals its expression over the registers holding the
  expression's variables, else over the entry registers bound to them (`x0 = δ + 8n − 8·x2` at a
  loop head). This is what connects an address register to its capability. The capabilities are
  stated over the type's variables, which the checker does not see.
* **No wrap:** a capability's bytes do not wrap.
* **Separation:** an exclusive capability misses each other one (`disjRangeT`).

Each candidate is kept when the view entails it, which the kernel repeats in `uniOkG`. The
existing disjointness test (`disjLits` under the path, which includes the cut's unary facts) then
resolves a load through a store whose addresses lie in different capabilities. Containment
needs no extra fact: it follows from the link, the index bounds (`1 ≤ k ≤ n`) and the
capability's length, by the same Presburger query.

**Width 32 (Thumb).** A link is an equality modulo `2^32`, so as a 64-bit equality the view does
not entail it and it is dropped. Thumb needs the link stated on the low 32 bits (`addw` form);
open.

**F3 targets** (§8.1):

* `regalloc-loopspill` (rv64, a64): `ld(st8(st8(M1, sp−24, ·), sp−16, ·), v206+8)`. This needs the
  input array to be disjoint from the stack frame. Typed caps are disjoint from the frame, but
  the view does not carry the frame yet (`TyView.caps` has only byte capabilities). The next step
  is a frame entry in the view, `[sp_entry − stack, sp_entry)`, entailed by the signature's
  `sigSeps` at entry.
* `memory/copy8` (rv64, a64): the source and destination are disjoint by the precondition. The
  remaining failure is the loop alignment, which is I's (§8.2).

The acceptance example is `examples/rel/a64/reload_{l,r}.s`: a store to `d[i]` followed by a
re-read of `s[i]`, equal to the stored value only because the buffers are disjoint. It is proved
(native, 4 min), but with no unary facts in the certificate. The entry separation
(`sigCapSeps` in `pre`) and the sampled affine invariants already decide it. So the new
candidates matter only where sampling does not relate a pointer to an entry register, and for
the stack frame, which needs a frame entry in `TyView` (shared `Holds`, coordinated with D).

### 3.3 P1 unary loop-invariant reuse (milestone 4)

The typed `#: inv` at a loop head is an affine description of each side's registers over index
variables (`sum.s`: `a0 = ρ + 8n − 8k`, `a1 = k`; `sum_endptr.s`: `a0 = ρ + 8n − 8k`,
`a1 = ρ + 8n`). A relational cut needs the same affine shape over shared cut variables. Proposal:
build the cut candidate from the two invariants: cut variables = the index variables, identified
across sides by the entry registers both depend on (`regVar`) and by the samples the Rust
inference already takes; registers with a typed `int(e)` get `e` directly; only the registers the
types leave as plain `int` (accumulators: `a2`) need relational inference (equality across sides).
This replaces the sampling-based affine solve for typed registers, and fixes the cases where it
fails: the right side's pointer has no left counterpart register, clang `-O0` keeps the counter in
a stack slot (typed `slots`).

First target `sum.s` vs `sum_endptr.s`: it is proved today (README) by the sampled cut
(`v200` = the counter, `a2`/`a3` as variables, facts `v200 ≠ 0`, `v200 ≤ a1`; the accepted
certificate has no uni facts). Baseline on ca3d3b02: `equiv prove --prove` (native) total
equivalence, 312 s wall, 1.97 GiB peak RSS, 1 candidate. Almost all of the time is in Lean
(`pickCert` with Houdini under `native_decide` and the typed checks), so the milestone measures
where the time goes and whether a typed cut that needs no Houdini round shortens it, then moves to
pairs that fail today (F3 `rv64-c2-sum-*`, `*-maxv`).

### 3.4 P1 function summaries

Calls are handled in three levels. A pair uses the first level that applies; nothing is keyed
to a program.

**Level 0: the callee runs as part of the caller (done, 1809ec47).** The linker side collects
the functions a function reaches by direct calls and tail calls, transitively. These are AArch64
`bl`/`b`, RV64 `jal` (any link register) and `auipc`+`jalr` (`call`/`tail`), each to a symbol the
source defines. Their ranges are added to the domain (`DL`/`DR`) and to the Rust sampler's code
(`emu::Code.extra`, `infer --left-extra/--right-extra`). The checkers already follow a `jal`/`bl`
and the return through the link register: Lean `Lowered.okJump` and A64 take a constant target,
and the saved link register comes back from the stack slot by load-through-store. The theorem is
unchanged: it speaks of the runs inside the domain, which now include the callees' code.
F3: `c1-calls-{inline,tail,outline,twice}` × {rv64, a64}: 0/8 before, 8/8 now (native and
kernel, Rust and Lean inference on RV64). `inline-bad` is rejected (both ISAs).

**Level 1: paired calls to the same callee (design).** Both sides call the same code `f` (same
bytes, or a pair already proved equivalent) at points the alignment pairs. Level 0 would explore
`f` again in every context, and `f`'s loops would need cuts in each one (ConvPerChannel: the inner
loop is in `nc_pair_dot`). The call becomes a *call cut*:

* At the call pair `(pcL, pcR)` the cut requires the callee's inputs to be equal on both sides.
  These are the argument registers of `f`'s signature (typed side: `sig.inRegs`; untyped: `a0–a7`
  / `x0–x7`), and the memory `f` may read (typed: the borrow/take regions of the signature;
  untyped: all memory outside the two stacks).
* After the call both sides continue at their return addresses. Caller-saved registers get fresh
  variables shared by both sides (`r_L = r_R = v_k`). Callee-saved registers and `sp` keep their
  values (typed: the call rule's frame facts; untyped: checked by running `f` once on its own,
  level 0). The memory `f` may write is a fresh memory variable shared by both sides; the rest of
  memory and the stack below the caller frame are unchanged.
* Soundness: determinism. One step function on equal inputs gives equal outputs, so the same `f`
  from two states equal on `f`'s inputs ends in states equal on `f`'s outputs. The lemma needed
  is `run_congr`: runs of one code region from states that agree on a read set `R` (registers,
  memory footprint) agree on the write set and on everything outside it. The read and write sets
  come from the typed signature (`Core.CallProof` `CallContract.Holds`, D/A), or for an untyped
  callee from the symbolic summary of level 0 (the registers and addresses its terms mention).
* Stack position: `sp` differs between the sides (different frames). `f`'s results must not
  depend on `sp`. For a typed callee this follows from the frame rule (its stack slots are its
  own, and it never returns a stack address). For an untyped one it holds if `sp` occurs in no
  output term and in no store address outside `f`'s own frame. This is checked on level 0's
  symbolic run of `f`.
* Inference: a call pair is proposed when both sides have one call to the same symbol on the
  sampled runs, in the same order (the sample runs give the order), as an extra cut pair. Both
  proposers get the same rule (Rust `infer.rs` `loop_candidates` gets call cuts next to loop
  heads; Lean `loopCands` gets call sites as candidate cuts).

**Level 2: different callees (`f_L ≠ f_R`), already proved equivalent.** These are the same as
level 1, with the equivalence theorem of `(f_L, f_R)` in place of determinism. The equivalence
must be relative to the inputs (precondition) that the call cut establishes. This is A's
`R_in ⇒ R_out` contracts (replacement, §9 of replacement-notes.md).

ConvPerChannel: only the candidate calls `nc_pair_dot`, and the original's inner loop is inline.
So it is level 0 (the callee's loop is in `DR`, and Lean `loopCands` sees it) plus the loop
alignment of §8.6. Level 1 applies to a changed caller around an unchanged callee, e.g. a
rescheduled outer loop that calls the same `nc_pair_dot` on both sides.

Order: level 1 for typed callees first (read/write sets from the signature); then untyped level 1;
then level 2 when A's contracts land. Typed call facts (`out` of the callee signature at the
return pc) also go into the assume table (unchanged plan).

### 3.5 Not planned now

P2 state merging (D has an opt-in bounded join, `runWithin`), P3 relational types.

## 4. F3 failure classes each strategy addresses

From the partial full run (`results/full-1*.jsonl`, 791 runs, automatic native, best per pair):

| Class (F3 outcome) | Pairs now | Typical cause | Strategy | Expected effect |
|---|---|---|---|---|
| rejected-stuck (a64) | 21 | instruction outside the step (SIMD `addp`, `cnt`, `rev`, `crc32`), `bl` | none | none (F3 ranks 1, 3, 4) |
| rejected-differ (a64) | 13 | bit-level identities, division by constants, `.rodata` tables | none (F3 rank 2, 5) | none; P0-memory only where a residual `ld(st(…))` appears |
| rejected-nocert (rv64) | 10 | loop invariant inference: `c2-sum-clang-O0-vs-*` (7: counter and accumulator in stack slots), `c0-*-maxv` (2) | P1 loop-invariant reuse (+ typed `slots`) | target: these 9, once typed |
| rejected-nocert (a64) | 4 | vector state at cuts (`fill`, `axpy32`) | none | none |
| timeout (a64) | 4 | `popcnt` loop against `cnt`, `gauss`, `fuse` | P0 pruning only if path count is the cause (to be measured) | unknown |
| path cap / exponential paths | 0 seen so far | — | P0 pruning | measured on typed pairs with many branches |

Honest summary: on the frozen F3 corpus most failures are coverage (instructions, bit-level
reasoning), which type guidance does not touch. Type guidance targets loop-invariant inference
(the largest RV64 class), alias residue, and path counts; its benefit has to be shown on typed
pairs.

## 5. Milestones and placement

| # | Content | Lean | Rust | Owner of touched shared files |
|---|---|---|---|---|
| 1 | this document | — | — | — |
| 2a | P0 assume points on `Rel.Gen` | `explore`/`explore_sound` hook (D's file) | — | D (request sent) |
| 2b | typed connection RV64 (table form of `uni_sound`); A64 `PtInv` + `styEntails` for `A64.Ty` (new file `A64/Rel/SigPre.lean`, read-only use of `A64/Sound/*`) | new files | — | G; E informed |
| 2c | inference of assume facts at undecided forks; JSON counters | — | `prove.rs`/`a64.rs` + Lean `InferTyped` | G |
| 3 | P0 memory: in-capability and separation facts at load pcs | `styHyps` extension if needed | candidates | G |
| 4 | P1 typed cut candidates | — | inference | G |

RV64 on the old `Rel/` checker gets the table form only if C's M8 has not yet replaced it; the
target is `Rel.Gen` for all three ISAs.

## 6. Measurement plan

* **Pairs.** (a) `subset-small.txt` (22 pairs, untyped: must not change at all, the regression
  check); (b) the typed pairs already in the repo (`examples/rel/*.s` with `#:`,
  `crates/nocompiler-rel/tests/relcert.sh` pairs, `examples/rel/a64/*`, fiat/tflm typed pairs);
  (c) a typed F3 subset: the F3 pairs of the targeted classes (rv64 `c2-sum-*`, `c0-*-maxv`,
  memory alias pairs, the branchy timeouts) with `#:` signatures and loop invariants added in
  `corpus/<isa>/<group>/typed/<id>.s` (checked by the typed checker; a rejected annotation is
  reported as such, not counted). Where available, `nocompiler compile` (RV64 C frontend) produces
  the annotations automatically; such pairs are reported separately as "typed, automatic".
* **Before/after.** Two binaries built from the same tree with and without the change (default
  flag off vs on, and the commit before the change), same flags, same machine, one run at a time
  under `nc-lean` (8 GiB, 600 s), as F3.
* **Metrics per run.** Outcome class (F3 classes), stage reached, wall time, peak RSS
  (`/usr/bin/time`), explored paths (`paths`, already in the JSON), symbolic forks, decision
  queries and their outcomes (`dec` calls: decided / undecided), assume facts proposed / kept, term
  size (sum of `Tm` node counts at path ends), kernel time. The counters are added to the Lean
  driver's printed stats (untrusted, diagnostic only) in M2c.
* **Non-regression.** Default behaviour (no typed facts) gives byte-identical certificates and
  verdicts on (a) and (b). No semantic negative becomes accepted (all labelled negatives in the
  subsets are rerun).
* **Report.** `benchmarks/equivalence/type-guided.md`: one table per milestone (pairs × metrics,
  before → after), the commands, the commits.

## 7. Decisions

1. Typed F3 mode (user, 2026-12-06): allowed, with three conditions. (a) Only annotations the typed
   checker checks (`#:` signatures and loop invariants); no unchecked hand-written specification.
   (b) Reported as a separate `typed` mode; F3 tables say "with annotations supplied" and never mix
   these numbers with automatic or assisted. (c) `benchmarks/equivalence/typed-annotations.md`
   lists every annotated file and why it was annotated. The frozen F3 run (F's worktree,
   `results/full-1*.jsonl`) is not touched.
2. Open: placement of the per-pc assume hook in `Rel.Gen` (D keeps the driver; spec sent in
   coord.md, G 13:3x).
3. Loops and arithmetic (user, 2026-12-06): no feature specific to one program. Both are extensions
   of what exists (§8), chosen from the F3 failure classes; person's requant and ConvPerChannel are
   acceptance tests only.

## 8. Loops and non-linear arithmetic: extending the existing inference

The loop inference exists (Rust proposer `prove.rs`/`infer.rs`, Lean `Rel/Infer.lean`). It puts cut
points at loop heads (`loopCands`) and samples both sides. It then solves affine invariants over the
cut variables (`invOf`), prunes facts with Houdini, and tries the alignments 1:1, 2:1 and 1:2. The
checker (`Rel/Check.lean`, `Rel.Gen`) decides each path condition and output equality with
`decArithWith`: linear forms modulo 2^64, then a Presburger refutation with checked certificates.
The work below extends these parts. It adds nothing keyed to a program.

### 8.1 F3 failure classes (frozen run, `results/full-1*.jsonl`, read-only)

219 equivalent pairs, 110 proved in some mode. The loop and arithmetic classes, native automatic:

| Class | Pairs (rv64 / a64) | What fails (`why`) | Extension |
|---|---|---|---|
| unrolling ×4 | `c1-loops-unroll4` (1/1) | "no alignment of the loops fits the sample runs": only 1:1, 2:1, 1:2 are tried | 8.2 k:1 |
| loop count changes | `fuse`, `fission`, `fuse-bad` (3/2; a64 times out) | no alignment: one loop against two | 8.3 |
| closed form | `gauss` (1/1) | no alignment: a loop against no loop; the sum is `n(n−1)/2` | 8.4 |
| strength reduction, LICM | `ivsr`, `licm` (2/2) | cut invariant fails: `a1 * v202`, `a2 * a2 + 1` are products of cut variables | 8.4 |
| unrolling ×2, end pointer | `unroll2`, `unroll2-nopre`, `endptr` (3/1) | the exit paths do not align ("one side returns while the other reaches a cut") | 8.2 |
| loop spill | `regalloc-loopspill` (1/1) | stack slot not in the cut's memory relation | 8.3 (memory part) |
| division by a constant | `udiv7`, `sdiv4` (2/2) | `divu(x,7)` vs `mulhu`-and-shift; `div(x,4)` vs bias-and-shift | 8.5 |
| high product | `mulh` (1/1) | `mulh` vs `mulhu` minus corrections | 8.5 |
| 32-bit operations, saturation | `addw`, `madd32`, `satadd` (0/3) | a64 only (the rv64 pairs pass) | 8.5 |

Not in scope here (coverage, other owners): bit identities (`andnot`, `abs`), SIMD, `crc32`,
`clz`, table lookups, calls, `-O0` stack frames.

The requant pair also had a tool bug: a backward branch that is not a loop was treated as a loop
head. That is fixed in both proposers. The Rust side keeps a back edge only if its target reaches
the branch inside the function (`infer.rs` `reaches`). Lean `loopCands` applies the same test
(`reachesIn`).

### 8.2 k:1 alignment and exit alignment

* **Ratios from samples.** For each pair of loop heads, the samples give per-run head visit
  counts `vL`, `vR`. Candidate ratios are the ones that hold on every sample: `vL = k·vR + c` or
  `vR = k·vL + c` with small `c` (a peeled remainder). This replaces the fixed list
  `[(1,1),(2,1),(1,2)]`. The checker already takes `kL`, `kR` per cut, so nothing changes in Lean.
* **Remainder loops.** An unrolled loop followed by a remainder loop gets two cuts on the same left
  head: one with ratio k:1 against the unrolled head, and one 1:1 against the remainder head. The
  cut is selected by the right-side pc it is paired with. The checker's cut list allows this
  already; the proposer has to emit it.
* **Exit alignment.** For `unroll2` and `endptr`, the reject is "left returns while right reaches a
  cut". The fix is a cut fact that bounds the trip counts against each other (`2·iR ≤ n`), derived
  from the samples like the affine invariants (`invOf` on the visit counters).

Measure: `c1-loops-{unroll2,unroll2-nopre,unroll4,endptr}` × 2 ISAs (7 pairs today).

**Built (rel/loop-infer, agent I, 2026-12-06).** What was built differs from the plan above in two places:

* Cut points are the loop latches (back-edge sources), not the heads: at a latch both loops
  have done whole iterations, so a k:1 cut needs no peeled remainder in the invariant. A remainder
  loop gets no cut of its own; it is explored inside the segment that leaves the unrolled loop,
  and the facts that bound it (`n & 3`) come from the precondition. Two cuts on one left pc with
  different `kL` would conflict, as cut lookup is by pc.
* Exit alignment needs no new kind of fact. The counter relation (`i = n - 2·r`), found by
  solving among the visit counters, plus the precondition's parity fact refutes "left returns
  while right reaches the cut".
  An AArch64 `b.cond` latch reads flags, which a cut cannot hold, so the instruction before it
  stands for the latch.

Ratios come from per-run visit counts (Rust, `infer::ratios`, up to 16:1) or from a fixed list
filtered by segment ends (Lean, `loopRatios`/`endsAlign`).

F3 `c1-loops` pairs, automatic native stage, run alone (full-1 outcome → now):

| pair | full-1 | after k:1 (before the rq-kernel merge) | now (with 03fe1c28) |
|---|---|---|---|
| rv64 unroll4 | rejected-nocert | **proved** 12.8 s | unknown |
| rv64 unroll2 | rejected-differ | **proved** 4.0 s | unknown |
| rv64 endptr | rejected-differ | **proved** 3.3 s | **proved** 3.3 s |
| rv64 unroll2-nopre (negative) | rejected | rejected | rejected |
| a64 endptr | proved | proved | proved |
| a64 unroll4, unroll2 | rejected | rejected | rejected |
| a64 unroll2-nopre (negative) | rejected | rejected | rejected |

So the gain was +3 Proved on RV64 and is +1 now. 03fe1c28 (`Arith.refutes` uses the extended
query only when the goal is an equality) removes the parity reasoning that the exit refutation
needs on a branch-condition literal, so unroll2/unroll4 go back to "one side returns while the
other reaches a cut". The request to G is in coord.md (18:1x). The A64 unroll pairs fail the same
way, at cut `0x21013c~0x2101d8`.

### 8.3 Loop fusion and fission (different numbers of loops)

One loop on one side covers two loops on the other side. The cut relates the left head of loop 1
to the right fused head, then the left head of loop 2 to the same right head on a second visit
sequence. Two things are needed:

* **Phase cuts.** The same right head is paired with different left heads in phases. The phase
  is fixed by the left pc, and the right head's visit counter is a cut variable. This is a Rust
  proposal change only, if the checker's per-cut visit counts suffice. The first step checks
  that on `fuse`/`fission`.
* **Range memory relations.** While loop 1 runs, the right side has already written array `b` up
  to `i`; the left side writes it later. The invariant is "for `j < i`, `b_R[j] = f(a[j])`, and
  `b_L` is untouched". It is a quantified memory relation, and `Rel/RegionPair.lean` already has
  region-indexed rules (`count`, `memory before`). The proposer would take the region and the
  per-element function from the samples (the store addresses are affine in the counter, the
  values are terms over the loads). This is the larger item; it also covers `loopspill`, a stack
  slot of the memory relation.

Measure: `c1-loops-{fuse,fission}` and `regalloc-loopspill` × 2 ISAs (6 pairs), with
`fuse-bad` kept as the negative.

**First step done (agent I, 2026-12-06): per-cut visit counts do not suffice for `fuse`/`fission`.**
`fuse_l` sums `p` in one loop and `q` in a second loop; `fuse_r` sums both in one loop; nothing
is stored. The right head runs one visit sequence per call, so "the same right head on a second
visit sequence" does not exist in one run. With the cut features that exist (`stepL`/`stepR`
for one waiting side, `carry`, `retL`), every phase order loses one of the sums:

* left loop 1 ∥ right loop (1:1): `a3_L = a3_R` holds, but when left loop 2 starts the right side
  has finished, and its `a4_R = Σq` is a cut variable that no fact relates to left's partial
  `a4_L`. "One side returns while the other reaches a cut".
* left loop 1 alone (right waits at entry), then left loop 2 ∥ right loop: `a4_L = a4_R` holds, but
  left's `a3_L = Σp` was carried as a free variable and right's `a3_R` is a partial sum.

An affine or degree-2 fact cannot state "`Σ_{j<i} ld(M, p+8j)`", so the invariant needs one of two
checker extensions (both are checker work, not proposer work):

1. a fold term in the term language (`sum i lo hi body`) with step rules `sum(i+1) = sum(i) +
   body(i)`; or
2. a self-composed product that runs the right side twice on the same input (determinism gives
   equal final states), pairing copy 1 with left loop 1 and copy 2 with left loop 2. Each pair
   is then an ordinary 1:1 cut, with facts like the ones that exist today.

(2) also covers `fission` (swap the sides) and needs no new reasoning in `Arith`. The stored-array
variant (range memory relations above) needs (1) or region facts in addition. The decision on
(1) versus (2) is with G (Rel/Gen, Term). Today the Rust proposer stops earlier, with "no alignment
of the loops fits the sample runs" (2 loops against 1), and `fuse-bad` is refused by the samples.

**Design: the self-composed product (option 2; agent I, started 2026-12-06).**

*Reduction (ISA-independent, planned `Core/SelfCompose.lean`).* `Twice step inD` runs two copies of the right
machine on a pair of states: copy 1 steps while it is inside its region, then copy 2. `InJoin`
keeps the doubled machine inside, and stuck, at a pair whose copies finished in different states.
So every finished run of the joined machine ends in an equal pair (`join_eq`), and two finished
runs of the right function give one of the joined machine (`run_of_runs`, `run_join`).
`partialEquiv_of_join`: partial equivalence of the left function against the joined machine,
started at `(enterR s, enterR s)` with the result read from copy 2, is partial equivalence against
the right function. Determinism is not needed, because the reduction only asks about the pair
`(sR, sR)`.

*Checker (a `Rel/Gen` instance, no new checker).* The doubled right machine is one more `Gen.Isa`
over the right image, with:

* pcs: copy 2's pc is the original pc with a tag bit (`pc ||| 2^63`, outside every real image).
  `inDom` clears the tag. Cut points name copy-tagged pcs, so a cut pairs a left pc with copy 1
  or copy 2.
* registers: copy 1 uses the certificate numbering 0–31. Copy 2's registers sit in slots
  `100 + r`, and copy 1's final registers are frozen in slots `200 + r`. `sym` on copy 2 renames
  `100 + r ↔ r` around the base ISA's `sym`.
* the switch: copy 1's return (pc = `var ra`) becomes a jump to the tagged entry. Copy 1's
  registers move to the frozen slots, copy 2's registers are set to the entry variables `var r`,
  and the memory becomes the entry memory `mvar 0`. Copy 1's memory is dropped, because the final
  memory comparison reads copy 2's, which equals copy 1's at a join.
* the join: copy 2's return branches on `∧ᵣ frozen r = copy2 r`. The true branch returns. The
  false branch goes to a tagged sink pc with no successor (the stuck pair of `InJoin`), which the
  explorer ends without a result.
* soundness: `Gen` soundness is for one `Mach` on both sides. So the doubled machine is a `Mach`
  on pairs `S × S` whose image carries a flag. With the flag false (the left side), only the first
  component steps. With it true (the right side), the steps are `Twice` with the join. `reg` reads
  the current copy (copy 1 until it finishes, then copy 2), and copy 1's frozen registers are `xw`
  slots `200 + r` (the `xrep` mechanism that holds AArch64's vector registers today). Then
  `Gen.Sym` for the doubled `Isa` follows from the base ISA's `Sym`, by cases on the tag. Its
  `PartialEquiv` on pairs projects to the plain one: left runs from `(s, s)` are left runs from
  `s`, and the right ones are covered by `partialEquiv_of_join`. So this needs no change to
  `Gen.Check`/`Gen.Sound`. The slots `100 + r` above become the current copy's 0–31, and the
  rename happens at the switch, not in every `sym`.

*Certificate.* There is no new field. `fuse` is two cuts, `(loop1 latch, copy-1 latch)` and
`(loop2 latch, copy-2 latch)`, plus a cut `(loop2 head, copy-2 entry)` with `stepR` as needed.
The facts are the existing affine ones: in phase 2, `a3_L` equals copy 1's frozen `a3`, and
`a4_L = a4` of copy 2. `fission` is the same with the sides swapped, which needs the doubled
machine on the left: `Twice` and `InJoin` are symmetric, so the left case is the same reduction
applied to the left run.

*Proposer.* The Rust proposer, when the left side has two loops and the right side one, samples
the doubled right side (one run per copy, same input) and pairs the loops in order. The rest is the
existing `fit`.

*Order.* (1) `Core/SelfCompose.lean` (drafted, not yet in the tree: v4/selfcompose-draft-I.lean). (2) The doubled
`Gen.Isa` and its `Sym` for RV64, then A64. (3) A route in `prove` (`--self-compose right|left`,
chosen automatically when the loop counts are 2:1). (4) `fuse`, `fission`, and `fuse-bad` as the
negative. The checker part is in G's `Rel/Gen` area; the instance goes in a new file
(`Rel/Gen/Twice.lean`), coordinated in coord.md.

`regalloc-loopspill` (accumulator and pointer in stack slots, 1:1) needs no new kind of cut. The
proposer's slots and the latch cut prove it on RV64 (rejected-nocert → **proved**, 4.7 s).
On AArch64 the Lean proposer missed it for a different reason: its samples are symbolic, and
the right side's array load `ld(st(st(M, sp−24, …), sp−16, …), x9)` cannot move past the stack spills
without a separation fact. The Rust proposers add buffer facts from the runs' accesses
(`a + len <=u sp − zone || sp <=u a`, no wrap, written buffers disjoint), but the Lean route had
no runs. Now the A64 sampler logs accesses (`Machine.log` in `nocompiler-ir`, off by default),
`infer::buffers_of`/`buffer_facts_for` take the register file, and the Lean route
(`a64_infer::buffer_pre`) passes the same facts as `pre`. They are entry assumptions of the
theorem, like the RV64 ones (the caller passes separate buffers).

### 8.4 Non-affine invariants

`ivsr` and `licm` need invariants that multiply a cut variable by an invariant value
(`p = base + i·stride`, `t = a2·a2`). `gauss` needs `2·s = i·(i−1)`. The extensions:

* **Candidates.** `invOf` solves over monomials of degree ≤ 2 in the cut variables and the
  loop-invariant registers, not over the variables alone. It is the same linear solve on a larger
  basis.
* **Checking.** The products are `mul` atoms. After a step, `(i+1)·s` has to meet `i·s + s`, so
  `norm` distributes a product over a sum when one factor is a linear form. That needs a lemma in
  `NormSound`, a ring identity on words. Equal products then cancel as atoms, and the linear and
  Presburger procedures need no change. For `gauss`, a loop against straight-line code is a cut
  with ratio k:0: the right side does not move and its value is a closed form of `n`. That is
  the same check with `kR = 0`.

Measure: `c1-loops-{ivsr,licm,gauss}` × 2 ISAs (6 pairs).

**Built (rel/loop-infer, agent I, 2026-12-06).**

* `norm`: `nfRop .mul` of two non-constant operands is `LinW.mulL` of their linear forms when the
  forms have at most 16 atom pairs. Each product of atoms is an atom with ordered operands
  (`pmul`), so `(i + 1)·k` and `i·k + k` have one normal form. The soundness proof is the ring
  identity `eval_mulL` in `NormSound` (standard axioms, `grind`). A product of two atoms keeps
  its old form. Test: `RelTests/NormProduct.lean`.
* Rust proposer (`fit`): every cut variable is tried as an affine term of two factors and their
  product, over a basis `[1, p, q, p·q]` with `p`, `q` each a counter or an argument register (no
  counter × counter). Each basis is small, and it needs `|basis| + 4` samples, so a spurious fit
  is unlikely. If the term mentions no cut variable (a hoisted `a2·a2 + 1`), it replaces the
  variable in the registers and slots. That is needed because a fact is not a substitution, and
  `ld·v` would not meet `ld·(a2·a2) + ld`. Otherwise it becomes a fact (`v203 == v202 * a1`).
* `norm`, for Thumb (H's CMSIS pairs): an `and` with a mask within the low word strips its other
  operand's 32-bit masks and extensions (`maskLow`, via `strip32`), so
  `((v − 4) & 0xffffffff) + 4` under the mask meets `v` under the mask. Proof: `maskLow_W`
  (`strip32_eval` and a `bv_decide` lemma).
* Lean proposer: `prodFact` also gives a right variable a degree-2 relation to a left counter
  (A64 `ivsr`: the right `t += k` against the left `madd`).
* `gauss` is not covered. `2·s = i·(i − 1)` holds mod 2^64 but does not determine `s` (it fixes
  `s` only up to `2^63`), so the closed form needs the right side's parity split as an `ite`
  invariant, and the proposer still stops at "no alignment" (one loop against none).

| pair | full-1 | now |
|---|---|---|
| rv64 ivsr | rejected-nocert | **proved** 3.7 s (Lean proposer too, 5.7 s) |
| rv64 licm | rejected-nocert | **proved** 3.0 s |
| rv64 gauss | rejected-nocert | rejected (no alignment) |
| a64 ivsr | rejected-differ | **proved** (Lean `prodFact` on the right variable) |
| a64 licm | theorem-native | proved |

### 8.5 Non-linear arithmetic on the kernel route (built: `Rel/Arith.lean`)

`bv_decide` ends in `ofReduceBool`, so it is not available on the kernel route. The kernel route
therefore extends the Presburger encoding. A second query, `refuteQueryX`, adds facts for atoms
the linear encoding leaves opaque. Each fact is proved once, in `extX_holds`:

| Atom | Fact |
|---|---|
| `srai u n`, `srli u n`, `sraiw`, `sraw u k`, `srliw` (n ≥ 1) | quotient by `2^n` rounded down: `2^n·q ≤ u ≤ 2^n·q + 2^n − 1` (signed, unsigned, or on the low 32 bits) |
| 32-bit operations (`w32`), `sraiw` | result in `[−2^31, 2^31)` |
| `mul a b` | if both are 32-bit signed: `(−2^31)(2^31−1) ≤ a·b ≤ 2^62`, and `a·b ≤ 2^62 − 2^31` unless both are `−2^31`, where it is exactly `2^62` |
| `andn u k` (`~k = 2^m − 1`) | `u` modulo `2^m` |
| `ite c a b`, `b2w c` (from `min`/`max`, `slt`) | one case per value of `c` |
| `or`/`xor` zero tests | `u ∣ v = 0` ⇔ both zero; `u ⊕ v = 0` ⇔ `u = v` |

The query is tried only when the linear one fails and such an atom occurs (`needX`). When the
goal has such atoms, it also gets the whole path, because relevance follows only the operands'
top-level atoms. Table entries refuted this way are marked (`xMark`), and `refCheck` checks
them against the extended query.

**Shift by a variable amount** is not Presburger. When the path bounds the amount's variable to
at most 65 values, `decSplit` decides each value apart. The bounds come from the path's
constants, shown by the same decision. In each case the variable is replaced by the constant and
the terms are normalised, so the shifts become shifts by constants. Every possible case must
give the same answer; a case whose path normalises to a false literal is impossible. The
soundness proofs are `decSplit_sound` (`substVar_eval`, `norm_B`) and `decArithWith_sound`.

**Decided `ite`s** (`iteSimp`). Before the split, every `ite` condition the path decides is fixed
in all literals and the goal (`iteFix`, then `norm`). A path that has simplified `max(s,0)` to `s`
under `0 < s` and a copy that still holds `ite(s<0,0,s)` then share one atom (`sllw x s`), and
no split is needed. Soundness `iteSimp_sound` (`iteFix_eval`).

**Collapsed `ite`s** (`iteColl`). An `ite c a b` of two words whose branches the path shows
equal where `c` does not pick `a` (then it is `a`), or where it does (then it is `b`), is
replaced by that branch: `max(s,0)` under `s ≤ 0` is `0` (so `sllw x (max s 0)` is the sign
extension of `x`), and `min(q, INT_MAX)` where `q ≤ INT_MAX` is `q`. The two queries are
ordinary goals of the same decision. Soundness `iteColl_sound` (`iteTo_eval`, `collOf_sound`).
With `ite`s in the goal or the path, the simplified goal is decided first (`itePrep`): the
unsimplified one is weaker, and a failed extended query on it costs most of the time.

**Gate.** The extended query runs when the linear one fails and the goal is an equality, or a
branch condition over an extended-kind atom, an operand of one, or a mask (`xGoal`; the parity
of a count halved by `srli` at a k:1 loop exit). A goal comparing a variable with a constant (a
shift-amount bound the split probes, an `ite` condition) is linear and does not run it.

**Packed values** (two 16-bit lanes in one register, as in a pair dot product) use the same
facts: a lane is `and`/`srli`/`srai` of the register. These are the mask and quotient facts
above, so `(x >> 16) & 0xffff` and `x & 0xffff` are integers with `x = 2^16·hi + lo`. The open
item is a multiply of two packed registers; the product facts only cover 32-bit operands. It is
handled when an acceptance test needs it, not by a rule for one shape.

Measure: F3 arithmetic classes on the kernel stage (`udiv7`, `sdiv4`, `mulh`, `addw`, `madd32`,
`satadd` × 2 ISAs). Acceptance: person requant (`rq_{orig,cand}.s`, A's scratch) with `--kernel`.
Status (2026-12-06): with `iteSimp` the 63-way split on `s` is gone. The saturation corner and
the `s ≤ 0` paths were one problem: the path's `sllw x (max s 0)` and the goal's product did not
share atoms, so `mulC` (which excludes `x = m = INT_MIN`) did not meet the path's literal.
`iteColl` makes them one atom. The rounding identity on the `p ≥ 0` path (the
original's truncating division of `p + 2^30` by `2^31` against the candidate's floor, its
`min` with `INT_MAX`, and the sign extension) is now decided (`some true`); the slowest
captured goals went from 188 s to 34 s and from 56 s to 8.5 s with the same verdicts.
`udiv7` needs `mulhu` facts (the high half of a 128-bit product); that is the next atom, with the
same shape of fact as `mul`.

Stopped (user, 2026-12-06 21:2x; goal-level hand proofs instead, docs/specification/equivalence.md
"Goals proved by hand"). Where it stands: with `--sext a0,a1,a2` and `--goal-rounds 6` the path
checker collects 7 goals (6 open paths: M < 0 with s > 0 and s ≤ 0, s = 0, the saturation
corner with s > 0, s < 0, s = 0; plus one goal undecided after 60 s) and accepts with them
assumed (`accept (checker)`). Each goal is proved by `goal_unfold; bv_decide` (53 s for all, the
product left to `bv_decide`), which serves native proofs only. For `--kernel` (and L4, which is
kernel-only), three standard-axiom facts on the product M of two sign-extended words were
proved (M ≥ −2^62 + 2^31; M ≤ 2^62 − 2^31 unless saturated; M = 2^62 when saturated), but with
these bounds the checker still leaves the simplest path open (s > 0, M < 0:
`srli(srai(M − c, 63), 33)` against the candidate's floor), so the rest needs either kernel
proofs of the 6 goals (case split on s, then `toInt` and `omega`) or extended-query facts for a
sign mask shifted right. L4 also needs the generator to pass `--lemmas` and to compare the ABI's
outputs, not all 31 registers (the two sides clobber different scratch registers).

### 8.6 ConvPerChannel against pair-dot: is 2:1 enough?

No. From `pair-dot-scalar.s` and `integrate-pair-dot.py` (A's person recheck directory):

* The original inner loop runs over the input depth once per output channel: one multiply and
  add per element.
* `nc_pair_dot` runs over the depth in chunks of 8, unrolled 8 times. Each 64-bit `ld` holds
  the weights of two channels. One `mul` and `add` accumulate both channels' sums, in the two
  32-bit halves of `a3`. ConvPerChannel' calls it once per pair of output channels.
* The alignment is unroll-and-jam: one candidate inner loop covers two consecutive runs of the
  original inner loop, 8 elements per iteration. That needs ratio 8:1 (8.2) and two runs of one
  loop fused (8.3 phase cuts). The outer channel loop is 2:1, which exists already.
* The arithmetic needs lane facts. `(x + 128)·(w0 + 2^32·w1)` must split into two lane sums,
  which needs the distributing `norm` (8.4). The lanes must not carry into each other, which
  follows from the bounds of 8-bit inputs times 32-bit weights over at most 256 elements (8.5,
  facts on the masks and quotients that extract a lane).
* The weights change layout: packed int64 words against the original int8 filter. The cut's
  memory relation has to relate the two tables (8.3 range relations, over the weights).

It is an acceptance test after 8.2–8.4, not a separate rule.

**Run on the person binaries (2026-12-06, agent I).** The int8 `ConvPerChannel` of
`person-orig.elf` (0x8d3e8, 0x79c bytes) against the same symbol in `person-pair-dot.elf`
(0x8d4a4, 0xc50 bytes), A's recheck directory. The pipeline stops before any alignment is tried:

1. `nocompiler equiv prove ELF:SYM ELF:SYM` fails in the CLI preflight
   (`cli.rs`: it reads each side with `read_to_string` to detect the target, so a linked ELF is
   "invalid-input: stream did not contain valid UTF-8"). `nocompiler-rel prove` has the same
   preflight. The proposer itself (`nocompiler-rel infer --left ELF:ENTRY:SIZE`) reads ELFs.
2. `nocompiler-rel infer` then rejects both sides: "built with the C extension (e_flags RVC)". The
   RV64 relational step has no compressed instructions, so no person function reaches the
   checker as linked.

   Fixed on rel/loop-infer: the preflight takes the target from the ELF's `e_machine` (1), and the
   `FILE.elf:SYMBOL` route of `equiv prove`, which had no RVC check and read compressed code as
   32-bit words, now refuses RVC with the same reason as the proposer (2). (2) stays a refusal
   until the relational step runs RV64Mixed with compressed decoding (C, rv64mixed/decode-ext);
   person cannot reach the alignment before that.
3. Past that (from the disassembly): the original has 30 backward-branch targets and 6 calls, the
   candidate 39 and 12 (the pointwise path is a second loop nest that calls `nc_pair_dot`). The
   Rust proposer stops at `ll.len() != lr.len()` ("loops differ", no candidate), and both
   proposers pair loops in address order. The loop that would need 8:1 + fused runs is inside
   the callee `nc_pair_dot`, so the alignment also crosses a call.

So the existing 2:1 alignment is never reached. As an acceptance test this needs, besides 8.2–8.4:
an RVC step (or a non-RVC build of both binaries), relational call handling for the inner call,
and loop pairing that is not by count and address order (8.3).

### 8.7 Two inference implementations (Rust and Lean)

Decision (user, 2026-12-06): both stay, selected with `--infer rust|lean` as for the typed
checker. Every extension in §8 goes into both. One may land first; the other is then recorded as
a remaining task in coord.md. The checker (`decArithWith`, the extended query, the case split)
is shared: whichever inference proposes the certificate, the same Lean check decides it.

| ISA | Rust inference | Lean inference | Remaining |
|---|---|---|---|
| RV64 | `infer.rs` (loop heads, samples, affine solve, alignments) | `Rel/Infer.lean` (`infer`, `withTable`; typed cut facts through `inferBlocks … uni`, `uniFor fnL fnR`) | — |
| AArch64 | `a64_infer.rs` (callees run as part of the function since §3.4 level 0) | `A64/Rel/Infer.lean`, `InferTyped.lean` | — |
| Thumb (Armv7-M) | `thumb_infer.rs` (`--infer rust`: mixed-width loop scan over the function and its callees, lifted samples, equalities only for 32-bit registers) | `Armv7em/Rel/Infer.lean` (H, the default) | typed cut facts in both (Thumb `checkU`/`equiv_of_sigU` are on main in `Armv7em/Rel/TypedView.lean`; the proposers do not use them yet); callees: collected (`bl`/`b.w`, `deploy.rs`) and in `DL`/`DR`, tail calls proved; `bl` + `pop {.., pc}` need the Thumb symbolic step (`Armv7em/Rel/Exec.lean`: a `push {.., lr}`/`pop {.., pc}` frame is not explored today, with or without a call) |

Status of the §8 items:

| Item | Rust | Lean |
|---|---|---|
| §3.4 level 0: callees run as part of the function (domain, sampler, loop scan) | RV64 `infer.rs`/`emu.rs`, A64 `a64_infer.rs`, Thumb `thumb_infer.rs` (example `examples/rel/thumb/tail_loop.s`) | RV64, A64 (`loopCands` over the whole domain), Thumb (H's `Infer.lean` over `DL`/`DR`) |
| user entry facts (`--pre`, `--range`) at every cut (untyped pairs) | RV64, A64 | RV64 (`inferBlocks` `pre`), A64 (`infer` `pre`) |
| acyclic backward branch is not a loop | RV64 `infer.rs`, A64 `a64_infer.rs` | RV64 `Rel/Infer.lean`, A64 `A64/Rel/Infer.lean` |
| 8.5 extended query, shift split | shared checker; the certificate tables built by `proveRef` (Lean); the Rust `tab_k` template uses `refCheck` | shared |
| 8.2 ratios from samples, exit alignment | built: latch cuts, `ratios` from visit counts, counter relations (RV64 `infer.rs`; A64 `a64_infer.rs` latch before `b.cond`) | built: `withLatches`, `loopRatios` + `endsAlign`, `scaledFact` (RV64 `Rel/Infer.lean`, A64 `A64/Rel/Infer.lean`) |
| 8.3 phase cuts, range memory relations | not buildable as proposer work: needs a checker extension (fold term or self-composed product, see §8.3) | same |
| 8.4 degree-2 candidates (`invOf`), distributing `norm` (shared) | built: `fit` degree-2 relations, hoisted argument polynomials in registers | built: `prodFact` (counter × argument register) in RV64 and A64 `invOf`; argument × argument needs nothing, as a hoisted `a·a + 1` is the same term in every symbolic sample. `norm` is shared |

Division of the remaining work (coord.md, 2026-12-06): I takes 8.2–8.4 in both proposers and the
parity test. G takes the A64 Rust proposer with callees (done) and the Thumb Rust proposer (done; the Lean
one is H's, on main).

**Parity test.** As with the typed checker's corpus, there should be a test that runs both
inferences on the same pairs. It compares the outcome (proved / rejected, and the check's
verdict on each certificate), not the certificate text, because the proposers may pick
different cuts. It also records where the certificates differ: cut points, ratios, invariants.
Pairs: the RV64 and A64 rows of `subset-small.txt` and the F3 loop pairs (`c1-loops-*`). The
place is `crates/nocompiler-rel/tests/`, next to `relcert.sh`. A mismatch in outcome is a
failure, and a difference in certificates is reported.

### 8.8 Order

1. 8.5: the kernel route for non-linear arithmetic (built; requant acceptance pending).
2. 8.2 (ratios from samples, exit alignment): built (rel/loop-infer). ConvPerChannel needs more
   than 2:1 (8.6), and its RVC sides wait for RV64Mixed in the relational step.
3. 8.4 (degree-2 candidates, distributing `norm`): built (rel/loop-infer), both proposers; `gauss`
   open (`ite` closed form).
4. 8.3 (phase cuts, range memory relations): blocked on a checker extension (fold term or
   self-composed product, G's decision). `loopspill` needed no phase cut and is proved on both
   ISAs.

Each step reports the F3 class counts before and after (native and kernel), `subset-small`
unchanged, and the labelled negatives rejected.
