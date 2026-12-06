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
| view of a point type (`TyView`, width) | `A64.Rel.tyView`, 64 | `Rel.styView`, 64 | `Armv7em.Rel.tyView`, 32 |
| view at a pc | `A64.Rel.viewAt` | (`Rel.uniCheck`, cut pcs) | `Armv7em.Rel.viewAt` |
| the view holds at reachable states (`Gen.PointsHold`) | `A64.Rel.points_of_typed` (from `reach_at`) | `Rel.reach_inv` + `styView_holds` | open (see below) |

Shared: `TyView.entails` and its soundness (one Presburger query), `Gen.viewCheck`/`Gen.uniOkG`
(each cut's unary facts against the views at its two pcs), `Gen.uniFromG_of_points` (the
cut-facts premise from both sides' `PointsHold`), `Gen.checkWithU` and its soundness.

* `TyView.width`: `int(e)` is `e` modulo `2^width`. Thumb-2 registers are 32-bit and held
  zero-extended by the relational checker, so the Thumb view has width 32.
* RV64's runtime path (`Rel.check`/`checkV` with `Cut.uniFacts`, `Cert.uniOkWith`) is unchanged;
  its entailment `styEntails` is now the shared query on `styView`, the same query as before.
* Thumb-2: `checkU`/`checkUV` and their soundness under `PreU` (the certificate's entry facts and
  `Gen.UniFromG`) are in `Armv7em/Rel/TypedView.lean`. Discharging `UniFromG` needs the per-pc
  invariant at reachable states, which `point_sound` (stated with `Core.Reach`) does not expose;
  for leaf functions it is a one-step lemma from the same case split (open; coord.md).
* The adapters are meant to disappear when the typed checkers share one point type and point
  invariant (D, docs/isa/typed-shared.md): `view` becomes that type's view and `PointsHold` its
  invariant; nothing downstream changes.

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
entailed by the type and checked by `styEntails`. Milestone 3 adds candidate generation at load
pcs and, if `styHyps` lacks it, the in-capability fact of the access (it is part of what the
typed checker proved at that pc; `styHyps` currently encodes separation and bounds of held
capabilities, not the access's own containment).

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

Calls through `Core.CallProof` contracts (`CallContract.Holds`, `CallTarget.call`,
`callOfHolds`, owned by D and A): a call step whose callee is typed contributes its signature's
`out` facts to the assume table at the return pc. Relational summaries (`f(x) = F(x)`) are A's
`R_in ⇒ R_out` contracts; not started here before those land.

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
| 2b | typed connection RV64 (table form of `uni_sound`); A64 `PtInv` + `styEntails` for `A64.Ty` (new file `A64/Rel/TypedInv.lean`, read-only use of `A64/Sound/*`) | new files | — | G; E informed |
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
