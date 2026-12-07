# Whole-program replacement: definitions and interface (P0)

Status: design, revised after the external review of 2026-12-06 (conditional approval). The
first PR proves the abstract composition theorem and the adapter from the existing checkers in
Lean (§3, §4). Everything else here is the plan, kept short on purpose.

**Question.** Two programs differ in one or more replaced regions. Do they behave the same?
- The *original* runs image `WL`; the *candidate* runs `WR`.
- Outside the regions, `WR` has the same instructions at the same addresses
  (layout-preserving).
- Inside, each region has new code, which may call *added helpers* in an added executable
  region.

**Principle.** Reuse Core (`Run`, `Steps`, `Reach`/`Exec`, `ReachP`/`ExecP`, `PartialEquiv`,
`transportEquiv`, `CommonReach`, `CallProof`) and add a definition only when none fits. P0 is
not a new verification framework.

## 1. Existing definitions used

| Definition | File | Used as |
|---|---|---|
| `Run step inD s s'`, `Run.N` | Core/Equiv.lean | finished runs, in every relation |
| `Steps step inD s s'` | Core/Equiv.lean | reachable states, prefixes |
| `Reach`, `Exec` | Core/Reach.lean | totality of a side or region |
| `PartialEquiv` (∀∀), `equiv_of_exec` | Core/Equiv.lean | partial equivalence; the two-state form is `PartialEquiv` with `enterL := id`, `enterR := fun _ => r0`, `pre := (· = l0)` |
| `transportEquiv` | Core/Equiv.lean | common-entry checker statements to related entries |
| `CommonReach` | Core/Composition.lean | the exact-state case of §3 |
| `CallTarget`, `checkedCall*` | Core/CallProof.lean | unary callee composition |
| `equiv_of_typed_leftZ`, `ObsFrom`, `ZoneEntry` | Rel/Point.lean, Rel/Sound.lean, Rel/Main.lean | RV64 region theorem consumed by the adapter (§4) |
| `checkWith_sound_fromEntries`, `FinalFrom`, `Mach`, `Isa`, `Sym` | Rel/Gen/*.lean | the ISA-generic region theorem (adapter planned) |
| `IsaLowering`, `MOp` access events | Shared/MOp.lean | the common meaning of accesses (§6) |
| `Linux.Input`, `Layout`, `*.initial` | Deployment/*.lean | L4 entry states (§9) |

## 2. Behavioural relations (Core/Refine.lean)

```lean
def PartialRefine (obs) (l0 r0)   := ∀ r, Run stepR inR r0 r → ∃ l, Run stepL inL l0 l ∧ obs l r
def TermPres (l0 r0)              := Exec stepL inL ⊤ l0 → Exec stepR inR ⊤ r0
def TotalRefine (obs) (l0 r0)     := PartialRefine obs l0 r0 ∧ TermPres l0 r0          -- unconditional
def CondTotalRefine (obs) (l0 r0) := Exec stepL inL ⊤ l0 → Exec stepR inR (fun r => ∃ l, Run stepL inL l0 l ∧ obs l r) r0
def Det step inD                  := ∀ s a b, inD s → step s a → step s b → a = b
```

`CondTotalRefine` is **conditional on the original's termination**; its name says so.
- If the original diverges it holds vacuously: an original that loops and a candidate that
  exits with 42 (or faults) satisfy it (`RelTests/ReplaceCore`: `loop42_cond`).
- `TotalRefine` (= `PartialRefine ∧ TermPres`) forbids that (`loop42_not_total`).
- `CondTotalRefine.totalRefine`: with the original's `Exec` as an explicit hypothesis, the
  conditional form gives `TotalRefine`. Every public theorem concluding `TotalRefine` states
  the original's totality (`RelSim.totalRefine`).

Relation to the existing `PartialEquiv` and the paper's functional equivalence (`PartialEquiv`
with both sides total, `equiv_of_exec`):
- `PartialEquiv.partialRefine`: `PartialEquiv` + total original ⇒ `PartialRefine` per entry.
- `PartialEquiv.of_partialRefine`: `PartialRefine` per entry + `Det` original ⇒ `PartialEquiv`.
- `totalRefine_iff_funEquiv`: for a deterministic original, total on `pre`, `TotalRefine` at
  every entry ⇔ `PartialEquiv ∧` the candidate total on `pre`. That is when the two coincide.

Proved lemmas:
- `Run.det`, `Run.exec`, `Run.append`, `Run.single`.
- `Run.N.split`: a counted run splits at the first state outside a sub-domain.
- `CondTotalRefine.of_runs` (under `Det` on the candidate), `.termPres`, `.totalRefine`;
  `TotalRefine.condTotalRefine`.

Not defined now:
- `TotalEquiv`. Under general non-determinism it can hold vacuously.
- `TraceRefine` / `TraceEquiv`: §8.
- `MemSafe` / `FaultFree`: §6.

## 3. Relational composition (Core/RelComposition.lean)

The Core theorem takes an arbitrary invariant `Inv : σ → σ → Prop`. Agreement relations
(§5) are one concrete choice made by the context checker, not part of Core.

```lean
structure RelSim (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop) (Inv obs : σ → σ → Prop) : Prop where
  dom   : ∀ l r, Inv l r → (inL l ↔ inR r)
  final : ∀ l r, Inv l r → ¬ inL l → obs l r
  seg   : ∀ l r, Inv l r → inL l → ∃ DL DR : σ → Prop, DL l ∧ (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
            ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv l' r'
theorem RelSim.match_finished_run : RelSim … → Inv l0 r0 → Run stepL inL l0 l → ∃ r, Run stepR inR r0 r ∧ obs l r
theorem RelSim.condTotalRefine    : RelSim … → Det stepR inR → Inv l0 r0 → CondTotalRefine … obs l0 r0
theorem RelSim.totalRefine        : RelSim … → Det stepR inR → Inv l0 r0 → Exec stepL inL ⊤ l0 → TotalRefine … obs l0 r0
```

`seg` intentionally does not require `DR r`: a right segment may take zero steps (deleted
code). The induction is on the left run's length, which `DL l` makes the left segment decrease.
Do not symmetrize it.

How this answers the review:

**Pieces are segments.** A *segment* is a run inside a sub-domain `DL` that contains the
current state: one shared instruction, or a whole replaced region.
- Non-emptiness comes from `DL l`: a finished run from a state inside `DL` takes at least one
  step. It does not come from `l ≠ l'`.
- Soundness of a piece needs no separate `pieceL_run`: a segment is a `Run` of the same step
  relation in a smaller domain, and `Run.append` glues it into the run in `inL`.

**Completeness ("cover") is a theorem, not a field.**
- `Run.N.split` cuts every left run at the first state outside the segment's domain.
- The rest is a strictly shorter left run, from a state back in `Inv`.
- So no path can escape the certificate. That includes region→region, a shared helper, and an
  unexpected exit: all are states where `Inv` must hold again, or `seg` must provide a
  segment.

**No `progress` field.** The right side's progress is the existence of the matching right run
in `seg`.

**One replacement framework.** `RelSim.ofCommonReach`: the existing exact-state composition
`CommonReach` (shared steps and exact-state replacements, any step counts) is a `RelSim` with
`Inv l r := l = r ∧ CommonReach … l` and `obs l r := l = r ∧ Q l`; a replacement's segment is
"before its exit state" (`Before`). `RelSim` adds what `CommonReach` cannot express: non-equal
states at segment boundaries. `RelSim.ofShared` is the shared-steps-only special case.

The region theorem enters through one interface:

```lean
structure RegionContract (σ) where
  Rin  : σ → σ → Prop
  Rout : σ → σ → σ → σ → Prop
def RegionRefines stepL stepR inL inR (c : RegionContract σ) : Prop :=
  ∀ s t, c.Rin s t → PartialEquiv stepL inL stepR inR (fun _ => s) (fun _ => t) (fun _ => True) (fun _ => c.Rout s t) ∧
                      TermPres stepL stepR inL inR s t
```

It reuses the existing definitions: the first part is `PartialEquiv` with the two entries fixed,
the second `TermPres`.

`RegionRefines.matchRun` turns it into the matching that `seg` needs, given the original
region's totality, which comes from its typed certificate.

## 4. Checker adapters (Rel/ReplaceAdapter.lean)

`regionRefines_of_typedZ`:
- **Hypotheses:** exactly the certificates of `equiv_of_typed_leftZ`:
  - typed checks of both functions;
  - `checkV`, `TableOk`;
  - `sigPreOk2`, `uniOkWith`, `sigWeaker`, `memFree`.
- **Contract** (`typedZContract`): both entries, the left precondition, and `ZoneEntry` on the
  way in; `ObsFrom` on the way out.
- **Proof route:**
  - the partial part comes from the rel theorem;
  - the candidate's totality comes from `Fn.check_sound_leaf` (typed);
  - it is moved to the permission-free step by `Step.restrict` (`exec_top`);
  - RV64's `Run` becomes `Core.Run` by `run_iff_core`.
- No checker-internal format appears.
- Kept minimal (leaf regions: `callees = []`, `¬ isPartial`, `memFree`); RV64 only. AArch64 and
  Thumb-2 reuse one ISA-generic adapter on the `Rel.Gen` soundness theorems
  (`Rel/ReplaceGen.lean`), not copies.
- The ISA-generic adapter is `Rel.Gen.regionRefines_of_gen` (`Rel/ReplaceGen.lean`).
  - The partial part is `checkWith_sound_split`, with a right entry state of its own (`SplitEntry`).
  - The termination part is the candidate's totality under a precondition `PreR` (`totR`). `Rel.Gen`
    proves nothing about termination.
  - Each ISA supplies only `totR` from its typed theorem. For AArch64 this is
    `Rel/ReplaceGenA64.lean`: `exec_mach` (typed `Exec` under a permission → the generic machine
    via `step_top` / `step_restrict`) and `regionRefines_of_checkV`.
  - Test: `RelTests/ReplaceGenA64Dbl` (`examples/rel/a64/replace_dbl_{l,r}.s`, generated certificates).

Tests:
- `RelTests/ReplaceAdapter.lean` is the positive adapter test: the checked pair
  `examples/rel/zone_{l,r}.s` (spill slot moved), as `RegionRefines`.
- `RelTests/ReplaceCore.lean` is the toy-machine test:
  - positive: the candidate region uses a different number of steps and a different scratch
    register; `RelSim`, `CondTotalRefine`, and `TotalRefine` from the total original hold;
  - semantic negatives: a wrong result, a non-terminating candidate, a faulting (stuck)
    candidate, and a clobbered register read later. Each is proved to violate
    `CondTotalRefine`; by `no_sim`, no `RelSim` relates its entries;
  - truth table: diverging original vs candidate returning 42.
- `RelTests/ReplaceRV64Facts`, `ReplaceRV64`, `ReplaceRV64Total` is the RV64 integration test
  (`examples/rel/replace_loop_{l,r}.s`): `main` calls `f` and `g` twice in a loop, and both
  regions are replaced (`f`: `slli` → `add`; `g`: one `addi` → two).
  - The chain: the regions' existing typed + rel certificates (`RelTests/ReplaceLoop`, generated by
    `nocompiler-rel prove --kernel`), then `regionRefines_of_typedZ`, then `RegionRefines.matchRun`
    segments plus one-step shared segments in `main` (`sim : RelSim`), then the original's
    totality (`left_total`), then `replace_loop : TotalRefine`.
  - `Inv` is agreement on every location except the hidden `regs 0`, plus left-side facts
    (aligned `sp`, the return address at each region entry).
  - Closed facts about the code are `decide +kernel` on Bool checks or small `Word`s.
  - The test runs no `simp` on concrete states (with the full simp set, `simpa` on a goal of
    the form `(t.setPc _).reg 9 = … + (0xfff#12).signExtend 64` exceeded 8 GB); post-states are
    named with `generalize` and described by generic lemmas.

## 5. State relations for the context checker (Rel/ReplaceCongr.lean, Rel/ReplaceCtx.lean)

The first context checker (CtxOk, from the archived walker) uses agreement on locations plus
per-side invariants:
- **Locations:** pc, registers, flags (NZCV), FP/vector registers, ITSTATE, memory bytes
  outside zones, trace, exit.
- **Per-side invariants:** `Mach.xinit`, as checked by `Isa.cutOk`, e.g. `ITSTATE = 0`; and the
  Thumb bit as `Mach.retOk`.

Notes:
- This is a concrete relation. Relations such as `r_L = 2·r_R + 1` stay expressible, because
  Core takes any `Inv`.
- "Agreement on every location" is not "equal states" unless an extensionality lemma is
  proved per ISA. Where equality is needed, the doc says which one.

Instruction congruence:
- It is **not** computed from syntax: addresses depend on run-time values, and there are
  conditional execution, partial writes and mixed-width stores.
- Shape, proved once:
  `AgreeOn S sL sR ∧ ValidFootprint W i sL sR ⇒ AgreeOn S' tL tR`.
- The footprint `W` is a conservative static footprint built from the access ranges the typed
  checker proved.
- RV64 and AArch64 get no large separate congruence proofs before the shared `MOp` form. Any
  interim adapter is minimal.
- Coordinated with D (coord.md).

Implemented (shared `MOp` form, every ISA with an `IsaLowering`):
- `Rel/ReplaceCongr.lean`: `MAgree V F Z` (registers, flags, pc, ISA-local state, memory outside
  `Z`); `postList` computes the agreeing set after an instruction (Bool); `run_congr`: same
  access trace and related outcomes, given the run loads no byte of `Z` (`MissesRd`, a run-time
  premise discharged from a static bound).
- `Rel/ReplaceCtx.lean`: `Ctx.Cert` (covered pcs `cov` as a function, agreeing set per pc,
  region entries, domains); `Ctx.rowOk` (Bool: same instruction on both sides, `postList`,
  static successors `succList` valid and `agr q ⊆ a`); `Ctx.RowsOk` (every covered pc passes);
  `Ctx.relSim`: a `RelSim` for `Ctx.Inv`, hypotheses `hmiss`, `hG` (left invariant) and `hreg`
  (region segments, from `RegionRefines` later). Small tables: `Ctx.ctxOk` over a list of pcs.
  Declared returns (`Cert.ret`, `Cert.out`): a covered pc whose instruction has a dynamic target
  (`ret`, `bx lr`) passes when its post set covers `out`; `relSim`'s `hret` (from a left
  invariant: the target is the entry return address) says the target leaves both programs and its
  agreeing set is within `out`.
  Declared target sets (`Cert.jt`): a dynamic jump or call whose possible targets are listed
  passes when every listed target is a valid point whose agreeing set the post set covers;
  `relSim`'s `hjt` (from a left invariant, or later a value analysis) says the actual target is
  listed. Test: `RelTests/CtxScale/Jt`.
  Opaque destinations (`Cert.ar`): `opaque x ds srcs` adds `ds` to the agreeing set when
  `ds.length ≤ ar x`; `relSim`'s `har` (per ISA, once: `opSem x` gives at least `ar x` results)
  makes it sound. Default `ar = 0` (destinations agree only if they did before). Needed for RV64's
  opaque register writes (32-bit forms, rotates, Zbb). Test: `RelTests/CtxScale/Arity`.
  Known left values (`Cert.kv`): register values the left program holds at a pc, e.g. the return
  address in `ra`/`lr` at a region entry. Each row proves the values of its successors from its
  own by a forward analysis of the lowered instruction (`kvList`: a write of a pc-relative constant
  while the pc is known adds a value, every other write removes it; `run_kv`). `Ctx.Inv` carries
  them (`Pt`: valid point and known values, for a running left state; a state stopped inside a
  region, e.g. by an exit, needs neither).
  Known value sets (`Cert.kvIn`, default none): a register holds one of several values at a pc,
  e.g. `ra` at the entry of a region called from several sites. Each predecessor row shows that
  its exact known value is one of them (`kinSub`). On RV64 the table gives the set as `ras`;
  `regionFitsZ` checks every address in it (`raAt`). Test: `RelTests/ReplaceTwoCtx`, where `f` is
  called from two sites. Negatives: a set missing a call site, a single known value, no value,
  and a value inside the region.
  Any step relation (`Ctx.relSimOn`): the `RelSim` holds for step relations that are the lowered
  machine's at covered pcs (`hsL`, `hsR`), e.g. RV64's `Step`, whose `ecall` steps through the
  system-call model, which the covered code does not contain. `Ctx.relSim` is the instance with
  the lowered machine itself.
- Real-ISA instances, all through the same check and theorem:
  - Thumb-2 (`Armv7em.Lower.isa`), `RelTests/ReplaceCtxThumb`. On Thumb the flags and the scratch
    register must agree (the IT decision). The IT-skip path makes a destination agree only if it
    agreed before; a known `itState = 0` would sharpen this.
  - AArch64 (`A64.Lower.isa`), `RelTests/ReplaceCtxA64`: the shared code as a `RelSim` by
    `decide`; a `bl` to a region entry with the return address in `lr` (`kv`); negatives.
    AArch64's view keeps the vector registers, FPSR and the environment in the ISA-local state,
    which therefore agrees in full.
  - RV64 (`RV64.Lower.isa`), `Rel/ReplaceCtxRV64` (below).
- `Rel/ReplaceCtxSeg.lean` (large programs): the table as a search tree of segments (`STree`),
  each a separate constant with its rows (`ITree`, O(log n) lookup) and its own code maps. One
  `decide` per segment (`segOk`, `codeOk`); `rowsOk_of_segsB` assembles `RowsOk` from the
  per-segment theorems without evaluating anything over the whole program.
  - Why: `ctxOk` over a list is O(n²) in the kernel (list search in `okPt`, array-literal
    indexing). Measured: 256 pcs 5.6 s / 1.8 GB.
  - Segmented, on a 32-bit toy lowering (RelTests/CtxScale, generator
    scripts/ctx-scale/genseg.py):
    - 1 × 1024 rows: 7.9 s, 1.8 GB;
    - 4 × 1024: 33 s, 2.0 GB;
    - 16 × 1024 with code agreement and `RelSim`: 186 s, 2.56 GB.
  - Linear in time, memory bounded per module.
  - 300k rows, run (293 × 1024 = 300,032 rows, 19 check modules of 16 segments,
    scripts/ctx-scale/genmod.py and runmod.sh, one lean process at a time):
    - segment definitions: 12 s / 1.16 GB per module;
    - each check module: about 205 s / 2.27 GB, flat from the first to the last;
    - the assembly into `RowsOk` and `RelSim`: 0.5 s / 0.57 GB;
    - 66 min in all; standard axioms.
  - Not yet done: sharing the lookups inside one row (a third of the time).

RV64 (`Rel/ReplaceCtxRV64.lean`, on `RV64.Lower.isa`; the interim RV64-only congruence and
table of the archived walker are deleted):
- Machine: RV64's `Step c Perm.top` is the lowered machine at every pc that is not `ecall`
  (`step_iff`), so `Ctx.relSimOn` applies to `Step`; `inDom D` is `Ctx.inX (dom D) live`.
- Table (`CtxCert`): covered pcs, agreeing registers per pc, the known `ra` at region entries
  (the shared `kv`), entries, domains. `ctxOk` = the shared `Ctx.ctxOk` and two RV64 facts of the
  covered code (`codeOk`: every `ecall` meets the syscall rule below; every `jalr` is a declared
  `ret`, `jalr x0, 0(ra)`).
- `J` comes from the original's typed certificate: `Typed.Fn.PtInv` (Rel/TypedInv.lean; derived
  from `Fn.runStep`, no change to Typed/Sound), a pending call of a region, or finished.
  - `mainOk` (Bool) checks `main`'s typed record, its return points (`keepsAt`: `ra` holds the
    entry `ra`), and its callees (exactly the regions and the unchanged callees).
  - `wholeRefine`: `TotalRefine` from these Bools, the original's totality from `Fn.check_sound`;
    the results related by the shared `Ctx.Inv`.
  - Test: `RelTests/ReplaceMainCtx` (`examples/rel/replace_main_{l,r}.s`), the L4 example
    `RelTests/L4Main` on it. Negatives (shared rows and `mainOk`): `RelTests/ReplaceMainCtxNegative`.
- Regions (`regionSegZ`): a replaced leaf function's typed and rel certificates; the region's
  `ObsFrom` gives the agreement after it; the `x0` slot of the view is kept by every step
  (`step_regs0`, from the lowering: `exec_aux`). Several regions: `rs`, one entry each.
- Added helpers (`mainOk … add`, `regionChecks … add`):
  - The candidate function of a region may call **added helpers** `add`, which are functions of
    the candidate only, placed in free space.
  - Its right domain is `regionDR fR add` (`fR.domIn` of the helpers' environment): its code plus
    the helpers' domains.
  - `fR` and the helpers must be a closed typed program of the candidate (`Prog.check cR []
    (add ++ [fR])`). Theorem D gives the right side's totality on `regionDR`.
  - The relational certificate is checked on `regionDR`, so the symbolic executor follows the
    calls into the helpers. That executor is the functional account of a helper (§9, symbolic
    inlining).
  - Unary cut facts are allowed on the left only, or on both sides for a leaf candidate.
  - `regionRefines_of_typedZH` is the adapter, and `regionFitsZ` requires `regionDR ⊆ C.domR`
    with the return address outside it.
  - Test: `RelTests/ReplaceHelperCtx` (`examples/rel/replace_helper_{l,r}.s`), where the candidate
    `f` saves `ra` in the dead zone and calls `h`. Negatives:
    - an undeclared helper;
    - a domain without the helper;
    - a different helper;
    - no zone.
  - The certificate generator (`nocompiler-rel prove`) speaks of one function's range. The test's
    certificate comes from a copy where `h` is a local label inside `f`, which gives the same image
    and the same domain membership.
- Syscalls in the shared code (`codeOk`, `Ctx.relSimOn`'s `hand`/`hsys`):
  - `ecall` lowers to the `.sys` handoff, so `Ctx.relSimOn` takes the handoff pcs (`hand`)
    apart: there the two programs take one kernel step each (`hsys`) instead of a lowered row.
  - An `ecall` at a covered pc is admitted when every register agrees there, the next pc is a
    valid point, and no `ra` is known at it. `mainOk` adds: no stack zone if the shared code has an
    `ecall` (`N = 0`: the states are then equal, so the candidate can take the same kernel step),
    and no `ecall` in a region's right domain (`noEcallDomB`).
  - The machine is a parameter (`Mach`: a sub-relation of `stepOf` that is exact off `ecall`,
    the same at equal `ecall` pcs, and total where `stepOf` is). `wholeRefine` keeps
    `stepOf` (with its `Det` hypothesis, which fails once the candidate has an `ecall`);
    `wholeRefineE E` is the statement on the fixed-environment machine `stepE E` (§7), with no
    `Det` hypothesis.
  - Test: `RelTests/ReplaceSysCtx` (`examples/rel/replace_sys_{l,r}.s`: `main` calls `f`, then
    exits with its result). Negatives: a register not agreeing at the `ecall`, a known `ra` after
    it, a stack zone, an `ecall` in the candidate's region.
- Unchanged callees (`sameFits`): typed, no calls, the same code on both sides; from equal states
  (every register agreeing, no zone: `eq_of_agree`) one run is the other's (`sameRun`). Test:
  `RelTests/ReplaceCalleeCtx`.
- Stack zones: `mainOk A N`: every call of `main` at typed depth `A`; with `N > 0`, every load of
  `main` from `sp` with a nonnegative offset at depth ≤ `A` (`loadsB`, giving `hmiss` on the
  lowered run's events), no unchanged callee, region certificates with entry and result zone `N`
  (`regionFitsZ`), the regions' stacks inside `main`'s. The dead zone is `deadZ A N s0`, the `N`
  bytes below `main`'s frame; the final states agree outside it. Test: `RelTests/ReplaceZoneCtx`
  (a candidate spilling below the caller's `sp`). Negatives: a load of `main` into the zone, a
  region certificate without the zone, an undeclared zone.

Caller-saved registers:
- They need not be ABI-preserved. The context checker proves the caller does not read them
  after the call.
- Compiler ABI conformance is never assumed.
- Region preconditions are not determined by the ABI: stack arguments, globals, TLS, FP mode,
  footprint and struct returns are part of `Rin`.

Relational call contracts (`Core/RelCall.lean`; one call model, agreed with D in coord.md 04:54):
- `RelContract T`: a `CallContract` shape per side (`Core.CallProof`; `Holds` from the ISA's ABI
  facts, M7), `Rin` on the entries, `Rout` on entries and exits.
- `RelContract.Refines`: `RegionRefines` of the two callees under their delegated permissions.
- `RelContract.seg`: inside the callers (permissions ≥ loans), every finished left run through
  the callee is matched with `Rout`, given the left callee's totality.
- `RelSim.ofCalls`: the one composition theorem. Every related running pair either takes its own
  segment or is at a callee entry with a met contract (`AtCall`); then the two programs are a
  `RelSim`.
- RV64 regions are instances (`Rel/ReplaceCtxRV64`, on `rv64Target` of `Rel/CallProof`):
  - `regionK`: on each side the call shape (the entry, the known return address, the region's
    domain, the whole permission, no stack bytes delegated) and the region's typed/rel contract
    (`typedZContractC`: typed entries on both domains, `ObsFrom` at the exits).
  - `regionK_refines`: the region's checks give `RelContract.Refines`.
  - `holds_entry`: the shape holds at a region entry (the `Entry` facts and the known `ra`).
  - `regionSegZ` takes the region's segment from `RelContract.seg`.
  - The unchanged callees of `main` (`sameRun`) are not yet an instance. They run under the
    machine of `wholeSim` (`Mach`, which may be `stepE E`), and `RelContract` is stated on
    `Step c P`.
- Calls from a replaced region into unchanged functions (`regionChecks … add sh`):
  - The left function may call functions `sh` of the original: `sh ++ [fL]` is a closed typed
    program of the original (Theorem D gives the left side's totality on `regionDL fL sh`, its
    code and its callees' domains). Such a region has no unary cut facts (`X.noUni`).
  - The candidate's function calls the same functions through `add` (typed on the candidate,
    `regionDR fR add`).
  - The relational certificate is checked on `regionDL` and `regionDR`, so the symbolic executor
    follows the calls on both sides. The callee's code need not be equal on the two sides: what is
    checked is the relation of the two whole runs.
  - `regionRefines_of_typedC` (Rel/ReplaceAdapter) is the adapter. `regionFitsZ` requires
    `regionDL ⊆ C.domL` and `regionDR ⊆ C.domR` with the return address outside both. `main`'s
    call sites avoid `regionDL` (`awayDB`).
  - Test: `RelTests/ReplaceCallCtx` (`examples/rel/replace_call_{l,r}.s`: `f` saves `ra`, calls
    `g`, doubles the result). Negatives:
    - `g` undeclared on the left;
    - `g` undeclared on the right;
    - a different `g` in the candidate;
    - the original's domain without `g`.
  - The proposer (`nocompiler-rel prove`) explores one function's range on RV64. The test's
    certificate comes from copies where `g` is a local label inside `f`, with the same images.
  - This inlines the callee symbolically, once per call. A callee called many times, or one with
    loops the checker cannot align, would need a call summary in the checker (an unchanged callee
    run from agreeing states, except for the return address) instead.

Untyped shared code (`Rel/ReplaceUntypedRV64`; M4 (c), the shape of person: a static binary
whose code outside the region has no typed certificate):
- Table `CtxCertU`: `CtxCert` plus `jt`, the declared targets of the shared code's dynamic jumps
  (`Cert.jt`). There are no declared returns. `ctxOkU` is the shared `Ctx.ctxOk` plus the
  `ecall` rule of `codeOk`.
- `mainOkU`: no covered pc is a region entry; each region passes `regionChecks` and `regionFitsC`
  with stack zone `0` and has no `ecall` in its right domain; the start pc is a valid point with
  no known `ra`. The memories agree everywhere (`Z = ∅`).
- The left invariant is reachability from `s0` (`Reached`: `Core.Steps` of the original inside
  its domain). What the typed `main` gave in `wholeRefine` is now a hypothesis about the
  original's reachable states:
  - H-total (`htot`): the original's run terminates;
  - H-entry (`EntryHyp`): at a reached region entry, `sp` is 16-aligned and the region's
    signature precondition holds;
  - H-jt (`JtHyp`): a reached dynamic jump, where the row's known register values hold, lands
    in its declared targets. The left invariant `ReachedK` carries those values (shown by the
    rows with `Ctx.kv_step`). `jtHyp_of_known` discharges H-jt by the Bool check `jtKnownB`: each
    `jt` pc is `jalr rd, off(ra)` with a known `ra` (e.g. after `auipc ra` of a call pair) and its
    target set is the computed one.
- `wholeRefineUM` (any `Mach M`) and `wholeRefineUE` (fixed environment `E`): `TotalRefine`
  from `ctxOkU`, `mainOkU`, the region tables and these hypotheses.
- These are program properties of the original, not derived from certificates. By §10 such a
  statement is conditional and is not a public theorem until they are discharged.
- Dynamic jumps without target sets (`CtxCertU.dyns`): a `jalr` pc that is not covered but is a
  table entry where every register agrees (`dynOkB`), taken one step at a time. The two sides
  take the same instruction on states equal outside `Z`. Where it lands is the hypothesis H-dyn
  (`DynHyp`): a valid point with no claimed `ra`, i.e. control-flow integrity of the shared
  code's returns and indirect jumps. This avoids enumerating `jt` sets (person: about 2600
  `jalr`).
- In-place replacement (`wholeSimZ`, `wholeRefineZM`/`ZE`): the two images differ in the
  replaced code bytes (`Deployment/InPlace`: `coupled_inplace`), so the memories agree outside a
  zone `Z` (`InvZ`). Three more hypotheses, each trivial for `Z = ∅` (`wholeRefineUM` is the
  case `Z = ∅`):
  - H-miss (`MissHyp`): no load of the shared code at a reached state, where the rows' known
    values hold, reads `Z`.
    - `CtxCert.kvx` lists further registers with a known left value at a pc. One example is the
      base of a PC-relative load after its `auipc`. The rows check these values like `ra`, and
      `noRa` (nothing claimed at a landing point) covers them too.
    - `loadMissB zb` discharges a load whose base register is known (`knownReg`), when every byte
      it reads is outside the Bool zone `zb`.
    - `missHyp_of_known` leaves the hypothesis `MissHypRest` for the other loads only.
      `missHyp_of_all` covers the case where every covered load is discharged.
    - Frame loads (`sp`-relative): `missHyp_of_sp` reduces them to one hypothesis, H-sp
      (`CallSpHyp`): at the reached shared states, `sp` lies in `[slo, shi)`. A Bool check per load
      (`spLoadB`, without wrap-around) shows that the bytes read miss the zone `[zlo, zhi)` for
      every such `sp`. `loadMissSB` combines it with `loadMissB`.
  - H-fp (`FpHyp`): at a reached region entry, the candidate's permission reads no byte of `Z`.
    It is discharged by `noFpB` when the candidate has no entry capability and no stack frame
    (`fpHyp_of_noFp`).
  - H-sys (`SysHyp`): the environment answers alike two requests that differ only in `Z`. It is
    discharged by `sysHyp_of_noEcall` when the shared code has no `ecall`.
  - A region runs its certificate from the left state itself, and the candidate's run moves to
    the right state by a step congruence modulo `Z` (`Rel/ReplaceCongrRV64`: `step_congrZ`,
    `run_congrZ`). The congruence comes from the lowering's `Lowered.exec_congr` with every
    register agreeing (`post_all`), along the candidate's typed `Exec`.
- From the Linux handoff (`Rel/ReplaceInPlaceRV64`): `agz_inplace` turns `coupled_inplace` into
  `AgZ` on the replaced code bytes `[lo, hi)` (`codeZone`). `refine_inplace` then gives
  `TotalRefine` from the left process's initial state to the right one's. Test
  `RelTests/L4InPlace` (docs/deployment/coupled.md).
- Test: `RelTests/ReplaceUntypedCtx` (the binaries of `ReplaceTwoCtx`, with `main` treated as
  untyped and its `ret` a declared jump to `0x10000`; `replace_inplace`: `Z` is `f`'s code
  bytes; `replace_dyn`: the `ret` in `dyns`; `replace_known_call`: a call through
  `auipc ra, 0; jalr ra, 20(ra)`, H-jt discharged by `jtKnownB`; `replace_known_load`: `auipc a5, 0; ld a4, 4(a5)`, H-miss
  discharged by `loadMissB`). Negatives:
  - no target declared;
  - a target inside the region;
  - a missing call site in `ras`;
  - a start pc that is not a valid point;
  - a declared dynamic jump that is not a `jalr`;
  - a dynamic jump that is also covered;
  - a wrong known `ra` at the call's `jalr`;
  - a target set other than the computed target;
  - no known `ra`;
  - a known-base load that meets the zone;
  - a load with no known base;
  - a wrong known base;
  - a value claimed at a region's return site.

## 6. Safety

Implemented (`Rel/ReplaceSafe.lean`, generic over `IsaLowering`; P1-E 1):
- `stepU code`: the unrestricted machine (the ISA's `exec`, no permission). Final statements
  are about it.
- `MemSafe code P inD s0`: every instruction that completes or hands off at a state reached by
  `stepU` is allowed (`InstrOk`).
- `MemSafeEv`: the same on the shared events, including attempted accesses that fault;
  `memSafe_of_ev` (through `lower_access`).
- `FaultFree code inD s0`: every reached state in the domain has an instruction that completes
  or hands off. An illegal access followed by a fault is excluded here.
- `run_of_safe`, `exec_U_of_P`/`exec_P_of_U`: from a memory-safe state the two machines have
  the same runs and totality. `totalRefine_of_safe`: `TotalRefine` of the permission-checked
  machines plus `MemSafe` of both sides gives `TotalRefine` of the unrestricted machines.
- `faultFree_of_exec`: a total candidate is fault free.
- `Replaces`: the joint L3 statement (unrestricted `TotalRefine`, candidate `MemSafe` and
  `FaultFree`).
- `SafeS U C inD s0` and `FaultFreeS U inD s0`: the same two judgements for any pair of an
  unrestricted machine `U` and a permission-checked machine `C`:
  - `SafeS`: every `U`-step from a reached state is a `C`-step;
  - `FaultFreeS`: every reached state has a `U`-step.
  - They are only stated together. A faulting access has no step, so `FaultFreeS` excludes it.
    This is the warning of the design note below.
  - `safe_of_reach`: a total checked run (`Core.Reach C`) gives `SafeS`, `FaultFreeS` and
    totality of `U`, when the permission is local: where a `C`-step exists, every `U`-step is one.
    `safe_of_exec` is the `IsaLowering` instance; `MemSafe.safeS` relates the two forms.

RV64 (`Rel/ReplaceSafeRV64.lean`):
- The judgements use the refinement's own machine `stepOf c = Step c Perm.top` (`ecall` with any
  kernel answer included), `Step c P` with `P` the signature's `Spec.perm`, and the domain
  `inDom D`. Locality is `Step.restrict`.
- `safe_of_meets`: a function meeting its signature is `SafeS`, `FaultFreeS` and total from every
  admitted entry.
- Typed reuse:
  - `Fn.check_congr`: `Fn.check` reads the image only at the function's points.
  - `Prog.check_iff`: `Prog.check` = every function's own check ∧ `Prog.checkEnv` (signatures, call
    distances, callee domains; arithmetic only).
  - `Fn.check_of_same`: an unchanged function's check on the original image is its check on the
    candidate when `Fn.sameAt` holds (one decode per point, no re-typing).
  - This generalizes the archived `Prog.check_replace` to any number of replaced or added records:
    the environment part is re-checked and may change, since a replaced callee can grow.
- `safe_equiv`, the joint theorem: from `wholeRefine`'s certificates and the candidate's closed
  typed program (with `main` in its environment at `C.domR`):
  - the candidate totally refines the original;
  - it is `SafeS` under `main`'s permission;
  - it is `FaultFreeS`;
  - it terminates where `main`'s signature holds.
  - Test: `RelTests/ReplaceMainSafe`, where the candidate's program reuses the original's `main`
    record.

Design notes (unchanged):

`MemSafe` and `FaultFree` are defined only after the correspondence with the existing
semantics is checked:
- Memory safety is defined from the shared access events (`MOp.Ev`, `allowedBy`), with
  equivalence or sufficiency proofs against each permission-checked step.
  - A definition through "every top-step is a P-step" would call a faulting illegal access
    safe.
- Each ISA adapter separates Running / Returned-Exited / Faulted / Stuck, and says whether a
  fault is the absence of a step (RV64, AArch64 today) or a transition to a fault state.
- First implementation: the candidate's safety comes from its typed whole-program check (done for
  RV64: `safe_equiv`).

Code immutability, needed for the code image to stay the ELF's image, must be derived from
certificates for **both** sides, syscalls included. The original side is a proof-internal
dependency, not a public conclusion.

## 7. Environment (common environment, before L3)

Non-determinism comes from syscall answers and AArch64's `exclFails`. Per ISA:
- `Env`, `stepE E`, with these obligations:
  - **Determinism** of `stepE E`;
  - **step soundness**: `stepE E ⊆ step`;
  - **run completeness**: ∀ run ∃ E, the whole run is a `stepE E` run. This is not ∀ step ∃ E.
    The answer history must distinguish every non-deterministic choice; AArch64's exclusive
    failures need their own component;
  - **environment congruence**: agreeing requests and history give equal answers.
- Theorems quantify `∀ E` first, with the same `E` on both sides.

RV64 (`Rel/ReplaceCtxRV64`, used by `wholeRefineE`):
- `SysEnv`: `next : State → State`, the kernel's answer at each state, with `valid`: where some
  `Sys` step exists, `next` is one.
- `stepE E c s t := stepOf c s t ∧ (c.instr s.pc = some .ecall → t = E.next s)`: deterministic
  (`stepE_det`), a sub-relation of `stepOf` (step soundness), and total where `stepOf` is.
- Environment congruence holds by construction: the answer depends on the state only, and the
  syscall rule makes the two states equal.
- Run completeness is partial. `E` is keyed by the whole state, so a run that reaches the same
  state twice and gets two different kernel answers is not a `stepE E` run. That needs a
  syscall that leaves no trace event (a failing one) and a program that then comes back to the
  same state. An example is an `EAGAIN` retry loop that reloads its arguments.

This is extended only when a concrete proof fails, and then minimally (decision of 2026-12-06).
`SysEnv` is sound as it is: what it lacks is run completeness only, and person and unzip do not
need that. If a proof does need it, the extension is not a history list. It is an abstract
environment state, like the world of CompCert's `Events.v`: a relation
`E → Req → Resp → E → Prop`, with the environment state carried in the run state.

## 8. Trace refinement (separate milestone)

Not required for the first L3, since person terminates.
- Obligation for the generic theorem: regions are *silent* (no event inside a candidate region
  run), and both region versions are total.
- A separate adapter lemma derives silence from a syscall-free check.
- Boundary agreement alone is not enough.

## 9. Replacement shape, ELF, L3 and L4 (plan)

**Regions and helpers.**
- Several regions with disjoint left domains.
- Right domains include the candidate code at the region's addresses and the added helpers
  (done for RV64: `regionDR`, §5).
- A helper only the candidate calls needs a *functional* account. A unary typed contract
  (safe, terminating) gives no result value. Options:
  - symbolic inlining in the rel checker;
  - a verified functional summary;
  - a relational summary.
- Self-equivalence of an unchanged callee first requires agreement on its whole read
  footprint. Precise dependency analysis comes later (P1-F).

**Contract refinement.**
- A changed caller-facing contract `C'` must refine `C`: `C.Pre ⇒ C'.Pre`, and `C'` guarantees
  at least what `C` does.
- Bool check, with a lemma `RegionRefines C' ⇒ RegionRefines C`.

**ELF and reuse.**
- Three kinds of candidate:
  - built by `patch elfL regions bytes`, where `SameOutside` is a lemma about `patch`;
  - given as an arbitrary ELF, checked equal to such a patch;
  - with changed headers.
- A candidate-specific deployment certificate covers what `SameOutside` does not:
  - program headers, permissions, offset↔vaddr;
  - initial memory and auxv;
  - interpretation of indirect targets.
- Reuse is bound in Lean to the ELF bytes, regions, ISA, ABI and contracts. A hash is only a
  cache key.

**Code vs memory.**
- Fetch reads the image; loads read memory.
- Equivalence does not restrict loads from code.
- Rejecting loads of changed bytes is a checker restriction, enforced by the context checker
  and by split-entry rel certificates.

**L3.**
```lean
∀ E, TotalRefine (stepE E WL) live (stepE E WR) live (fun l r => tr l = tr r ∧ exit l = exit r) l0 r0
```
- Hypotheses: certificates only (CtxOk, region rel and typed certificates, `patch`), plus the
  public entry relation.
- First instances: RV64Mixed and AArch64 toy pairs.

**L4.**
- Starts from `LinuxRV64.initial elf input choice`, the same `input`, `choice` and `E` on both
  sides (`Coupled`), and legality of the choice for both ELFs.
- Equal-layout scope only.

**Parameter records.**
- No new `ReplIsa`/`Abi` record before an audit against `Rel.Gen.Mach`/`Isa`/`IsaLowering`.
- The audit lists duplicated fields, derivable fields and new per-ISA proofs. It is shared with
  D.

## 10. Hypothesis categories (statement audit)

| Hypothesis | Category |
|---|---|
| entry relation, input, layout choice and its legality, region preconditions | public input |
| properties of an untyped original: H-safe (`FaultFreeS`), H-term (`TermS`), H-cfi, H-miss (H-miss-rest: the original never reads the replaced code as data), H-sys | input contract (asserted by the user; a typed original derives H-safe and H-term instead, §14) |
| H-dyn (`DynHyp`, §15): the original never enters the replaced region partway, after an indirect jump or a system call | input contract (user decision 2026-12-06; deriving it from the typed check for a typed original is future work, as option (b) for H-safe) |
| H-call (`CallHyp`, §16): a dynamic jump into the region comes from a listed call site; H-callsp (`CallSpHyp`): `sp` 16-aligned there; H-sysmiss (`SysMissHyp`): no reached system call reads the replaced bytes | input contract (user decision 2026-12-06); H-call is supported by the address-taken scan (§16) |
| `∀ E`, environment model, equal-layout coupling, environment locality (`EnvLocal`, §16) | explicit environment assumption |
| region theorems, the candidate's totality and safety, indirect targets, silence, `SameOutside`, code binding, code immutability | derived from certificates; never a hypothesis of a public theorem |
| L2 run-time relocation | stated (L2 only) |
| the conclusion restated | forbidden |

## 11. From the archived RV64 walker (archive/2026-12-06/person/tests-p1)

**Reused as ideas:**
- `Agree`/`AgreeZ` → the concrete relation of §5;
- `exec_agree` → the interim RV64 congruence (since replaced by the shared `MOp` congruence, `run_congr`);
- `CtxOk`, `RowsOkL`, `rowsOk_of_left` → the one-time table certificate, with the chunked
  kernel `decide` of `WalkChunks`;
- `ans_eq`, `step_stepE` → §7;
- `safe_equiv_set` → the joint theorem's shape.

**Replaced by Core:**
- `walk`/`walk_total` → `RelSim`;
- `Walk.Reach`/`Rel.Run` → `Steps`/`Core.Run`;
- `box`/`boxT` hypotheses → adapters (§4);
- `indirect`, `h0`/`k0` → certificates and the entry state.

## 12. person layout (feasibility, 2026-12-06)

Report: `~/Dev/agents/v4/person-layout-feasibility.md`. Prototypes ran under qemu-riscv64 7.2.0,
not on hardware.

**What the earlier candidate replaced** (`person-pair-dot.elf`):
- `ConvPerChannel`: 1,948 B at 0x8d3e8 originally; 3,152 B replaced.
- A new helper `nc_pair_dot`: 188 B.
- `MultiplyByQuantizedMultiplier`: 140 B originally; 76 B replaced.
- There is one call site, an `auipc`+`jalr` at 0x8be10.

**Layout that keeps every address: (a)+(b).**
- Extend the text `PT_LOAD` to the end of its page (0x498 = 1,176 B). This needs a 0x1000-byte
  file gap at offset 0xcbb68, because text and RW share a file page. The RW file offsets move by
  +0x1000; no address changes.
- Reuse `__libc_freeres_fn` (0xdc344–0xdcb68, 2,084 B) right before that tail. That gives 3,260
  contiguous bytes for `ConvPerChannel`.
- Put the helper in the freed original slot.
- Every target is within `jal` range.
- Prototypes with stubs in these areas run with output byte-identical to the original, and with
  the same heap and `mprotect` system calls.
- Caveat: that `__libc_freeres_fn` is dead is supported by a reference scan, not proved. A
  proof needs the table check to show the region is never entered.

**What startup reads.** glibc's static startup reads program headers through `__ehdr_start`,
not `AT_PHDR`/`AT_PHNUM`:
- `_dl_find_object_init` reads `p_vaddr` and `p_memsz` of every `PT_LOAD`. The changed text
  `p_memsz` therefore flows into its table.
- `__libc_setup_tls` reads `PT_TLS`; `_dl_non_dynamic_init` reads `GNU_STACK` and `GNU_RELRO`.
- NOTE headers, file offsets and `p_filesz` are not read.

**Consequence for the context checker.** It must allow a differing value that is loaded and
stored into a data table, and later read only on the unwinding path. Options:
- track a differing data zone, generalizing the stack zone to absolute regions;
- or prove the table's readers unreachable.

**Option (c), NOTE→`PT_LOAD` at a high address.** It works under qemu but moves the heap start
and the early TLS block. It is not layout-preserving for brk.

## 13. Table-free in-place replacement on the mixed-width machine (Rel/ReplaceMixed*)

`Rel/ReplaceMixed` proves in-place replacement on `RV64Mixed` (compressed and ordinary
instructions) without an agreement table. The certificate observes all 31 registers.
- `step_congrM`: one step from equal fetches, modulo `Z` (`AgM`: `AgZ` plus equal `fp`). It is
  built from `Lowered.exec_congr` through `RV64MixedLower.isa`, with `postList_all` for
  op lists that have no system op.
- `stepM E img`: a hardware step (`RV64Mixed.Step`), or at an `ecall` the answer of a fixed
  `SysEnv` `E`.
  - `E` agrees with `Sys` where `Sys` answers (read, write, exit).
  - The other Linux system calls (`brk`, `mprotect`, …) are answered by `E` without
    constraint; person makes seven of them.
  - `stepM_of_process` embeds C's `ProcessStep`.
- `bindB img c`: every region word is fetched as an ordinary instruction that decodes to `c`.
  `run_lower`/`run_lift` move a typed region run between the fixed-width code and the image.
- `refineM`: `TotalRefine (stepM E imgL) (stepM E imgR)` under `regionChecks`, in a process
  domain `P` (`inP P`; `fullDom` for a whole process, where `inP_full` makes it `live`).

  Its hypotheses are program properties of the original (§14):
  - H-safe (`FaultFreeS`) and H-term (`TermS`); `prefixM` drops H-term;
  - H-cfi (`CfiHyp`): a step from a reached state outside the region enters it only at its
    entry. The original's own states inside the region are not constrained; the relation
    `InvM` carries `AtEntry` at segment boundaries;
  - H-entry (`EntryHypM`: `sp` 16-aligned, `ra` 4-aligned and outside the region);
  - H-miss (`MissHypM`);
  - H-sys (`SysHypM`).

  Outside the region, the right side moves 0 or 1 steps per step (`single_right`).

`Rel/ReplaceMixedElf` binds a real ELF.
- A 1 MB file cannot be a `ByteArray` literal in the kernel: the kernel sees it as a `List`, and
  walking it ran out of 8 GB. `file_tree "PATH" d` embeds the file as a perfect binary tree
  (`PTree d`) of 8-byte leaves, and `treeBytes` reads through it.
- Facts about the whole file come from lemmas, not from evaluation: `patch_get`, `byte_patch`,
  `textImage_get`.
- `patchElf elf off bytes` is the candidate ELF.
- `agm_initial` gives `AgM Z` between the two processes from `Linux.coupled_initial`.

> **2026-12-07:** candidate B2's person proofs (`RelTests/PersonL4`, `PersonL4Hyps`, `PersonL4Full`,
> `PersonMulti`, `Requant`, `RequantRegion`) were removed, superseded by the fast candidate's
> `Person.L4FastFull.person_l4_fast_full`. The person proofs now live in
> `benchmarks/optimization/person/lean` (library `PersonProof`, not a default target); the scans
> below are `PersonScan.Cfi`, `PersonScan.Hyps`, `PersonScan.Addr`, `Person.Parsed`, stated for the fast
> candidate's `fnL` (same region and entry). The text below describes B2's proofs as they were.

Test `RelTests/PersonL4` covers person `MultiplyByQuantizedMultiplier`, **candidate B2**: 140 B at
0x8dbf4, layout only.
- `person_l4` loads `examples/deploy/person-orig.elf` and its B2 patch.
- It proves `TotalRefine` between the two processes, conditional on H-safe, H-term, H-cfi,
  H-entry, H-miss and H-sys. `person_prefix` drops H-term.
- **Status: the decode gap is closed** (C's `rv64mixed/decode-ext`, merged into this stack). Person's
  real run executed 196 distinct instruction words that RV64Mixed did not decode (coord 17:40),
  such as compressed `c.lui`/`c.lw`/`c.sw`/`c.addiw`, `fence`, the A extension, F/D arithmetic and
  fcsr. All of them now decode:
  - LR/SC/AMO are modelled.
  - F/D arithmetic, fcsr accesses and `fence` run as one deterministic but unspecified step
    (`unmodeledStep`). Both sides take the same step, so the theorems hold for every such step.
  - H-safe for person's run in the model is no longer refuted by a missing decode. It is still a
    hypothesis (input contract), not checked.
  - The syscall gap is closed by `stepM`.
- `elfL`'s header fields were written from `readelf`; `RelTests.PersonParsed.elfL_parsed` (now `Person.Parsed.elfL_parsed`) checks in
  the kernel that the header-only parser (#154) reads exactly them from the file
  (`ElfHeaders.parsedFor`, about 1 s).
- Negatives:
  - B2's code does not bind the original image;
  - the images differ inside the region;
  - a patch one byte past the region start is rejected.

## 14. Splitting H-total: H-safe and H-term (design, 2026-12-06)

`Core.Exec step inD (fun _ => True) s0` (H-total) says two things about the original:
- no state it reaches inside `inD` is stuck;
- every run terminates.

They are split into:
- **H-safe**: `FaultFreeS step inD s0` (`Rel/ReplaceSafe`). Every reached state in `inD` can
  step. On the mixed machine a stuck state is a fetch or decode failure, a misaligned access
  or a faulting jump. An `ecall` always steps, since `E` answers it (`stepM`).
- **H-term**: `TermS step inD s0`. No infinite run inside `inD`: the accessibility of the step
  relation restricted to reached states in `inD`, as an inductive like `Core.Reach` without the
  progress clause.
- `exec_iff_safe_term`: `Exec step inD (fun _ => True) s0 ↔ FaultFreeS step inD s0 ∧ TermS step inD s0`.

Implemented:
- `Rel/ReplaceSafe`: `TermS`, `FaultFreeS.next`, `exec_iff_safe_term`.
- `Core/RelComposition`: `prefix_of_segs`.
- `Rel/ReplaceMixed`: `inP`, `fullDom`, `segM`, `prefixM`, `refineM`, `exec_lift`, `codeImage`.
- `Rel/ReplaceMixedSafe`: `safe_term_of_meets`, `safe_term_of_prog`.
- Tests: `RelTests/PersonL4` (`person_l4`, `person_prefix`) and `RelTests/ReplaceMixedSafe`
  (option (b) on the typed original of `ReplaceMain`).
- Glue restriction: `bindB` binds no `ecall`, so (b) applies today to typed programs without
  system calls. Programs with system calls need `bindB` to admit `ecall` words, with `E` answering
  them as `Sys` does.

**Two theorems on the mixed machine** (`Rel/ReplaceMixed`):
- `refineM` (total): `TotalRefine` under H-safe and H-term (they give H-total by the lemma
  above), plus the other hypotheses.
- `prefixM` (no termination): under H-safe alone. Every running prefix of the candidate's run
  extends to a state related to a reached original state:
  `∀ x, Steps stepR live r0 x → ∃ l r, ReachedM l ∧ Steps stepR live x r ∧ AgM Z l r`.
  - `AgM` makes the traces and exits equal, and a trace only grows along steps. So the
    candidate's events up to `x` are a prefix of the original's events up to `l`. This covers
    diverging runs, such as servers and `while (1)` loops, too.
  - Proof: strong induction on the length of the right prefix.
    - Outside the region, H-safe gives the left step and `step_congrM` the right one. Right
      determinism puts `x` on that run.
    - In the region, the region's typed totality gives the left segment and `regionSegM` the
      right one. Either `x` lies on the right segment (it reaches the segment's end), or the
      remaining prefix is shorter.
  - H-safe is what makes the original able to move while the candidate moves. Without it, the
    candidate could continue after an original fault.

**Where H-safe comes from.** Both options are kept:
- **(a) Assumed.** A hypothesis of the public theorem. The statement audit lists it under a new
  category, *input contract*: a property of the original that the user asserts and the
  checkers do not establish, as for an untyped original (person, with glibc). H-term is in the
  same category.
- **(b) Derived** from nocompiler's typed check. For a closed typed program `fs` whose `main`
  record has domain `D`:
  - `Typed.Prog.check_sound_closed` gives `Meets`.
  - `ReplaceSafeRV64.safe_of_meets` gives `FaultFreeS` and `Exec` on the fixed-width machine
    `stepOf c`, inside `inDom D`, from every admitted entry.
  - The glue lifts both to the mixed image: every word of `c` bound by `bindB`, `step_lift`,
    and determinism of `stepM`.
  - An `ecall`'s `E` answer is one of `stepOf c`'s answers, by `SysEnv.valid`, where `Sys`
    answers. A program that the typed checker accepts uses only `Sys`'s system calls.
  - That gives H-safe and H-term on `inDom D` of the mixed machine.
  - So `refineM` and `prefixM` are stated for a process domain `P`:
    `inP u := inDom P u.integer`. For person, `P` is the whole address space, where `inP` is
    `live`. For a typed program, `P` is its `main` domain.
  - Shown on a small typed example: the binaries of `RelTests/ReplaceMainSafe`, placed in a
    mixed image.

**H-dyn** is in the same category (user decision, 2026-12-06). It is what remains of H-cfi after
the image scan (§15): a reached indirect jump (`jalr`, including returns) or `ecall` outside the
region does not land strictly inside the region. In words, the original never enters the
replaced region partway, after an indirect jump or a system call. It is asserted by the user, as
H-safe and H-term are.
- Future work: derive it from the typed check for a typed original, as (b) does for H-safe.

Person keeps (a) for now. Its glibc is not typed, and person also executes instructions the
mixed model does not decode yet (coord 17:40: compressed c.lui/c.lw/c.sw/c.addiw/c.addw/c.subw,
fence, the A extension, F/D arithmetic, fcsr). C's `rv64mixed/decode-ext` closes that gap (§13).

## 15. Discharging H-cfi and H-miss by scans (Rel/ReplaceMixedCfi, Rel/ReplaceMixedMiss)

**H-cfi.** A machine step's next pc is one of the instruction's static successors (`staticSuccs`,
`step_succ`):
- the fall-through;
- a `jal` target;
- a branch target or the fall-through.

`jalr` and `ecall` have none. They are dynamic.

`cfiHyp_of_scan` reduces `CfiHyp` to three facts:
- a Bool scan `cfiOk`: at every pc outside `D`, no static successor lies in `D` except its
  entry;
- the start state is not strictly inside `D`;
- **H-dyn** (`DynHyp`): a reached dynamic jump or `ecall` outside `D` does not land strictly
  inside it. Input contract (§10, §14).

The scan covers every 2-aligned pc of the image, including pcs that fall in the middle of an
instruction. It does not need to know which pcs are reachable.

Cost of the scan:
- Reading each byte through the tree embedding is a 17-level descent. In the kernel that costs
  about 0.13 MB and 0.75 ms per byte (oom-log 17:47). The scan therefore walks the tree's 8-byte
  leaves in order (`walkT`). It checks each leaf's halfwords from that leaf and its successor
  (`chkLeaf`, `pairGet`).
- Most halfwords are filtered on the opcode bits (`jumpLike`): only an ordinary `jal`/branch
  opcode or a compressed `c.j`/`c.beqz`/`c.bnez` can have a successor other than the
  fall-through. Those halfwords, and those whose fall-through meets `D`, are decoded fully.
- The filter is proved sound in three parts:
  - `decode_jal` and `decode_branch` for the base decoder;
  - the compressed decoder, checked on all 2^16 halfwords in eight kernel chunks (about 22 s);
  - `succs_fall`.

  The compressed check would become a structural proof if `decodeCompressed` were not private.
- `cfiOk_of_walks` assembles walks that cover the text into `cfiOk` at every pc.

Person, `RelTests/PersonCfi` (now `PersonScan.Cfi`):
- The text of person-orig is scanned in eight chunks of 48 KB; together they take about 5 minutes.
- `person_l4_dyn` and `person_prefix_dyn` replace H-cfi with H-dyn.
- The compiled check found no pc of person's text with a static successor strictly inside
  requant. There are 3,597 dynamic positions.

**H-miss.** `missHypM_of_sp` splits it by the load's base register:
- **H-sp** (`SpHypM`): at reached states outside the region, `sp ≥ zhi + 2048` and
  `sp + 2055 < 2^64`. The stack stays above the code, so every `sp`-based load misses the zone.
- **H-miss-rest** (`MissRestM`): loads with another base miss the zone. **Input contract**
  (user decision, 2026-12-06): the original program never reads the replaced function's code as
  data. No discharge is planned for auipc-based loads.

Only loads read memory (`evs_rd`). In person, sp-based loads are 8,560 of the 23,888 static loads.
## 16. H-entry and H-sys from checks (Rel/ReplaceMixedEntry, Rel/ReplaceMixedSys)

Both follow the pattern of H-cfi (`cfiHyp_of_scan`): Boolean checks over the original's image,
decided in the kernel, a soundness lemma "check = true → hypothesis", and the smallest residual
left explicit.

**H-entry** (`entryHyp_of_scan`). An invariant of the original's reached states (`EntInv`): a
running state in the region `D` is at one of its words, with `sp` 16-aligned and `ra` 4-aligned
and outside `D`. By induction over the run (`entInv_reached`):
- inside `D`: `regionOk` on every region word — an ordinary integer instruction that writes
  neither `ra` nor `sp` (`keepsRS`, `execInteger_reg`), static successors in `D` at words of the
  region, the only dynamic jump `ret` (it lands at `ra`, outside `D`: `ret_target`), no `ecall`;
- entering `D` from outside, at its entry (H-cfi):
  - not by a static step: the **strict** scan `cfiOk fetch D e'` with `e' ∉ D` (no static
    successor in `D` at all). The same scan gives H-cfi's static part at the entry
    (`cfiOk_strict`), so one whole-image scan serves both;
  - by a dynamic step (`jalr`, `ecall`) only from a listed call site — residual **H-call**
    (`CallHyp`, input contract). Each site is checked (`callOk`): a 4-byte `jalr ra, …` whose return address is
    4-aligned and outside `D`, so after the step `ra` is that address and `sp` is unchanged;
  - `sp` 16-aligned at the call sites — **H-callsp** (`CallSpHyp`, input contract). A scan cannot give it:
    person writes `sp` by `alloca` (`sub sp, sp, a0`), frame-pointer restores (`addi sp, s0, k`)
    and loads (`ld sp, …`, setjmp/longjmp).
- the precondition: `freePre` (no facts, capabilities or stack; inputs distinct plain variables)
  makes `Sig.Pre` hold in every state (`pre_of_free`).

**H-sys** (`sysHyp_of_local`). Split into
- environment locality `EnvLocal E foot` (explicit environment assumption, §10, independent of
  the program): for any set `S`, states equal outside `S` whose call footprint misses `S` are
  answered with states equal outside `S`. `linuxFoot` is the read footprint of the Linux calls
  person makes, by `a7` (`write`: the buffer; `readlinkat`/`newfstatat`: the path, at most
  `PATH_MAX`; `prlimit64`: the new limit; `read`, `brk`, `mprotect`, `getrandom`, `exit_group`, …:
  none); any other call reads the whole memory, so locality says nothing about it. Effects after
  `exit_group` (robust-list walk, `clear_child_tid`) are not observable and not modelled.
- the assumption is satisfiable by a kernel that performs writes: `writeEnv` (writes the whole
  buffer, up to `maxRW`; `read` fails; `exit`/`exit_group` exit; anything else `-ENOSYS`) agrees
  with `Sys` (`SysEnv.valid`) and is local for `linuxFoot` (`writeEnv_local`).
- **H-sysmiss** (`SysMissHyp`, input contract): the footprint of every reached `ecall`
  misses `Z` — the program never hands the kernel a pointer into the replaced bytes.
- checks: no halfword of the region fetches as `ecall` (`noEcall`), and the images fetch the same
  outside the region.

**Status** (user decision 2026-12-06): H-call, H-callsp and H-sysmiss are **input contracts** of
the caller — what the program around the replaced function must meet — and listed as such in the
statement audit. `EnvLocal` stays an explicit environment assumption.

**Address-taken scan** (supporting H-call, `Rel/ReplaceMixedAddr`). A cheap kernel-decided check
that the program has no other way to obtain the entry's address than the listed call sites:
- data: no 8-byte little-endian value at any byte offset of the file part of a loaded segment
  other than the text equals the entry (`dataFree`, over the tree reader's leaves);
- relocations: the image is `ET_EXEC` without `.rela`/`.rel` sections, so no run-time relocation
  writes an address (checked by the generator from the section headers; recorded in the instance);
- immediate pairs: in the text, no `auipc`/`lui rd` followed within the next instructions by an
  `addi`/`addiw`/`jalr`/load/store on `rd` (or `auipc` alone) computes the entry, except the
  `auipc ra; jalr ra` pairs of the call sites (`textFree`).
It does not prove H-call (an address can be computed arithmetically), but it rules out the
usual ways a function pointer is made: a table, a relocation, an `la`.

How far the residuals go down: H-call is already the weakest form of its kind — combined with
H-dyn it says "a dynamic jump from outside lands in the region only at its entry, and then from
a listed call site"; any target table `T` disjoint from the region gives a stronger statement.
H-callsp and H-sysmiss concern register values at specific pcs (sp at the call sites, buffer
pointers at system calls); deriving them needs data flow along the original's paths to those pcs,
which again needs control-flow integrity of the whole program (no jump into the middle of
`li a7, N; ecall` or of a caller's prologue-to-call path).

Test `RelTests/PersonHyps` (now `PersonScan.Hyps`, without `person_entry`/`person_sys`): `person_entry` (requant's 35 words, its 18 `auipc ra`+`jalr ra`
call sites, `freePre`, initial pc outside the region, the strict whole-image scan
`PersonCfi.scan_strict`; H-dyn and the input contracts H-call and H-callsp) and `person_sys` (the
input contract H-sysmiss, environment locality). `RelTests/PersonL4Full.person_l4_full`
is person L4 under input contracts and environment assumptions only (statement audit).
`RelTests/PersonAddr` (now `PersonScan.Addr`) is the address-taken scan for person (`addr_scan`, `data_free`).

## 17. person L4 with everything wired (RelTests/PersonL4Full, removed; see `Person.L4FastFull`)

`person_l4_full` (total refinement) and `person_prefix_full` (prefixes, no H-term) are about person
requant, **candidate B2**, on the parsed ELF (`PersonParsed.elfL_parsed`). They combine:
- H-cfi: the strict image scan (`PersonCfi.scan_strict`) plus H-dyn;
- H-entry: J's checks (`PersonHyps.person_entry`) plus H-call and H-callsp;
- H-miss: `missHypM_of_sp` from H-sp plus H-miss-rest;
- H-sys: `PersonHyps.person_sys` from `EnvLocal` plus H-sysmiss.

The remaining hypotheses, by category (§10):

| Hypothesis | Category |
|---|---|
| H-safe (`FaultFreeS`): the original never faults | input contract |
| H-term (`TermS`): the original terminates (not in `person_prefix_full`) | input contract |
| H-dyn (`DynHyp`): the original never enters requant partway, after a `jalr` or an `ecall` | input contract |
| H-call (`CallHyp`): the original enters requant dynamically only from its 18 call sites | input contract |
| H-callsp (`CallSpHyp`): `sp` is 16-aligned at those call sites | input contract |
| H-sp (`SpHypM`): the original's stack stays above requant's code | input contract |
| H-miss-rest (`MissRestM`): the original never reads requant's code as data | input contract |
| H-sysmiss (`SysMissHyp`): no system call of the original reads requant's code | input contract |
| `EnvLocal E linuxFoot`: the environment's answer depends only on the call's footprint | explicit environment assumption |

Person's static loads (23,888): 8,560 are sp-based and covered by H-sp. 1,224 are auipc-based
(their addresses do not reach requant). The other 14,103 take pointers from memory or arguments.
H-miss-rest is the input contract for all non-sp loads (user decision); auipc-based loads are not
discharged separately.

**Non-vacuity, checked on the real run (2026-12-06).** person-orig ran under qemu-user 7.2 with
`-singlestep -d exec,cpu` (215,669,191 steps). The pc and registers before every step were
streamed into a checker, which tested each hypothesis of `person_l4_full` on that run:
- every pc lies in the text segment, and none of the 46,089,145 memory accesses is misaligned (the
  model faults on a misaligned access): H-safe, given the decode coverage of decode-ext;
- the run exits: H-term;
- every entry into requant is at its entry: H-dyn;
- `sp` is 16-aligned at the call sites: H-callsp;
- `sp` always lies far above requant's code: H-sp;
- no load reads requant's bytes: H-miss, for sp-based loads and the rest;
- all 24 system calls are in `linuxFoot`, and their footprints miss requant: H-sysmiss.

**H-call fails as first stated.** requant has 18 auipc+jalr call sites. `PersonHyps.callSites`
listed 12 of them, and 214,272 entries in the run come from the other six (0x8f468, 0x8f614,
0x8f71c, 0x8f80c, 0x8f8e8, 0x931c0). With 12 sites, H-call is false and `person_l4_full` is
vacuous. The list goes to 18 (J). The rerun with all 18 sites is clean: every one of the
463,108 entries into requant comes from one of the 18, and `sp` is 16-aligned at all of them.
With 18 sites, every hypothesis of `person_l4_full` holds on the real run. The kernel address-taken
scan (`RelTests/PersonAddr`, §16) fails on the 12-site list at 0x931c0's `auipc ra` and passes
with the 18.

This is evidence for one run under one emulator, not a proof. The F/D results of `unmodeledStep`
are qemu's.

## 18. Generating an L4 instance (`verify ORIG.elf:FUNC CAND.s`)

    nocompiler verify ORIG.elf:FUNC CAND.s[:FN] [--name NAME] [--keep DIR] [--no-build]
    nocompiler verify ORIG.elf:START:END CAND.s[:FN] …

(`nocompiler-rel l4 … [--infer lean|rust] --build` is the deprecated spelling; it keeps the batch
options of [l4-batch.md](../../benchmarks/equivalence/results/l4-batch.md).) It replaces the function at `[START, END)` of a static RV64 `ET_EXEC` by a typed candidate of the
same size and writes the L4 theorem for it (crates/nocompiler-rel/src/l4gen.rs, templates in
`l4gen/*.lean.in`). It
- checks the file: ELF64 little-endian RISC-V `ET_EXEC`, no `PT_DYNAMIC`/`PT_INTERP`, no
  `.rela`/`.rel` section (the relocation part of the address-taken scan), one executable LOAD
  segment holding the region and sharing no page with another segment;
- disassembles the region's words into typed assembly (the candidate's `#:` signature, labels
  for in-region targets; a static jump out of the region is rejected) and proves the pair with
  `prove --outs <all 31> --zone 0 --infer lean --kernel`, both sides linked at `START`;
- finds the call sites (`auipc ra` + `jalr ra` targeting `START`) and prechecks the kernel scans
  (static jumps into the region, the address-taken scan over data and immediate pairs), so a
  failing scan is reported before Lean runs (`--force` writes the modules anyway);
- writes `lean/L4Gen/NAME/{Region, RegionOk, Elf, Parsed, Cfi, Hyps, Addr, Main}.lean`, a linear
  import chain (lean_lib `L4Gen`, not a default target), and the patched candidate ELF in the work
  directory.

`L4Gen.NAME.Main.l4_contracts` is the L4 theorem under the input contracts (H-safe, H-term,
H-dyn, H-call, H-callsp, H-sp, H-miss-rest, H-sysmiss) and the environment assumption
(`EnvLocal`, coupling) only; `Elf.l4` is the form with the original hypotheses, `Addr` the
address-taken scan supporting H-call. The person instance (`--name Person`, region
`0x8dbf4:0x8dc80`, `examples/rel/requant_b2.s`) reproduced `RelTests/PersonL4Full` (removed 2026-12-07).

The [RV64 C1 batch evaluation](../../benchmarks/equivalence/results/l4-batch.md) records which linked ELF pairs this generator can verify and where the other pairs stop.

## 19. General signatures, memory-reading candidates, tables, ABI outputs (rel/l4-gen-general)

The L4 instance no longer needs a free signature, a memory-free candidate, an empty agreement
table or a certificate observing all 31 registers.

- **H-pre** (`PreHyp`, input contract, Rel/ReplaceMixedEntry): at a reached entry the original's
  precondition holds (argument ranges, borrowed memory, stack frame). `preHyp_of_free` discharges
  it for a `freePre` signature; `entryHyp_of_scanP` builds H-entry from it.
- **H-rdz** (`RdHyp`, input contract, Rel/ReplaceMixed): at a reached entry, for every
  precondition witness, the bytes the candidate's signature may read miss the replaced code `Z`.
  `rdHyp_of_noFp` discharges it for a memory-free candidate. `refineMR`/`prefixMR` take it;
  `refineM`/`prefixM` keep the `noFpR` form.
- **Agreement tables**: the generator emits each entry as `ref_k` with its own kernel check
  `tab_k`. It also splits the certificate's entry facts into `pre_k`/`pre_ok_k`: a single
  `decide` over all of them exceeded the 8 GiB cap on C1 memory-storeptr.
- **ABI outputs** (Rel/ReplaceMixedDead). The certificate observes the signature's results and
  `ra, sp, gp, tp, s0–s11` (`outsV X`). The other registers may differ after the region while they
  are dead. A dead map `K` (pc ↦ registers that may differ) is checked by the kernel (`deadOk`):
  - each listed instruction reads none of them (its agreeing set computed by `postList`, as
    `Lowered.exec_congr` uses it);
  - it has only static successors, whose agreeing sets are covered;
  - an `ecall` keeps them;
  - a pc fetching or decoding nothing needs nothing.

  `refineV` relates states by `InvV` (equal but for memory in `Z` and the registers `vSt K`
  allows to differ; none at a pc outside `K`, all once the process has finished). It takes:
  - **H-exit** (`ExitHyp`, discharged by `exitHyp_of_scan`): the region exits by `ret` to a
    return site `call+4` (`RaInv`, the entry invariant extended with `ra`), or to a static
    successor (`exitOk`), where the dead map leaves only observed registers agreeing (`retOk`);
  - **H-sys with dead registers** (`SysHypV`, from `sysHypV_of_regs`):
    - the environment assumption `EnvRegs E linuxFoot linuxRegs` (which implies `EnvLocal`): the
      kernel's answer depends only on the call's registers (`a0`, `a7` for `exit`; `a0`–`a5`,
      `a7` otherwise), the trace and the memory it reads, and resumes at `pc + 4`;
    - the input contract **H-sysdead** (`SysDeadHyp`): no reached `ecall` reads a register the
      dead map lets differ there.

  The generator walks forward from each return site with the caller-saved registers that are not
  results, dropping each written register. It uses this route when the walk closes, and observes
  all 31 registers otherwise. E's C1 arith-mul10, rejected under all 31 for `x11`, builds L4 this
  way.
- **Region statement and hand proofs** (`RegionEqV cL cR D e P V`, Rel/ReplaceMixedDead). This is
  the region equivalence the whole-program theorem consumes: from an entry satisfying `P Z` with
  the two states agreeing (memory but `Z`), the original's region run terminates, and every run of
  it is matched by a run of the candidate agreeing on `V`. The checker gives it
  (`regionEqV_typed`, with `P = sigPreRdV` and `V = outsV X`). A hand Lean theorem of the same
  type can stand in: the generator's `region_proof` (module, theorem) makes `RegionOk` import it
  instead of the certificate. `refineVE` builds the refinement from it with the dead-map scan.
  `refineVS` takes the per-step fact `DeadStepHyp` instead of `deadOk`, with `hKD`: the region is
  outside the dead map. `deadStepHyp_of_deadOk` gives that fact from the scan, and C's
  Rel/ReplaceMixedDeadX gives it from a scan with exceptions plus an input contract.
