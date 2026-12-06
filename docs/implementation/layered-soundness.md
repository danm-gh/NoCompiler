# Layered soundness across ISAs (design; approved, being implemented)

Status: approved (design commit 28cc7b53); implementation in progress, see Appendix A. Branch `refactor/layered-isa-soundness`
(from `feat/thumb2-shared-isa`; unrelated to the merged call-proof work of
`refactor/shared-isa-call-proof`, PR #70, which this builds on).

Goal: adding an ISA should mean proving *its semantics and its connection to a shared
verifier*, not writing a new checker and thousands of lines of soundness proof. The interface
must not just move the large theorems into an adapter.

## 1. Where we are (survey of `feat/thumb2-shared-isa` @ a029be67)

### Size

| | Checker | Soundness proof | Theorems in the proof | Shape of the step proof |
|---|---|---|---|---|
| Typed, RV64 (`Typed/`, `Typed/Sound/`) | ≈2.4k | 10.5k (47 files) | 393 | per-operation files |
| Typed, AArch64 (`A64/`, `A64/Sound/`) | ≈2.1k | 10.1k + 0.55k adequacy | 548 | per-operation files; reuses ≈1.5k of RV64's `Typed/Sound` |
| Typed, Armv7em (`Armv7em/`, `Armv7em/Sound/`) | ≈1.5k + 1k machine | 6.8k + 0.4k adequacy | 120 | **one 2.6k-line proof** (`stepExecuted_sound`, `Sound/Main.lean:723`–`3386`) |
| Rel, RV64 (`Rel/`) | own checker | own core ≈0.8k + DAG/slices etc. | 584 (incl. shared terms/arith) | `symStep_sound` 221 lines |
| Rel, shared (`Rel/Gen`) | 240 | 804 | 27 | — |
| Rel, AArch64 (`A64/Rel`) | ≈1.1k sym step | ≈5.5k for `Sym.sound` (+DAG 2.5k, SigPre, Infer) | 564 | ≈60 `cov_*` lemmas |
| Rel, Armv7em (`Armv7em/Rel`) | 550 sym step | 2.2k for `Sym.sound` | 68 | **one 796-line proof** (`stepExec_sound`) |
| `Core/` (Reach, Rank, Equiv, Composition, CallProof) | — | 840 | 45 | used by A64, Armv7em; RV64 bridged |

### What is already shared

* The constraint language and its decision procedure (`Typed.Lang`, `Lin`, `Presburger`,
  `Search`, `CheckBase`; `Query.decide_sound`): all three ISAs.
* `Core.Reach`/`Core.Rank` (A64, Armv7em; RV64 has its own `Step.Reach` and `Typed/Sound/Rank`,
  bridged by `Rel/CallProof.lean` `reach_iff_core_live`).
* `Core.CallProof.CallTarget` (four instances: RV64, RV64 mixed, A64, Thumb).
* `Rel.Gen` (A64, Armv7em; RV64 keeps its own copy because Gen lacks typed "uni" facts at
  cuts, the event trace and `refineLoad`).
* Term normalisation and Presburger refutation for Rel (`Rel/Term`, `Norm`, `Arith`).

### Duplicated (the same mathematics, 2–3 copies)

Typed side, ≈5.7k lines in all (largest rows):

| Layer | Content | RV64 | A64 | Armv7em |
|---|---|---|---|---|
| 1 | region / perm / domain | `Step.lean:30–189` | reuses RV64 (64-bit) | `Machine.lean:32–112` (`Region32`…, a line-for-line copy) |
| 1 | little-endian read/write frame lemmas | `Mem.lean`, `Lemmas.lean`, `Sound/Addr` | `Sound/Mem.lean`, `Adequacy:162` | `Sound/Core:1076–1154`, `Step:423` |
| 1 | capability semantics (valid, separated, Pre/Post/Meets) | `Typed/Sem.lean` | rewraps RV64 | `Armv7em/Sem.lean` (32-bit copy) |
| 1 | `HasInt`, modular arithmetic | `WordFacts`, `ArithFacts`, `ArithBase` | `Values` | `Core:40–146` (`hasInt32_*`) |
| 1 | AddWithCarry / NZCV / condition facts | — | `Values:13–420`, `Cond` | `Core:146–310`, `Step:163–253` |
| 1 | entailment, subtyping, edge soundness | `Inv:1–540` (shared with A64) | `Basic:552–735` | `Core:590–697`, `1231–1308` |
| 2 | access safety (cap-cover, stack-cover, alignment) | `MemAccess`, `Addr`, `FrameSlot` | `Step:34–98`, `Stack` | `Core:856–1076` |
| 2 | load/store abstract-state update | `MemStore`, `MemLoad` | `Store`, `Load` | `Step:423–830` |
| 3 | return | `Ret` | `Ret` | `Core:697–856` |
| 3 | calls | `Call*`, `Rename` (≈2k) | `Call`, `CallOwn` (1.7k) | `Step:1039–1743` |
| 3 | loop/rank driver, function/program wrappers | `Rank`, `Runner`, `Main`, `Prog` | `Main`, `Prog` | `Main:3386–3707` |

Rel side, ≈2.1k lines (≈1.5k proof): RV64 core vs `Rel.Gen` (exploration, symbolic memory,
cut entry/exit, loop-cut induction, final observation: ≈0.8k), `SigPre` (RV64/A64), DAG checker
(RV64/A64), `Infer` (untrusted, RV64/A64), Spec/Main wrappers, flag/condition terms (A64/Armv7em).

### Genuinely ISA-specific

Decode and fetch (Thumb 16/32-bit offsets), register file and ABI (x0, x30/sp, AAPCS32 r4–r11,
Thumb bit), addressing modes (base+imm; pre/post-index, register offset, pairs, LD1;
`ldm`/`stm`/`push`/`pop`), flags and conditional execution (none; NZCV + csel/ccmp; NZCVQ + IT),
per-opcode value semantics (division, bit-field, DSP, SIMD), system calls, hardware adequacy,
RV64's byte tracking.

### Metrics (current values; the targets are in §5)

| Metric | Now |
|---|---|
| Proof obligations an ISA must discharge (typed) | the whole soundness theorem (no interface) |
| Proof obligations an ISA must discharge (rel) | `Mach` (8 trivial) + `Sym` (4 trivial + `sound`, which is the whole step proof) |
| Duplicated theorems/lines | ≈5.7k (typed) + ≈2.1k (rel) |
| Proof for a 4th ISA, Armv7em-like features | ≈6.5–7k typed + ≈3k rel ≈ 10k |
| Proof for a 4th ISA, AArch64-like features | ≈10–11k typed + ≈6k rel |

## 2. The central idea: lower each instruction to shared micro-operations

Making the step proof generic needs more than shared lemmas: today every ISA proves one theorem
"the transfer function is sound for every instruction", and a shared lemma library only shortens
it. The design instead puts **one shared micro-operation language** between the ISA and the
checkers. (Revised after the review of PR #83, see §2.6: the correspondence is exact in both
directions, the concrete semantics has no `havoc`, accesses and faults are part of the
correspondence, and the optimisation API is `Safe ∧ Safe ∧ PartialEquiv`.)

### 2.1 Micro-operations and their concrete semantics

```lean
/-- Shared, width-parameterised micro-operations (Layer 1). `w` is the register/address width,
    `R` the ISA's register names, `X` the ISA's opaque operations (DSP, SIMD, saturation, clz…). -/
inductive MOp (w : Nat) (R X : Type) where
  | setReg   (d : R) (e : VExp w R)                 -- d := e (pure bit-vector expression)
  | load     (d : R) (acc : Access) (a : VExp w R)  -- d := ext (mem[a, acc.bytes])
  | store    (acc : Access) (a : VExp w R) (v : VExp w R)
  | setFlags (f : FlagExp w R)                      -- NZCV(Q) from AddWithCarry / logic / sat
  | setPc    (t : VExp w R)                         -- the next pc (fall-through is explicit)
  | branch   (c : CExp w R) (t : VExp w R)          -- conditional pc update
  | guard    (c : CExp w R)                         -- the ISA faults unless c (e.g. C2 SP alignment)
  | opaque   (x : X) (ds : List R) (srcs : List R)  -- exact: ds := (I.opSem x) (values of srcs, flags, aux)
  | sys                                             -- hand the state to the ISA's environment
  | ite      (c : CExp w R) (t e : List (MOp w R X)) -- state-dependent execution (decision 4, §7)

structure Access where
  bytes : Nat          -- 1, 2, 4, 8, 16
  align : Nat          -- the alignment the ISA requires (misalignment faults)
  signed : Bool        -- extension on load
  -- little-endian for all three ISAs (`Shared.readLE`/`writeLE`)
```

`MState w R A` has registers `R → BitVec w`, the byte memory `BitVec w → Byte`, flags, pc and an
ISA-local component `aux : A` (ITSTATE, the exit status, the trace of the environment), so that
`view` is injective (decision 5, §7).

The concrete semantics is **deterministic and exact**:

```lean
inductive Out (w R A) | ok (s : MState w R A) | fault | trap (s : MState w R A)  -- trap: `sys`
def MOp.run (I : OpSem w R X A) : List (MOp w R X) → MState w R A → Out w R A × List (Ev w)
```

* `opaque x ds srcs` is computed by the ISA-supplied function `I.opSem x`; it is a total,
  concrete function (the same definition the ISA's `exec` uses for that instruction), so the
  concrete language can express every instruction exactly. There is **no `havoc`** in the
  concrete semantics. "Unknown value" exists only in the abstract and symbolic transfer
  functions (§2.3), where it is the sound over-approximation of `opaque`.
* `load`/`store` fault (`fault`) on misalignment for `acc.align`; `guard c` faults when `c` is
  false; the run stops at the first `fault` or at `sys`.
* The run also returns the **access trace** `List (Ev w)`, one `Ev.rd a n` / `Ev.wr a n` per
  `load`/`store` in order (and nothing else); this is what permissions are checked against.

### 2.2 The per-ISA obligation: an exact two-way correspondence

```lean
structure IsaLowering (w : Nat) where
  State : Type; Instr : Type; R : Type; X : Type; A : Type
  I      : OpSem w R X A
  view   : State → MState w R A
  unview : MState w R A → State
  unview_view : ∀ s, unview (view s) = s          -- view injective (decision 5, §7)
  exec   : Instr → State → Option State          -- ordinary completion in the ISA semantics
  handoff : Instr → State → Option State         -- state passed to the environment, if reached
  lower  : Instr → Option (List (MOp w R X))
  /-- (1) exact, both directions, success and failure: the ISA step *is* the lowered run. -/
  lower_exact : ∀ i ops s, lower i = some ops →
    (exec i s).map view = (MOp.run I ops (view s)).1.toOption
  /-- (2) on completion or handoff, the permission judgement is exactly "every access of
      the lowered run is allowed". A fault can stop before a required access. -/
  lower_access : ∀ i ops s P, lower i = some ops →
    (MOp.run I ops (view s)).1 ≠ .fault →
    (InstrOk P i s ↔ ∀ e ∈ (MOp.run I ops (view s)).2, e.allowedBy P)
  /-- (3) the state at the system operation reached on the executed path. -/
  lower_sys : ∀ i ops s, lower i = some ops →
    (handoff i s).map view = (MOp.run I ops (view s)).1.handoff
```

`(Out.ok m).toOption = some m`, `fault.toOption = none`; `trap` is handled by (3). From
`lower_exact` both transfers follow, which is what safety needs:

* shared run succeeds with `m` ⇒ `exec i s = some (unview m)` (the ISA step exists, so a checker
  that proves "the lowered run does not fault" proves the ISA does not get stuck);
* shared run faults ⇔ both `exec i s` and `handoff i s` are `none`;
* shared run traps ⇔ the ISA hands the corresponding state to the environment. This also covers
  a system operation inside a taken conditional branch, wherever that branch is nested;
* checking a lowered transfer requires `lower i = some ops`. The checker must discharge
  ordinary completion or a supported environment handoff before applying the access guarantee.

`lower_exact` and `lower_access` are proved **per opcode class by unfolding both sides**
(`simp [exec, MOp.run, lower]`): they state what the instruction does (addresses, widths,
alignment, register/flag/pc update, faults), not why the checker is right. This is where the
"giant theorem in an adapter" risk is avoided: the obligation mentions no checker invariant.

### 2.3 Memory safety, intermediate states, multi-access instructions

* **Per-access obligation.** Safety of a step is `InstrOk P i s ∧ exec i s ≠ none`. By (2) and
  (1) it is "every `Ev` of the lowered run is allowed by `P`, and the run does not fault". The
  shared lemma `Shared.Access.safe` discharges one `load`/`store`: an access whose address is
  covered by a capability or the stack frame, with the alignment `acc.align`, is allowed and does
  not fault. The checker proves it once per micro-operation, not per instruction.
* **Intermediate states.** The micro-operations of one instruction run in order on `MState`; the
  states between them are proof artefacts, not machine states: the ISA step is atomic (one
  thread, no interrupts, no other writer — the environment assumptions of
  [environment.md](../specification/environment.md)). Each access is checked in the intermediate state in which
  the lowered run performs it, which is the state the ISA uses for that access because (1) fixes
  the final state *and* (2) fixes the list of accesses.
* **Multi-access instructions** (LDM/STM/PUSH/POP, LDP/STP, LDRD/STRD): lowered to one `load` /
  `store` per transfer, addresses computed from the *initial* base (a temporary, not the base
  register), the base writeback last, and `guard`s for the ISA's own fault conditions
  (alignment, writeback of SP after C2, register-list constraints). The trace then lists every
  transfer, and (2) says the ISA's `InstrOk` asks exactly for those bytes. A partially executed
  LDM/STM is not a state of the model: if one access faults, `exec` is `none` and the run is
  `fault` — no memory or register change is observed.
* **Control flow and events.** pc is a field of `MState`; every lowering ends with `setPc` or
  `branch`; `call`/`ret` are checker annotations on `setPc` (with the link-register update as a
  `setReg`), not semantic operations. Observable events are only the environment's (system calls
  via `sys`, which appends to the ISA's trace in `aux`).

### 2.4 Abstract and symbolic transfer

* typed: `transfer : MOp w R X → Abs → Option Abs` (and successors for branches), proved sound
  **once** against `MOp.run`; `opaque x ds _` sets `ds` to "unknown" unless the ISA supplies a
  value fact for `x` (`Facts`, an ISA-local lemma about `I.opSem x`).
* relational: `symStep : MOp w R X → Side → …` (`Rel.Gen.Isa.sym` becomes `symMOps ∘ lower`),
  `Sym.sound` proved **once** for micro-operations; `opaque x` becomes an uninterpreted function
  application `x(srcs)` in the symbolic term (the same `x` on both sides is the same function, so
  equal arguments give equal results — the semantics is deterministic, so no nondeterminism has to
  be matched between the two sides).
* abstract-domain **extensions are components** each ISA selects (§3, Layer 3): byte tracking,
  ownership/capabilities, vector values. Each is an `AbsExt` (component state, γ, transfer per
  micro-operation, join/subsumption, its soundness lemma once); the generic driver is parametric in
  the chosen list. They are not tied to the ISA that introduced them.

### 2.5 The relational API: `Safe ∧ Safe ∧ PartialEquiv`

`PartialEquiv` relates only runs that finish on both sides. The model has `none` where hardware
executes something (an unaligned SP write after C2, an unaligned access the core would perform,
and whatever else an ISA leaves undefined), so on such inputs `PartialEquiv` says nothing. The
public result of an optimisation check is therefore the conjunction, with **one** precondition
for all three:

```lean
OptOk orig opt pre obs :=
  (∀ s, pre s → Safe orig s) ∧ (∀ s, pre s → Safe opt s) ∧ PartialEquiv orig opt pre obs
```

where `Safe` is `Core.Exec` of the permission-restricted step (terminates, never stuck, accesses
within the contract). This is `Core.equiv_of_exec` (`Core/Equiv.lean`), which already takes the
two `Exec`s and the `PartialEquiv` with the same `pre`; the generic relational theorem will be
stated in this form, and docs/specification/equivalence.md will say that a `PartialEquiv` alone is not
an equivalence on inputs where a side is stuck.

### 2.6 Changes after the review of PR #83

| Review item | Change |
|---|---|
| 1. `lower_fault` redundant | replaced by `lower_exact` (equality of `Option` results), bijective `view` |
| 2. `havoc` vs deterministic run | `havoc` removed; `opaque x` with the ISA's concrete `opSem`; "unknown" only in transfer |
| 3. accesses, faults, intermediate states | `MOp.run` returns the access trace; `lower_access`, `guard`, `lower_sys`; §2.3 |
| 4. undefined behaviour | `Safe ∧ Safe ∧ PartialEquiv` with one precondition (§2.5) |
| 5. acceptance | each milestone compares acceptance on the corpora before/after (§4) |
| 6. extensions | `AbsExt` components selectable per ISA (§2.4) |
| 7. allocation no-wrap | `Region.NoWrap` (`base + size ≤ 2^w`) in `Shared/Cap` and deployment well-formedness; `Region.mem` stays modular |
| 8. metrics | per-milestone report, §4 |

## 3. The layers

### Layer 1 — shared primitives, proved once (`NoCompiler/Shared/`)

| Module | Content | Replaces |
|---|---|---|
| `Shared/Mem` | `Region w`, `Perm w`, `Dom w`, `canRead/canWrite`, `readLE`/`writeLE` on `BitVec w → Byte`, `aligned`; frame lemmas (read-after-write same/disjoint, region cover, no wrap of aligned accesses at `2^w`) | `Step.lean:30–189`, `Armv7em/Machine.lean:32–142`, LE lemmas ×3, `embedMem` lemmas later |
| `Shared/Access` | `Access`; `access_safe`: an access covered by a capability (or the stack frame) with the required alignment is inside `Dom` with the needed permission and does not fault | `MemAccess`/`Addr`/`FrameSlot`, A64 `Step:34–98`/`Stack`, Armv7em `Core:856–1076` |
| `Shared/BV` | `HasInt w`, modular-arithmetic facts, AddWithCarry and NZCV(Q) facts, condition codes | `WordFacts`/`ArithFacts`, A64 `Values`/`Cond`, Armv7em `Core:40–310` |
| `Shared/Cap` | capability semantics over width `w` (valid, separated, pools, tokens), Pre/Post/Meets; `Region.NoWrap r` (`r.base.toNat + r.size ≤ 2^w`) required of allocations, stack frames and ELF segments (also by deployment well-formedness), while `Region.mem` stays modular | `Typed/Sem`, `A64/Sem`, `Armv7em/Sem` |
| `Shared/MOp` | `MOp`, `MState`, `Out`, `Ev`, `MOp.run` (exact, with the access trace), `OpSem` | — |
| existing | constraint language, `Query.decide_sound`, certificate checking, `Core.*` | unchanged |

The definitions in `Typed.Lang` that fix width 64 (`HasInt` on `Word`, `Field.width = 8`) are
split out so that `Lin`/`Presburger`/`Search` no longer import the RV64 machine.

### Layer 2 — ISA refinement (per ISA, `NoCompiler/<Isa>/Lower*.lean`)

* `IsaLowering` instance: `view`, `unview`, `lower`, `lower_exact`, `lower_access`, `lower_sys`, the ISA's `opSem` for opaque operations.
* `Abi w R` instance (data + small facts): argument/result registers, callee-saved registers,
  link register and how a return address is formed (Thumb bit), stack pointer and its alignment,
  red zone. Its facts are about register names only.
* Fetch/decode adequacy (unchanged, ISA-specific): `Step` = fetch → decode → `exec`.
* `opSem` for its opaque operations (exact), and optional `Facts` about them for the transfer.

The relation γ_I of the request is `Abs.holds (view s)`: the abstract state is shared, so γ is
shared too; what each ISA proves is that its state *is* a shared state (`view`) and that its
instructions *are* micro-operation sequences (`lower_exact`, with the same accesses: `lower_access`). The access-safety part of
"LocalSound" follows from `Shared/Access` applied to the lowered `load`/`store`.

### Layer 3 — generic checkers, proved once (`NoCompiler/Generic/`)

* `Generic.Typed.check (L : IsaLowering w) (A : Abi w L.R) (P) (C) : Bool` — the program-point
  driver (cuts with annotations, edges by subtyping, loops by `Core.Rank`, calls through
  `Core.CallProof` with `Abi`, returns, whole function, whole program).
* `Generic.Typed.check_sound : check L A P C = true → Safe L P C` where `Safe` is stated with
  `Core.Reach` over the ISA's own step; its proof uses only `lower_exact`/`lower_access`/`lower_sys` and the
  shared lemmas.
* `Rel.Gen` stays the relational layer 3; `Rel.Gen.Isa.sym` is obtained from the lowering, and
  `Sym.sound` is proved once (`Generic.Rel.sym_sound L`). The remaining `Mach` fields are the
  trivial `setPc_*` facts.

### Correspondence with today's theorems

| Today | After |
|---|---|
| `Typed.Fn.check_sound`, `A64.Fn.check_sound`, `Armv7em.Fn.check_sound` | `Generic.Typed.check_sound` instantiated; the old names kept as corollaries with the same statements |
| `Prog.check_sound` ×3, `check_sound_hw` | idem, plus the unchanged ISA adequacy |
| `A64.Rel.sym_sound`, `Armv7em.Rel.sym_sound` | `Generic.Rel.sym_sound` + `lower_exact` |
| `Rel.check_sound` (RV64 own core) | through `Rel.Gen` once Gen has uni facts, trace and the load hook |
| RV64 `Step.Reach`, `Typed/Sound/Rank` | `Core.Reach`, `Core.Rank` |

Statements of the existing public theorems (and the names the Rust side emits into generated
proofs) do not change; `TypedTests/*Audit*` keep checking their axioms.

## 4. Migration (small steps; each ends with all three ISAs' tests and axiom audits green)

Each step: full `lake build` through `nc-lean` (module by module when needed), the `#print axioms`
audits, `cargo test -p nocompiler-rel -p nocompiler-cli -p nocompiler-typed`, the QEMU
differential test, and the relational/benchmark corpora accepted exactly as before. Kernel-time
regressions in `decide +kernel` tests are watched: shared definitions must stay reducible to the
same normal forms (`abbrev`/`@[reducible]` instances), and each step records build time and peak
memory of the heaviest RelTests.

Each milestone reports (in Appendix A), after the review of PR #83:

* **acceptance preserved**: the verdicts on the existing corpora (Fiat-Crypto, TFLM, musl, the
  typed trials, the AArch64 corpus, the relational corpora) compared before and after, per
  function; any newly rejected program is reported, not only test success;
* the number of ISA-specific proof obligations and the ISA-specific checker and proof size;
* the change in the trusted base (files and definitions);
* Lean build time and peak memory (whole build and the heaviest modules).

The name-based duplicate count of `scripts/toolkit/soundness-metrics.sh` is a reference only.

| Step | Change | Est. lines touched | Risk |
|---|---|---|---|
| M0 | merge main (#79 touches `Typed/Sound/Inv`); a shell script that prints the metrics of §1 (lines, theorems, duplicated declarations) | small | — |
| M1 | **`Shared/Mem` (the first primitive: load/store)**: `Region w`/`Perm w`/`Dom w`/`readLE`/`writeLE` + frame lemmas; RV64 `Region` = `Region 64`, `Region32` = `Region 32` as abbreviations; the three LE-lemma copies replaced by the shared ones | +400 / −700 | low (definitional abbreviations) |
| M2 | `Shared/Access`: one access-safety lemma; RV64 `MemAccess`, A64 `Step`/`Stack`, Armv7em `Core:856–1076` use it | +300 / −700 | medium |
| M3 | `Shared/BV`: `HasInt w`, NZCV(Q) facts; A64 (32/64) and Armv7em use them | +400 / −800 | low |
| M4 | `Shared/Cap`: width-parameterised capability semantics; `Typed/Sem`, `A64/Sem`, `Armv7em/Sem` become instances | +300 / −500 | medium (RV64 generated proofs mention these names: keep aliases) |
| M5 | RV64 onto `Core.Reach`/`Core.Rank`; generic loop/point driver used by all three | +500 / −900 | high churn in RV64 `Typed/Sound` |
| M6 | `Shared/MOp` + `IsaLowering`; generic typed transfer and its soundness; **Armv7em first** (replaces the 2.6k-line `stepExecuted_sound`), then A64, then RV64 | +3k / −8k over the three | high; the main step |
| M7 | `Abi w R`; generic calls/returns on `Core.CallProof` | +1k / −3k | high |
| M8 | Rel: `Generic.Rel.sym_sound` from the lowering (Armv7em, then A64); Gen gains uni facts, trace and the load hook; RV64 Rel onto Gen | +1.5k / −4k | high (RelTests are kernel-heavy) |
| M9 | width-parameterised `Rel` memory, removing `embedMem` | optional | high, deep in `Rel/` |

Rough effort: M0–M4 a few sessions each; M5–M8 the bulk.

## 5. Targets

| Metric | Now | After M8 |
|---|---|---|
| ISA proof obligations (typed) | the whole soundness theorem | `lower_exact`/`lower_access` per opcode class, `Abi` facts, adequacy |
| ISA proof obligations (rel) | `Sym.sound` (the whole step proof) | none beyond the lowering and trivial `Mach` facts |
| Duplicated theorems | ≈7.8k lines | ISA-specific value semantics only |
| Proof for a 4th ISA | ≈10k (Armv7em-like) | ≈2–3.5k: lowering per opcode class (≈1.5–3k), ABI (≈0.3k), flags if any |

### M8 RV64 proof cleanup

On the RV64 Gen migration (`2e879f60`) integrated with main (`e4fb4de6`),
`scripts/toolkit/soundness-metrics.sh` counts 18,650 → 18,581 RV64 relational lines
and 812 → 801 theorem declarations. Shared code and proofs count 5,825 lines
and 288 declarations in both runs. The cleanup removes the obsolete conditional
evaluator and unused lemmas in `BvEquiv`, `Main`, and `Sound`. The `Refine`
proofs still serve the Gen-based path.

The table records one elaboration per module before and after, with cached
imports, `LEAN_NUM_THREADS=2`, and the 8 GiB `nc-lean` cap. RSS is the maximum
resident set reported by `/usr/bin/time`.

| Module | Wall time before → after | Peak RSS before → after |
|---|---:|---:|
| `Rel/Sound.lean` | 1.93 → 2.00 s | 679,784 → 665,872 KiB |
| `Rel/Main.lean` | 0.83 → 0.86 s | 594,224 → 581,148 KiB |
| `Rel/BvEquiv.lean` | 1.08 → 1.16 s | 788,992 → 780,572 KiB |

## 6. Guarantees kept

No new axioms, `sorry`, unproved hypotheses or trusted code; the trusted machine models
(`isa/*`, `Arm64/Trusted`) keep their meaning: a definition moved to a shared module is the same
definition (M1: `readLE`/`writeLE`, `Region`/`Perm`/`Dom` now live in
`isa/shared/NoCompiler/Shared/Mem.lean`, which joins the trusted base and is listed in
docs/trust.md); `Arm64/Trusted` is not changed; the public theorem statements and the module names
used by generated proofs stay; nothing accepted today (tests, proofs, benchmarks) may be
rejected after a step. A step that cannot meet these is not merged into the branch.

## 7. Questions raised at review, and decisions

1. Is the micro-operation lowering (§2) acceptable as the shared interface, rather than a
   library of shared lemmas each ISA still assembles into its own proof?
2. RV64's byte tracking (`Track*`, ≈2.6k) and A64's SIMD/own-capability features: keep them as
   ISA-local extensions of the generic checker (extra abstract-state fields with their own
   transfer lemmas), or generalise them?
3. Order: M6 starts with Armv7em (smallest feature set, largest monolithic proof). RV64 last.

**Decisions** (taken with the approval, following the recommendations):

1. **Decided: micro-operation lowering.** The shared interface is `IsaLowering`
   (`lower`, `lower_exact`, `lower_access`, `lower_sys`; revised after the PR #83 review, §2.6), not a lemma library: the per-ISA obligation is a
   statement about the ISA's semantics only.
2. **Decided: ISA-local extensions.** RV64 byte tracking and AArch64 SIMD / own capabilities
   stay ISA-local extensions of the generic checker: extra abstract-state components with their
   own transfer functions and lemmas, plugged into the generic driver through a fixed extension
   interface (the generic proof is parametric in the extension), so they do not reintroduce a
   whole-checker proof per ISA. They are generalised only if a second ISA needs the feature.
3. **Decided: order** M1 (memory primitives) → M2–M4 (access, bit-vector, capability
   primitives) → M5 (RV64 onto `Core.Reach`/`Core.Rank`, shared driver) → M6 lowering, Armv7em
   first, then AArch64, then RV64 → M7 ABI/calls → M8 relational side (Armv7em, AArch64 through
. **Decided (M6 interface): state-dependent execution.** `lower` sees only the instruction,
   but some instructions behave by state (IT-block conditional execution, the ISA's own fault
   checks). `MOp` has `ite c t e`; the condition is computed by an `opaque` operation into a
   temporary register of the lowering. No new condition forms over `aux`.
5. **Decided (M6 interface): `view` is injective, not onto.** Temporaries of the lowering are
   registers of `MState` that the ISA state does not have, so `view` cannot be a bijection.
   `IsaLowering` keeps `unview_view` (left inverse); `view_unview` is dropped. A run's final
   state is in the image of `view` by `lower_exact` itself (the lowering clears its
   temporaries), and `exec_of_run_ok`, `exec_none_iff`, `safe_iff` need only `unview_view`.

## Appendix A. Progress

Each step is committed and pushed only with the whole `lake build` (through `nc-lean`, heavy
modules one at a time), `cargo test -p nocompiler-rel -p nocompiler-cli -p nocompiler-typed`,
the QEMU differential test and the axiom audits passing.

| Step | State | Commit | Notes |
|---|---|---|---|
| M0 | done | (this) | baseline, `scripts/toolkit/soundness-metrics.sh`: typed RV64 10,495 lines / 393 theorems, A64 10,696 / 575, Armv7em 7,311 / 136; rel RV64 13,616 / 593, A64 10,630 / 565, Armv7em 3,056 / 94; shared 1,884 / 71; 86 theorem names in 2+ ISAs. Full `lake build` 721 jobs; heaviest modules: `RelTests.DeploymentMemory` 211–335 s / 9.7 GB peak alone (above the 8 GB cap only when built alongside others), `Armv7em.Sound.Main` 139–152 s / 1.5 GB |
| M1a | done | (this) | `isa/shared/NoCompiler/Shared/Mem.lean`: `Region w`, `Perm w`, `Dom w` and their lemmas (incl. `within`, `le_of`, `le_top`, `canRead_of_covers`, `canWrite_far`, `sub_of_ranges`), `readLE`/`writeLE` with `readLE_congr`, `writeLE_other`, `readLE_writeLE_same`. RV64/A64 `Region`/`Perm`/`Dom` and Armv7em `Region32`/`Perm32`/`Dom32` are now abbreviations; the two copies (Step.lean, Lemmas.lean, Spec.lean, Rel/Main.lean, Armv7em/Machine.lean, Armv7em/CallProof.lean) are deleted. lake build 721 jobs OK, standard axioms; cargo tests 118 OK; QEMU diff 64 programs OK |
| M1b | done | (this) | RV64 `readLE`/`writeLE` are the shared ones (`isa/shared`, a lake library of its own because the precompiled ISA-model libraries import it; added to docs/trust.md); `writeLE_other`, `readLE_congr`, `readLE_writeLE_same`, `mod_pow_succ_256` single copies (RV64 Lemmas/Mem, Armv7em `readLE_writeLE_self`, a private `readLE_congr` and an inline copy deleted). lake build 721 jobs, built module by module (the whole-tree build once ran out of the 8 GB cap: `DeploymentMemory` 212 s in parallel with others); cargo tests 118 OK incl. QEMU diff; acceptance comparison: see the M1 row below |
| M1 acceptance | done | | Rust checker (no `--prove`), all RV64/AArch64 typed corpora: the Rust sources are unchanged by M1 (`crates/` diff empty), so the verdicts are identical by construction (145 rejected, 161 checked, 45 assumed, 9 declared, 2 external, 3 no ledger). Lean memory, two representatives at 14 GB, before (0d6a1a58) / after (639742e8): `musl/wmemcmp.s` proved, 2.90 GB / 2.89 GB; `musl/memcpy.s` killed at 14 GB in both. Known existing problem, not a regression of M1: `musl/memcpy.s`, `memccpy*.s` exceed 14 GB with `--prove`; `l64a.s` needs 12.1 GB |
| M2 | done | (this) | `isa/shared/NoCompiler/Shared/Access.lean`: address arithmetic without wrap-around (`sub_lt_iff`, `toNat_ofInt_of`, `toNat_add_ofNat`, `diff_toNat`, `below_toNat`), `Region.ofInt`/`Region.below` with `ofInt_mem_iff`, `below_mem_iff`, `ofInt_covers`, `below_covers`, `covers_mem_add`, `Aligned`; RV64 `Addr.lean` proofs, AArch64 `stackRegion_mem_iff` and `held_range` arithmetic, ARMv7E-M `region32_covers_perm` and the stack/capability cover arithmetic use them; `readLE_lt` (3 copies) and `add_ofNat_add` (2 copies) single. Build 727 jobs, module by module, 13 min |
| M3a | done | (this) | `NoCompiler/Shared/BV.lean`: `HasIntW n` with `iff_sub`, `iff_emod`, `congr`, `of_eq`, `toNat_eq`, `word_eq`, `of_toNat`, `of_var`, `add`, `sub`, `smul`, `shl`, `ofInt`, `zero`, proved once; RV64 `HasInt` (`Word.lean`) and ARMv7E-M `HasInt32` lemmas are one-line instances |
| merge | done | 14c2c39b, fe9a4544 | origin/main (#74 squashed, #85) merged; conflicts resolved as main plus the refactor delta since ac378b2c. Two #85 uses of pre-M1/M2 names (`readLE_lt`, `unfold Dom.mem`) fixed in fe9a4544; they broke the Lean build and with it CI core, typed-smoke and rust-typed on 14c2c39b |
| M3b | done | (this) | `NoCompiler/Shared/Flags.lean`: `awc w` (ASL `AddWithCarry` over `BitVec (w+1)`); AArch64 `AddWithCarry64/32` are `awc 64/32` by `rfl`; ARMv7E-M `addWithCarry` has its result and carry (`addWithCarry_res`, `addWithCarry_c`). Result, C, Z and N ≠ V after add/sub proved once (`awc_add/sub/res`, `sub_c`, `add_c`, `sub_z`, `add_z`, `sub_nv`, `add_nv`, `toInt_not`); the 22 AArch64 32/64-bit copies in `Values.lean` and the ARMv7E-M flag arithmetic in `condFact_sound` are one-line instances. ARMv7E-M overflow (V) bridge left for M6 (`setFlags`) |
| M5 (1–2) | merged | dad2560d, 841bb77c | by the M5 agent (refactor/m5-rv64-reach): RV64 Reach/ReachP are Core.Reach/Core.ReachP, RV64 termination on Core.Rank (LexN removed); merged with main #88 in 841bb77c |
| M4a | done | (this) | `NoCompiler/Shared/Cap.lean`: `TokDefW w`, `CapW.bytesRegion/regions/fp/fieldHolds k/valid k/Separated`, `SigW.pool/readRegions/writeRegions`, and the width-free `Cap.exclusive`, `Borrow.exitCap`, `Sig.entryCaps/exitCaps/fresh` (moved from `Typed/Sem`, same names); lemmas `fieldHolds_congr`, `valid_congr`, `fp_F_congr`, `valid_F_congr`, `fp_token` once. `Typed/Sem`: `TokDef = TokDefW 64`, its definitions equal `CapW` at `w = 64, k = 8` by `rfl` (`*_eq`); the RV64/AArch64 `field_congr`, `Cap.valid_congr`, `Cap.fp_F_congr`, `Cap.valid_F_congr`, `Cap.fp_token` are one-line instances. `Armv7em/Sem`: its own 32-bit copies (`TokDef32`, `bytesCapRegion32`, `capRegions32`, `capFp32`, `capExclusive32`, `fieldHolds32`, `Separated32`, `Sig32.entryCaps/exitCaps/pool/fresh/readRegions/writeRegions`) deleted, uses are `CapW`/`SigW` at `w = 32, k = 4`; `capValid32` kept by name for `Sound/Main` (M5 owns it), `capValid32_eq` by `rfl`. Trusted base: `Shared/Cap.lean` replaces the duplicated text (docs/trust.md). M4b (later, after M5 leaves `Typed/Sound`): the 64-bit names become aliases and generic `Pre`/`Post` over the machine view (with M7) |
| M5 (3) | merged | 64016495, 0c1d82d5 | by the M5 agent: shared program-point driver `Core/Driver.lean` (`Core.Reach.points`, `Core.ReachP.points`), used by RV64 `Fn.run`, AArch64 and ARMv7E-M `check_sound*`. M5 complete |
| M6a (interface) | done | (this) | `NoCompiler/Shared/MOp.lean`: `VExp`/`CExp`/`FlagExp`, `Access`, `MOp` (with `ite`, decision 4), `MState` (`aux`), `Out`, `Ev`, `OpSem`, the exact run `MOp.run` with access trace (`run_cons`, `run_append`), `IsaLowering` (`lower_exact`, `lower_access`, `lower_sys`; `view` injective, decision 5) and its consequences once: `exec_of_run_ok`, `exec_none_iff`, `exec_view`, `safe_iff`. `Shared/Flags`: `awc_v` and `awcFlags_eq` (the micro-operations' flags are `awc`). `Shared/Cap`: `Region.NoWrap`, `mem_iff_of_noWrap`, `bytesRegion_noWrap` (review item 7). No ISA instance yet |
| M8 AArch64 proof cleanup | measured | base `f5eb0ffa` | Removed the unused DAG region soundness theorem and the helper it alone used. `scripts/toolkit/soundness-metrics.sh` reports AArch64 relational code and proofs at 11,154 → 11,090 lines and 555 → 553 theorem declarations. Shared code and proofs count 5,754 lines and 286 declarations in both runs. With cached imports and two Lean threads, elaborating `A64/Rel/DagRun.lean` under `nc-lean` took 1.85 → 1.81 s at 876,552 → 860,692 KiB peak RSS (one sample each). The executable region checker and its kernel regressions are retained. The `RelTests.DagRegions` build passed (979 jobs). |
