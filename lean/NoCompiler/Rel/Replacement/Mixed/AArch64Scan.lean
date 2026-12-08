import NoCompiler.Rel.Replacement.Mixed.AArch64Elf
import NoCompiler.Rel.Replacement.Mixed.Addr
import NoCompiler.Rel.Replacement.Mixed.Instance
import NoCompiler.ISA.AArch64.Rel.SigPre
import NoCompiler.ISA.AArch64.Ext.Lemmas

/-!
# AArch64 whole-program scans, region certificate bridge, and L4 discharge lemmas

AArch64 counterpart to RV64's `Mixed/{Cfi,Entry,Sys,Miss,Addr}.lean` + `Context/RV64.lean`, built
directly on the ISA-generic `Mixed/Scan.lean` (`cfiHyp_of_scanG`, `entInv_reachedG`,
`sysHyp_of_localG`, `wordLeaf`, `wordOk_of_walks`), `Mixed/Addr.lean` (`dataLeaf`,
`dataFree_of_walk`), `Mixed/AArch64Elf.lean`, `A64.Rel.*`, and `A64.Sound.Main`.

Key design choices:
- **Micro-op static analyses (`opsPcSuccs`, `opsPreserves`, `opsPureFlagsAux`)**: proved once by
  structural induction on `Shared.MOp.run` rather than per-instruction case analysis over
  `Arm64.Instr`.
- **Unified CFI + static-call scan (`cfiCallOk`)**: unlike RV64 (`auipc+jalr ra`), AArch64 calls
  functions directly via `bl target` as well as indirectly via `blr`. A single 2-word-per-leaf
  `PTree` walk proves both `CfiHyp` (`cfiHyp_of_scanG`) and that every static jump from outside
  `D` into `fnL.entry` is in `callSites` (feeding `entInv_reachedG`).
- **Typed region bridge (`typedSeg`)**: matches RV64's 10-argument `typedSeg` signature so single-
  and multi-region templates share the exact same structure across RV64 and AArch64.
-/
namespace NoCompiler.Rel.ReplaceMixedA64Scan
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Deployment NoCompiler.Rel
open NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceMixedGeneric NoCompiler.Rel.ReplaceMixedA64
open NoCompiler.Rel.ReplaceMixedScan NoCompiler.Rel.ReplaceMixedA64Elf
open NoCompiler.Rel.ReplaceMixed (allFrom walkT walkT_sound leafAt leafPair treeGet pairGet
  pairGet_eq' freePre scan4 scan4_sound)
open NoCompiler.Rel.ReplaceMixedElf (PTree getP toByte)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)

/-! ## 1. Generic `MOp` static properties (PC successors, register preservation, flags/aux purity) -/

/-- Static PC expression evaluator: matches `nextPc` (`.bin .add .pc (.lit 4)`), `target off`
    (`.bin .add .pc (.lit off)`), and `.pc`. -/
def expPc? (pc : Word) : A64.Lower.Exp → Option Word
  | .pc => some pc
  | .bin .add .pc (.lit off) => some (pc + off)
  | _ => none

theorem expPc?_sound {pc : Word} {e : A64.Lower.Exp} {t : Word}
    (h : expPc? pc e = some t) {m : MState 64 A64.Lower.Slot Arm64.State} (hpc : m.pc = pc) :
    e.eval m = t := by
  cases e with
  | pc => simp only [expPc?, Option.some.injEq] at h; subst h; exact hpc
  | bin op a b =>
    cases op <;> cases a <;> cases b <;> simp only [expPc?, Option.some.injEq] at h
    all_goals try contradiction
    subst h; simp [VExp.eval, BinOp.eval, hpc]
  | _ => simp [expPc?] at h

mutual
/-- Sound over-approximation of final `pc` values reachable from a single micro-op starting at `pc`.
    Returns `none` on dynamic PC writes (e.g. `br`, `blr`, `ret`) or `sys`. -/
def opPcSuccs (pc : Word) : A64.Lower.Op → Option (List Word)
  | .setReg _ _ | .load _ _ _ | .store _ _ _ | .setFlags _ | .guard _ | .opaque _ _ _ => some [pc]
  | .setPc e => (expPc? pc e).map fun t => [t]
  | .branch _ e => (expPc? pc e).map fun t => [pc, t]
  | .ite _ t e =>
    match opsPcSuccs pc t, opsPcSuccs pc e with
    | some ts, some es => some (ts ++ es)
    | _, _ => none
  | .sys => none

/-- Sound over-approximation of final `pc` values reachable from a micro-op list starting at `pc`. -/
def opsPcSuccs (pc : Word) : List A64.Lower.Op → Option (List Word)
  | [] => some [pc]
  | op :: ops =>
    match opPcSuccs pc op with
    | none => none
    | some [pc'] => opsPcSuccs pc' ops
    | some ts => if ops.isEmpty then some ts else none
end

theorem mstate_setRegs_pc {w : Nat} {R A : Type} [DecidableEq R]
    (m : MState w R A) (ds : List R) (vs : List (BitVec w)) :
    (m.setRegs ds vs).pc = m.pc := by
  induction ds generalizing m vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih (m.setReg d v) vs

mutual
theorem opPcSuccs_sound {op : A64.Lower.Op} {m m' : MState 64 A64.Lower.Slot Arm64.State}
    {evs : List (Ev 64)} {succs : List Word}
    (hr : MOp.exec1 A64.Lower.sem m op = (.ok m', evs))
    (hs : opPcSuccs m.pc op = some succs) :
    m'.pc ∈ succs := by
  cases op with
  | setReg d e =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    simp only [opPcSuccs, Option.some.injEq] at hs
    rw [← hr.1, ← hs]; simp [MState.setReg]
  | load d a e =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr
      simp only [opPcSuccs, Option.some.injEq] at hs
      rw [← hr.1, ← hs]; simp [MState.setReg]
    · simp at hr
  | store a e v =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr
      simp only [opPcSuccs, Option.some.injEq] at hs
      rw [← hr.1, ← hs]; simp
    · simp at hr
  | setFlags f =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    simp only [opPcSuccs, Option.some.injEq] at hs
    rw [← hr.1, ← hs]; simp
  | guard c =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr
      simp only [opPcSuccs, Option.some.injEq] at hs
      rw [← hr.1, ← hs]; simp
    · simp at hr
  | «opaque» x ds srcs =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    simp only [opPcSuccs, Option.some.injEq] at hs
    rw [← hr.1, ← hs]; simp [mstate_setRegs_pc]
  | setPc e =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    simp only [opPcSuccs] at hs
    cases he : expPc? m.pc e with
    | none => simp [he] at hs
    | some t =>
      simp only [he, Option.map_some, Option.some.injEq] at hs
      rw [← hr.1, ← hs]
      simp [expPc?_sound he rfl]
  | branch c e =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    simp only [opPcSuccs] at hs
    cases he : expPc? m.pc e with
    | none => simp [he] at hs
    | some t =>
      simp only [he, Option.map_some, Option.some.injEq] at hs
      rw [← hr.1, ← hs]
      by_cases hc : c.eval m = true <;> simp [hc, expPc?_sound he rfl]
  | ite c t e =>
    simp only [MOp.exec1] at hr
    simp only [opPcSuccs] at hs
    cases ht : opsPcSuccs m.pc t with
    | none => simp [ht] at hs
    | some ts =>
      cases he : opsPcSuccs m.pc e with
      | none => simp [ht, he] at hs
      | some es =>
        simp only [ht, he, Option.some.injEq] at hs
        rw [← hs]
        by_cases hc : c.eval m = true
        · rw [ite_eq_left hc] at hr
          exact List.mem_append_left es (opsPcSuccs_sound hr ht)
        · rw [ite_eq_right hc] at hr
          exact List.mem_append_right ts (opsPcSuccs_sound hr he)
  | sys => simp [opPcSuccs] at hs

theorem opsPcSuccs_sound {ops : List A64.Lower.Op} {m m' : MState 64 A64.Lower.Slot Arm64.State}
    {evs : List (Ev 64)} {succs : List Word}
    (hr : MOp.run A64.Lower.sem ops m = (.ok m', evs))
    (hs : opsPcSuccs m.pc ops = some succs) :
    m'.pc ∈ succs := by
  cases ops with
  | nil =>
    simp only [MOp.run, Prod.mk.injEq, Out.ok.injEq] at hr
    simp only [opsPcSuccs, Option.some.injEq] at hs
    rw [← hr.1, ← hs]; simp
  | cons op ops =>
    rw [MOp.run_cons] at hr
    cases h1 : MOp.exec1 A64.Lower.sem m op with
    | mk o1 ev1 =>
      rw [h1] at hr
      cases o1 with
      | fault => simp [seqR] at hr
      | trap => simp [seqR] at hr
      | ok m1 =>
        simp only [seqR] at hr
        cases h2 : MOp.run A64.Lower.sem ops m1 with
        | mk o2 ev2 =>
          rw [h2] at hr
          simp only [Prod.mk.injEq] at hr
          cases o2 with
          | fault => simp at hr
          | trap => simp at hr
          | ok m2 =>
            simp only [Out.ok.injEq] at hr
            have hm2 : m2 = m' := hr.1
            subst hm2
            simp only [opsPcSuccs] at hs
            cases hop : opPcSuccs m.pc op with
            | none => simp [hop] at hs
            | some ts =>
              have hpc1 := opPcSuccs_sound h1 hop
              cases ts with
              | nil => simp at hpc1
              | cons t1 rest =>
                cases rest with
                | nil =>
                  simp only [hop] at hs
                  have heq : m1.pc = t1 := by simpa using hpc1
                  rw [← heq] at hs
                  exact opsPcSuccs_sound h2 hs
                | cons t2 rest2 =>
                  simp only [hop] at hs
                  cases ops with
                  | nil =>
                    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hs
                    simp only [MOp.run, Prod.mk.injEq, Out.ok.injEq] at h2
                    rw [← h2.1, ← hs]; exact hpc1
                  | cons _ _ => simp at hs
end

mutual
/-- Decidable check that a micro-op never writes slot `r`. -/
def opPreserves (r : A64.Lower.Slot) : A64.Lower.Op → Bool
  | .setReg d _ => d != r
  | .load d _ _ => d != r
  | .opaque _ ds _ => !ds.contains r
  | .ite _ t e => opsPreserves r t && opsPreserves r e
  | _ => true

def opsPreserves (r : A64.Lower.Slot) : List A64.Lower.Op → Bool
  | [] => true
  | op :: ops => opPreserves r op && opsPreserves r ops
end

theorem mstate_setRegs_ne {w : Nat} {R A : Type} [DecidableEq R]
    (m : MState w R A) (ds : List R) (vs : List (BitVec w)) (r : R) (hr : r ∉ ds) :
    (m.setRegs ds vs).reg r = m.reg r := by
  induction ds generalizing m vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have hne : r ≠ d := fun h => hr (by simp [h])
      have hnin : r ∉ ds := fun h => hr (by simp [h])
      rw [MState.setRegs, ih (m.setReg d v) vs hnin]
      simp [MState.setReg, hne]

mutual
theorem opPreserves_sound {r : A64.Lower.Slot} {op : A64.Lower.Op}
    {m m' : MState 64 A64.Lower.Slot Arm64.State} {evs : List (Ev 64)}
    (hr : MOp.exec1 A64.Lower.sem m op = (.ok m', evs))
    (hp : opPreserves r op = true) :
    m'.reg r = m.reg r := by
  cases op with
  | setReg d e =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    simp only [opPreserves, bne_iff_ne] at hp
    rw [← hr.1]; simp [MState.setReg, Ne.symm hp]
  | load d a e =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr
      simp only [opPreserves, bne_iff_ne] at hp
      rw [← hr.1]; simp [MState.setReg, Ne.symm hp]
    · simp at hr
  | store a e v =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr; rw [← hr.1]
    · simp at hr
  | setFlags f | setPc _ =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr; rw [← hr.1]
  | branch c _ =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    by_cases hc : c.eval m = true <;> simp [hc] at hr <;> rw [← hr.1]
  | guard c =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr; rw [← hr.1]
    · simp at hr
  | «opaque» x ds srcs =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    have hnin : r ∉ ds := by simp [opPreserves] at hp; exact hp
    rw [← hr.1]
    exact mstate_setRegs_ne m ds _ r hnin
  | ite c t e =>
    simp only [MOp.exec1] at hr
    simp only [opPreserves, Bool.and_eq_true] at hp
    by_cases hc : c.eval m = true
    · rw [ite_eq_left hc] at hr; exact opsPreserves_sound hr hp.1
    · rw [ite_eq_right hc] at hr; exact opsPreserves_sound hr hp.2
  | sys => simp [MOp.exec1, MOp.step] at hr

theorem opsPreserves_sound {r : A64.Lower.Slot} {ops : List A64.Lower.Op}
    {m m' : MState 64 A64.Lower.Slot Arm64.State} {evs : List (Ev 64)}
    (hr : MOp.run A64.Lower.sem ops m = (.ok m', evs))
    (hp : opsPreserves r ops = true) :
    m'.reg r = m.reg r := by
  cases ops with
  | nil => simp [MOp.run] at hr; rw [← hr.1]
  | cons op ops =>
    rw [MOp.run_cons] at hr
    simp only [opsPreserves, Bool.and_eq_true] at hp
    cases h1 : MOp.exec1 A64.Lower.sem m op with
    | mk o1 ev1 =>
      rw [h1] at hr
      cases o1 with
      | fault | trap => simp [seqR] at hr
      | ok m1 =>
        simp only [seqR] at hr
        cases h2 : MOp.run A64.Lower.sem ops m1 with
        | mk o2 ev2 =>
          rw [h2] at hr
          cases o2 with
          | fault | trap => simp at hr
          | ok m2 =>
            simp only [Prod.mk.injEq, Out.ok.injEq] at hr
            rw [← hr.1, opsPreserves_sound h2 hp.2, opPreserves_sound h1 hp.1]
end

mutual
/-- Decidable check that a micro-op leaves both `flags` (NZCV) and `aux` (vector registers,
    memory metadata, status, etc.) untouched. -/
def opPureFlagsAux : A64.Lower.Op → Bool
  | .setFlags _ | .store _ _ _ | .sys => false
  | .opaque x _ _ =>
    match x with
    | .running | .value _ | .checkSpan _ _ | .pairPerm _ _ => true
    | _ => false
  | .ite _ t e => opsPureFlagsAux t && opsPureFlagsAux e
  | _ => true

def opsPureFlagsAux : List A64.Lower.Op → Bool
  | [] => true
  | op :: ops => opPureFlagsAux op && opsPureFlagsAux ops
end

theorem mstate_setRegs_flags_aux {w : Nat} {R A : Type} [DecidableEq R]
    (m : MState w R A) (ds : List R) (vs : List (BitVec w)) :
    (m.setRegs ds vs).flags = m.flags ∧ (m.setRegs ds vs).aux = m.aux := by
  induction ds generalizing m vs with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs => exact ih (m.setReg d v) vs

mutual
theorem opPureFlagsAux_sound {op : A64.Lower.Op}
    {m m' : MState 64 A64.Lower.Slot Arm64.State} {evs : List (Ev 64)}
    (hr : MOp.exec1 A64.Lower.sem m op = (.ok m', evs))
    (hp : opPureFlagsAux op = true) :
    m'.flags = m.flags ∧ m'.aux = m.aux := by
  cases op with
  | setReg d e =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    rw [← hr.1]; exact ⟨rfl, rfl⟩
  | load d a e =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr; rw [← hr.1]; exact ⟨rfl, rfl⟩
    · simp at hr
  | setPc _ =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    rw [← hr.1]; exact ⟨rfl, rfl⟩
  | branch c _ =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    by_cases hc : c.eval m = true <;> simp [hc] at hr <;> rw [← hr.1] <;> exact ⟨rfl, rfl⟩
  | guard c =>
    simp only [MOp.exec1, MOp.step] at hr
    split at hr
    · simp only [Prod.mk.injEq, Out.ok.injEq] at hr; rw [← hr.1]; exact ⟨rfl, rfl⟩
    · simp at hr
  | «opaque» x ds srcs =>
    simp only [MOp.exec1, MOp.step, Prod.mk.injEq, Out.ok.injEq] at hr
    cases x <;> simp only [opPureFlagsAux] at hp
    all_goals try contradiction
    all_goals (rw [← hr.1]; exact ⟨rfl, rfl⟩)
  | ite c t e =>
    simp only [MOp.exec1] at hr
    simp only [opPureFlagsAux, Bool.and_eq_true] at hp
    by_cases hc : c.eval m = true
    · rw [ite_eq_left hc] at hr; exact opsPureFlagsAux_sound hr hp.1
    · rw [ite_eq_right hc] at hr; exact opsPureFlagsAux_sound hr hp.2
  | setFlags _ | store _ _ _ | sys => simp [opPureFlagsAux] at hp

theorem opsPureFlagsAux_sound {ops : List A64.Lower.Op}
    {m m' : MState 64 A64.Lower.Slot Arm64.State} {evs : List (Ev 64)}
    (hr : MOp.run A64.Lower.sem ops m = (.ok m', evs))
    (hp : opsPureFlagsAux ops = true) :
    m'.flags = m.flags ∧ m'.aux = m.aux := by
  cases ops with
  | nil => simp [MOp.run] at hr; rw [← hr.1]; exact ⟨rfl, rfl⟩
  | cons op ops =>
    rw [MOp.run_cons] at hr
    simp only [opsPureFlagsAux, Bool.and_eq_true] at hp
    cases h1 : MOp.exec1 A64.Lower.sem m op with
    | mk o1 ev1 =>
      rw [h1] at hr
      cases o1 with
      | fault | trap => simp [seqR] at hr
      | ok m1 =>
        simp only [seqR] at hr
        cases h2 : MOp.run A64.Lower.sem ops m1 with
        | mk o2 ev2 =>
          rw [h2] at hr
          cases o2 with
          | fault | trap => simp at hr
          | ok m2 =>
            simp only [Prod.mk.injEq, Out.ok.injEq] at hr
            have ⟨hf1, ha1⟩ := opPureFlagsAux_sound h1 hp.1
            have ⟨hf2, ha2⟩ := opsPureFlagsAux_sound h2 hp.2
            rw [← hr.1]
            exact ⟨hf2.trans hf1, ha2.trans ha1⟩
end

/-! ## 2. AArch64 static successors and unified CFI + static-call scan -/

/-- Extract the `MOp.run` result directly from `A64.Lower.execute` via `A64.Lower.run_lower`. -/
theorem run_of_execute {i : Arm64.Instr} {ops : List A64.Lower.Op} {l l' : Arm64.State}
    (hl : A64.Lower.lower i = some ops) (hex : A64.Lower.execute i l = some l') :
    ∃ evs, MOp.run A64.Lower.sem ops (A64.Lower.view l) = (.ok (A64.Lower.view l'), evs) := by
  obtain ⟨trace, hrun, _⟩ := A64.Lower.run_lower hl l
  have his : (A64.Lower.execute i l).isSome = true := by simp [hex]
  have hl' : A64.exec i l = l' := by
    unfold A64.Lower.execute at hex; split at hex
    · exact Option.some.inj hex
    · cases hex
  rw [his, ite_eq_left rfl, hl'] at hrun
  exact ⟨trace, hrun⟩

/-- Static successors of an AArch64 instruction `i` at `pc`, directly via `opsPcSuccs` on its
    lowering (`none` for `br`, `blr`, `ret`, `svc`, or unlowered instructions). -/
def a64StaticSuccs (pc : Word) (i : Arm64.Instr) : Option (List Word) :=
  (A64.Lower.lower i).bind (opsPcSuccs pc)

theorem a64_step_succ {E : SysEnv} {img : A64Image} {l l' : Arm64.State} {i : Arm64.Instr}
    {succs : List Word} (st : stepM E img l l') (hf : img.fetch l.pc = some i)
    (hs : a64StaticSuccs l.pc i = some succs) : l'.pc ∈ succs := by
  rcases st with ⟨i', ops, hf', hl, _, _, hex⟩ | ⟨hh, _, _⟩
  · change img.fetch l.pc = some i' at hf'
    rw [hf] at hf'; cases hf'
    change A64.Lower.lower i = some ops at hl
    simp only [a64StaticSuccs, hl] at hs
    obtain ⟨evs, hr⟩ := run_of_execute hl hex
    exact opsPcSuccs_sound hr hs
  · change img.fetch l.pc = some (.system false 0#16) at hh
    rw [hf] at hh; cases hh
    simp [a64StaticSuccs, lower_svc_none] at hs

/-- Unified CFI + static-call check at `pc`: outside `D`, every static successor of `pc` lies
    outside `D`, OR equals `e` when `pc ∈ S` (allowing direct `bl e` at listed call sites). -/
def cfiCallOk (fetch : Word → Option Arm64.Instr) (D : Dom) (e : Word) (S : List Word)
    (pc : Word) : Bool :=
  decide (D.mem pc) ||
    match fetch pc with
    | none => true
    | some i =>
      match a64StaticSuccs pc i with
      | none => true
      | some succs => succs.all fun t => !decide (D.mem t) || (t == e && S.contains pc)

def cfiOk (fetch : Word → Option Arm64.Instr) (D : Dom) (e pc : Word) : Bool :=
  cfiOkG a64Mach a64StaticSuccs fetch D e pc

theorem cfiOk_of_cfiCallOk {fetch : Word → Option Arm64.Instr} {D : Dom} {e : Word}
    {S : List Word} {pc : Word} (h : cfiCallOk fetch D e S pc = true) :
    cfiOk fetch D e pc = true := by
  unfold cfiOk cfiOkG
  unfold cfiCallOk at h
  simp only [a64Mach, MixedMach.ofLowering, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl h
  · right
    cases hf : fetch pc with
    | none => simp
    | some i =>
      simp only [hf] at h ⊢
      cases hs : a64StaticSuccs pc i with
      | none => simp
      | some succs =>
        simp only [hs] at h ⊢
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        intro t ht
        rcases h t ht with h1 | ⟨h2, _⟩
        · exact .inl h1
        · exact .inr h2

/-- Leaf predicate for chunked `PTree` CFI + static-call scan (2 words per 8-byte leaf). -/
def chkLeaf (base T0 TS : Nat) (D : Dom) (e : Word) (S : List Word) (lo hi : Nat) :
    Nat → Nat → Nat → Bool :=
  wordLeaf (fun pc w =>
    decide (D.mem pc) ||
      match Arm64.decode w with
      | none => true
      | some i =>
        match a64StaticSuccs pc i with
        | none => true
        | some succs => succs.all fun t => !decide (D.mem t) || (t == e && S.contains pc))
    base T0 TS lo hi

theorem cfiCallOk_of_walks {d : Nat} {t : PTree d} {base T0 TS FS : Nat} {D : Dom} {e : Word}
    {S : List Word} (hFS : FS ≤ 8 * 2 ^ d) (hTS : T0 + TS ≤ FS) (hT0 : T0 % 4 = 0)
    (hw : base + TS < 2 ^ 64)
    (hwalk : ∀ x, T0 ≤ x → x < T0 + TS → ∃ lo hi, lo ≤ x ∧ x < hi ∧
      walkT (chkLeaf base T0 TS D e S lo hi) lo hi d t 0 0 = true) :
    ∀ pc, cfiCallOk (fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base)) D e S pc = true := by
  intro pc
  unfold cfiCallOk fetchG
  cases hfw : fetchW4 (treeGet d t T0 TS FS) (BitVec.ofNat 64 base) pc with
  | none => simp
  | some w =>
    have hpred := wordOk_of_walks hT0 hTS hFS hw hwalk pc hfw
    simpa [Option.bind_some] using hpred

/-- **AArch64 H-dyn** (`DynHypG` instantiated to `a64Mach` and `a64StaticSuccs`). -/
abbrev DynHyp (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) (D : Dom) (e : Word) :
    Prop :=
  DynHypG a64Mach a64StaticSuccs E img.fetch P s0 D e

/-- **AArch64 H-cfi from scan and H-dyn** (1-line wrapper around `cfiHyp_of_scanG`). -/
theorem cfiHyp_of_scan {E : SysEnv} {img : A64Image} {P : Dom} {s0 : Arm64.State} {D : Dom}
    {e : Word} (hscan : ∀ pc, cfiOk img.fetch D e pc = true) (h0 : AtEntry D e s0)
    (hdyn : DynHyp E img P s0 D e) : CfiHyp E img P s0 D e :=
  cfiHyp_of_scanG a64Mach (fun _ _ _ _ st hf hs => a64_step_succ st hf hs) hscan h0 hdyn

/-! ## 3. AArch64 Entry ABI invariant and `EntryHypM` -/

abbrev EntInv (D : Dom) (e : Word) (s : Arm64.State) : Prop :=
  EntInvG a64Mach (fun u => u.regs.read 30#5) (fun u => u.sp) D e s

theorem entInv_of_out {D : Dom} {e : Word} {s : Arm64.State} (h : ¬ D.mem s.pc) :
    EntInv D e s := entInvG_of_out a64Mach h

abbrev CallHyp (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) (D : Dom) (e : Word)
    (S : List Word) : Prop :=
  CallHypG a64Mach a64StaticSuccs E img.fetch P s0 D e S

abbrev CallSpHyp (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) (S : List Word) : Prop :=
  CallSpHypG a64Mach (fun u => u.sp) E img.fetch P s0 S

/-- Check that `pc` is a valid AArch64 call site to `e`: either `bl off` with `pc + off == e` or
    `blr r`, with return address `pc + 4` 4-byte aligned and outside `D`. -/
def callOk (fetch : Word → Option Arm64.Instr) (D : Dom) (e pc : Word) : Bool :=
  match fetch pc with
  | some (.bl off) =>
    (pc + off == e) && decide ((pc + 4).toNat % 4 = 0) && !decide (D.mem (pc + 4))
  | some (.blr _) =>
    decide ((pc + 4).toNat % 4 = 0) && !decide (D.mem (pc + 4))
  | _ => false

/-- Check that an instruction inside region `D` (entry `e`) preserves `sp` and `x30`, is lowered
    (no `svc`), and either returns via `ret x30` or has static successors that stay 4-aligned from
    `e` whenever they remain in `D`. -/
def regionOk (fetch : Word → Option Arm64.Instr) (D : Dom) (e pc : Word) : Bool :=
  match fetch pc with
  | none => false
  | some i =>
    match A64.Lower.lower i with
    | none => false
    | some ops =>
      sysFree ops && opsPreserves .sp ops && opsPreserves (.gpr 30#5) ops &&
        match i with
        | .ret (.gpr 30#5) => true
        | _ =>
          match opsPcSuccs pc ops with
          | none => false
          | some succs => succs.all fun t => !decide (D.mem t) || (t - e).toNat % 4 == 0

theorem a64_call_step {E : SysEnv} {img : A64Image} {D : Dom} {e : Word} {l l' : Arm64.State}
    (hc : callOk img.fetch D e l.pc = true) (st : stepM E img l l')
    (hsp : l.sp.toNat % 16 = 0) :
    l'.sp.toNat % 16 = 0 ∧ (l'.regs.read 30#5).toNat % 4 = 0 ∧ ¬ D.mem (l'.regs.read 30#5) := by
  cases hf : img.fetch l.pc with
  | none => simp [callOk, hf] at hc
  | some i =>
    cases i with
    | bl off =>
      simp only [callOk, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hc
      rcases st with ⟨i', _, hf', _, _, _, hex⟩ | ⟨hh, _, _⟩
      · change img.fetch l.pc = some i' at hf'; rw [hf] at hf'; cases hf'
        change A64.Lower.execute (.bl off) l = some l' at hex
        unfold A64.Lower.execute at hex
        split at hex
        · have hl' := Option.some.inj hex
          subst hl'
          simp only [A64.exec, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.writeReg64,
            Arm64.RegFile.read, Arm64.RegFile.write]
          exact ⟨hsp, by simpa using hc.1.2, by simpa using hc.2⟩
        · cases hex
      · change img.fetch l.pc = some (.system false 0#16) at hh; rw [hf] at hh; cases hh
    | blr r =>
      simp only [callOk, hf, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hc
      rcases st with ⟨i', _, hf', _, _, _, hex⟩ | ⟨hh, _, _⟩
      · change img.fetch l.pc = some i' at hf'; rw [hf] at hf'; cases hf'
        change A64.Lower.execute (.blr r) l = some l' at hex
        unfold A64.Lower.execute at hex
        split at hex
        · have hl' := Option.some.inj hex
          subst hl'
          simp only [A64.exec, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.writeReg64,
            Arm64.RegFile.read, Arm64.RegFile.write]
          exact ⟨hsp, by simpa using hc.1, by simpa using hc.2⟩
        · cases hex
      · change img.fetch l.pc = some (.system false 0#16) at hh; rw [hf] at hh; cases hh
    | _ => simp [callOk, hf] at hc

theorem a64_region_step {E : SysEnv} {img : A64Image} {D : Dom} {e : Word}
    (hreg : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → regionOk img.fetch D e pc = true)
    {l l' : Arm64.State} (hl : live l) (hD : D.mem l.pc) (st : stepM E img l l')
    (hi : EntInv D e l) : EntInv D e l' := by
  obtain ⟨hal, hsp, hra4, hraOut⟩ := hi hl hD
  have hok := hreg l.pc hD hal
  cases hf : img.fetch l.pc with
  | none => simp [regionOk, hf] at hok
  | some i =>
    simp only [regionOk, hf] at hok
    cases hlow : A64.Lower.lower i with
    | none => simp [hlow] at hok
    | some ops =>
      simp only [hlow, Bool.and_eq_true] at hok
      obtain ⟨⟨⟨_, hps⟩, hplr⟩, hctl⟩ := hok
      rcases st with ⟨i', ops', hf', hl', _, _, hex⟩ | ⟨hh, _, _⟩
      · change img.fetch l.pc = some i' at hf'; rw [hf] at hf'; cases hf'
        change A64.Lower.lower i = some ops' at hl'; rw [hlow] at hl'; cases hl'
        obtain ⟨evs, hr⟩ := run_of_execute hlow hex
        have hsp' : l'.sp = l.sp := opsPreserves_sound hr hps
        have hlr' : l'.regs.read 30#5 = l.regs.read 30#5 := opsPreserves_sound hr hplr
        intro _ hD'
        refine ⟨?_, by change l'.sp.toNat % 16 = 0; rw [hsp']; exact hsp,
          by change (l'.regs.read 30#5).toNat % 4 = 0; rw [hlr']; exact hra4,
          by change ¬ D.mem (l'.regs.read 30#5); rw [hlr']; exact hraOut⟩
        cases i with
        | ret rn =>
          cases rn with
          | gpr idx =>
            by_cases h30 : idx = 30#5
            · subst h30
              change A64.Lower.execute (.ret (.gpr 30#5)) l = some l' at hex
              unfold A64.Lower.execute at hex
              split at hex
              · have he := Option.some.inj hex; subst he
                have hpcR : (A64.exec (.ret (.gpr 30#5)) l).pc = l.regs.read 30#5 := rfl
                change D.mem (A64.exec (.ret (.gpr 30#5)) l).pc at hD'
                rw [hpcR] at hD'
                exact absurd hD' hraOut
              · cases hex
            · cases hsucc : opsPcSuccs l.pc ops with
              | none => simp [h30, hsucc] at hctl
              | some succs =>
                have hm : l'.pc ∈ succs := opsPcSuccs_sound hr hsucc
                have hctl' : succs.all (fun t => !decide (D.mem t) || (t - e).toNat % 4 == 0) = true := by
                  simpa [h30, hsucc] using hctl
                have ht := List.all_eq_true.mp hctl' l'.pc hm
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at ht
                exact ht.resolve_left (fun hn => hn hD')
          | sp | xzr =>
            cases hsucc : opsPcSuccs l.pc ops with
            | none => simp [hsucc] at hctl
            | some succs =>
              have hm : l'.pc ∈ succs := opsPcSuccs_sound hr hsucc
              simp only [hsucc, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, beq_iff_eq] at hctl
              exact (hctl l'.pc hm).resolve_left (fun hn => hn hD')
        | _ =>
          cases hsucc : opsPcSuccs l.pc ops with
          | none => simp [hsucc] at hctl
          | some succs =>
            have hm : l'.pc ∈ succs := opsPcSuccs_sound hr hsucc
            simp only [hsucc, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, beq_iff_eq] at hctl
            exact (hctl l'.pc hm).resolve_left (fun hn => hn hD')
      · change img.fetch l.pc = some (.system false 0#16) at hh; rw [hf] at hh; cases hh
        rw [lower_svc_none] at hlow; cases hlow

/-- Valuation reading each input variable of a `freePre` signature from an `Arm64.State`. -/
def freeValA64 (σ : Typed.Sig) (s : Arm64.State) : Typed.Val := fun x =>
  match σ.inRegs.find? (fun p => p.2 == Typed.IExpr.var x) with
  | some p => (A64.reg s p.1).toNat
  | none => 0

theorem pre_of_free_a64 {σ : Typed.Sig} (h : freePre σ = true) (T : Typed.TokEnv)
    (s : Arm64.State) : ∃ a : Typed.Val × Typed.TokFp, A64.Sig.Pre σ T a.1 a.2 s := by
  simp only [freePre, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hpre, hcaps⟩, hst⟩, hvar⟩, hdist⟩ := h
  refine ⟨(freeValA64 σ s, fun _ => []), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hc, ht⟩ := hvar p hp
    obtain ⟨r, ⟨c, ts⟩⟩ := p
    simp only at hc ht ⊢
    subst hc
    match ts, ht with
    | [(1, x)], _ =>
      have hfind : ∃ q, σ.inRegs.find? (fun p => p.2 == Typed.IExpr.var x) = some q := by
        apply Option.isSome_iff_exists.mp
        rw [List.find?_isSome]
        exact ⟨_, hp, by simp [Typed.IExpr.var]⟩
      obtain ⟨q, hq⟩ := hfind
      have hqm := List.mem_of_find?_eq_some hq
      have hqe : q.2 = Typed.IExpr.var x := by simpa using List.find?_some hq
      have hr : q.1 = r := by
        rcases hdist q hqm ⟨r, ⟨0, [(1, x)]⟩⟩ hp with h1 | h1
        · exact absurd (hqe.trans rfl) h1
        · exact h1
      simp only [Typed.HasInt, Typed.IExpr.eval, freeValA64, hq, hr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero, Int.zero_add]
  · show Typed.Constr.eval _ σ.pre = true
    revert hpre; cases σ.pre <;> simp [Typed.Constr.eval]
  · intro c hc; rw [List.isEmpty_iff.mp hcaps] at hc; cases hc
  · intro i j hi; rw [List.isEmpty_iff.mp hcaps] at hi; cases hi
  · intro c hc; rw [List.isEmpty_iff.mp hcaps] at hc; cases hc
  · rw [hst]; exact Nat.zero_le _

/-- The domain of a single AArch64 typed function `f`. -/
def regionDL (f : A64.Fn) (_add : List A64.Fn := []) : Dom := [(f.entry, 4 * f.size)]
def regionDR (f : A64.Fn) (_add : List A64.Fn := []) : Dom := [(f.entry, 4 * f.size)]

/-- Entry precondition for a region `fnL` on AArch64: `A64.Entry`, `A64.Sig.Pre`, `Mapped`,
    `Protected`. -/
def sigPre (fnL : A64.Fn) (T : Typed.TokEnv) (s : Arm64.State) : Prop :=
  A64.Entry (regionDL fnL) fnL.entry s ∧
  ∃ a : Typed.Val × Typed.TokFp,
    A64.Sig.Pre fnL.sig T a.1 a.2 s ∧
    A64.Mapped ((A64.Sig.spec fnL.sig T).perm a s) s.mem ∧
    (∀ x, ((A64.Sig.spec fnL.sig T).perm a s).writable x → ¬ (regionDL fnL).mem x)

/-- **H-pre**: at every reached entry state of `fnL`, `fnL.sig`'s entry conditions hold. -/
def PreHyp (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) (fnL : A64.Fn)
    (T : Typed.TokEnv) : Prop :=
  ∀ l, ReachedM E img P s0 l → live l → l.pc = fnL.entry →
    ∃ a : Typed.Val × Typed.TokFp,
      A64.Sig.Pre fnL.sig T a.1 a.2 l ∧
      A64.Mapped ((A64.Sig.spec fnL.sig T).perm a l) l.mem ∧
      (∀ x, ((A64.Sig.spec fnL.sig T).perm a l).writable x → ¬ (regionDL fnL).mem x)

theorem noFp_perm_false {σ : Typed.Sig} (hc : σ.entryCaps.isEmpty = true) (hs : σ.stack = 0)
    (T : Typed.TokEnv) (a : Typed.Val × Typed.TokFp) (s : Arm64.State) :
    (∀ x, ¬ ((A64.Sig.spec σ T).perm a s).readable x) ∧
    (∀ x, ¬ ((A64.Sig.spec σ T).perm a s).writable x) := by
  have he : σ.entryCaps = [] := List.isEmpty_iff.mp hc
  have hwr : ∀ x, ¬ ((A64.Sig.spec σ T).perm a s).writable x := by
    intro x ⟨r, hr, hx⟩
    simp only [A64.Spec.perm, A64.Sig.spec, Typed.Sig.writeRegions, he, hs, List.filter_nil,
      List.flatMap_nil, List.nil_append, List.mem_singleton] at hr
    rw [hr] at hx
    simp [A64.Spec.stackRegion, Shared.Region.mem] at hx
  refine ⟨fun x ⟨r, hr, hx⟩ => ?_, hwr⟩
  simp only [A64.Spec.perm, A64.Sig.spec, Typed.Sig.readRegions, Typed.Sig.writeRegions, he, hs,
    List.filter_nil, List.flatMap_nil, List.nil_append, List.mem_singleton] at hr
  rw [hr] at hx
  simp [A64.Spec.stackRegion, Shared.Region.mem] at hx

theorem preHyp_of_free {E : SysEnv} {img : A64Image} {P : Dom} {s0 : Arm64.State} {fnL : A64.Fn}
    {T : Typed.TokEnv} (hf : freePre fnL.sig = true) : PreHyp E img P s0 fnL T := by
  intro l _ _ _
  obtain ⟨a, hpre⟩ := pre_of_free_a64 hf T l
  have hcopy := hf
  simp only [freePre, Bool.and_eq_true, beq_iff_eq] at hcopy
  obtain ⟨hnoR, hnoW⟩ := noFp_perm_false hcopy.1.1.1.2 hcopy.1.1.2 T a l
  exact ⟨a, hpre, ⟨fun x hx => absurd hx (hnoR x), fun x hx => absurd hx (hnoW x)⟩,
    fun x hx => absurd hx (hnoW x)⟩

/-- **AArch64 H-entry**: at every reached entry state of `fnL`, `sigPre fnL T` holds. -/
def EntryHypM (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) (fnL : A64.Fn)
    (T : Typed.TokEnv) : Prop :=
  ∀ l, ReachedM E img P s0 l → live l → l.pc = fnL.entry → sigPre fnL T l

/-- **AArch64 H-entry from scans**, supporting both static `bl` and dynamic `blr` calls! -/
theorem entryHyp_of_scanP (T : Typed.TokEnv) {E : SysEnv} {img : A64Image} {P : Dom}
    {s0 : Arm64.State} {fnL : A64.Fn} {S : List Word}
    (hcfi : CfiHyp E img P s0 (regionDL fnL) fnL.entry)
    (hcallScan : ∀ pc, cfiCallOk img.fetch (regionDL fnL) fnL.entry S pc = true)
    (hreg : ∀ pc, (regionDL fnL).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
      regionOk img.fetch (regionDL fnL) fnL.entry pc = true)
    (hcalls : ∀ pc ∈ S, callOk img.fetch (regionDL fnL) fnL.entry pc = true)
    (hpre : PreHyp E img P s0 fnL T)
    (hentMem : (regionDL fnL).mem fnL.entry)
    (h0 : EntInv (regionDL fnL) fnL.entry s0)
    (hcall : CallHyp E img P s0 (regionDL fnL) fnL.entry S)
    (hsp : CallSpHyp E img P s0 S) :
    EntryHypM E img P s0 fnL T := by
  intro l reach hl hpc
  have hinv := entInv_reachedG a64Mach hcfi
    (fun u v _ hD st iu => a64_region_step hreg (by
      rcases st with ⟨_, _, _, _, _, _, hex⟩ | ⟨_, hlu, _⟩
      · change A64.Lower.execute _ u = some v at hex
        unfold A64.Lower.execute at hex; split at hex
        · rename_i hrun; exact hrun.1
        · cases hex
      · exact hlu) hD st iu)
    (fun u v i succs _ hD st _ hv hf hs => by
      have hm := a64_step_succ st hf hs
      change v.pc = fnL.entry at hv
      rw [hv] at hm
      have hsc := hcallScan u.pc
      change ¬ (regionDL fnL).mem u.pc at hD
      change img.fetch u.pc = some i at hf
      change a64StaticSuccs u.pc i = some succs at hs
      simp only [cfiCallOk, hD, decide_false, Bool.false_or, hf, hs, List.all_eq_true] at hsc
      have he := hsc fnL.entry hm
      simp only [hentMem, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        beq_self_eq_true, true_and] at he
      exact List.contains_iff_mem.mp he)
    (fun u v _ hS st _ _ hspu => a64_call_step (hcalls u.pc hS) st hspu)
    h0 hcall hsp reach
  obtain ⟨_, hspL, hra4, hraOut⟩ := hinv hl (by change (regionDL fnL).mem l.pc; rw [hpc]; exact hentMem)
  have hal : aligned (A64.reg l A64.Reg.x30) 4 := by
    change (l.regs.read 30#5).toNat % 4 = 0
    exact hra4
  have hspAl : aligned (A64.reg l A64.Reg.sp) 16 := by
    change l.sp.toNat % 16 = 0
    exact hspL
  have hret : ¬ (regionDL fnL).mem (A64.reg l A64.Reg.x30) := by
    change ¬ (regionDL fnL).mem (l.regs.read 30#5)
    exact hraOut
  exact ⟨⟨hpc, hl, hret, hal, hspAl⟩, hpre l reach hl hpc⟩

/-! ## 4. Region certificate bridge (`regionChecks`, `typedSeg`, `Seg.ofEq`, `refineMR`) -/

/-- Candidate signature has no entry capabilities and zero stack (`RdHyp` vacuous). -/
def noFpR (fR : A64.Fn) : Bool := fR.sig.entryCaps.isEmpty && fR.sig.stack == 0

/-- Every AArch64 general register `x0..x30` and `sp` (31) is observed by the certificate
    (either in `X.outs` or in `A64.preservedRegs`). -/
def outsAll (X : Rel.Cert) : Bool :=
  (List.range 32).all fun r =>
    X.outs.any (fun p => p.val == r) || A64.preservedRegs.any (fun p => p.val == r)

/-- Every instruction in `c` lowers to a `sys`-free micro-op list that:
    1. leaves `flags` (NZCV), `aux` (SIMD/status/memory metadata), and raw GPR slot 31 untouched;
    2. preserves `x30` (`lr`) and either returns via `ret x30` or jumps only to 4-aligned PCs
       relative to `c.base` (so every in-region step stays 4-aligned from `c.base`). -/
def noFlagsAuxCode (c : Code) : Bool :=
  (List.range c.words.size).all fun k =>
    match c.words[k]? with
    | none => false
    | some w =>
      let pc := c.base + BitVec.ofNat 64 (4 * k)
      match Arm64.decode w with
      | none => false
      | some i =>
        match A64.Lower.lower i with
        | none => false
        | some ops =>
          sysFree ops && opsPureFlagsAux ops && opsPreserves (.gpr 31#5) ops &&
            opsPreserves (.gpr 30#5) ops &&
            match i with
            | .ret (.gpr 30#5) => true
            | _ =>
              match opsPcSuccs pc ops with
              | none => false
              | some succs =>
                succs.all fun t => !decide (Shared.Dom.mem [(c.base, 4 * c.words.size)] t) ||
                  (t - c.base).toNat % 4 == 0

/-- Combined kernel check for an AArch64 region pair (`RegionOk.region_ok`). -/
def regionChecks (cL cR : Code) (fL fR : A64.Fn) (X : Rel.Cert) : Bool :=
  A64.Rel.typedLeafOk fL cL && fL.callees.isEmpty &&
  A64.Rel.typedLeafOk fR cR && fR.callees.isEmpty &&
  A64.Rel.checkUV cL (regionDL fL) fL.entry cR (regionDR fR) fR.entry X &&
  A64.Rel.uniOkWith fL fR X &&
  A64.Rel.sigPreOk2 fL.sig fR.sig X.pre &&
  A64.Rel.sigWeaker fL.sig fR.sig &&
  fR.sig.memFree &&
  (cL.base == fL.entry) && (cL.words.size == fL.size) &&
  (cR.base == fR.entry) && (cR.words.size == fR.size) &&
  noFlagsAuxCode cL &&
  noFlagsAuxCode cR

theorem noFlagsAux_at {c : Code} (h : noFlagsAuxCode c = true) {k : Nat} (hk : k < c.words.size) :
    ∃ w i ops, c.words[k]? = some w ∧ Arm64.decode w = some i ∧ A64.Lower.lower i = some ops ∧
      sysFree ops = true ∧ opsPureFlagsAux ops = true ∧
      opsPreserves (.gpr 31#5) ops = true ∧ opsPreserves (.gpr 30#5) ops = true ∧
      (i = .ret (.gpr 30#5) ∨ ∃ succs, opsPcSuccs (c.base + BitVec.ofNat 64 (4 * k)) ops = some succs ∧
        ∀ t ∈ succs, Shared.Dom.mem [(c.base, 4 * c.words.size)] t → (t - c.base).toNat % 4 = 0) := by
  have hall := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  cases hw : c.words[k]? with
  | none => simp [hw] at hall
  | some w =>
    simp only [hw] at hall
    cases hd : Arm64.decode w with
    | none => simp [hd] at hall
    | some i =>
      simp only [hd] at hall
      cases hlow : A64.Lower.lower i with
      | none => simp [hlow] at hall
      | some ops =>
        simp only [hlow, Bool.and_eq_true] at hall
        obtain ⟨⟨⟨⟨hsf, hpfa⟩, hp31⟩, hp30⟩, hctl⟩ := hall
        refine ⟨w, i, ops, rfl, hd, hlow, hsf, hpfa, hp31, hp30, ?_⟩
        cases i with
        | ret rn =>
          cases rn with
          | gpr idx =>
            by_cases h30 : idx = 30#5
            · subst h30; exact .inl rfl
            · right
              cases hsc : opsPcSuccs (c.base + BitVec.ofNat 64 (4 * k)) ops with
              | none => simp [h30, hsc] at hctl
              | some succs =>
                refine ⟨succs, rfl, fun t ht hmem => ?_⟩
                have hctl' : succs.all (fun t => !decide (Shared.Dom.mem [(c.base, 4 * c.words.size)] t) ||
                    (t - c.base).toNat % 4 == 0) = true := by simpa [h30, hsc] using hctl
                have := List.all_eq_true.mp hctl' t ht
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
                exact this.resolve_left (fun hn => hn hmem)
          | sp | xzr =>
            right
            cases hsc : opsPcSuccs (c.base + BitVec.ofNat 64 (4 * k)) ops with
            | none => simp [hsc] at hctl
            | some succs =>
              refine ⟨succs, rfl, fun t ht hmem => ?_⟩
              simp only [hsc, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, beq_iff_eq] at hctl
              exact (hctl t ht).resolve_left (fun hn => hn hmem)
        | _ =>
          right
          cases hsc : opsPcSuccs (c.base + BitVec.ofNat 64 (4 * k)) ops with
          | none => simp [hsc] at hctl
          | some succs =>
            refine ⟨succs, rfl, fun t ht hmem => ?_⟩
            simp only [hsc, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, beq_iff_eq] at hctl
            exact (hctl t ht).resolve_left (fun hn => hn hmem)

theorem noFlagsAux_step {c : Code} (h : noFlagsAuxCode c = true) {P : Perm}
    {s t : Arm64.State} (st : A64.Step c P s t)
    (hret : ¬ Shared.Dom.mem [(c.base, 4 * c.words.size)] (s.regs.read 30#5)) :
    (A64.Lower.view t).flags = (A64.Lower.view s).flags ∧
    (A64.Lower.view t).aux = (A64.Lower.view s).aux ∧
    (A64.Lower.view t).reg (.gpr 31#5) = (A64.Lower.view s).reg (.gpr 31#5) ∧
    t.regs.read 30#5 = s.regs.read 30#5 ∧
    (Shared.Dom.mem [(c.base, 4 * c.words.size)] t.pc → (t.pc - c.base).toNat % 4 = 0) := by
  cases st with
  | @exec i hrun hi _ hrun' =>
    unfold A64.instrAt Code.fetch at hi
    dsimp only at hi
    split at hi
    · rename_i hal
      cases hw : c.words[(s.pc - c.base).toNat / 4]? with
      | none => rw [hw] at hi; cases hi
      | some w =>
        rw [hw] at hi
        simp only [Option.bind_some] at hi
        have hk : (s.pc - c.base).toNat / 4 < c.words.size :=
          (Array.getElem?_eq_some_iff.mp hw).1
        obtain ⟨w', i', ops, hw', hd', hlow, _, hpfa, hp31, hp30, hctl⟩ := noFlagsAux_at h hk
        rw [hw] at hw'; cases hw'; rw [hi] at hd'; cases hd'
        have hex : A64.Lower.execute i s = some (A64.exec i s) := by
          simp [A64.Lower.execute, hrun, hrun']
        obtain ⟨evs, hr⟩ := run_of_execute hlow hex
        have ⟨hf, ha⟩ := opsPureFlagsAux_sound hr hpfa
        have hg31 := opsPreserves_sound hr hp31
        have hg30 := opsPreserves_sound hr hp30
        refine ⟨hf, ha, hg31, hg30, fun hmemT => ?_⟩
        rcases hctl with rfl | ⟨succs, hsc, hall⟩
        · have : (A64.exec (.ret (.gpr 30#5)) s).pc = s.regs.read 30#5 := rfl
          exact absurd (this ▸ hmemT) hret
        · have hpc : c.base + BitVec.ofNat 64 (4 * ((s.pc - c.base).toNat / 4)) = s.pc := by
            have h4 : 4 * ((s.pc - c.base).toNat / 4) = (s.pc - c.base).toNat := by omega
            rw [h4, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
          rw [hpc] at hsc
          have hmemS : (A64.exec i s).pc ∈ succs := opsPcSuccs_sound hr hsc
          exact hall _ hmemS hmemT
    · simp at hi
  | @ext i _ he _ _ =>
    unfold A64.extAt Code.fetch at he
    dsimp only at he
    split at he
    · cases hw : c.words[(s.pc - c.base).toNat / 4]? with
      | none => rw [hw] at he; cases he
      | some w =>
        have hk : (s.pc - c.base).toNat / 4 < c.words.size :=
          (Array.getElem?_eq_some_iff.mp hw).1
        obtain ⟨w', i', _, hw', hd', _⟩ := noFlagsAux_at h hk
        rw [hw] at hw'; cases hw'
        rw [hw] at he
        simp [A64.decodeAll, hd'] at he
    · simp at he
  | @svc _ _ hi _ _ =>
    unfold A64.instrAt Code.fetch at hi
    dsimp only at hi
    split at hi
    · cases hw : c.words[(s.pc - c.base).toNat / 4]? with
      | none => rw [hw] at hi; cases hi
      | some w =>
        have hk : (s.pc - c.base).toNat / 4 < c.words.size :=
          (Array.getElem?_eq_some_iff.mp hw).1
        obtain ⟨w', i', _, hw', hd', hlow, _⟩ := noFlagsAux_at h hk
        rw [hw] at hw'; cases hw'
        rw [hw] at hi
        simp only [Option.bind_some] at hi
        rw [hi] at hd'; cases hd'
        rw [lower_svc_none] at hlow; cases hlow
    · simp at hi

theorem noFlagsAux_run {c : Code} (h : noFlagsAuxCode c = true) {P : Perm}
    {s t : Arm64.State} (hret : ¬ Shared.Dom.mem [(c.base, 4 * c.words.size)] (s.regs.read 30#5))
    (run : Core.Run (A64.Step c P) (A64.InD [(c.base, 4 * c.words.size)]) s t) :
    (A64.Lower.view t).flags = (A64.Lower.view s).flags ∧
    (A64.Lower.view t).aux = (A64.Lower.view s).aux ∧
    (A64.Lower.view t).reg (.gpr 31#5) = (A64.Lower.view s).reg (.gpr 31#5) := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | step _ st _ ih =>
    have ⟨hf1, ha1, hg1, hlr1, _⟩ := noFlagsAux_step h st hret
    have ⟨hf2, ha2, hg2⟩ := ih (hlr1 ▸ hret)
    exact ⟨hf2.trans hf1, ha2.trans ha1, hg2.trans hg1⟩

/-- Every step of `stepM E img` inside `c` matches `A64.Step c Perm.top` on 4-aligned PCs when
    `bindB img c = true`. -/
theorem step_a64_of_stepM {E : SysEnv} {img : A64Image} {c : Code} (hb : bindB img c = true)
    {s t : Arm64.State} (hmem : Shared.Dom.mem [(c.base, 4 * c.words.size)] s.pc)
    (hal : (s.pc - c.base).toNat % 4 = 0)
    (st : stepM E img s t) : A64.Step c Perm.top s t := by
  obtain ⟨i, hci, hfi, _, hne, _⟩ := bindB_code hb hmem hal
  rcases st with ⟨i', _, hfi', _, _, hiok, hex⟩ | ⟨hh, _, _⟩
  · change img.fetch s.pc = some i' at hfi'
    rw [hfi] at hfi'; cases hfi'
    exact (ReplaceCtxA64.checkedStep_iff hci hne).mpr ⟨i, hci, hiok, hex⟩
  · change img.fetch s.pc = some (.system false 0#16) at hh
    rw [hfi] at hh; exact absurd (Option.some.inj hh) hne

theorem stepM_of_step_a64 {E : SysEnv} {img : A64Image} {c : Code} (hb : bindB img c = true)
    {P : Perm} {s t : Arm64.State} (hmem : Shared.Dom.mem [(c.base, 4 * c.words.size)] s.pc)
    (hal : (s.pc - c.base).toNat % 4 = 0)
    (st : A64.Step c P s t) : stepM E img s t := by
  obtain ⟨i, hci, hfi, hext, hne, hlow⟩ := bindB_code hb hmem hal
  have stTop := A64.Rel.step_top st
  cases stTop with
  | exec hrun hi hiokTop hrun' =>
    rw [hci] at hi; cases hi
    obtain ⟨ops, hl, hsf⟩ := lowerOk_spec hlow
    exact .inl ⟨i, ops, hfi, hl, hsf, hiokTop, by
      change A64.Lower.execute i s = some (A64.exec i s)
      simp [A64.Lower.execute, hrun, hrun']⟩
  | ext _ he _ _ => rw [hext] at he; cases he
  | svc _ hi _ _ => rw [hci] at hi; exact absurd (Option.some.inj hi) hne

theorem run_a64_of_stepM {E : SysEnv} {img : A64Image} {c : Code} (hb : bindB img c = true)
    (hpure : noFlagsAuxCode c = true) {s t : Arm64.State}
    (hal : (s.pc - c.base).toNat % 4 = 0)
    (hret : ¬ Shared.Dom.mem [(c.base, 4 * c.words.size)] (s.regs.read 30#5))
    (run : Core.Run (stepM E img) (inP [(c.base, 4 * c.words.size)]) s t) :
    A64.Rel.Run c [(c.base, 4 * c.words.size)] s t := by
  induction run with
  | done h => exact .done h
  | @step u v w hu st rest ih =>
    have stA := step_a64_of_stepM hb hu.1 hal st
    have ⟨_, _, _, hlr1, halV⟩ := noFlagsAux_step hpure stA hret
    by_cases hv : Shared.Dom.mem [(c.base, 4 * c.words.size)] v.pc
    · exact .step hu stA (ih (halV hv) (hlr1 ▸ hret))
    · cases rest with
      | done => exact .step hu stA (.done (fun h => hv h.1))
      | step hv' _ _ => exact absurd hv'.1 hv

/-- Simulate a `noFp` (zero-permission) `A64.Step c P` run on `stepM E imgR` from a state `r`
    agreeing with `l` outside `Z`. -/
theorem sim_noFp_run {E : SysEnv} {imgR : A64Image} {cR : Code} {P : Perm} {Z : Word → Prop}
    (hbR : bindB imgR cR = true) (hpureR : noFlagsAuxCode cR = true)
    (hnoR : ∀ x, ¬ P.readable x)
    {l r l' : Arm64.State} (hal : (l.pc - cR.base).toNat % 4 = 0)
    (hret : ¬ Shared.Dom.mem [(cR.base, 4 * cR.words.size)] (l.regs.read 30#5))
    (ag : AgM A64.Lower.isa Z l r)
    (run : Core.Run (A64.Step cR P) (A64.InD [(cR.base, 4 * cR.words.size)]) l l') :
    ∃ r', Core.Run (stepM E imgR) (inP [(cR.base, 4 * cR.words.size)]) r r' ∧
      AgM A64.Lower.isa Z l' r' := by
  induction run generalizing r with
  | @done s hdone =>
    refine ⟨r, .done (fun hr => hdone ⟨by
      have hpc : s.pc = r.pc := agm_pc ag
      change Shared.Dom.mem _ s.pc; rw [hpc]; exact hr.1,
      (live_ag ag).mpr hr.2⟩), ag⟩
  | @step u v w hu st rest ih =>
    have stM : stepM E imgR u v := stepM_of_step_a64 hbR hu.1 hal st
    have ⟨_, _, _, hlr1, halV⟩ := noFlagsAux_step hpureR st hret
    obtain ⟨i, hci, hfi, hext, hne, hlow⟩ := bindB_code hbR hu.1 hal
    have hmiss : ∀ i' ops', imgR.fetch u.pc = some i' → A64.Lower.lower i' = some ops' →
        ∀ e ∈ (MOp.run A64.Lower.sem ops' (A64.Lower.view u)).2, MissesRd Z e := by
      intro i' ops' hfi' hl' e he
      change imgR.fetch u.pc = some i' at hfi'
      rw [hfi] at hfi'; cases hfi'
      cases st with
      | exec hrun hi hiok hrun' =>
        rw [hci] at hi; cases hi
        obtain ⟨trace, htr, hacc⟩ := A64.Lower.run_lower hl' u
        have hex : (A64.Lower.execute i u).isSome = true := by
          simp [A64.Lower.execute, hrun, hrun']
        have htr2 : (MOp.run A64.Lower.sem ops' (A64.Lower.view u)).2 = trace :=
          congrArg Prod.snd htr
        rw [htr2] at he
        have hall := (hacc hex P).mp hiok e he
        cases e with
        | wr _ _ => trivial
        | rd a n =>
          intro k hk
          exact absurd (hall k hk) (hnoR _)
      | ext _ he' _ _ => rw [hext] at he'; cases he'
      | svc _ hi _ _ => rw [hci] at hi; exact absurd (Option.some.inj hi) hne
    have hnh : ¬ a64Mach.isHandoff imgR.fetch u.pc := by
      change imgR.fetch u.pc ≠ some (.system false 0#16)
      rw [hfi]; exact fun h => hne (Option.some.inj h)
    obtain ⟨r1, stR, ag1⟩ := a64Mach.step_congr stM hnh rfl hmiss ag
    have hrIn : inP [(cR.base, 4 * cR.words.size)] r :=
      ⟨by have hpc : u.pc = r.pc := agm_pc ag
          change Shared.Dom.mem _ r.pc; rw [← hpc]; exact hu.1,
       (live_ag ag).mp hu.2⟩
    by_cases hv : Shared.Dom.mem [(cR.base, 4 * cR.words.size)] v.pc
    · obtain ⟨r', runR, ag'⟩ := ih (halV hv) (hlr1 ▸ hret) ag1
      exact ⟨r', .step hrIn stR runR, ag'⟩
    · cases rest with
      | done =>
        exact ⟨r1, .step hrIn stR (.done fun h => hv (by
          have hpc : v.pc = r1.pc := agm_pc ag1
          change Shared.Dom.mem _ v.pc; rw [hpc]; exact h.1)), ag1⟩
      | step hv' _ _ => exact absurd hv'.1 hv

/-- Combine `A64.Rel.Obs.Eq` (zone 0, all 32 regs) with `noFlagsAux_run` to obtain full
    `AgM A64.Lower.isa Z` agreement between `l'` and `r0'`. -/
theorem agm_of_obsEq {X : Rel.Cert} {Z : Word → Prop} {s l' r0' : Arm64.State}
    (houts : outsAll X = true) (hzone : X.zone = 0)
    (hobs : (A64.Rel.obsOf X).Eq s l' r0')
    (hfl : (A64.Lower.view l').flags = (A64.Lower.view r0').flags)
    (haux : (A64.Lower.view l').aux = (A64.Lower.view r0').aux)
    (hg31 : (A64.Lower.view l').reg (.gpr 31#5) = (A64.Lower.view r0').reg (.gpr 31#5)) :
    AgM A64.Lower.isa Z l' r0' := by
  obtain ⟨hpc, _, hregs, hmem⟩ := hobs
  have hregAll : ∀ r : NoCompiler.Reg, A64.reg l' r = A64.reg r0' r := by
    intro r
    have hr := List.all_eq_true.mp houts r.val (List.mem_range.mpr r.isLt)
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hr
    apply hregs
    simp only [A64.Rel.obsOf, List.mem_append]
    rcases hr with ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩
    · left; have : p = r := Fin.ext hpe; exact this ▸ hp
    · right; have : p = r := Fin.ext hpe; exact this ▸ hp
  refine ⟨?_, ?_, ?_, hpc, haux⟩
  · intro slot _
    cases slot with
    | gpr idx =>
      by_cases h31 : idx = 31#5
      · subst h31; exact hg31
      · have hlt : idx.toNat < 31 := by
          have := idx.isLt
          have hne : idx.toNat ≠ 31 := fun h => h31 (BitVec.eq_of_toNat_eq h)
          omega
        have := hregAll ⟨idx.toNat, by omega⟩
        simp only [A64.reg, hlt, ↓reduceIte, BitVec.ofNat_toNat] at this
        change l'.regs.read idx = r0'.regs.read idx
        simpa [BitVec.setWidth_eq] using this
    | sp =>
      have := hregAll A64.Reg.sp
      change l'.sp = r0'.sp
      have hval : (A64.Reg.sp : NoCompiler.Reg).val = 31 := rfl
      simp only [A64.reg, hval] at this
      exact this
    | scratch | pairSecond | addressTemp => rfl
  · intro f _
    exact congrArg (fun fl => fl.get f) hfl
  · intro x _
    exact hmem x (by simp [A64.Rel.obsOf, hzone, A64.Spec.stackRegion, Shared.Region.mem])

private theorem run_top_of_perm {c : Code} {P : Perm} {D : Dom} {s t : Arm64.State}
    (run : Core.Run (A64.Step c P) (A64.InD D) s t) : A64.Rel.Run c D s t := by
  induction run with
  | done h => exact .done h
  | step hu st _ ih => exact .step hu (A64.Rel.step_top st) ih

/-- **Typed region certificate as a `Seg` on `a64Mach`** (matching RV64's 10-argument `typedSeg`
    interface so single- and multi-region templates share the exact same structure). -/
noncomputable def typedSeg {E : SysEnv} {imgL imgR : A64Image} {Z : Word → Prop}
    {codeL codeR : Code} {fnL fnR : A64.Fn} {X : Rel.Cert} (T : Typed.TokEnv)
    (hchk : regionChecks codeL codeR fnL fnR X = true)
    (htab : TableOk X.table)
    (houts : outsAll X = true)
    (hzone : X.zone = 0)
    (hnofp : noFpR fnR = true)
    (hbL : bindB imgL codeL = true)
    (hbR : bindB imgR codeR = true)
    (hdom : regionDR fnR [] = regionDL fnL [])
    (hent : fnR.entry = fnL.entry) :
    Seg E imgL imgR Z where
  D := regionDL fnL []
  e := fnL.entry
  Pre := sigPre fnL T
  matchR l r hl hpc hpre ag l' runL := by
    simp only [regionChecks, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htL, hcalL⟩, htR⟩, hcalR⟩, hrel⟩, huni⟩, hsigP⟩, hweak⟩, _⟩,
      hcLb⟩, hcLs⟩, hcRb⟩, hcRs⟩, hpureL⟩, hpureR⟩ := hchk
    have hDL : regionDL fnL [] = [(codeL.base, 4 * codeL.words.size)] := by
      simp [regionDL, hcLb, hcLs]
    have hDR : regionDR fnR [] = [(codeR.base, 4 * codeR.words.size)] := by
      simp [regionDR, hcRb, hcRs]
    have hDLR : [(codeR.base, 4 * codeR.words.size)] = [(codeL.base, 4 * codeL.words.size)] := by
      rw [← hDR, hdom, hDL]
    obtain ⟨heL, a, hpL, hmL, hprotL⟩ := hpre
    have hretL : ¬ Shared.Dom.mem [(codeL.base, 4 * codeL.words.size)] (l.regs.read 30#5) := by
      rw [← hDL]; exact heL.ret
    have hpcL : l.pc = fnL.entry := hpc
    have runLA : A64.Rel.Run codeL (regionDL fnL []) l l' := by
      rw [hDL] at runL ⊢
      exact run_a64_of_stepM hbL hpureL (by rw [hpcL, hcLb]; simp) hretL runL
    have hset : l.setPC fnR.entry = l := by
      cases l; simp only [Arm64.State.setPC] at *; simp [hent, ← hpcL]
    have heR : A64.Entry (regionDR fnR []) fnR.entry (l.setPC fnR.entry) := by
      rw [hset, hdom, hent]; exact heL
    have hprotL' : A64.Protected codeL ((A64.Sig.spec fnL.sig T).perm a l) := by
      intro x hx hmem
      have hmemD : (regionDL fnL []).mem x := by
        rw [hDL]
        simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
        exact hmem
      exact hprotL x hx hmemD
    have hprotR' : A64.Protected codeR ((A64.Sig.spec fnL.sig T).perm a l) := by
      intro x hx hmem
      have hmemD : (regionDL fnL []).mem x := by
        rw [hDL, ← hDLR]
        simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
        exact hmem
      exact hprotL x hx hmemD
    have hokL := htL
    have hokR := htR
    simp only [A64.Rel.typedLeafOk, Bool.and_eq_true, Bool.not_eq_true'] at hokL hokR
    have hmeetsL := A64.Fn.check_sound fnL codeL T hokL.1.1 hcalL hokL.2
    have hmeetsR := A64.Fn.check_sound fnR codeR T hokR.1.1 hcalR hokR.2
    have hpR := A64.Rel.sigWeaker_sound hweak hpL fnR.entry
    have hmR := A64.Rel.mapped_weaker hweak hpL fnR.entry hmL
    have hprotR := A64.Rel.protected_weaker hweak hpL fnR.entry hprotR'
    have hpe := A64.Rel.checkUV_sound hrel htab
    have hpreX : A64.Rel.PreU codeL (regionDL fnL []) codeR (regionDR fnR []) fnR.entry X l :=
      ⟨A64.Rel.sigPre2_sound hsigP hpL hpR,
        A64.Rel.uniFrom_of_typed htL htR huni heL hpL hmL heR hpR hmR⟩
    have hequiv := A64.Rel.equiv_of_meets hmeetsL hmeetsR hpe l a a heL hpL hmL heR hpR hmR
      hprotL' hprotR hpreX
    have hexR := hmeetsR a (l.setPC fnR.entry) heR hpR hmR hprotR
    obtain ⟨r0, hrunR_perm, _⟩ := Core.Exec.run hexR
    rw [hset] at hrunR_perm
    have hrunR_top : A64.Rel.Run codeR (regionDR fnR []) l r0 := run_top_of_perm hrunR_perm
    have hobs : (A64.Rel.obsOf X).Eq l l' r0 :=
      hequiv.2.2.2 l' r0 runLA (by rw [hset]; exact hrunR_top)
    have hnoR : ∀ x, ¬ ((A64.Sig.spec fnR.sig T).perm a l).readable x := by
      simp only [noFpR, Bool.and_eq_true, beq_iff_eq] at hnofp
      exact (noFp_perm_false hnofp.1 hnofp.2 T a l).1
    have hretR : ¬ Shared.Dom.mem [(codeR.base, 4 * codeR.words.size)] (l.regs.read 30#5) := by
      rw [hDLR]; exact hretL
    have hrunR_perm' : Core.Run (A64.Step codeR ((A64.Sig.spec fnR.sig T).perm a l))
        (A64.InD [(codeR.base, 4 * codeR.words.size)]) l r0 := by
      rw [← hDR]; exact hrunR_perm
    obtain ⟨r', hrunR', agR'⟩ := sim_noFp_run hbR hpureR hnoR (by rw [hpcL, ← hent, hcRb]; simp)
      hretR ag hrunR_perm'
    have ⟨hflL, hauxL, hg31L⟩ := noFlagsAux_run hpureL hretL (hDL ▸ runLA)
    have ⟨hflR, hauxR, hg31R⟩ := noFlagsAux_run hpureR hretR hrunR_perm'
    have ag0 : AgM A64.Lower.isa Z l' r0 :=
      agm_of_obsEq houts hzone hobs (hflL.trans hflR.symm) (hauxL.trans hauxR.symm)
        (hg31L.trans hg31R.symm)
    refine ⟨r', ?_, agm_trans ag0 agR'⟩
    rw [hDL, ← hDLR]
    exact hrunR'

/-- Single-region whole-program refinement for AArch64 (`refineMM` on `[typedSeg ...]`),
    matching RV64's `refineMR` signature for shared single-region templates. -/
theorem refineMR {E : SysEnv} {imgL imgR : A64Image} {P : Dom} {s0 r0 : Arm64.State}
    {Z : Word → Prop} {codeL codeR : Code} {fnL fnR : A64.Fn} {X : Rel.Cert} (T : Typed.TokEnv)
    (hchk : regionChecks codeL codeR fnL fnR X = true)
    (htab : TableOk X.table)
    (houts : outsAll X = true)
    (hzone : X.zone = 0)
    (hnofp : noFpR fnR = true)
    (hbL : bindB imgL codeL = true)
    (hbR : bindB imgR codeR = true)
    (hdom : regionDR fnR [] = regionDL fnL [])
    (hent : fnR.entry = fnL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fnL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fnL []).mem pc → P.mem pc)
    (ag0 : AgM A64.Lower.isa Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0)
    (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL P s0 fnL T)
    (hmiss : MissHypM E imgL P s0 (regionDL fnL []) Z)
    (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMM E imgL imgR P s0 Z
        [typedSeg T hchk htab houts hzone hnofp hbL hbR hdom hent]) s0 r0 := by
  let g := typedSeg (E := E) (imgL := imgL) (imgR := imgR) (Z := Z)
    T hchk htab houts hzone hnofp hbL hbR hdom hent
  have hu : ReplaceMixedA64Elf.unionD [g] = regionDL fnL [] := by
    simp [ReplaceMixedA64Elf.unionD, ReplaceMixedGeneric.unionD, g, typedSeg]
  refine refineMM (gs := [g]) ?_ (by rw [hu]; exact hfetch)
    (fun g' hg' => by simp only [List.mem_singleton] at hg'; subst hg'; exact hsub)
    ag0 hsafe hterm
    (fun g' hg' => by simp only [List.mem_singleton] at hg'; subst hg'; exact hcfi)
    (fun g' hg' => by
      simp only [List.mem_singleton] at hg'; subst hg'
      exact fun l reach hl hpc => hentry l reach hl.2 hpc)
    (by rw [hu]; exact hmiss) hsys
  intro g1 hg1 g2 hg2
  simp only [List.mem_singleton] at hg1 hg2
  exact .inl (congrArg (fun x => x.D) (hg2.trans hg1.symm))

/-! ## 5. AArch64 H-sys (environment locality and `noSvc`) -/

/-- Environment locality for AArch64 `svc #0` handlers (`EnvLocalG` on `a64Mach`). -/
abbrev EnvLocal (E : SysEnv) (foot : Arm64.State → Word → Prop) : Prop :=
  EnvLocalG a64Mach (fun E s => E s) E foot

/-- Linux AArch64 syscall read footprint (asm-generic syscall numbers in `x8`, args in `x0..x5`):
    matches RV64's `linuxFoot` syscall table identically. -/
def linuxFoot (u : Arm64.State) (x : Word) : Prop :=
  match (u.regs.read 8#5).toNat with
  | 63 | 93 | 94 | 96 | 99 | 214 | 215 | 222 | 226 | 278 => False
  | 64 => inBytesW (u.regs.read 1#5) (u.regs.read 2#5).toNat x
  | 78 | 79 => inBytesW (u.regs.read 1#5) 4096 x
  | 261 => inBytesW (u.regs.read 2#5) 16 x
  | _ => True

/-- No instruction at `pc` decodes as `svc #0`. -/
def noSvc (fetch : Word → Option Arm64.Instr) (pc : Word) : Bool :=
  fetch pc != some (.system false 0#16)

/-- **H-sysmiss** for AArch64 (`SysMissHypG` on `a64Mach`). -/
abbrev SysMissHyp (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State)
    (foot : Arm64.State → Word → Prop) (Z : Word → Prop) : Prop :=
  SysMissHypG a64Mach E img.fetch P s0 foot Z

/-- **AArch64 H-sys from environment locality**, H-sysmiss, no `svc #0` in `D`, and equal fetches
    outside `D` (1-line wrapper around `ReplaceMixedScan.sysHyp_of_localG`). -/
theorem sysHyp_of_local {E : SysEnv} {imgL imgR : A64Image} {P : Dom} {s0 : Arm64.State}
    {foot : Arm64.State → Word → Prop} {Z : Word → Prop} {D : Dom}
    (hloc : EnvLocal E foot) (hmiss : SysMissHyp E imgL P s0 foot Z)
    (hno : ∀ pc, D.mem pc → noSvc imgL.fetch pc = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc) :
    SysHypM E imgL imgR P s0 Z :=
  sysHyp_of_localG a64Mach
    (fun l l' hh st => by
      rcases st with hlow | ⟨_, hl, rfl⟩
      · obtain ⟨i, ops, hf, hlo, _, _, _⟩ := hlow
        change imgL.fetch l.pc = some (.system false 0#16) at hh
        change imgL.fetch l.pc = some i at hf
        rw [hh] at hf; cases hf
        change A64.Lower.lower (.system false 0#16) = some ops at hlo
        rw [lower_svc_none] at hlo; cases hlo
      · exact ⟨hl, rfl⟩)
    (fun r hh hl => .inr ⟨hh, hl, rfl⟩)
    hloc hmiss
    (fun pc hD hh => by
      have := hno pc hD
      change imgL.fetch pc = some (.system false 0#16) at hh
      simp [noSvc, hh] at this)
    (fun pc hD hh => by
      change imgL.fetch pc = some (.system false 0#16) at hh
      change imgR.fetch pc = some (.system false 0#16)
      rw [← hfetch pc hD]; exact hh)

/-! ## 6. AArch64 H-miss (`SpHypM`, `MissRestM`, `missHypM_of_sp`) -/

/-- Decidable check that an AArch64 instruction is an SP-based scalar/pair load with immediate
    offset in `[-4096, 32767]` (all standard SP-relative `ldr`/`ldur`/`ldp` frame accesses). -/
def isSpLoad : Arm64.Instr → Bool
  | .ldr _ _ _ _ (.Offset .sp off) | .ldr _ _ _ _ (.UnscaledOffset .sp off)
  | .ldr _ _ _ _ (.PreIndex .sp off) => decide ((off + 4096#64).toNat < 36864)
  | .ldr _ _ _ _ (.PostIndex .sp _) => true
  | .ldp _ _ _ _ (.Offset .sp off) | .ldp _ _ _ _ (.PreIndex .sp off) =>
    decide ((off + 4096#64).toNat < 36864)
  | .ldp _ _ _ _ (.PostIndex .sp _) => true
  | _ => false

theorem sp_off_miss {sp off : Word} {zhi k : Nat} (h1 : zhi + 4096 ≤ sp.toNat)
    (h2 : sp.toNat + 32800 < 2 ^ 64) (hoff : (off + 4096#64).toNat < 36864) (hk : k < 32) :
    zhi ≤ (sp + off + BitVec.ofNat 64 k).toNat := by
  have hsp := sp.isLt
  have hoff_lt := off.isLt
  have h1' : (off + 4096#64).toNat = (off.toNat + 4096) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  rw [h1'] at hoff
  have hsum : (sp + off + BitVec.ofNat 64 k).toNat =
      (sp.toNat + off.toNat + k) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp [Nat.add_mod]
  rw [hsum]
  by_cases hneg : off.toNat + 4096 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hneg] at hoff
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hwrap : (off.toNat + 4096) % 2 ^ 64 = off.toNat + 4096 - 2 ^ 64 := by omega
    rw [hwrap] at hoff
    have hmod : (sp.toNat + off.toNat + k) % 2 ^ 64 = sp.toNat + off.toNat + k - 2 ^ 64 := by omega
    rw [hmod]
    omega

/-- **AArch64 H-sp**: at every reached running state outside `D`, `sp` stays at least 4096 bytes
    above `zhi` and at least 32800 bytes below `2^64`. -/
def SpHypM (E : SysEnv) (imgL : A64Image) (P : Dom) (s0 : Arm64.State) (D : Dom) (zhi : Nat) :
    Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.pc →
    zhi + 4096 ≤ l.sp.toNat ∧ l.sp.toNat + 32800 < 2 ^ 64

/-- **AArch64 H-miss-rest**: at every reached running state outside `D`, every read of an
    instruction other than an SP-immediate load misses `Z`. -/
def MissRestM (E : SysEnv) (imgL : A64Image) (P : Dom) (s0 : Arm64.State) (D : Dom)
    (Z : Word → Prop) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.pc →
    ∀ i ops, imgL.fetch l.pc = some i → A64.Lower.lower i = some ops →
      isSpLoad i = false →
      ∀ e ∈ (MOp.run A64.Lower.sem ops (A64.Lower.view l)).2, MissesRd Z e

theorem spLoad_miss {i : Arm64.Instr} {ops : List A64.Lower.Op} {l : Arm64.State}
    {Z : Word → Prop} {zhi : Nat}
    (hZ : ∀ x, Z x → x.toNat < zhi)
    (hl : A64.Lower.lower i = some ops)
    (hspL : isSpLoad i = true)
    (h1 : zhi + 4096 ≤ l.sp.toNat) (h2 : l.sp.toNat + 32800 < 2 ^ 64) :
    ∀ e ∈ (MOp.run A64.Lower.sem ops (A64.Lower.view l)).2, MissesRd Z e := by
  intro e he
  have ldr_case : ∀ w size signed rt addr (off : Word),
      i = .ldr w size signed rt addr →
      (off + 4096#64).toNat < 36864 →
      A64.ea l addr = l.sp + off → MissesRd Z e := by
    intro w size signed rt addr off hi hoff hea
    subst hi
    have hlow : ops = A64.Lower.running ++ A64.Lower.load w size signed rt addr := by
      simp [A64.Lower.lower, A64.Lower.mixedOp?, A64.Lower.memoryBody] at hl
      exact hl.symm
    subst hlow
    rw [A64.Lower.running_run] at he
    by_cases hrun : l.status = .Running
    · rw [ite_eq_left hrun, A64.Lower.run_load] at he
      have hm : e = .rd (A64.ea l addr) size.bytes := by
        split at he
        · simpa using he
        · split at he <;> simp at he; exact he
      subst hm
      intro k hk hz
      have hkz := hZ _ hz
      have hsz : size.bytes ≤ 8 := by cases size <;> decide
      rw [hea] at hkz
      have := sp_off_miss h1 h2 hoff (k := k) (by omega)
      omega
    · rw [ite_eq_right hrun] at he; simp at he
  have ldp_case : ∀ w signed rt1 rt2 addr (off : Word),
      i = .ldp w signed rt1 rt2 addr →
      (off + 4096#64).toNat < 36864 →
      A64.ea l addr = l.sp + off → MissesRd Z e := by
    intro w signed rt1 rt2 addr off hi hoff hea
    subst hi
    have hlow : ops = A64.Lower.running ++ A64.Lower.loadPair w signed rt1 rt2 addr := by
      simp [A64.Lower.lower, A64.Lower.mixedOp?, A64.Lower.memoryBody] at hl
      exact hl.symm
    subst hlow
    rw [A64.Lower.running_run] at he
    by_cases hrun : l.status = .Running
    · rw [ite_eq_left hrun, A64.Lower.run_loadPair] at he
      split at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have hsz : (A64.Lower.loadPairSize w signed).bytes ≤ 8 := by
          cases w <;> cases signed <;> decide
        rcases he with he1 | he2
        · rw [he1]; intro k hk hz
          have hkz := hZ _ hz
          rw [hea] at hkz
          have := sp_off_miss h1 h2 hoff (k := k) (by omega)
          omega
        · rw [he2]; intro k hk hz
          have hkz := hZ _ hz
          rw [hea] at hkz
          have hadd : l.sp + off + BitVec.ofNat 64 (A64.Lower.loadPairSize w signed).bytes +
              BitVec.ofNat 64 k =
              l.sp + off + BitVec.ofNat 64 ((A64.Lower.loadPairSize w signed).bytes + k) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp
          rw [hadd] at hkz
          have := sp_off_miss h1 h2 hoff
            (k := (A64.Lower.loadPairSize w signed).bytes + k) (by omega)
          omega
      · simp at he
    · rw [ite_eq_right hrun] at he; simp at he
  unfold isSpLoad at hspL
  split at hspL
  · exact ldr_case _ _ _ _ _ _ rfl (decide_eq_true_eq.mp hspL)
      (by simp [A64.ea, Arm64.evalAddrMode, Arm64.State.readReg64])
  · exact ldr_case _ _ _ _ _ _ rfl (decide_eq_true_eq.mp hspL)
      (by simp [A64.ea, Arm64.evalAddrMode, Arm64.State.readReg64])
  · exact ldr_case _ _ _ _ _ _ rfl (decide_eq_true_eq.mp hspL)
      (by simp [A64.ea, Arm64.evalAddrMode, Arm64.State.readReg64])
  · exact ldr_case _ _ _ _ _ 0#64 rfl (by decide)
      (by simp [A64.ea, Arm64.evalAddrMode, Arm64.State.readReg64])
  · exact ldp_case _ _ _ _ _ _ rfl (decide_eq_true_eq.mp hspL)
      (by simp [A64.ea, Arm64.evalAddrMode, Arm64.State.readReg64])
  · exact ldp_case _ _ _ _ _ _ rfl (decide_eq_true_eq.mp hspL)
      (by simp [A64.ea, Arm64.evalAddrMode, Arm64.State.readReg64])
  · exact ldp_case _ _ _ _ _ 0#64 rfl (by decide)
      (by simp [A64.ea, Arm64.evalAddrMode, Arm64.State.readReg64])
  · cases hspL

/-- **AArch64 H-miss from H-sp and H-miss-rest**, for a zone below `zhi`. -/
theorem missHypM_of_sp {E : SysEnv} {imgL : A64Image} {P : Dom} {s0 : Arm64.State}
    {D : Dom} {Z : Word → Prop} {zhi : Nat} (hZ : ∀ x, Z x → x.toNat < zhi)
    (hsp : SpHypM E imgL P s0 D zhi) (hrest : MissRestM E imgL P s0 D Z) :
    MissHypM E imgL P s0 D Z := by
  intro l reach hl hD i ops hf hlow e he
  cases hspL : isSpLoad i with
  | false => exact hrest l reach hl hD i ops hf hlow hspL e he
  | true =>
    obtain ⟨h1, h2⟩ := hsp l reach hl hD
    exact spLoad_miss hZ hlow hspL h1 h2 e he

/-! ## 7. AArch64 Address-taken scan (`addrOk`, `addrLeaf`, `addrOk_of_walks`) -/

/-- Check that `pc` does not materialize entry address `e` via `adr` or `adrp + add/ldr`. -/
def addrOk (fetch : Word → Option Arm64.Instr) (e : Word) (_S : List Word) (pc : Word) : Bool :=
  match fetch pc with
  | some (.adr false rd off) => rd == .xzr || (pc + off != e)
  | some (.adr true rd off) =>
    let hi := (pc &&& ~~~0xfff#64) + off
    if rd == .xzr || (e &&& ~~~0xfff#64) != hi then true
    else
      match fetch (pc + 4) with
      | some (.addSubImm .W64 .ADD rd' rn imm sh) =>
        let lo : Word := if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64
        rd' == rd && rn == rd && (hi + lo != e)
      | some (.ldr _ _ _ rt (.Offset rn _)) => rt == rd && rn == rd
      | _ => false
  | _ => true

theorem addrOk_congr {f g : Word → Option Arm64.Instr} {e : Word} {S : List Word} {pc : Word}
    (h0 : f pc = g pc) (h1 : f (pc + 4) = g (pc + 4)) :
    addrOk f e S pc = addrOk g e S pc := by
  unfold addrOk
  rw [h0, h1]

/-- `addrOk` at the 4-byte word at file offset `off + r` (`r ∈ {0, 4}`), using the two-leaf
    reader `pairGet` so `pc + 4` is read from the same or next leaf. -/
def addrAt (base T0 TS FS : Nat) (e : Word) (S : List Word) (lo hi off c nxt r : Nat) : Bool :=
  !(decide (lo ≤ off + r) && decide (off + r < hi) && decide (T0 ≤ off + r) &&
      decide (off + r < T0 + TS)) ||
    addrOk (fetchG (pairGet T0 TS FS off c nxt) (BitVec.ofNat 64 base)) e S
      (BitVec.ofNat 64 (base + (off + r - T0)))

/-- The two 4-byte words (`r = 0, 4`) of the 8-byte leaf at `off`. -/
def addrLeaf (base T0 TS FS : Nat) (e : Word) (S : List Word) (lo hi off c nxt : Nat) : Bool :=
  addrAt base T0 TS FS e S lo hi off c nxt 0 && addrAt base T0 TS FS e S lo hi off c nxt 4

theorem addrOk_of_walks {d : Nat} {t : PTree d} {base T0 TS FS : Nat} {e : Word} {S : List Word}
    (hFS : FS ≤ 8 * 2 ^ d) (hTS : T0 + TS ≤ FS) (hT0 : T0 % 8 = 0) (hb : base % 4 = 0)
    (hw : base + TS + 8 < 2 ^ 64)
    (hwalk : ∀ x, T0 ≤ x → x < T0 + TS → ∃ lo hi, lo ≤ x ∧ x < hi ∧
      walkT (addrLeaf base T0 TS FS e S lo hi) lo hi d t 0 0 = true) :
    ∀ pc, addrOk (fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base)) e S pc = true := by
  intro pc
  cases hfw : fetchW4 (treeGet d t T0 TS FS) (BitVec.ofNat 64 base) pc with
  | none =>
    simp [addrOk, fetchG, hfw]
  | some w =>
    unfold fetchW4 at hfw
    dsimp only at hfw
    split at hfw
    · cases hfw
    · rename_i hmod
      have h4 : (pc - BitVec.ofNat 64 base).toNat % 4 = 0 := by omega
      cases hg0 : treeGet d t T0 TS FS (pc - BitVec.ofNat 64 base).toNat with
      | none => rw [hg0] at hfw; cases hfw
      | some b0 =>
        have hjT : (pc - BitVec.ofNat 64 base).toNat < TS := by
          unfold treeGet at hg0; split at hg0
          · assumption
          · cases hg0
        generalize hJ : (pc - BitVec.ofNat 64 base).toNat = j at h4 hjT
        have hbase : (BitVec.ofNat 64 base).toNat = base := by
          simp only [BitVec.toNat_ofNat]; omega
        have hpc : BitVec.ofNat 64 (base + j) = pc := by
          have : pc = BitVec.ofNat 64 base + BitVec.ofNat 64 j := by
            rw [← hJ, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
          rw [this]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hbase, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        obtain ⟨lo, hi, hlo, hhi, hwk⟩ := hwalk (T0 + j) (by omega) (by omega)
        have ws := walkT_sound d t 0 0 hwk ((T0 + j) / 8) (by omega) (by omega) (by omega)
        simp only [Nat.zero_add] at ws
        generalize hq : (T0 + j) / 8 = q at ws
        have hr : (T0 + j) % 8 = 0 ∨ (T0 + j) % 8 = 4 := by omega
        have hagree := fun k (hk : (T0 + j) % 8 + k < 16) =>
          pairGet_eq' (t := t) (TS := TS) (FS := FS) hFS hq k hk
        generalize (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) = nxt at ws hagree
        have hh : addrAt base T0 TS FS e S lo hi (8 * q) (leafAt d t q) nxt ((T0 + j) % 8) = true := by
          simp only [addrLeaf, Bool.and_eq_true] at ws
          rcases hr with h | h <;> rw [h]
          · exact ws.1
          · exact ws.2
        have hx : 8 * q + (T0 + j) % 8 = T0 + j := by omega
        simp only [addrAt, hx, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at hh
        rcases hh with (((h | h) | h) | h) | h
        all_goals try omega
        have hxj : T0 + j - T0 = j := by omega
        rw [hxj, hpc] at h
        rw [← h]
        refine addrOk_congr ?_ ?_
        · unfold fetchG
          congr 1
          exact fetchW4_congr
            (by rw [hJ]; simpa using (hagree 0 (by omega)).symm)
            (by rw [hJ]; exact (hagree 1 (by omega)).symm)
            (by rw [hJ]; exact (hagree 2 (by omega)).symm)
            (by rw [hJ]; exact (hagree 3 (by omega)).symm)
        · unfold fetchG
          congr 1
          have hJ4 : (pc + 4 - BitVec.ofNat 64 base).toNat = j + 4 := by
            have : pc + 4 - BitVec.ofNat 64 base = (pc - BitVec.ofNat 64 base) + 4 := by bv_omega
            rw [this, BitVec.toNat_add, hJ]; simp; omega
          exact fetchW4_congr
            (by rw [hJ4]; exact (hagree 4 (by omega)).symm)
            (by rw [hJ4]; exact (hagree 5 (by omega)).symm)
            (by rw [hJ4]; exact (hagree 6 (by omega)).symm)
            (by rw [hJ4]; exact (hagree 7 (by omega)).symm)

end NoCompiler.Rel.ReplaceMixedA64Scan

