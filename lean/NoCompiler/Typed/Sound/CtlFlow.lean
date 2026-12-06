import NoCompiler.Typed.Sound.Branch
import NoCompiler.Typed.Sound.Edge
import NoCompiler.Typed.Sound.Runner

/-!
Soundness of the control transfers checked through the shared lowering
(`NoCompiler/Typed/CtlFlow.lean`): the abstract domain's transfers (`CtlFlow.sound`), then one
step of the checker (`Fn.ctl_step`), whose execution, permissions and successor come from
`Generic.Transfer.checkInstruction_sound` and the RV64 lowering's correspondence.
-/
namespace NoCompiler.Typed.CtlFlow

open NoCompiler.Shared

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {F : TokFp}

theorem brOf_eval {c : CExp 64 LReg} {op : BrOp} {a b : Reg} (h : brOf c = some (op, a, b))
    (s : State) : c.eval (RV64.Lower.view s) = evalBr op (s.reg a) (s.reg b) := by
  unfold brOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;>
    first
    | exact RV64.Lower.brCond_eval .beq s _ _ | exact RV64.Lower.brCond_eval .bne s _ _
    | exact RV64.Lower.brCond_eval .blt s _ _ | exact RV64.Lower.brCond_eval .bge s _ _
    | exact RV64.Lower.brCond_eval .bltu s _ _ | exact RV64.Lower.brCond_eval .bgeu s _ _

/-- The abstract state `q` describes the micro-operation state `m`: `m` is an RV64 state at
    `q.pc` of type `q.S`, under a valuation agreeing with `ι` below `f.fresh`. -/
def Holds (f : Fn) (T : TokEnv) (P : Perm) (s0 : State) (ι0 : Val) (F : TokFp) (ι : Val)
    (q : Q) (m : MState 64 LReg RV64.Lower.Aux) : Prop :=
  ∃ s ι', m = RV64.Lower.view s ∧ s.pc = q.pc ∧ Inv f T P s0 ι0 q.S s ι' F ∧
    ∀ y, y < f.fresh → ι' y = ι y

theorem sound (hprot : ∀ x ∈ f.protectedVars, x < f.fresh) (ι : Val) :
    Generic.Transfer.Sound (transfer f.branchFacts) RV64.Lower.sem P (Holds f T P s0 ι0 F ι) where
  step := by
    intro q q' op m hs hq
    obtain ⟨s, ι', rfl, hpc, hI, hag⟩ := hq
    cases op <;> simp only [transfer, step, reduceCtorEq] at hs
    case guard c =>
      split at hs
      · rename_i hk
        cases hs
        have hc : c.eval (RV64.Lower.view s) = true :=
          Generic.Known.cond_sound (fun _ _ h => by cases h) (by simp [hpc])
            (fun _ _ h => by cases h) hk
        exact ⟨RV64.Lower.view s, [], by simp [MOp.step, hc], ⟨s, ι', rfl, hpc, hI, hag⟩, by simp⟩
      · cases hs
    case setPc e =>
      cases he : Generic.Known.eval (fun _ => none) q.pc (fun _ => none) e with
      | none => rw [he] at hs; cases hs
      | some v =>
        rw [he] at hs
        cases hs
        have hv : e.eval (RV64.Lower.view s) = v :=
          Generic.Known.eval_sound (fun _ _ h => by cases h) (by simp [hpc])
            (fun _ _ h => by cases h) he
        refine ⟨RV64.Lower.view (s.setPc v), [], by simp [MOp.step, hv]; rfl,
          ⟨s.setPc v, ι', rfl, rfl, hI.setPc v, hag⟩, by simp⟩
  assume := by
    intro q c m hq
    obtain ⟨s, ι', rfl, hpc, hI, hag⟩ := hq
    simp only [transfer, assume]
    cases hb : brOf c with
    | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
    | some t =>
      obtain ⟨op, r1, r2⟩ := t
      dsimp only
      cases h1 : q.S.reg r1 with
      | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
      | some e1 =>
        cases h2 : q.S.reg r2 with
        | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
        | some e2 =>
          obtain ⟨ι'', g1, g2, gt, gf⟩ := f.branch_sound hprot hI h1 h2 op
          have hI2 := hI.congr g2 (fun y hy => g1 y (hprot y hy))
          refine ⟨_, rfl, s, ι'', rfl, hpc, ?_, fun y hy => (g1 y hy).trans (hag y hy)⟩
          rw [brOf_eval hb s]
          cases hev : evalBr op (s.reg r1) (s.reg r2)
          · simpa using hI2.addFacts (gf hev)
          · simpa using hI2.addFacts (gt hev)

/-- A control transfer the checker accepted through the lowering, as one step of a run. -/
theorem Fn.ctl_step (hst : f.StructSpec) {c : Code} {D : Dom} {Qf : State → Prop}
    (rn : Runner c P D Qf) {k : Nat} {S : STy} {s : State} {ι : Val} {i : Instr}
    (cont : ∀ (S1 : STy) (s' : State) (ι1 : Val) (k' : Nat), s'.pc = f.pcOf k' →
      Inv f T P s0 ι0 S1 s' ι1 F → (∀ y : Nat, y < f.fresh → ι1 y = ι y) →
      f.edge (some k) S1 k' = true → rn.later s')
    (hd : D.mem s.pc) (hI : Inv f T P s0 ι0 S s ι F) (hi : c.instr s.pc = some i)
    (hpc : s.pc = f.pcOf k) (hk : Fn.ctlOk f f.branchFacts k S i = true) : rn.R s := by
  obtain ⟨s', q', hok, hx, hq', hpost⟩ :=
    Generic.Transfer.checkInstruction_sound RV64.Lower.isa (transfer f.branchFacts)
      (sound (T := T) (P := P) (s0 := s0) (ι0 := ι0) (F := F) hst.protFresh ι)
      (s := s) (q := ⟨S, f.pcOf k⟩) ⟨s, ι, rfl, hpc, hI, fun _ _ => rfl⟩ hk
  obtain ⟨s'', ι', hv, hpc', hI', hag⟩ := hq'
  have key : ∀ a b : State, RV64.Lower.view a = RV64.Lower.view b → a = b := fun a b h => by
    rw [← RV64.Lower.unview_view a, h, RV64.Lower.unview_view]
  have hs := key s' s'' hv
  subst hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hpost
  have hx' : exec i s = some s' := hx
  exact rn.exec hd hI.live hi hok hx' <| rn.later_next _ (cont q'.S s' ι' _ (by rw [hpc', hpost.1]) hI' hag hpost.2)

end NoCompiler.Typed.CtlFlow
