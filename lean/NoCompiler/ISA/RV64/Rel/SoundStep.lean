import NoCompiler.Rel.Symbolic.Exec
import NoCompiler.ISA.RV64.Lemmas

/-! RV64 symbolic sides represent machine states (`Side.Rep`); the step itself is `Rel/Lowered.lean`. -/
namespace NoCompiler.Rel

/-- `σ` represents the machine state `s` under `ρ`; `tr` is the trace of the entry. -/
def Side.Rep (ρ : Env) (tr : List Event) (σ : Side) (s : State) : Prop :=
  (match σ.pc with | some p => s.pc = p | none => s.pc = ρ.w 1) ∧ s.exit = none ∧
    s.trace = tr ∧ (∀ r : Reg, s.reg r = (σ.get r).W ρ) ∧ s.mem = σ.mem.M ρ

/-- The conditions of a path hold. -/
def Path.Holds (ρ : Env) (P : Path) : Prop := ∀ q ∈ P, q.1.B ρ = q.2

theorem Side.get_set (σ : Side) (rd r : Reg) (t : Tm) :
    (σ.set rd t).get r = if r = 0 then .lit 0 else if r = rd then t else σ.get r := by
  unfold Side.set Side.get
  by_cases hr : r = 0
  · subst hr; split <;> simp_all
  · have hr' : r.val ≠ 0 := fun h => hr (Fin.ext h)
    by_cases hd : rd.val = 0
    · have : rd = 0 := Fin.ext hd
      subst this; simp [hr, hr']
    · simp only [hd, if_false, hr', hr]
      by_cases e : r = rd
      · subst e; simp
      · have : r.val ≠ rd.val := fun h => e (Fin.ext h)
        simp [e, this]

theorem Side.Rep.get {ρ : Env} {tr : List Event} {σ : Side} {s : State} (h : σ.Rep ρ tr s) (r : Reg) :
    (σ.get r).W ρ = s.reg r := (h.2.2.2.1 r).symm

theorem evalI_iopR (op : IOp) (x i : Word) : evalI op x i = evalR (iopR op) x i := by
  cases op <;> rfl

theorem sext32_add (x y : Word) : sext32 (x + y) = evalRW .addw x y := by
  simp [sext32, evalRW, w32, BitVec.setWidth_add]

theorem and_not_one_of_aligned {x : Word} (h : aligned x 4) : x &&& ~~~1 = x := by
  unfold aligned at h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi]
  rcases i with _ | i
  · simp [BitVec.getLsbD, Nat.testBit_zero]; omega
  · simp

end NoCompiler.Rel
