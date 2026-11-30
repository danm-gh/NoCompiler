import NoCompiler.Rel.Exec
import NoCompiler.Lemmas

/-! A symbolic step represents the machine step (`symStep_sound`). -/
namespace NoCompiler.Rel

/-- `σ` represents the machine state `s` under `ρ`; `tr` is the trace of the entry. -/
def Side.Rep (ρ : Env) (tr : List Event) (σ : Side) (s : State) : Prop :=
  (match σ.pc with | some p => s.pc = p | none => s.pc = ρ.w 1) ∧ s.exit = none ∧
    s.trace = tr ∧ (∀ r : Reg, s.reg r = (σ.get r).W ρ) ∧ s.mem = σ.mem.M ρ

/-- The conditions of a path hold. -/
def Path.Holds (ρ : Env) (P : Path) : Prop := ∀ q ∈ P, q.1.B ρ = q.2

/-- What a symbolic step promises about the machine's successor `s'`. -/
def Res.Covers (ρ : Env) (tr : List Event) (s' : State) : Res → Prop
  | .next σ' => σ'.Rep ρ tr s'
  | .fork c t f => (c.B ρ = true ∧ t.Rep ρ tr s') ∨ (c.B ρ = false ∧ f.Rep ρ tr s')
  | .dead => False
  | .stuck => True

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

theorem Side.Rep.set {ρ : Env} {tr : List Event} {σ : Side} {s : State}
    (h : σ.Rep ρ tr s) (rd : Reg) (t : Tm) (v : Word) (hv : t.W ρ = v) (q : Option Word)
    (pc' : Word) (hq : match q with | some p => pc' = p | none => pc' = ρ.w 1) :
    ({ σ.set rd t with pc := q } : Side).Rep ρ tr ((s.setReg rd v).setPc pc') := by
  obtain ⟨_, hx, ht, hreg, hm⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases q <;> simpa using hq
  · simp [hx]
  · simp [ht]
  · intro r
    have e : ((s.setReg rd v).setPc pc').reg r = (s.setReg rd v).reg r := rfl
    rw [e, State.reg_setReg]
    show _ = ((σ.set rd t).get r).W ρ
    rw [Side.get_set]
    by_cases h0 : r = 0
    · simp [h0, Tm.W_lit]
    · by_cases h1 : r = rd
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1, hv]
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1, hreg r]
  · show _ = (σ.set rd t).mem.M ρ
    have : (σ.set rd t).mem = σ.mem := by unfold Side.set; split <;> rfl
    rw [this]; simp [hm]

/-- A register's term replaced by one with the same value. -/
theorem Side.Rep.replace {ρ : Env} {tr : List Event} {σ : Side} {s : State} (h : σ.Rep ρ tr s)
    (rd : Reg) (t : Tm) (ht : t.W ρ = (σ.get rd).W ρ) : (σ.set rd t).Rep ρ tr s := by
  obtain ⟨hp, hx, htr, hreg, hm⟩ := h
  have hpc : (σ.set rd t).pc = σ.pc := by unfold Side.set; split <;> rfl
  have hmem : (σ.set rd t).mem = σ.mem := by unfold Side.set; split <;> rfl
  refine ⟨by rw [hpc]; exact hp, hx, htr, ?_, by rw [hmem]; exact hm⟩
  intro r
  rw [Side.get_set]
  by_cases h0 : r = 0
  · rw [if_pos h0]; have := hreg r; rw [this]; simp [Side.get, h0]
  · rw [if_neg h0]
    by_cases h1 : r = rd
    · rw [if_pos h1, ht, ← h1]; exact hreg r
    · rw [if_neg h1]; exact hreg r

theorem Side.Rep.setPc {ρ : Env} {tr : List Event} {σ : Side} {s : State} (h : σ.Rep ρ tr s)
    (p : Word) : ({ σ with pc := some p } : Side).Rep ρ tr (s.setPc p) := by
  obtain ⟨_, hx, ht, hreg, hm⟩ := h
  exact ⟨rfl, hx, ht, hreg, hm⟩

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

theorem jalr_sound {ρ : Env} {tr : List Event} {σ : Side} {s s' : State} {p : Word}
    {rd rs1 : Reg} {off : BitVec 12}
    (hr : σ.Rep ρ tr s) (hpc : s.pc = p) (hra : aligned (ρ.w 1) 4)
    (hx : exec (.jalr rd rs1 off) s = some s') : (symStep p (.jalr rd rs1 off) σ).Covers ρ tr s' := by
  have hW := nf_W ρ (.rop .add (σ.get rs1) (.lit (off.signExtend 64)))
  simp only [Tm.W_rop, evalR, Tm.W_lit, hr.get] at hW
  have e : symStep p (.jalr rd rs1 off) σ =
      jalrRes p rd σ (nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64)))) := rfl
  rw [e]
  generalize nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64))) = T at hW
  simp only [exec, jumpTo] at hx
  unfold jalrRes
  split
  · rename_i t
    rw [Tm.W_lit] at hW
    rw [← hW] at hx
    split at hx
    · rename_i ha; cases hx
      rw [if_pos ha]; simp only [Res.Covers]; rw [hpc]
      exact hr.set rd _ _ rfl _ _ rfl
    · cases hx
  · rename_i i
    split
    · rename_i hi; subst hi
      rw [Tm.W_var] at hW
      rw [← hW, and_not_one_of_aligned hra, if_pos hra] at hx; cases hx
      simp only [Res.Covers]; rw [hpc]
      exact hr.set rd _ _ rfl none _ rfl
    · trivial
  · trivial

theorem symStep_sound {ρ : Env} {tr : List Event} {σ : Side} {s s' : State} {p : Word} {i : Instr}
    (hr : σ.Rep ρ tr s) (hp : σ.pc = some p) (hra : aligned (ρ.w 1) 4)
    (hx : exec i s = some s') : (symStep p i σ).Covers ρ tr s' := by
  have hpc : s.pc = p := by have := hr.1; rw [hp] at this; exact this
  have hm : s.mem = σ.mem.M ρ := hr.2.2.2.2
  cases i with
  | lui rd imm =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    exact hr.set rd _ _ rfl (some (p + 4)) _ rfl
  | auipc rd imm =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    exact hr.set rd _ _ rfl (some (p + 4)) _ rfl
  | jal rd off =>
    simp only [exec, jumpTo] at hx
    simp only [symStep]; rw [hpc] at hx
    split at hx
    · rename_i ha; cases hx; simp only [ha, if_true, Res.Covers]
      exact hr.set rd _ _ rfl _ _ rfl
    · cases hx
  | jalr rd rs1 off => exact jalr_sound hr hpc hra hx
  | branch op rs1 rs2 off =>
    simp only [exec, jumpTo] at hx
    simp only [symStep]
    split
    · rename_i ha
      simp only [Res.Covers]
      have hc := nf_B ρ (.br op (σ.get rs1) (σ.get rs2))
      simp only [Tm.B_br, hr.get] at hc
      rw [hpc] at hx
      split at hx
      · rename_i hb; cases hx
        exact .inl ⟨hc.trans hb, hr.setPc _⟩
      · rename_i hb; cases hx
        exact .inr ⟨hc.trans (Bool.eq_false_iff.2 hb), hr.setPc _⟩
    · trivial
  | load op rd rs1 off =>
    simp only [exec] at hx
    split at hx
    · cases hx
      simp only [symStep, Res.Covers]; rw [hpc]
      refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
      rw [nf_W]; simp only [Tm.W_ld, nf_W, Tm.W_rop, evalR, Tm.W_lit, hr.get, ← hm, ea]
    · cases hx
  | store op rs1 rs2 off =>
    simp only [exec] at hx
    split at hx
    · cases hx
      simp only [symStep, Res.Covers]; rw [hpc]
      refine ⟨rfl, by simp [hr.2.1], by simp [hr.2.2.1], fun r => hr.2.2.2.1 r, ?_⟩
      simp only [State.setPc_mem, State.setMem_mem, Tm.M_st, nf_W, Tm.W_rop, evalR, Tm.W_lit]
      rw [← hm, hr.get, hr.get]; rfl
    · cases hx
  | iop op rd rs1 imm =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
    rw [nf_W]; simp [hr.get, evalI_iopR]
  | addiw rd rs1 imm =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
    rw [nf_W]; simp [hr.get, sext32_add]
  | shift op rd rs1 sh =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
    rw [nf_W]; simp [hr.get]
  | shiftw op rd rs1 sh =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
    rw [nf_W]; simp [hr.get]
  | rop op rd rs1 rs2 =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
    rw [nf_W]; simp [hr.get]
  | rwop op rd rs1 rs2 =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
    rw [nf_W]; simp [hr.get]
  | uop op rd rs1 =>
    simp only [exec] at hx; cases hx
    simp only [symStep, Res.Covers]; rw [hpc]
    refine hr.set rd _ _ ?_ (some (p + 4)) _ rfl
    rw [nf_W]; simp [hr.get]
  | ecall => simp [exec_ecall] at hx
  | unimp => simp [exec_unimp] at hx

end NoCompiler.Rel
