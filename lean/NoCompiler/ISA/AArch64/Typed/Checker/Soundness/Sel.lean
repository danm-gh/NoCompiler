import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Cond
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Val

/-!
Conditional selects (`csel`, `csinc`, hence `cset`/`cinc`) after flags the rules know: the
result is the first operand where the condition holds, the second (plus one) where it does not,
at the instruction's width (`Fn.selSuccs`).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-- The result before the write: what upstream's `execCondSelect` computes. -/
def selRes (w : RegWidth) (op : CondSelectOp) (rn rm : Arm64.Reg) (cond : CondCode)
    (s : Arm64.State) : Word :=
  if ConditionHolds cond s.pstate then s.readReg w rn
  else match op with
    | .CSEL => s.readReg w rm
    | .CSINC => s.readReg w rm + 1#64
    | .CSINV => ~~~(s.readReg w rm)
    | .CSNEG => 0#64 - s.readReg w rm

theorem exec_condSelect (w : RegWidth) (op : CondSelectOp) (rd rn rm : Arm64.Reg)
    (cond : CondCode) (s : Arm64.State) :
    exec (.condSelect w op rd rn rm cond) s =
      (s.writeReg64 rd (atWidth w (selRes w op rn rm cond s))).advancePC := by
  cases w <;> cases op <;> rfl

/-- The selected word, at the width, against the operands' types. -/
theorem selRes_sound {ι : Val} {w : RegWidth} {op : CondSelectOp} {rn rm : Arm64.Reg}
    {cond : CondCode} {s : Arm64.State} {a b : IExpr} (hop : op = .CSEL ∨ op = .CSINC)
    (ha : HasInt ι (s.readReg64 rn) a) (hb : HasInt ι (s.readReg64 rm) b) :
    let M : Nat := if w = .W32 then 2 ^ 32 else 2 ^ 64
    let v := atWidth w (selRes w op rn rm cond s)
    (v.toNat : Int) < M ∧
      (ConditionHolds cond s.pstate = true → ((v.toNat : Int) - a.eval ι) % M = 0) ∧
      (ConditionHolds cond s.pstate = false →
        ((v.toNat : Int) - (if op = .CSINC then b.add (.lit 1) else b).eval ι) % M = 0) := by
  intro M v
  have hA := (s.readReg64 rn).isLt
  have hB := (s.readReg64 rm).isLt
  unfold HasInt at ha hb
  have hv : v.toNat = (selRes w op rn rm cond s).toNat % 2 ^ wBits w := atWidth_toNat _ _
  refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · have := Nat.mod_lt (selRes w op rn rm cond s).toNat (Nat.two_pow_pos (wBits w))
    cases w <;> simp only [M, wBits] at hv this ⊢ <;> simp <;> omega
  · simp only [selRes, hc, ↓reduceIte, readReg_eq, atWidth_toNat] at hv
    cases w <;> simp only [M, wBits] at hv ⊢ <;> simp <;> omega
  · rcases hop with rfl | rfl
    · simp only [selRes, hc, Bool.false_eq_true, ↓reduceIte, readReg_eq, atWidth_toNat] at hv
      cases w <;> simp only [M, wBits] at hv ⊢ <;> simp <;> omega
    · have e1 : (selRes w .CSINC rn rm cond s).toNat =
          ((s.readReg64 rm).toNat % 2 ^ wBits w + 1) % 2 ^ 64 := by
        simp only [selRes, hc, Bool.false_eq_true, ↓reduceIte, readReg_eq]
        rw [BitVec.toNat_add, atWidth_toNat]; rfl
      rw [e1] at hv
      simp only [IExpr.eval_add, IExpr.eval_lit, reduceIte]
      cases w <;> simp only [M, wBits] at hv ⊢ <;> simp <;> omega

theorem selSuccs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    {k : Nat} (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    {i : Arm64.Instr} {outs : List (Nat × Ty)} (hs : f.selSuccs k S i = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  unfold Fn.selSuccs at hs
  split at hs
  rotate_left
  · cases hs
  rename_i w op rd rn rm cond
  cases hfl : S.flags with
  | none => rw [hfl] at hs; cases hs
  | some fl =>
  rw [hfl] at hs
  simp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hop
  cases hci : Fn.condInfo (f.freshAt S) fl cond with
  | none => rw [hci] at hs; cases hs
  | some dp =>
  obtain ⟨ds, p⟩ := dp
  cases hra : readTy S rn with
  | none => rw [hci, hra] at hs; cases hs
  | some a =>
  cases hrb : readTy S rm with
  | none => rw [hci, hra, hrb] at hs; cases hs
  | some b =>
  rw [hci, hra, hrb] at hs
  simp only at hs
  obtain ⟨S', hw, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨-, -, -, hpf, -⟩ := structOk_spec C.struct
  -- the result's variable first, then the condition's representatives
  have hx0 : f.freshAt S = max f.fresh (S.maxVar + 1) := rfl
  have hy1 : S.maxVar < f.freshAt S + 2 := by rw [hx0]; omega
  have hy2 : f.fresh ≤ f.freshAt S + 2 := by rw [hx0]; omega
  let v := atWidth w (selRes w op rn rm cond s)
  have hy := h.fresh hy1 hy2 hpf v.toNat
  obtain ⟨ι', hlow, hhigh, h', hds, hcp⟩ := condInfo_sound C.struct hy hfl hci
  have hιy : ι' (f.freshAt S + 2) = v.toNat := by
    rw [hhigh _ (Nat.lt_succ_self _)]; simp [setVal]
  have ha := readTy_sound h' hra
  have hb := readTy_sound h' hrb
  obtain ⟨hM, hT, hF⟩ := selRes_sound (cond := cond) (w := w) hop ha hb
  rw [exec_condSelect]
  refine ⟨trivial, by simp [State.advancePC, writeReg64_status, h.run], ?_⟩
  have hv : HasInt ι' v (.var (f.freshAt S + 2)) := hasInt_toNat _ _ _ hιy
  refine lands_next hpc rfl (((h'.write hw hv).addFacts (fun d hd => ?_)).advancePC) ?_
  · rcases List.mem_append.1 hd with hd | hd
    · exact hds d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [Constr.holds, Constr.eval, hιy]
    · have hM' : ((v.toNat : Nat) : Int) < ((if w = .W32 then 2 ^ 32 else 2 ^ 64 : Nat) : Int) := hM
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_var,
        IExpr.eval_lit, decide_eq_true_eq, hιy]
      omega
    · cases hc : ConditionHolds cond s.pstate
      · have hnp : ¬ p.holds ι' := fun hp => by rw [hcp.2 hp] at hc; cases hc
        have := hF hc
        simp only [Constr.holds, Constr.eval, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, IExpr.eval_sub, IExpr.eval_var, hιy] at hnp ⊢
        refine .inr ⟨by simpa using hnp, ?_⟩
        push_cast at this ⊢
        omega
      · have hp := hcp.1 hc
        have := hT hc
        simp only [Constr.holds, Constr.eval, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, IExpr.eval_sub, IExpr.eval_var, hιy] at hp ⊢
        refine .inl ⟨hp, ?_⟩
        push_cast at this ⊢
        omega
  · intro z hz
    rw [hlow z hz]
    have : z ≠ f.freshAt S + 2 := by rw [hx0]; omega
    simp [setVal, this]

end NoCompiler.A64
