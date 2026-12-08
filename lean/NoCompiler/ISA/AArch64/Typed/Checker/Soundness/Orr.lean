import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Val

/-!
Lemma 2 for `orrInfo`: `orr rd, rn, rm` of two registers writes a word whose low `k ≤ 4` bits
are zero iff both operands' are (`orBit`), and `valInfo'` (`valInfo`, else `orrInfo`).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem exec_orr_reg (w : RegWidth) (rd rn rm : Arm64.Reg) (s : Arm64.State) :
    exec (.logicalShift w .ORR rd rn rm .LSL 0) s =
      (s.writeReg64 rd (atWidth w (atWidth w (s.readReg64 rn) ||| atWidth w (s.readReg64 rm)))).advancePC := by
  cases w <;> simp [A64.exec, execInstWithSvc, State.writeReg, State.readReg, evalLogical, shiftVal, shift64,
    shift32, atWidth, State.readReg32]

/-- The low `k ≤ wBits w` bits of the `orr` result are zero iff both operands' are. -/
theorem orr_low_iff (w : RegWidth) (X Y : Word) {k : Nat} (hk : k ≤ wBits w) :
    (atWidth w (atWidth w X ||| atWidth w Y)).toNat % 2 ^ k = 0 ↔
      X.toNat % 2 ^ k = 0 ∧ Y.toNat % 2 ^ k = 0 := by
  have hm : ∀ n, n % 2 ^ wBits w % 2 ^ k = n % 2 ^ k := fun n => mod_mod_pow n k (wBits w) hk
  rw [atWidth_toNat, hm, BitVec.toNat_or, Nat.or_mod_two_pow, atWidth_toNat, atWidth_toNat, hm, hm]
  exact Nat.or_eq_zero_iff

theorem int_low {X : Word} {ι : Val} {e : IExpr} (h : HasInt ι X e) {k : Nat} (hk : k ≤ 64) :
    ((X.toNat % 2 ^ k : Nat) : Int) = e.eval ι % 2 ^ k := by
  unfold HasInt at h
  have hdk : ((2 : Int) ^ k) ∣ 2 ^ 64 := by
    have := Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 hk); exact_mod_cast this
  push_cast
  rw [← Int.emod_emod_of_dvd (X.toNat : Int) hdk, h, Int.emod_emod_of_dvd _ hdk]


theorem orrInfo_shape {S : Ty} {x : Var} {i : Arm64.Instr} {r : Arm64.Reg × List Constr × IExpr}
    (hv : orrInfo S x i = some r) :
    ∃ w rd rn rm a b, i = .logicalShift w .ORR rd rn rm .LSL 0 ∧ readTy S rn = some a ∧
      readTy S rm = some b ∧ r = (rd, [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ wBits w))] ++
        [1, 2, 3, 4].map (fun k => orBit k x a b), .var x) := by
  unfold orrInfo at hv
  split at hv
  · rename_i w rd rn rm
    split at hv
    · cases hv
    · split at hv
      · rename_i a b ha hb
        exact ⟨w, rd, rn, rm, a, b, rfl, ha, hb, (Option.some.inj hv).symm⟩
      · cases hv
  · cases hv

theorem orrInfo_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {rd : Arm64.Reg} {ds : List Constr} {e : IExpr} {outs : List (Nat × Ty)}
    (hv : orrInfo S (f.freshAt S) i = some (rd, ds, e))
    (hs : (write S rd e).map (fun S' => [(k + 1, S'.addFacts ds)]) = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  obtain ⟨w, rd0, rn, rm, a0, b0, rfl, ha, hb, hr⟩ := orrInfo_shape hv
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  have hW : (atWidth w (atWidth w (s.readReg64 rn) ||| atWidth w (s.readReg64 rm))).toNat < 2 ^ wBits w := by
    rw [atWidth_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine val_lands' C h hpc (by trivial) (exec_orr_reg _ _ _ _ s)
    ((atWidth w (atWidth w (s.readReg64 rn) ||| atWidth w (s.readReg64 rm))).toNat : Int) 0
    (fun h2 => ⟨?_, ?_⟩) hs
  · intro c hc
    have hA := readTy_sound h2 ha
    have hB := readTy_sound h2 hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
    rcases hc with (rfl | rfl) | ⟨kk, hk, rfl⟩
    · simp [Constr.holds, Constr.eval, val2_x]
    · simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_var,
        IExpr.eval_lit, val2_x, decide_eq_true_eq]
      have : ((BitVec.toNat (atWidth w (atWidth w (s.readReg64 rn) ||| atWidth w (s.readReg64 rm))) : Int))
        < ((2 ^ wBits w : Nat) : Int) := by exact_mod_cast hW
      push_cast at this ⊢; omega
    · have hk4 : kk ≤ 4 := by omega
      have hkw : kk ≤ wBits w := by cases w <;> (simp only [wBits]; omega)
      have hiff := orr_low_iff w (s.readReg64 rn) (s.readReg64 rm) hkw
      have hA' := int_low hA (k := kk) (by omega)
      have hB' := int_low hB (k := kk) (by omega)
      simp only [orBit, Constr.holds, Constr.eval, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, IExpr.eval_var, val2_x]
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      generalize BitVec.toNat (atWidth w (atWidth w (s.readReg64 rn) ||| atWidth w (s.readReg64 rm))) = V at *
      generalize (s.readReg64 rn).toNat = A at *
      generalize (s.readReg64 rm).toNat = B at *
      generalize IExpr.eval (val2 ι (f.freshAt S) (V : Int) 0) a0 = ea at *
      generalize IExpr.eval (val2 ι (f.freshAt S) (V : Int) 0) b0 = eb at *
      have h1 := hiff.1
      have h2 := hiff.2
      rcases hk with rfl | rfl | rfl | rfl <;> push_cast at * <;> omega
  · apply hasInt_toNat; rw [val2_x]

theorem valInfo'_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {rd : Arm64.Reg} {ds : List Constr} {e : IExpr} {outs : List (Nat × Ty)}
    (hv : valInfo' S (f.freshAt S) (f.pcOf k) i = some (rd, ds, e))
    (hs : (write S rd e).map (fun S' => [(k + 1, S'.addFacts ds)]) = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  unfold valInfo' at hv
  cases hvi : valInfo S (f.freshAt S) (f.pcOf k) i <;> rw [hvi] at hv
  · exact orrInfo_sound C h hpc hv hs
  · exact valInfo_sound C h hpc (hvi.trans (by simpa [Option.orElse] using hv)) hs

end NoCompiler.A64
