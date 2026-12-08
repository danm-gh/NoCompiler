import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.PairMem
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Simd
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.SimdMem
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Cond
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Sel
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Orr

/-! `succs_sound`: every rule of the profile describes its instruction's step (Lemma 2). -/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

private theorem flow_lands {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State}
    {ι : Val} {k j : Nat} {i : Arm64.Instr} (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hc : Lower.checkFlow i (f.pcOf k) (f.pcOf j) = true) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι [(j, S)] := by
  have hcheck : Lower.checkFlow i s.pc (f.pcOf j) = true := hpc ▸ hc
  obtain ⟨hok, he⟩ := Lower.checkFlow_sound h.run P hcheck
  rw [he]
  exact ⟨hok, h.run, _, List.mem_singleton_self _, rfl, ι, h.setPC _, fun _ _ => rfl⟩

theorem succs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {outs : List (Nat × Ty)} (hs : f.succs k S i = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  unfold Fn.succs at hs
  split at hs
  · exact movz_sound h hpc hs
  · exact mov_sound C h hpc hs
  · rename_i op rd rn rm amt
    rw [exec_addSubShift]
    refine ⟨trivial, addSub_lands C h hpc ?_⟩
    by_cases hamt : amt < 64
    · simp only [hamt, ↓reduceIte] at hs
      cases ha : readTy S rn <;> cases hb : readTy S rm <;> simp only [ha, hb] at hs
      · exact .inr hs
      · exact .inr hs
      · exact .inr hs
      · rw [Nat.mod_eq_of_lt hamt]
        exact .inl ⟨_, _, readTy_sound h ha, hasInt_shl (readTy_sound h hb) amt, hs⟩
    · simp [hamt] at hs
  · rename_i op rd rn imm sh
    rw [exec_addSubImm]
    refine ⟨trivial, addSub_lands C h hpc ?_⟩
    split at hs
    · cases hs
    · cases ha : readTy S rn <;> simp only [ha] at hs
      · exact .inr hs
      · have h0 : HasInt ι (imm.zeroExtend 64) (.lit (imm.toNat : Int)) := by
          unfold HasInt
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le imm.isLt (by decide)),
            IExpr.eval_lit]
        refine .inl ⟨_, _, readTy_sound h ha, ?_, hs⟩
        cases sh
        · simpa using h0
        · exact (hasInt_shl h0 12).of_eq (by simp [IExpr.smul, IExpr.eval, IExpr.lit]; omega)
  · -- `mov wd, wm, lsl #k`
    rename_i rd rm amt
    cases he : readTy S rm <;> simp only [he] at hs
    · refine dp_sound C h hpc (rd := rd) (fl := false) ?_ ?_ ?_ <;> first | rfl | trivial | simpa using hs
    · split at hs
      · exact mov32_sound C h hpc ‹_› he hs
      · refine dp_sound C h hpc (rd := rd) (fl := false) ?_ ?_ ?_ <;> first | rfl | trivial | simpa using hs
  · rename_i op rd rn rm amt
    by_cases hamt : amt < 32
    · simp only [hamt, ↓reduceIte] at hs
      cases ha : readTy S rn <;> cases hb : readTy S rm <;> simp only [ha, hb] at hs
      · refine addSubAny_dp C h hpc ?_ ?_ hs <;> first | rfl | trivial
      · refine addSubAny_dp C h hpc ?_ ?_ hs <;> first | rfl | trivial
      · refine addSubAny_dp C h hpc ?_ ?_ hs <;> first | rfl | trivial
      · rw [exec_addSubShift32 _ _ _ _ _ hamt]
        exact ⟨trivial, addSub32_lands C h hpc (fun _ h' => readTy_sound h' ha)
          (fun _ h' => hasInt_shl (readTy_sound h' hb) amt) hs⟩
    · simp [hamt] at hs
  · rename_i op rd rn imm sh
    split at hs
    · cases hs
    · cases ha : readTy S rn <;> simp only [ha] at hs
      · refine addSubAny_dp C h hpc ?_ ?_ hs <;> first | rfl | trivial
      · rw [exec_addSubImm32]
        refine ⟨trivial, addSub32_lands C h hpc (fun _ h' => readTy_sound h' ha) (fun ι' _ => ?_) hs⟩
        have h0 : HasInt ι' (imm.zeroExtend 64) (.lit (imm.toNat : Int)) := by
          unfold HasInt
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le imm.isLt (by decide)),
            IExpr.eval_lit]
        cases sh
        · simpa using h0
        · exact (hasInt_shl h0 12).of_eq (by simp [IExpr.smul, IExpr.eval, IExpr.lit]; omega)
  · rename_i w nz rt off
    cases he : readTy S rt <;> cases hj : f.target k off <;> simp only [he, hj] at hs
    all_goals try cases hs
    · obtain ⟨hok, hbranch⟩ := Lower.checked_cbz s h.run P w nz rt off
      rw [hbranch]
      exact ⟨hok, by split <;> split <;> exact h.run, either_lands h hpc hj _⟩
    · exact cbz_sound h hpc he hj
  · rename_i w nz rt bit off
    cases he : readTy S rt <;> cases hj : f.target k off <;> simp only [he, hj] at hs
    all_goals try cases hs
    · obtain ⟨hok, hbranch⟩ := Lower.checked_tbz s h.run P w nz rt bit off
      rw [hbranch]
      exact ⟨hok, by split <;> exact h.run, either_lands h hpc hj _⟩
    · split at hs
      · cases hs; exact tbz_sound C h hpc he hj ‹_›
      · cases hs
        obtain ⟨hok, hbranch⟩ := Lower.checked_tbz s h.run P w nz rt bit off
        rw [hbranch]
        exact ⟨hok, by split <;> exact h.run, either_lands h hpc hj _⟩
  · rename_i cond off
    cases hfl : S.flags <;> cases hj : f.target k off <;> simp only [hfl, hj] at hs
    all_goals try cases hs
    · obtain ⟨hok, hbranch⟩ := Lower.checked_bCond s h.run P cond off
      rw [hbranch]
      exact ⟨hok, by split <;> exact h.run, either_lands h hpc hj _⟩
    rename_i fl j
    cases hp : Fn.condInfo (f.freshAt S) fl cond <;> rw [hp] at hs <;>
      simp only [Option.some.injEq] at hs <;> subst hs
    · obtain ⟨hok, hbranch⟩ := Lower.checked_bCond s h.run P cond off
      rw [hbranch]
      exact ⟨hok, by split <;> exact h.run, either_lands h hpc hj _⟩
    · exact bCond_sound C h hpc hfl hj hp
  · rename_i off
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hs
    apply flow_lands (i := .b off) (j := j) h hpc
    rw [Lower.checkFlow_b, (target_sound hj).1, beq_self_eq_true]
  · exact ldrSuccs_sound C h hpc hs
  · cases hs
    exact ccmp_sound h hpc (.inl ⟨_, _, _, _, _, _, rfl⟩)
  · cases hs
    exact ccmp_sound h hpc (.inr ⟨_, _, _, _, _, _, rfl⟩)
  · cases hvi : valInfo' S (f.freshAt S) (f.pcOf k) i <;> rw [hvi] at hs
    · simp only at hs
      cases hsel : f.selSuccs k S i <;> rw [hsel] at hs
      rotate_left
      · simp only [Option.some.injEq] at hs
        subst hs
        exact selSuccs_sound C h hpc hsel
      simp only at hs
      cases hpm : f.pairMemSuccs k S i <;> rw [hpm] at hs
      rotate_left
      · -- a pair through a capability
        simp only [Option.some.injEq] at hs
        subst hs
        exact pairMemSuccs_sound C h hpc hpm
      simp only at hs
      cases hss : f.strSuccs k S i <;> rw [hss] at hs
      · simp only at hs
        cases hps : f.pairSuccs k S i <;> rw [hps] at hs
        rotate_left
        · -- a pair through the stack
          simp only at hs
          rename_i r
          subst hs
          rcases pairSuccs_shape hps with ⟨rt1, rt2, addr, rfl⟩ | ⟨rt1, rt2, addr, rfl⟩
          · exact stp_sound C h hpc hps
          · exact ldp_sound C h hpc hps
        simp only at hs
        cases hsd : f.simdSuccs k S i <;> rw [hsd] at hs
        rotate_left
        · -- a SIMD/FP data-processing instruction
          simp only [Option.some.injEq] at hs
          subst hs
          exact simdSuccs_sound C h hpc hsd
        simp only at hs
        cases hsm : f.simdMemSuccs k S i <;> rw [hsm] at hs
        rotate_left
        · -- a SIMD/FP load or store
          simp only [Option.some.injEq] at hs
          subst hs
          exact simdMemSuccs_sound C h hpc hsm
        simp only at hs
        by_cases hn : isNop i = true
        · have : i = .nop := by cases i <;> simp_all [isNop]
          subst this
          simp only [isNop, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          apply flow_lands (i := .nop) (j := k + 1) h hpc
          rw [Lower.checkFlow_nop, pcOf_succ, beq_self_eq_true]
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at hs
        cases hd : dpDest i <;> rw [hd] at hs
        · cases hs
        · rename_i p
          obtain ⟨rd, fl⟩ := p
          have hok : InstrOk P i s := by
            cases i <;> simp only [dpDest, reduceCtorEq] at hd <;> trivial
          exact dp_sound C h hpc hd hok hs
      · -- a store
        simp only at hs
        obtain ⟨sz, rt, addr, rfl⟩ : ∃ sz rt addr, i = .str sz rt addr := by
          cases i <;> first | exact ⟨_, _, _, rfl⟩ | simp [Fn.strSuccs] at hss
        rename_i r
        subst hs
        exact strSuccs_sound C h hpc hss
    · rename_i t
      obtain ⟨rd, ds, e⟩ := t
      exact valInfo'_sound C h hpc hvi hs


/-- The shared scalar transfer establishes non-faulting execution. The precise typed
successor facts still come from the instruction's value and control rules. -/
theorem checkedSuccs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State}
    {ι : Val} {k : Nat} (C : RuleCtx f E P s ι) (h : Holds f E S s ι)
    (hpc : s.pc = f.pcOf k) {i : Arm64.Instr} {outs : List (Nat × Ty)}
    (hs : f.succs k S i = some outs) (hc : Lower.checkScalarBody i = true) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  have hsucc := succs_sound C h hpc hs
  cases hb : Lower.body i with
  | none => exact hsucc
  | some ops =>
    have hc' : Lower.checkScalar i = true := by simpa [Lower.checkScalarBody, hb] using hc
    obtain ⟨hok, hrun⟩ := Lower.checkScalar_sound h.run P hc'
    exact ⟨hok, hrun, hsucc.2.2⟩

end NoCompiler.A64
