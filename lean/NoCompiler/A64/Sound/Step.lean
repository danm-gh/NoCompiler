import NoCompiler.A64.Sound.Rules

/-
Lemma 2, instruction by instruction, and `succs_sound`: the rule for any instruction of the
profile describes its step.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem writeReg64_status (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).status = s.status := by cases r <;> rfl

/-! ### Memory: a range readable byte by byte is readable -/

theorem canRead_of_bytes (m : Memory) : ∀ (n : Nat) (a : Word),
    (∀ i < n, m.canRead (a + BitVec.ofNat 64 i) 1 = true) → m.canRead a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Memory.canRead, Memory.allPerm,
      Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true] at h0
    have ih := canRead_of_bytes m n (a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_eq_true] at ih ⊢
    exact ⟨⟨h0.1, ih.1⟩, h0.2, ih.2⟩

/-! ### Loads: the capability that allows them -/

/-- A load of `n` bytes the rule accepts reads inside a held capability: the permission allows
    every byte, and the memory has them mapped readable. -/
theorem capFor_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {e : IExpr} {n : Nat} {w : Word}
    (hn : 0 < n) (hw : HasInt ι w e) (hc : f.capFor S e n = true) :
    P.canRead w n ∧ s.mem.canRead w n = true := by
  unfold Fn.capFor at hc
  obtain ⟨c, hcm, hc⟩ := List.any_eq_true.1 hc
  split at hc
  · rename_i b hk
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := hc
    have hg' := h.ent C.sigOk C.caps hg
    have hlo' := h.ent C.sigOk C.caps hlo
    have hhi' := h.ent C.sigOk C.caps hhi
    have hv := h.caps C.sigOk C.caps c hcm
    simp only [Cap.valid, hk] at hv
    obtain ⟨h0, hl0, hend, -⟩ := hv hg'
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit] at hlo' hhi'
    have he : (w.toNat : Int) = e.eval ι := hw.toNat_eq (by omega) (by omega)
    have hbyte : ∀ i < n, P.readable (w + BitVec.ofNat 64 i) := by
      intro i hi
      apply C.perm c hcm
      refine ⟨b.region ι, by simp [Cap.regions, hk, show c.cap.guard.eval ι = true from hg'], ?_⟩
      simp only [Region.mem, BytesCap.region]
      have hb : (BitVec.ofInt 64 (b.base.eval ι)).toNat = (b.base.eval ι).toNat := by
        rw [BitVec.toNat_ofInt]; omega
      rw [BitVec.toNat_sub, BitVec.toNat_add, hb, BitVec.toNat_ofNat]
      omega
    exact ⟨hbyte, canRead_of_bytes _ n w (fun i hi => C.mapped _ (hbyte i hi))⟩
  · cases hc

/-! ### Each rule -/

theorem movz_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {rd : Arm64.Reg} {imm : BitVec 16} {hw : Nat}
    {outs : List (Nat × Ty)}
    (hs : (write S rd (.lit ((imm.toNat * 2 ^ hw : Nat) : Int))).map (fun S' => [(k + 1, S')]) = some outs) :
    InstrOk P (.moveWide .W64 .MOVZ rd imm hw) s ∧ (exec (.moveWide .W64 .MOVZ rd imm hw) s).status = .Running ∧
      Lands f E (exec (.moveWide .W64 .MOVZ rd imm hw) s) ι outs := by
  obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
  rw [exec_movz]
  have h0 : HasInt ι (imm.zeroExtend 64) (.lit (imm.toNat : Int)) := by
    unfold HasInt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le imm.isLt (by decide)),
      IExpr.eval_lit]
  have hv : HasInt ι ((imm.zeroExtend 64) <<< hw) (.lit ((imm.toNat * 2 ^ hw : Nat) : Int)) :=
    (hasInt_shl h0 hw).of_eq (by simp [IExpr.smul, IExpr.eval, IExpr.lit, Int.mul_comm])
  exact ⟨trivial, by simp [State.advancePC, writeReg64_status, h.run],
    lands_next hpc rfl (h.write hw' hv).advancePC (fun _ _ => rfl)⟩

theorem mov_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {rd rm : Arm64.Reg}
    {amt : Nat} {outs : List (Nat × Ty)}
    (hs : (match readTy S rm with
      | some e => if amt < 64 then (write S rd (e.smul (2 ^ amt))).map fun S' => [(k + 1, S')]
          else (writeAny S rd (f.freshAt S)).map fun S' => [(k + 1, S')]
      | none => (writeAny S rd (f.freshAt S)).map fun S' => [(k + 1, S')]) = some outs) :
    InstrOk P (.logicalShift .W64 .ORR rd .xzr rm .LSL amt) s ∧
      (exec (.logicalShift .W64 .ORR rd .xzr rm .LSL amt) s).status = .Running ∧
      Lands f E (exec (.logicalShift .W64 .ORR rd .xzr rm .LSL amt) s) ι outs := by
  rw [exec_mov]
  refine ⟨trivial, by simp [State.advancePC, writeReg64_status, h.run], ?_⟩
  have hany : (writeAny S rd (f.freshAt S)).map (fun S' => [(k + 1, S')]) = some outs →
      Lands f E (s.writeReg64 rd (s.readReg64 rm <<< (amt % 64))).advancePC ι outs := by
    intro hs
    obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
    have h' := C.fresh h (s.readReg64 rm <<< (amt % 64)).toNat
    exact lands_next hpc rfl (h'.writeAny hw' (by simp [setVal])).advancePC (setVal_low ι _)
  split at hs
  · rename_i e he
    split at hs
    · rename_i hamt
      obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
      have hv := hasInt_shl (readTy_sound h he) amt
      rw [Nat.mod_eq_of_lt hamt]
      exact lands_next hpc rfl (h.write hw' hv).advancePC (fun _ _ => rfl)
    · exact hany hs
  · exact hany hs

theorem addSub_lands {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {op : AddSubOp}
    {rd : Arm64.Reg} {x y : Word} {outs : List (Nat × Ty)}
    (hs : (∃ a b, HasInt ι x a ∧ HasInt ι y b ∧
        (addSubTy S op rd a b).map (fun S' => [(k + 1, S')]) = some outs) ∨
      (addSubAny S op rd (f.freshAt S)).map (fun S' => [(k + 1, S')]) = some outs) :
    (addSubState op rd x y s).status = .Running ∧ Lands f E (addSubState op rd x y s) ι outs := by
  refine ⟨by rw [addSubState_status]; exact h.run, ?_⟩
  rcases hs with ⟨a, b, ha, hb, hs⟩ | hs
  · obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨h1, hp⟩ := addSubState_sound h ha hb hw'
    exact lands_next hpc hp h1 (fun _ _ => rfl)
  · obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
    have h' := C.fresh h (AddWithCarry64 x (if subOp op then ~~~y else y) (subOp op)).1.toNat
    obtain ⟨h1, hp⟩ := addSubAny_sound (x := x) (y := y) h' (by simp [setVal]) hw'
    exact lands_next hpc hp h1 (setVal_low ι _)

theorem cbz_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {nz : Bool} {rt : Arm64.Reg} {off : Word}
    {e : IExpr} (he : readTy S rt = some e) (hj : f.target k off = some j) :
    InstrOk P (.cbz .W64 nz rt off) s ∧ (exec (.cbz .W64 nz rt off) s).status = .Running ∧
      Lands f E (exec (.cbz .W64 nz rt off) s) ι
        (let z := Constr.eqMod e (.lit 0)
         let (taken, fall) := if nz then (Constr.not z, z) else (z, Constr.not z)
         [(j, S.addFacts [taken]), (k + 1, S.addFacts [fall])]) := by
  have hv := readTy_sound h he
  have hz := zero_iff hv
  obtain ⟨htj, -⟩ := target_sound hj
  rw [exec_cbz]
  refine ⟨trivial, by split <;> split <;> exact h.run, ?_⟩
  by_cases h0 : s.readReg64 rt = 0#64
  · have hzh := hz.1 h0
    cases nz
    · simp only [h0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], ι,
        (h.addFacts (by simpa using hzh)).setPC _, fun _ _ => rfl⟩
    · simp only [h0, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [State.advancePC, hpc, pcOf_succ], ι, (h.addFacts (by simpa using hzh)).advancePC,
        fun _ _ => rfl⟩
  · have hzh : ¬ (Constr.eqMod e (.lit 0)).holds ι := fun hh => h0 (hz.2 hh)
    have hn : (Constr.not (Constr.eqMod e (.lit 0))).holds ι := by
      simpa [Constr.holds, Constr.eval] using hzh
    have hb : (s.readReg64 rt == 0#64) = false := by simpa using h0
    cases nz
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [State.advancePC, hpc, pcOf_succ], ι, (h.addFacts (by simpa using hn)).advancePC,
        fun _ _ => rfl⟩
    · simp only [hb, Bool.false_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
        ↓reduceIte]
      refine ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], ι,
        (h.addFacts (by simpa using hn)).setPC _, fun _ _ => rfl⟩

theorem bCond_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {cond : CondCode} {off : Word} {fl : Flags}
    {p : Constr} (hfl : S.flags = some fl) (hj : f.target k off = some j)
    (hp : condFact cond fl = some p) :
    InstrOk P (.bCond cond off) s ∧ (exec (.bCond cond off) s).status = .Running ∧
      Lands f E (exec (.bCond cond off) s) ι [(j, S.addFacts [p]), (k + 1, S.addFacts [.not p])] := by
  obtain ⟨htj, -⟩ := target_sound hj
  have hf := h.flags; rw [hfl] at hf
  have hz := flagZ_iff hf
  rw [exec_bCond]
  refine ⟨trivial, by split <;> exact h.run, ?_⟩
  -- the condition holds exactly when `p` does
  have hcp : ConditionHolds cond s.pstate = true ↔ p.holds ι := by
    cases cond <;> simp only [condFact, Option.some.injEq, reduceCtorEq] at hp <;> subst hp
    · simp only [ConditionHolds]; exact hz
    · simp only [ConditionHolds, Bool.not_eq_true', Constr.holds, Constr.eval, Bool.not_eq_true']
      rw [← Bool.not_eq_true, hz]; simp [Constr.holds]
  by_cases hc : ConditionHolds cond s.pstate = true
  · simp only [hc, ↓reduceIte]
    exact ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], ι,
      (h.addFacts (by simpa using hcp.1 hc)).setPC _, fun _ _ => rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hn : (Constr.not p).holds ι := by
      have := mt hcp.2 hc; simpa [Constr.holds, Constr.eval] using this
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      by simp [State.advancePC, hpc, pcOf_succ], ι, (h.addFacts (by simpa using hn)).advancePC,
      fun _ _ => rfl⟩

/-- A conditional branch the rules learn nothing from: either way, the same type. -/
theorem either_lands {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {off : Word} (hj : f.target k off = some j)
    (c : Bool) :
    Lands f E (if c then s.setPC (s.pc + off) else s.advancePC) ι [(j, S), (k + 1, S)] := by
  obtain ⟨htj, -⟩ := target_sound hj
  cases c
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      by simp [State.advancePC, hpc, pcOf_succ], ι, h.advancePC, fun _ _ => rfl⟩
  · exact ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], ι, h.setPC _, fun _ _ => rfl⟩

/-- Any data-processing instruction: its register gets an unknown word, the flags unknown if
    it sets them. -/
theorem dp_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {rd : Arm64.Reg} {fl : Bool} (hd : dpDest i = some (rd, fl)) (hok : InstrOk P i s)
    {outs : List (Nat × Ty)}
    (hs : (writeAny S rd (f.freshAt S)).map (fun S' =>
      [(k + 1, if fl then { S' with flags := none } else S')]) = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  obtain ⟨v, ps, he⟩ := dp_exec hd s
  rw [he]
  refine ⟨hok, by cases fl <;> simp [State.advancePC, State.setPState, writeReg64_status, h.run], ?_⟩
  obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
  have h1 := (C.fresh h v.toNat).writeAny (v := v) hw' (by simp [setVal])
  cases fl
  · exact lands_next hpc rfl h1.advancePC (setVal_low ι _)
  · exact lands_next hpc rfl (h1.setPState ps (fl := none) trivial).advancePC (setVal_low ι _)

theorem ccmp_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    (hi : (∃ w sub rn rm nzcv c, i = .condCompareReg w sub rn rm nzcv c) ∨
      (∃ w sub rn imm nzcv c, i = .condCompareImm w sub rn imm nzcv c)) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧
      Lands f E (exec i s) ι [(k + 1, { S with flags := none })] := by
  obtain ⟨ps, he⟩ := condCompare_exec hi s
  have hok : InstrOk P i s := by
    rcases hi with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> trivial
  rw [he]
  cases ps with
  | none =>
    exact ⟨hok, h.run, lands_next hpc rfl (h.setFlags (fl := none) trivial).advancePC fun _ _ => rfl⟩
  | some p =>
    exact ⟨hok, h.run, lands_next hpc rfl (h.setPState p (fl := none) trivial).advancePC fun _ _ => rfl⟩

theorem b_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {off : Word} (hj : f.target k off = some j) :
    InstrOk P (.b off) s ∧ (exec (.b off) s).status = .Running ∧
      Lands f E (exec (.b off) s) ι [(j, S)] := by
  obtain ⟨htj, -⟩ := target_sound hj
  rw [exec_b]
  exact ⟨trivial, by simp [State.setPC, h.run], _, List.mem_singleton_self _,
    by simp [State.setPC, hpc, htj], ι, h.setPC _, fun _ _ => rfl⟩

end NoCompiler.A64
