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


/-- The `n` bytes at `w` inside a held byte range (static, or own): the permission allows reading
    them (writing them if the range is written), they miss the stack, and where they lie. -/
theorem held_range {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {c : HCap} (hcm : c ∈ f.caps ++ S.own)
    {b : BytesCap} (hk : c.cap.kind = .bytes b) {e : IExpr} {n : Nat} {w : Word} (hn : 0 < n)
    (hw : HasInt ι w e)
    (hg : f.ent S c.cap.guard = true) (hlo : f.ent S (.le b.base e) = true)
    (hhi : f.ent S (.le (e.add (.lit n)) (b.base.add b.len)) = true) :
    (∀ i < n, P.readable (w + BitVec.ofNat 64 i)) ∧
    (c.cap.exclusive = true → ∀ i < n, P.writable (w + BitVec.ofNat 64 i)) ∧
    (∀ i < n, ¬ (Spec.stackRegion E.s0 f.sig.stack).mem (w + BitVec.ofNat 64 i)) ∧
    (∀ i < n, (c ∈ f.caps ∧ c.cap.fp E.ι0 E.F (w + BitVec.ofNat 64 i)) ∨
      (c ∈ S.own ∧ c.cap.fp ι E.F (w + BitVec.ofNat 64 i))) := by
  have hg' := h.ent C.sigOk C.caps hg
  have hlo' := h.ent C.sigOk C.caps hlo
  have hhi' := h.ent C.sigOk C.caps hhi
  obtain ⟨Fo, ho⟩ := h.own
  -- the range's bounds, from its validity
  have hb : 0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 64 := by
    rcases List.mem_append.1 hcm with hcm | hcm
    · have hv := h.caps C.sigOk C.caps c hcm
      simp only [Cap.valid, hk] at hv
      obtain ⟨h0, hl0, hend, -⟩ := hv hg'
      exact ⟨h0, hl0, hend⟩
    · have hv := ho.valid c hcm
      simp only [Cap.valid, hk] at hv
      obtain ⟨h0, hl0, hend, -⟩ := hv hg'
      exact ⟨h0, hl0, hend⟩
  obtain ⟨h0, hl0, hend⟩ := hb
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit] at hlo' hhi'
  have he : (w.toNat : Int) = e.eval ι := hw.toNat_eq (by omega) (by omega)
  have hfp : ∀ (G : TokFp), ∀ i < n, c.cap.fp ι G (w + BitVec.ofNat 64 i) := by
    intro G i hi
    refine ⟨b.region ι, by simp [Cap.regions, hk, show c.cap.guard.eval ι = true from hg'], ?_⟩
    simp only [Region.mem, BytesCap.region]
    have hb : (BitVec.ofInt 64 (b.base.eval ι)).toNat = (b.base.eval ι).toNat := by
      rw [BitVec.toNat_ofInt]; omega
    rw [BitVec.toNat_sub, BitVec.toNat_add, hb, BitVec.toNat_ofNat]
    omega
  rcases List.mem_append.1 hcm with hcm | hcm
  · refine ⟨fun i hi => C.perm c hcm _ (hfp _ i hi), fun hex i hi => C.permW c hcm hex _ (hfp _ i hi),
      fun i hi => C.capsStack c hcm _ (hfp _ i hi), fun i hi => .inl ⟨hcm, ?_⟩⟩
    exact ((cap_congr (T := E.T) (fun y hy =>
      h.prot y (param_protected (capVars_params C.sigOk c hcm y hy)))).1 _).1 (hfp _ i hi)
  · exact ⟨fun i hi => (C.hP _).1 (ho.perm c hcm _ (hfp _ i hi)).1,
      fun hex i hi => (C.hP _).2 ((ho.perm c hcm _ (hfp _ i hi)).2 hex),
      fun i hi => ho.stack c hcm _ (hfp _ i hi), fun i hi => .inr ⟨hcm, hfp _ i hi⟩⟩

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
    obtain ⟨hbyte, -, -, -⟩ := held_range C h hcm hk hn hw hg hlo hhi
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

/-- The register at the instruction's width is zero exactly when its type is 0 modulo the
    width. -/
theorem zeroW_iff {ι : Val} {w : RegWidth} {s : Arm64.State} {rt : Arm64.Reg} {e : IExpr}
    (hv : HasInt ι (s.readReg64 rt) e) :
    s.readReg w rt = 0#64 ↔
      (Constr.dvd (if w = .W32 then 2 ^ 32 else 2 ^ 64) (e.sub (.lit 0))).holds ι := by
  cases w
  · simp only [State.readReg, State.readReg32, reduceIte]
    unfold HasInt at hv
    have := (s.readReg64 rt).isLt
    simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, Int.sub_zero,
      decide_eq_true_eq]
    constructor
    · intro e0
      have := congrArg BitVec.toNat e0
      simp at this; omega
    · intro hz; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [State.readReg, reduceCtorEq, ↓reduceIte]
    have := zero_iff hv
    simpa [Constr.eqMod] using this

theorem cbz_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {w : RegWidth} {nz : Bool} {rt : Arm64.Reg}
    {off : Word} {e : IExpr} (he : readTy S rt = some e) (hj : f.target k off = some j) :
    InstrOk P (.cbz w nz rt off) s ∧ (exec (.cbz w nz rt off) s).status = .Running ∧
      Lands f E (exec (.cbz w nz rt off) s) ι
        (let z := Constr.dvd (if w = .W32 then 2 ^ 32 else 2 ^ 64) (e.sub (.lit 0))
         let (taken, fall) := if nz then (Constr.not z, z) else (z, Constr.not z)
         [(j, S.addFacts [taken]), (k + 1, S.addFacts [fall])]) := by
  have hv := readTy_sound h he
  have hz := zeroW_iff (w := w) hv
  obtain ⟨htj, -⟩ := target_sound hj
  rw [exec_cbz]
  refine ⟨trivial, by split <;> split <;> exact h.run, ?_⟩
  by_cases h0 : s.readReg w rt = 0#64
  · have hzh := hz.1 h0
    cases nz
    · simp only [h0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], ι,
        (h.addFacts (by simpa using hzh)).setPC _, fun _ _ => rfl⟩
    · simp only [h0, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [State.advancePC, hpc, pcOf_succ], ι, (h.addFacts (by simpa using hzh)).advancePC,
        fun _ _ => rfl⟩
  · have hn : (Constr.not (Constr.dvd (if w = .W32 then 2 ^ 32 else 2 ^ 64) (e.sub (.lit 0)))).holds ι := by
      have : ¬ (Constr.dvd (if w = .W32 then 2 ^ 32 else 2 ^ 64) (e.sub (.lit 0))).holds ι :=
        fun hh => h0 (hz.2 hh)
      simpa [Constr.holds, Constr.eval] using this
    have hb : (s.readReg w rt == 0#64) = false := by simpa using h0
    cases nz
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [State.advancePC, hpc, pcOf_succ], ι, (h.addFacts (by simpa using hn)).advancePC,
        fun _ _ => rfl⟩
    · simp only [hb, Bool.false_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
        ↓reduceIte]
      refine ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], ι,
        (h.addFacts (by simpa using hn)).setPC _, fun _ _ => rfl⟩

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

/-- An add or subtract with an unknown operand, at either width, by the data-processing rule. -/
theorem addSubAny_dp {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {op : AddSubOp} {rd : Arm64.Reg} (hd : dpDest i = some (rd, flagOp op)) (hok : InstrOk P i s)
    {outs : List (Nat × Ty)}
    (hs : (addSubAny S op rd (f.freshAt S)).map (fun S' => [(k + 1, S')]) = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  refine dp_sound C h hpc hd hok ?_
  rw [← hs]; unfold addSubAny; rw [Option.map_map]; rfl

theorem shl_mod32 (N : Nat) (A : Int) (amt : Nat) (hv : (N : Int) % 2 ^ 64 = A % 2 ^ 64) :
    (A * 2 ^ amt - ((N * 2 ^ amt % 2 ^ 32 : Nat) : Int)) % 2 ^ 32 = 0 := by
  have hd : (2 : Int) ^ 64 ∣ (N : Int) - A := Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨t, ht⟩ := hd
  have hA : A = N - 2 ^ 32 * (2 ^ 32 * t) := by rw [← Int.mul_assoc]; omega
  have hc : ((N * 2 ^ amt % 2 ^ 32 : Nat) : Int) = ((N : Int) * 2 ^ amt) % 2 ^ 32 := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow]; rfl
  rw [hc, hA, Int.sub_mul, Int.mul_assoc]
  generalize ((N : Int) * 2 ^ amt) = Q
  generalize 2 ^ 32 * t * 2 ^ amt = R
  omega

/-- `mov wd, wm, lsl #k` (`orr` from `wzr`): the low word, shifted, zero-extended. -/
theorem mov32_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {rd rm : Arm64.Reg}
    {amt : Nat} {e : IExpr} (hamt : amt < 32) (he : readTy S rm = some e) {outs : List (Nat × Ty)}
    (hs : (write32 S rd (f.freshAt S) (e.smul (2 ^ amt))).map (fun S' => [(k + 1, S')]) = some outs) :
    InstrOk P (.logicalShift .W32 .ORR rd .xzr rm .LSL amt) s ∧
      (exec (.logicalShift .W32 .ORR rd .xzr rm .LSL amt) s).status = .Running ∧
      Lands f E (exec (.logicalShift .W32 .ORR rd .xzr rm .LSL amt) s) ι outs := by
  rw [exec_mov32 _ _ _ hamt]
  refine ⟨trivial, by simp [State.advancePC, writeReg64_status, h.run], ?_⟩
  obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
  have hvn : (((s.readReg64 rm).setWidth 32 <<< amt).setWidth 64).toNat =
      ((s.readReg64 rm).toNat * 2 ^ amt) % 2 ^ 32 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    rw [Nat.mod_mul_mod, Nat.mul_mod]
  have h' := C.fresh h (((s.readReg64 rm).setWidth 32 <<< amt).setWidth 64).toNat
  have hv := readTy_sound h' he
  unfold HasInt at hv
  have hlt : ((((s.readReg64 rm).setWidth 32 <<< amt).setWidth 64).toNat : Int) < 2 ^ 32 := by
    rw [hvn]; have := Nat.mod_lt ((s.readReg64 rm).toNat * 2 ^ amt) (show 2 ^ 32 > 0 by decide)
    omega
  have hc := shl_mod32 _ _ amt hv
  rw [← hvn] at hc
  exact lands_next hpc rfl (h'.write32 hw' (by simp [setVal]) hlt
    (by rw [IExpr.eval_smul, Int.mul_comm]; exact hc)).advancePC (setVal_low ι _)

/-- A 32-bit add or subtract of known values. -/
theorem addSub32_lands {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {op : AddSubOp}
    {rd : Arm64.Reg} {x y : Word} {a b : IExpr}
    (ha : ∀ ι', Holds f E S s ι' → HasInt ι' x a) (hb : ∀ ι', Holds f E S s ι' → HasInt ι' y b)
    {outs : List (Nat × Ty)}
    (hs : (addSubTy32 S op rd (f.freshAt S) a b).map (fun S' => [(k + 1, S')]) = some outs) :
    (addSubState32 op rd x y s).status = .Running ∧ Lands f E (addSubState32 op rd x y s) ι outs := by
  refine ⟨by rw [addSubState32_status]; exact h.run, ?_⟩
  obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
  have h' := C.fresh h ((AddWithCarry32 (x.setWidth 32)
    (if subOp op then ~~~(y.setWidth 32) else y.setWidth 32) (subOp op)).1.setWidth 64).toNat
  exact lands_next hpc (addSubState32_pc _ _ _ _ _)
    (addSubState32_sound h' (ha _ h') (hb _ h') (by simp [setVal]) hw') (setVal_low ι _)

theorem b_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {off : Word} (hj : f.target k off = some j) :
    InstrOk P (.b off) s ∧ (exec (.b off) s).status = .Running ∧
      Lands f E (exec (.b off) s) ι [(j, S)] := by
  obtain ⟨htj, -⟩ := target_sound hj
  rw [exec_b]
  exact ⟨trivial, by simp [State.setPC, h.run], _, List.mem_singleton_self _,
    by simp [State.setPC, hpc, htj], ι, h.setPC _, fun _ _ => rfl⟩

end NoCompiler.A64
