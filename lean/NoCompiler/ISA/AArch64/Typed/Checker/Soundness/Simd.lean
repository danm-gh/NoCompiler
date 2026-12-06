import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.SimdStep
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Rules

/-!
The SIMD/FP data-processing rule (`Fn.simdSuccs`, audit A-11) is sound: from `SimdStep`, a step
of such an instruction runs on (for every state, as at the empty one), keeps memory, sp and the
general registers but the one it may write, and leaves v8 to v15 alone when it does not name
them; so the type survives with that register unknown and the flags forgotten.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem writeReg64_mem (s : Arm64.State) (r : Arm64.Reg) (x : Word) :
    (s.writeReg64 r x).mem = s.mem := rfl

theorem writeReg64_vregs (s : Arm64.State) (r : Arm64.Reg) (x : Word) :
    (s.writeReg64 r x).vregs = s.vregs := rfl

/-- After a step that wrote at most the general register `r`: every place `reg` reads is as in
    `s` with `r` set to its new value. -/
theorem regs_simd_write {s s' : Arm64.State} {r : Arm64.Reg}
    (hregs : ∀ i : BitVec 5, (∀ r', some r = some r' → r' ≠ .gpr i) → s'.regs.read i = s.regs.read i)
    (i : BitVec 5) (hi : i ≠ 31#5) : s'.regs.read i = (s.writeReg64 r (s'.readReg64 r)).regs.read i := by
  cases r with
  | gpr j =>
    by_cases e : i = j
    · subst e
      simp [State.writeReg64, State.readReg64, RegFile.read, RegFile.write, hi]
    · have hne := hregs i (fun r' hr' => by cases hr'; intro h'; cases h'; exact e rfl)
      rw [hne]
      by_cases j31 : j = 31#5
      · simp [State.writeReg64, j31]
      · simp [State.writeReg64, RegFile.read, RegFile.write, j31, e]
  | sp => exact hregs _ (fun r' hr' => by cases hr'; intro h'; cases h')
  | xzr => exact hregs _ (fun r' hr' => by cases hr'; intro h'; cases h')

theorem reg_simd_write {s s' : Arm64.State} {r : Arm64.Reg}
    (hregs : ∀ i : BitVec 5, (∀ r', some r = some r' → r' ≠ .gpr i) → s'.regs.read i = s.regs.read i)
    (hsp : s'.sp = s.sp) (q : Reg) : reg s' q = reg (s.writeReg64 r (s'.readReg64 r)) q := by
  unfold reg
  split
  · rename_i hq
    apply regs_simd_write hregs
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · cases r <;> simp [State.writeReg64, State.readReg64, hsp]

set_option maxHeartbeats 1000000 in
theorem simd_step {i : Arm64.Instr} {g : Option Arm64.Reg} {v : Option (BitVec 5)}
    (h : Fn.simdDst i = some (g, v)) :
    (∀ s, Eff s g v (exec i s)) ∧ Unif (fun s => exec i s) ∧ ∀ s, access i s = .pure := by
  cases i <;> simp only [Fn.simdDst, reduceCtorEq] at h
  case fmovGprVec sf ft rmode opc rn rd =>
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      rename_i hc <;>
      exact ⟨fun s => by
        have e := fmov_eff sf ft rmode opc rn rd s
        try dsimp only at e
        first | (rw [if_pos hc, if_pos hc] at e; exact e) | (rw [if_neg hc, if_neg hc] at e; exact e), fmov_unif _ _ _ _ _ _, fun _ => rfl⟩
  case fpFixedConv sf ft rmode opc scale rn rd =>
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      rename_i hc <;>
      exact ⟨fun s => by
        have e := fcvt_eff sf ft rmode opc scale rn rd s
        try dsimp only at e
        first | (rw [if_pos hc, if_pos hc] at e; exact e) | (rw [if_neg hc, if_neg hc] at e; exact e), fcvt_unif _ _ _ _ _ _ _, fun _ => rfl⟩
  case simdInsDup q op imm5 imm4 rn rd =>
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      rename_i hc <;>
      exact ⟨fun s => by
        have e := insDup_eff q op imm5 imm4 rn rd s
        try dsimp only at e
        first | (rw [if_pos hc, if_pos hc] at e; exact e) | (rw [if_neg hc, if_neg hc] at e; exact e), insDup_unif _ _ _ _ _ _, fun _ => rfl⟩
  case simdImmShift q op immh immb opc rn rd =>
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i hc
      exact ⟨immShift_eff q op immh immb opc rn rd, immShift_unif _ _ _ _ _ _ _,
        fun s => (show access (.simdImmShift q op immh immb opc rn rd) s =
          (if (immh = 0 ∧ opc.getLsbD 0 = true) ∨ (immh ≠ 0 ∧ opc = 0b11101) then Access.none
           else Access.pure) from rfl).trans (if_neg hc)⟩
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  case fpDataProc1 => exact ⟨fp1_eff _ _ _ _, fp1_unif _ _ _ _, fun _ => rfl⟩
  case fpDataProc2 => exact ⟨fp2_eff _ _ _ _ _, fp2_unif _ _ _ _ _, fun _ => rfl⟩
  case fpCompare => exact ⟨fcmp_eff _ _ _ _ _, fcmp_unif _ _ _ _ _, fun _ => rfl⟩
  case fpImm => exact ⟨fpImm_eff _ _ _, fpImm_unif _ _ _, fun _ => rfl⟩
  case fpCondCompare => exact ⟨fccmp_eff _ _ _ _ _ _, fccmp_unif _ _ _ _ _ _, fun _ => rfl⟩
  case fpCondSelect => exact ⟨fpSel_eff _ _ _ _ _, fpSel_unif _ _ _ _ _, fun _ => rfl⟩
  case fpDataProc3 => exact ⟨fp3_eff _ _ _ _ _ _ _, fp3_unif _ _ _ _ _ _ _, fun _ => rfl⟩
  case simdThreeSame => exact ⟨threeSame_eff _ _ _ _ _ _ _, threeSame_unif _ _ _ _ _ _ _, fun _ => rfl⟩
  case simdTwoRegMisc => exact ⟨twoReg_eff _ _ _ _ _ _, twoReg_unif _ _ _ _ _ _, fun _ => rfl⟩
  case simdAcrossLanes => exact ⟨across_eff _ _ _ _ _ _, across_unif _ _ _ _ _ _, fun _ => rfl⟩
  case simdPermute => exact ⟨permute_eff _ _ _ _ _ _, permute_unif _ _ _ _ _ _, fun _ => rfl⟩
  case simdExt => exact ⟨ext_eff _ _ _ _ _, ext_unif _ _ _ _ _, fun _ => rfl⟩
  case simdTbl => exact ⟨tbl_eff _ _ _ _ _ _, tbl_unif _ _ _ _ _ _, fun _ => rfl⟩
  case simdAddpScalar => exact ⟨addp_eff _ _, addp_unif _ _, fun _ => rfl⟩
  case simdDupScalar => exact ⟨dupS_eff _ _ _, dupS_unif _ _ _, fun _ => rfl⟩
  case simdPmull => exact ⟨pmull_eff _ _ _ _ _, pmull_unif _ _ _ _ _, fun _ => rfl⟩
  case simdThreeDiff => exact ⟨threeDiff_eff _ _ _ _ _ _ _, threeDiff_unif _ _ _ _ _ _ _, fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
theorem simd_flk {i : Arm64.Instr} {d} (h : Fn.simdDst i = some d) (hk : Fn.simdKeepsFlags i = true) :
    ∀ s, FlK s (exec i s) := by
  cases i <;> simp only [Fn.simdDst, Fn.simdKeepsFlags, reduceCtorEq] at h hk
  case simdThreeSame => exact threeSame_flk _ _ _ _ _ _ _
  case simdTwoRegMisc => exact twoReg_flk _ _ _ _ _ _
  case simdAcrossLanes => exact across_flk _ _ _ _ _ _
  case simdPermute => exact permute_flk _ _ _ _ _ _
  case simdExt => exact ext_flk _ _ _ _ _
  case simdTbl => exact tbl_flk _ _ _ _ _ _
  case simdAddpScalar => exact addp_flk _ _
  case simdDupScalar => exact dupS_flk _ _ _
  case simdPmull => exact pmull_flk _ _ _ _ _
  case simdThreeDiff => exact threeDiff_flk _ _ _ _ _ _ _
  case fpDataProc1 => exact fp1_flk _ _ _ _
  case fpDataProc2 => exact fp2_flk _ _ _ _ _
  case fpImm => exact fpImm_flk _ _ _
  case fpCondSelect => exact fpSel_flk _ _ _ _ _
  case fpDataProc3 => exact fp3_flk _ _ _ _ _ _ _
  case fmovGprVec => exact fmov_flk _ _ _ _ _ _
  case fpFixedConv => exact fcvt_flk _ _ _ _ _ _ _
  case simdInsDup => exact insDup_flk _ _ _ _ _ _
  case simdImmShift => exact immShift_flk _ _ _ _ _ _ _

theorem writeAny_vdirty {S S' : Ty} {rd : Arm64.Reg} {x : Var} (hw : writeAny S rd x = some S') :
    S'.vdirty = S.vdirty := by
  unfold A64.writeAny at hw
  obtain ⟨S1, h1, rfl⟩ := Option.map_eq_some_iff.1 hw
  cases rd with
  | xzr => simp only [A64.write, Option.some.injEq] at h1; subst h1; rfl
  | sp => simp only [A64.write, Option.some.injEq] at h1; subst h1; rfl
  | gpr i =>
    simp only [A64.write] at h1
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h1
    rfl

/-- A step that keeps every general register but `g`'s place, sp, the memory and the unmarked
    of v8 to v15 keeps a type without flags. -/
theorem Holds.simdKeep {f : Fn} {E : Env} {S : Ty} {s s' : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (hreg : ∀ p ∈ S.regs, reg s' p.1 = reg s p.1) (hm : s'.mem = s.mem)
    (hv : ∀ i : Nat, 8 ≤ i → i < 16 → i ∉ S.vdirty →
      s'.vregs.read (BitVec.ofNat 5 i) = s.vregs.read (BitVec.ofNat 5 i))
    (hrun : s'.status = .Running) {b : Bool} (hb : b = true → s'.pstate = s.pstate) :
    Holds f E { S with flags := if b then S.flags else none } s' ι :=
  ⟨fun p hp => by rw [hreg p hp]; exact h.regs p hp, h.facts,
    by cases b
       · trivial
       · exact h.flags.of_pstate (hb rfl), h.prot, hm ▸ h.mem,
    fun i h1 h2 hi => by rw [hv i h1 h2 hi]; exact h.vregs i h1 h2 hi,
    fun p hp => by rw [hm]; exact h.slots p hp, fun p hp => by rw [hm]; exact h.slots4 p hp, hrun, hm ▸ h.own⟩

private theorem simdPure_sound (f : Fn) (E : Env) (ι : Val) :
    Lower.VectorDomainSound Fn.simdPureTy (fun ty s => Holds f E ty s ι) where
  running h := h.run
  pc h a := h.setPC a
  vector {S T s op} h hs := by
    unfold Fn.simdPureTy at hs
    cases hd : Fn.simdDst op.val with
    | none => rw [hd] at hs; contradiction
    | some dst =>
      obtain ⟨g, v⟩ := dst
      cases g with
      | some r => rw [hd] at hs; contradiction
      | none =>
        simp only [hd] at hs
        split at hs
        · rename_i hruns
          cases hs
          obtain ⟨heff, hunif, _⟩ := simd_step hd
          have hnative : (exec op.val s).status = .Running := by
            rcases hunif with hu | hu
            · exact (hu s).2 h.run
            · exact absurd (of_decide_eq_true hruns) (hu _)
          have hx := Lower.vector_result op s h.run
          have hstatus : (op.eval s).status = .Running := by
            by_cases hn : (op.eval s).status = .Running
            · exact hn
            · simp only [hn, ↓reduceIte, Lower.vectorResult] at hx
              rw [hx] at hnative
              exact False.elim (hn hnative)
          simp only [hstatus, ↓reduceIte] at hx
          refine ⟨hstatus, ?_⟩
          obtain ⟨hm, _, hsp, hregs, hvr⟩ := heff s hnative
          let S0 := v.elim S S.markV
          have h0 : Holds f E S0 s ι := by
            cases v
            · exact h
            · exact h.markV _
          have ht : Holds f E { S0 with flags := if Fn.simdKeepsFlags op.val then S0.flags else none }
              (exec op.val s) ι :=
            h0.simdKeep (fun p _ => by
              unfold reg
              split
              · exact hregs _ (fun r hr => by cases hr)
              · exact hsp) hm (fun j h1 h2 hj => by
              cases v
              · exact hvr _ (by simp)
              · exact hvr _ (fun he => markV_ne h1 h2 hj (Option.some.inj he).symm))
              hnative (fun hk => simd_flk hd hk s hnative)
          have tf := ht.setPC s.pc
          rw [hx] at tf
          exact tf
        · contradiction

private theorem vector_dst (op : Lower.VectorOp) :
    ∃ d, Fn.simdDst op.val = some (none, d) := by
  rcases op with ⟨i, hi⟩
  cases i <;> simp only [Lower.vectorOnly] at hi <;> try contradiction
  case simdImmShift q op immh immb opc rn rd =>
    let bad := (immh = 0 ∧ opc.getLsbD 0 = true) ∨ (immh ≠ 0 ∧ opc = 0b11101)
    have hbad : ¬bad := by
      change (!decide bad) = true at hi
      intro hb
      rw [decide_eq_true hb] at hi
      contradiction
    change ∃ d, (if bad then none else some (none, some rd)) = some (none, d)
    rw [if_neg hbad]
    exact ⟨some rd, rfl⟩
  all_goals exact ⟨_, rfl⟩

private theorem simdPure_lands {f : Fn} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} {k : Nat} (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (op : Lower.VectorOp) {outs : List (Nat × Ty)}
    (hs : f.simdSuccs k S op.val = some outs) :
    InstrOk P op.val s ∧ (exec op.val s).status = .Running ∧ Lands f E (exec op.val s) ι outs := by
  obtain ⟨d, hd⟩ := vector_dst op
  have ht : (Fn.simdPureTy S op).map (fun ty => [(k + 1, ty)]) = some outs := by
    unfold Fn.simdSuccs at hs
    simp only [Fn.simdPureTy, hd] at hs ⊢
    split at hs <;> rename_i hr
    · have hr := (Bool.and_eq_true_iff.mp hr).1
      simp only [hr, ↓reduceIte]
      cases d <;> exact hs
    · contradiction
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp ht
  let post : Lower.ValueFlow Ty → Bool := fun q => decide (q.ty = T ∧ q.flow.pc = f.pcOf (k + 1))
  have hc : Lower.checkVector Fn.simdPureTy op.val s.pc S post = true := by
    rw [hpc, Lower.checkVector_lower, hT]
    exact decide_eq_true ⟨rfl, pcOf_succ f k⟩
  obtain ⟨t, q, hp, hex, hq, ht, hpost⟩ :=
    Lower.checkVector_sound Fn.simdPureTy (simdPure_sound f E ι) P h hc
  obtain ⟨hT, hqpc⟩ := of_decide_eq_true hpost
  rw [hex]
  exact ⟨hp, ht.run, _, List.mem_singleton_self _, hq.trans hqpc, ι, hT ▸ ht, fun _ _ => rfl⟩

private theorem simdSuccs_fallback {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {outs : List (Nat × Ty)} (hs : f.simdSuccs k S i = some outs) (hv : Lower.vectorOp? i = none) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  unfold Fn.simdSuccs at hs
  cases hd : Fn.simdDst i with
  | none => rw [hd] at hs; cases hs
  | some d =>
  obtain ⟨g, v⟩ := d
  rw [hd] at hs
  simp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hruns
  obtain ⟨hruns, hchecked⟩ := Bool.and_eq_true_iff.mp hruns
  obtain ⟨heff, hunif, _⟩ := simd_step hd
  have hrun : (exec i s).status = .Running := by
    rcases hunif with hu | hu
    · exact (hu s).2 h.run
    · simp only [Fn.simdRuns, decide_eq_true_eq] at hruns
      exact absurd hruns (hu _)
  have hsafe : InstrOk P i s ∧ (exec i s).status = .Running := by
    unfold Lower.checkSimdShape at hchecked
    cases hm : Lower.mixedOp? i with
    | none =>
      rw [hm] at hchecked
      simp [Lower.vectorOp?, hchecked] at hv
    | some op =>
      rw [hm] at hchecked
      have hi : op.val = i := by
        unfold Lower.mixedOp? at hm
        split at hm
        · exact congrArg Subtype.val (Option.some.inj hm).symm
        · contradiction
      subst i
      exact Lower.checkMixed_sound op s P h.run hrun hchecked
  refine ⟨hsafe.1, hsafe.2, ?_⟩
  obtain ⟨hm, hpc', hsp, hregs, hvr⟩ := heff s hrun
  -- the type with the written vector register marked
  suffices key : ∀ S0 : Ty, Holds f E S0 s ι → (∀ j : Nat, 8 ≤ j → j < 16 → j ∉ S0.vdirty →
      (exec i s).vregs.read (BitVec.ofNat 5 j) = s.vregs.read (BitVec.ofNat 5 j)) →
      ((match g with
        | some r => writeAny S0 r (f.freshAt S0)
        | none => some S0).map fun (S' : Ty) =>
          [(k + 1, { S' with flags := if Fn.simdKeepsFlags i then S'.flags else none })]) = some outs →
      Lands f E (exec i s) ι outs by
    cases v with
    | none => exact key S h (fun j _ _ _ => hvr _ (by simp)) hs
    | some w =>
      exact key (S.markV w) (h.markV w)
        (fun j h1 h2 hj => hvr _ (fun e => markV_ne h1 h2 hj (Option.some.inj e).symm)) hs
  intro S0 h0 hv8 hs
  -- the register the step may write, as a fresh unknown word
  cases g with
  | none =>
    obtain ⟨S', hS', rfl⟩ := Option.map_eq_some_iff.1 hs
    cases hS'
    refine lands_next hpc hpc' (h0.simdKeep (fun p _ => ?_) hm hv8 hrun
      (fun hk => simd_flk hd hk s hrun)) (fun _ _ => rfl)
    unfold reg
    split
    · exact hregs _ (fun r hr => by cases hr)
    · exact hsp
  | some r =>
    obtain ⟨S1, hS1, rfl⟩ := Option.map_eq_some_iff.1 hs
    have h' := C.fresh h0 ((exec i s).readReg64 r).toNat
    have hw := h'.writeAny hS1 (v := (exec i s).readReg64 r) (by simp [setVal])
    refine lands_next hpc hpc' (hw.simdKeep (fun p _ => ?_) (by rw [writeReg64_mem]; exact hm)
      (fun j h1 h2 hj => by rw [writeReg64_vregs]; exact hv8 j h1 h2 (writeAny_vdirty hS1 ▸ hj)) hrun
      (fun hk => simd_flk hd hk s hrun)) (setVal_low ι _)
    exact reg_simd_write hregs hsp p.1
theorem simdSuccs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {outs : List (Nat × Ty)} (hs : f.simdSuccs k S i = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  cases hv : Lower.vectorOp? i with
  | none => exact simdSuccs_fallback C h hpc hs hv
  | some op =>
    have hi : op.val = i := by
      unfold Lower.vectorOp? at hv
      split at hv
      · exact congrArg Subtype.val (Option.some.inj hv).symm
      · contradiction
    subst i
    exact simdPure_lands h hpc op hs

end NoCompiler.A64
