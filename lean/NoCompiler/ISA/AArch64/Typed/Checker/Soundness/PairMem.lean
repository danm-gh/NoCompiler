import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Pair

/-!
Register pairs through a held capability (`stp`/`ldp` of x or w registers, `pairMemSuccs`): the
two words are two accesses of the width, both inside one capability. A store keeps the stack's
slots (a capability is apart from the stack); a load gives each register a fresh value below
the width's bound.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64
open Fn (pairBytes)

/-- The memory width of one register of a pair. -/
def pairSz : RegWidth → MemWidth
  | .W32 => .W32
  | .W64 => .X64

theorem pairSz_bytes (w : RegWidth) : (pairSz w).bytes = pairBytes w := by cases w <;> rfl

theorem pairBytes_pos (w : RegWidth) : 0 < pairBytes w := by cases w <;> decide

theorem pairBytes_le (w : RegWidth) : pairBytes w ≤ 8 := by cases w <;> decide

theorem pair_shift (a : Word) (n i : Nat) :
    a + BitVec.ofNat 64 n + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (n + i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem exec_stpm_eq {w : RegWidth} {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hw : s.mem.canWrite (evalAddrMode s addr).1 (pairSz w).bytes = true)
    (hw2 : s.mem.canWrite ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w))
      (pairSz w).bytes = true) :
    exec (.stp w rt1 rt2 addr) s =
      (wbState (s.setMem ((s.mem.writeSized (pairSz w) (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
        (pairSz w) ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w)) (s.readReg64 rt2)))
        (evalAddrMode s addr).2).advancePC := by
  cases w <;>
  · simp only [pairSz, pairBytes] at hw hw2 ⊢
    simp only [A64.exec, execInstWithSvc, execStp, hb, hw, hw2, Bool.not_true, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte]
    cases h : (evalAddrMode s addr).2 <;> simp [h, wbState] <;> rfl

theorem exec_ldpm_eq {w : RegWidth} {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hr : s.mem.canRead (evalAddrMode s addr).1 (pairSz w).bytes = true)
    (hr2 : s.mem.canRead ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w))
      (pairSz w).bytes = true) :
    exec (.ldp w false rt1 rt2 addr) s =
      (((wbState s (evalAddrMode s addr).2).writeReg64 rt1
          (loadVal w (s.mem.readSized (pairSz w) false (evalAddrMode s addr).1))).writeReg64 rt2
          (loadVal w (s.mem.readSized (pairSz w) false
            ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w))))).advancePC := by
  cases w <;>
  · simp only [pairSz, pairBytes] at hr hr2 ⊢
    simp only [A64.exec, execInstWithSvc, execLdp, hb, hr, hr2, Bool.not_true, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte, State.writeReg]
    cases h : (evalAddrMode s addr).2 <;> simp [h, wbState, loadVal] <;> rfl

/-- The bytes of both words of a pair at `a`, as the bytes `a + i`, `i < 2·bytes`. -/
theorem pair_bytes {w : RegWidth} {a : Word} {p : Word → Prop}
    (h : ∀ i < 2 * pairBytes w, p (a + BitVec.ofNat 64 i)) :
    (∀ j < (pairSz w).bytes, p (a + BitVec.ofNat 64 j)) ∧
      ∀ j < (pairSz w).bytes, p (a + BitVec.ofNat 64 (pairBytes w) + BitVec.ofNat 64 j) := by
  rw [pairSz_bytes]
  refine ⟨fun j hj => h j (by omega), fun j hj => ?_⟩
  rw [pair_shift]; exact h _ (by omega)

theorem stpm_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {w : RegWidth}
    {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {outs : List (Nat × Ty)}
    (hs : f.pairMemSuccs k S (.stp w rt1 rt2 addr) = some outs) :
    InstrOk P (.stp w rt1 rt2 addr) s ∧ (exec (.stp w rt1 rt2 addr) s).status = .Running ∧
      Lands f E (exec (.stp w rt1 rt2 addr) s) ι outs := by
  simp only [Fn.pairMemSuccs] at hs
  cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha] at hs
  · cases hs
  rename_i t
  obtain ⟨base, e, wb, ds⟩ := t
  simp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hc
  simp only [Option.some.injEq] at hs
  subst hs
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hcap, hf⟩, hok⟩, -⟩, hcheck⟩ := hc
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  have hn : 0 < 2 * pairBytes w := by have := pairBytes_pos w; omega
  obtain ⟨hP, -, hout⟩ := capForW_sound C0 h1 hn hea hcap
  obtain ⟨hw1, hw2⟩ := pair_bytes (w := w) (a := ea s addr) hP
  have hcw1 : s.mem.canWrite (evalAddrMode s addr).1 (pairSz w).bytes = true :=
    canWrite_of_bytes _ _ _ (fun i hi => C0.mappedW _ (hw1 i hi))
  have hcw2 : s.mem.canWrite ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w))
      (pairSz w).bytes = true :=
    canWrite_of_bytes _ _ _ (fun i hi => C0.mappedW _ (hw2 i hi))
  have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
  obtain ⟨hallow, hrun⟩ := Lower.checkStorePair_sound s h.run P hcheck hsp
    (by cases w <;> exact hcw1) (by cases w <;> exact hcw2)
    (by cases w <;> exact hw1) (by cases w <;> exact hw2)
  refine ⟨hallow, hrun, ?_⟩
  rw [exec_stpm_eq hsp hcw1 hcw2]
  refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_
    (setVal_low (S := S) ι (idxVal s addr))
  apply Holds.advancePC
  generalize hm' : ((s.mem.writeSized (pairSz w) (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
    (pairSz w) ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w)) (s.readReg64 rt2)) = m'
  have hm1 := memMono_writeSized s.mem (pairSz w) (evalAddrMode s addr).1 (s.readReg64 rt1)
  have hm2 := memMono_writeSized (s.mem.writeSized (pairSz w) (evalAddrMode s addr).1 (s.readReg64 rt1))
    (pairSz w) ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w)) (s.readReg64 rt2)
  -- a byte neither word writes reads as before
  have hkeep : ∀ x, (∀ j < (pairSz w).bytes, x ≠ ea s addr + BitVec.ofNat 64 j) →
      (∀ j < (pairSz w).bytes, x ≠ ea s addr + BitVec.ofNat 64 (pairBytes w) + BitVec.ofNat 64 j) →
      m'.read8 x = s.mem.read8 x := by
    intro x h1x h2x
    simp only [ea] at h1x h2x
    rw [← hm', read8_writeSized _ _ _ _ _ h2x, read8_writeSized _ _ _ _ _ h1x]
  have hmem := h1.mem.store hf (hm' ▸ hm1.trans hm2) (fun x hx => hkeep x
    (fun j hj e => hx (e ▸ C.hP0 _ (hw1 j hj)))
    (fun j hj e => hx (e ▸ C.hP0 _ (hw2 j hj))))
  obtain ⟨hs1, hs2⟩ := pair_bytes (w := w) (a := ea s addr) (p := fun x =>
    ¬ (Spec.stackRegion E.s0 f.sig.stack).mem x) hout
  -- the stack is untouched
  have hstack : ∀ x, (Spec.stackRegion E.s0 f.sig.stack).mem x → m'.read8 x = s.mem.read8 x :=
    fun x hx => hkeep x (fun j hj e => hs1 j hj (e ▸ hx)) (fun j hj e => hs2 j hj (e ▸ hx))
  have hsl : ∀ p ∈ (S.addFacts ds).slots, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
      HasInt (setVal ι (f.freshAt S) (idxVal s addr))
        (m'.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2 := by
    intro p hp
    obtain ⟨a1, a2, -, a3⟩ := h1.slots p hp
    replace a3 := slotVal8.mp a3
    obtain ⟨-, -, b3⟩ := slot_byte C0 a1 a2
    refine ⟨a1, a2, ?_⟩
    rw [read64_congr (fun i hi => hstack _ (b3 i hi))]
    exact a3
  have hsl4 : ∀ p ∈ (S.addFacts ds).slots4, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      ((m'.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
        p.2.eval (setVal ι (f.freshAt S) (idxVal s addr)) % 2 ^ 32 := by
    intro p hp
    obtain ⟨a1, a2, -, a3⟩ := h1.slots4 p hp
    replace a3 := slotVal4.mp a3
    obtain ⟨-, -, b3⟩ := slot4_byte C0 a1 a2
    refine ⟨a1, a2, ?_⟩
    rw [read32_congr (fun i hi => hstack _ (b3 i hi))]
    exact a3
  have hpb : (pairSz w).bytes = pairBytes w := by cases w <;> rfl
  have hown := h1.ownStore (m' := m') (w := ea s addr) (n := 2 * pairBytes w)
    (fun i hi => .inl (capForW_caps C0 h1 hn hea hcap i hi))
    (fun x hx => hkeep x (fun j hj => hx j (by omega))
      (fun j hj e => hx (pairBytes w + j) (by omega) (by rw [e, pair_shift])))
  have h2 := h1.setMemSlots hmem hsl hsl4 hown
  exact h2.wb hq (ldrAddr_wb h1.dropFacts ha)

theorem ldpm_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {w : RegWidth}
    {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {outs : List (Nat × Ty)}
    (hs : f.pairMemSuccs k S (.ldp w false rt1 rt2 addr) = some outs) :
    InstrOk P (.ldp w false rt1 rt2 addr) s ∧
      (exec (.ldp w false rt1 rt2 addr) s).status = .Running ∧
      Lands f E (exec (.ldp w false rt1 rt2 addr) s) ι outs := by
  simp only [Fn.pairMemSuccs] at hs
  cases ha : ldrAddr S (f.freshAt S) addr <;> cases hr1 : gpr? rt1 <;> cases hr2 : gpr? rt2 <;>
    simp only [ha, hr1, hr2] at hs
  all_goals try cases hs
  rename_i t q1 q2
  obtain ⟨base, e, wb, ds⟩ := t
  simp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hcap, hok⟩, -⟩, -⟩, hcheck⟩ := hc
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  have hn : 0 < 2 * pairBytes w := by have := pairBytes_pos w; omega
  obtain ⟨hP, -⟩ := capFor_sound C0 h1 hn hea hcap
  obtain ⟨hr1', hr2'⟩ := pair_bytes (w := w) (a := ea s addr) hP
  have hcr1 : s.mem.canRead (evalAddrMode s addr).1 (pairSz w).bytes = true :=
    canRead_of_bytes _ _ _ (fun i hi => C0.mapped _ (hr1' i hi))
  have hcr2 : s.mem.canRead ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w))
      (pairSz w).bytes = true :=
    canRead_of_bytes _ _ _ (fun i hi => C0.mapped _ (hr2' i hi))
  have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
  obtain ⟨hallow, hrun⟩ := Lower.checkLoadPair_sound s h.run P hcheck hsp
    (by cases w <;> exact hcr1) (by cases w <;> exact hcr2)
    (by cases w <;> exact hr1') (by cases w <;> exact hr2')
  refine ⟨hallow, hrun, ?_⟩
  rw [exec_ldpm_eq hsp hcr1 hcr2]
  cases hS2 : writeBelow (Fn.wbTy (S.addFacts ds) base wb) rt1 (f.freshAt (S.addFacts ds))
    (2 ^ (8 * pairBytes w)) <;> simp only [hS2, Option.bind_none, Option.bind_some] at hs
  · cases hs
  rename_i S2
  cases hS' : writeBelow S2 rt2 (f.freshAt S2) (2 ^ (8 * pairBytes w)) <;> simp only [hS'] at hs
  · cases hs
  rename_i S'
  simp only [Option.map_some, Option.some.injEq] at hs
  subst hs
  generalize hv1 : loadVal w (s.mem.readSized (pairSz w) false (evalAddrMode s addr).1) = v1
  generalize hv2 : loadVal w (s.mem.readSized (pairSz w) false
    ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w))) = v2
  have hb1 : v1.toNat < 2 ^ (8 * pairBytes w) := by
    have := loadVal_lt w s.mem (pairSz w) false (evalAddrMode s addr).1
    rw [hv1] at this; simpa [loadBound, pairSz_bytes] using this
  have hb2 : v2.toNat < 2 ^ (8 * pairBytes w) := by
    have := loadVal_lt w s.mem (pairSz w) false
      ((evalAddrMode s addr).1 + BitVec.ofNat 64 (pairBytes w))
    rw [hv2] at this; simpa [loadBound, pairSz_bytes] using this
  -- the first fresh variable: the first word
  let ι0 := setVal ι (f.freshAt S) (idxVal s addr)
  let ι1 := setVal ι0 (f.freshAt (S.addFacts ds)) v1.toNat
  have hl1 : ∀ x < f.fresh, ι1 x = ι0 x := setVal_low (S := S.addFacts ds) ι0 v1.toNat
  have hh1 := C0.fresh h1 v1.toNat
  have hwb1 := hh1.wb hq (ldrAddr_wb hh1.dropFacts ha) (ev := (evalAddrMode s addr).2)
  have hS2h := hwb1.writeBelow hS2 (v := v1) (by simp [setVal]) hb1
  -- the second: the second word
  let ι2 := setVal ι1 (f.freshAt S2) v2.toNat
  have hl2 : ∀ x < f.fresh, ι2 x = ι1 x := setVal_low (S := S2) ι1 v2.toNat
  have hh2 := hS2h.fresh (x := f.freshAt S2) (by unfold Fn.freshAt; omega)
    (by unfold Fn.freshAt; omega) C.protLt v2.toNat
  have hS'h := hh2.writeBelow hS' (v := v2) (by simp [setVal]) hb2
  refine lands_next (ι' := ι2) hpc (by simp only [State.advancePC]; rw [writeReg64_pc',
    writeReg64_pc', wbState_pc]) (Holds.advancePC hS'h)
    (fun x hx => by rw [hl2 x hx, hl1 x hx]; exact setVal_low (S := S) ι _ x hx)

theorem pairMemSuccs_shape {f : Fn} {k : Nat} {S : Ty} {i : Arm64.Instr} {r : List (Nat × Ty)}
    (h : f.pairMemSuccs k S i = some r) :
    (∃ w rt1 rt2 addr, i = .stp w rt1 rt2 addr) ∨
      (∃ w rt1 rt2 addr, i = .ldp w false rt1 rt2 addr) := by
  unfold Fn.pairMemSuccs at h
  split at h
  · exact .inl ⟨_, _, _, _, rfl⟩
  · exact .inr ⟨_, _, _, _, rfl⟩
  · cases h

theorem pairMemSuccs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    {k : Nat} (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    {i : Arm64.Instr} {outs : List (Nat × Ty)} (hs : f.pairMemSuccs k S i = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  rcases pairMemSuccs_shape hs with ⟨w, rt1, rt2, addr, rfl⟩ | ⟨w, rt1, rt2, addr, rfl⟩
  · exact stpm_sound C h hpc hs
  · exact ldpm_sound C h hpc hs

end NoCompiler.A64
