import NoCompiler.A64.Sound.PairMem

/-!
SIMD/FP loads and stores (`Fn.simdMemSuccs`, audit A-11): `ldr`/`str` of b/h/s/d/q registers
and their pairs. A load reads bytes inside a held capability or the stack and writes a vector
register (not v8 to v15) and the base's write-back; a store writes bytes inside a held writable
capability, which keeps the stack's slots.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### The vector registers -/

theorem vFree_ne {j : BitVec 5} (h : Fn.vFree j = true) {i : Nat} (h1 : 8 ≤ i) (h2 : i < 16) :
    BitVec.ofNat 5 i ≠ j := by
  intro e
  subst e
  simp only [Fn.vFree, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  have : (BitVec.ofNat 5 i).toNat = i := by simp; omega
  rw [this] at h; omega

theorem Holds.writeVReg {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {vt : BitVec 5} (hv : Fn.vFree vt = true) (x : BitVec 128) :
    Holds f E S (s.writeVReg128 vt x) ι :=
  ⟨fun p hp => h.regs p hp, h.facts, h.flags.of_pstate rfl, h.prot, h.mem,
    fun i h1 h2 => by
      simp only [State.writeVReg128, VRegFile.read, VRegFile.write, vFree_ne hv h1 h2, ↓reduceIte]
      exact h.vregs i h1 h2,
    h.slots, h.slots4, h.run⟩

/-! ### The steps -/

/-- The step between the two words of a pair. -/
def simdStep (sz : SimdMemSize) : Word :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

theorem simdStep_eq (sz : SimdMemSize) : simdStep sz = BitVec.ofNat 64 sz.bytes := by
  cases sz <;> rfl

theorem exec_ldrSimd_eq {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hr : s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true) :
    exec (.ldrSimd sz vt addr) s =
      ((wbState s (evalAddrMode s addr).2).writeVReg128 vt
        (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC := by
  simp only [A64.exec, execInstWithSvc, hb, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases h : (evalAddrMode s addr).2 <;> simp [h, wbState] <;> rfl

theorem exec_ldpSimd_eq {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hr : s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true)
    (hr2 : s.mem.canRead ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = true) :
    exec (.ldpSimd sz vt1 vt2 addr) s =
      (((wbState s (evalAddrMode s addr).2).writeVReg128 vt1
        (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
        (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + simdStep sz))).advancePC := by
  cases sz <;> simp only [simdStep] at hr2 ⊢ <;>
  simp only [A64.exec, execInstWithSvc, hb, hr, hr2, Bool.not_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte] <;>
  cases h : (evalAddrMode s addr).2 <;> simp [h, wbState] <;> rfl

theorem exec_strSimd_eq {sz : SimdMemSize} {vt : BitVec 5} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true) :
    exec (.strSimd sz vt addr) s =
      (wbState (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
        (evalAddrMode s addr).2).advancePC := by
  simp only [A64.exec, execInstWithSvc, hb, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases h : (evalAddrMode s addr).2 <;> simp [h, wbState] <;> rfl

theorem exec_stpSimd_eq {sz : SimdMemSize} {vt1 vt2 : BitVec 5} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true)
    (hw2 : s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = true) :
    exec (.stpSimd sz vt1 vt2 addr) s =
      (wbState (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized
        sz ((evalAddrMode s addr).1 + simdStep sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC := by
  cases sz <;> simp only [simdStep] at hw2 ⊢ <;>
  simp only [A64.exec, execInstWithSvc, hb, hw, hw2, Bool.not_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte] <;>
  cases h : (evalAddrMode s addr).2 <;> simp [h, wbState] <;> rfl

/-! ### What a SIMD store writes -/

theorem writeSimd_eq (m : Memory) (sz : SimdMemSize) (a : Word) (v : BitVec 128) :
    m.writeSimdSized sz a v = match sz with
      | .B8 => m.writeSized .B8 a (v.truncate 64)
      | .H16 => m.writeSized .H16 a (v.truncate 64)
      | .S32 => m.writeSized .W32 a (v.truncate 64)
      | .D64 => m.writeSized .X64 a (v.truncate 64)
      | .Q128 => (m.writeSized .X64 a (v.extractLsb' 0 64)).writeSized .X64 (a + 8#64) (v.extractLsb' 64 64) := by
  cases sz <;> simp [Memory.writeSimdSized, Memory.writeSized, Memory.write128] <;>
    (congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]; omega)

theorem writeSimd_mono (m : Memory) (sz : SimdMemSize) (a : Word) (v : BitVec 128) :
    MemMono m (m.writeSimdSized sz a v) := by
  rw [writeSimd_eq]
  cases sz
  all_goals first
    | exact memMono_writeSized _ _ _ _
    | exact (memMono_writeSized _ _ _ _).trans (memMono_writeSized _ _ _ _)

theorem writeSimd_out (m : Memory) (sz : SimdMemSize) (a : Word) (v : BitVec 128) (x : Word)
    (hx : ∀ j < sz.bytes, x ≠ a + BitVec.ofNat 64 j) : (m.writeSimdSized sz a v).read8 x = m.read8 x := by
  rw [writeSimd_eq]
  cases sz
  all_goals first
    | exact read8_writeSized _ _ _ _ _ (fun j hj => hx j (by simpa [MemWidth.bytes] using hj))
    | skip
  -- a quadword: two doublewords
  rw [read8_writeSized _ _ _ _ _ (fun j hj => by
      have := hx (8 + j) (by simp [MemWidth.bytes] at hj ⊢; omega)
      rwa [← pair_shift] at this),
    read8_writeSized _ _ _ _ _ (fun j hj => hx j (by simp [MemWidth.bytes] at hj ⊢; omega))]

/-! ### A store inside a held writable capability keeps the type (factored from the pair rule) -/

theorem capStore_holds {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h1 : Holds f E S s ι) (hf : f.fieldless = true) {w : Word} {n : Nat}
    (hP : P.canWrite w n)
    (hout : ∀ i < n, ¬ (Spec.stackRegion E.s0 f.sig.stack).mem (w + BitVec.ofNat 64 i))
    {m' : Memory} (hmono : MemMono s.mem m')
    (hkeep : ∀ x, (∀ j < n, x ≠ w + BitVec.ofNat 64 j) → m'.read8 x = s.mem.read8 x) :
    Holds f E S (s.setMem m') ι := by
  have hmem := h1.mem.store hf hmono (fun x hx => hkeep x (fun j hj e => hx (e ▸ C.hP0 _ (hP j hj))))
  have hstack : ∀ x, (Spec.stackRegion E.s0 f.sig.stack).mem x → m'.read8 x = s.mem.read8 x :=
    fun x hx => hkeep x (fun j hj e => hout j hj (e ▸ hx))
  have hsl : ∀ p ∈ S.slots, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
      HasInt ι (m'.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2 := by
    intro p hp
    obtain ⟨a1, a2, a3⟩ := h1.slots p hp
    obtain ⟨-, -, b3⟩ := slot_byte C a1 a2
    exact ⟨a1, a2, by rw [read64_congr (fun i hi => hstack _ (b3 i hi))]; exact a3⟩
  have hsl4 : ∀ p ∈ S.slots4, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      ((m'.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
        p.2.eval ι % 2 ^ 32 := by
    intro p hp
    obtain ⟨a1, a2, a3⟩ := h1.slots4 p hp
    obtain ⟨-, -, b3⟩ := slot4_byte C a1 a2
    exact ⟨a1, a2, by rw [read32_congr (fun i hi => hstack _ (b3 i hi))]; exact a3⟩
  exact h1.setMemSlots hmem hsl hsl4

/-! ### The rule -/

theorem simdMemSuccs_shape {f : Fn} {k : Nat} {S : Ty} {i : Arm64.Instr} {r : List (Nat × Ty)}
    (h : f.simdMemSuccs k S i = some r) :
    (∃ sz vt addr, i = .ldrSimd sz vt addr) ∨ (∃ sz vt1 vt2 addr, i = .ldpSimd sz vt1 vt2 addr) ∨
      (∃ sz vt addr, i = .strSimd sz vt addr) ∨ (∃ sz vt1 vt2 addr, i = .stpSimd sz vt1 vt2 addr) := by
  unfold Fn.simdMemSuccs at h
  split at h
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))
  · cases h

/-- The common start: the address, its facts, and the type with them. -/
theorem simdAddr {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {addr : AddrMode} {base : Arm64.Reg} {e : IExpr}
    {wb : Option IExpr} {ds : List Constr} (ha : ldrAddr S (f.freshAt S) addr = some (base, e, wb, ds)) :
    let ι0 := setVal ι (f.freshAt S) (idxVal s addr)
    RuleCtx f E P s ι0 ∧ Holds f E (S.addFacts ds) s ι0 ∧ HasInt ι0 (ea s addr) e ∧
      (src? base).isSome = true ∧ addr.baseReg = base ∧ WbOk ι0 base wb (evalAddrMode s addr).2 ∧
      ∀ x < f.fresh, ι0 x = ι x := by
  intro ι0
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  exact ⟨C0, h1, hea, hq, hbase, ldrAddr_wb h1.dropFacts ha, setVal_low (S := S) ι (idxVal s addr)⟩

theorem simdMemSuccs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    {k : Nat} (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    {i : Arm64.Instr} {outs : List (Nat × Ty)} (hs : f.simdMemSuccs k S i = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  have hsp' := (reg E.s0 Reg.sp).isLt
  rcases simdMemSuccs_shape hs with ⟨sz, vt, addr, rfl⟩ | ⟨sz, vt1, vt2, addr, rfl⟩ |
    ⟨sz, vt, addr, rfl⟩ | ⟨sz, vt1, vt2, addr, rfl⟩
  · -- ldr of a vector register
    simp only [Fn.simdMemSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    split at hs
    rotate_left; · cases hs
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨hcap, hok⟩, hv⟩ := hc
    obtain ⟨C0, h1, hea, hq, hbase, hwb, hlow⟩ := simdAddr C h ha
    have hn : 0 < sz.bytes := by cases sz <;> decide
    have hacc : P.canRead (ea s addr) sz.bytes ∧ s.mem.canRead (ea s addr) sz.bytes = true := by
      rcases hcap with hcap | hcap
      · exact capFor_sound C0 h1 hn hea hcap
      · obtain ⟨a, b, -, -⟩ := stack_access C0 h1 hn hea hcap; exact ⟨a, b⟩
    have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
    rw [exec_ldrSimd_eq hsp hacc.2]
    refine ⟨hacc.1, by simp only [State.advancePC, State.writeVReg128, wbState_status]; exact h.run, ?_⟩
    refine lands_next hpc (by simp only [State.advancePC, State.writeVReg128]; rw [wbState_pc]) ?_ hlow
    exact ((h1.wb hq hwb).writeVReg hv _).advancePC
  · -- ldp of vector registers
    simp only [Fn.simdMemSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    split at hs
    rotate_left; · cases hs
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨⟨hcap, hok⟩, hv1⟩, hv2⟩ := hc
    obtain ⟨C0, h1, hea, hq, hbase, hwb, hlow⟩ := simdAddr C h ha
    have hn : 0 < 2 * sz.bytes := by cases sz <;> decide
    have hacc : P.canRead (ea s addr) (2 * sz.bytes) ∧
        s.mem.canRead (ea s addr) (2 * sz.bytes) = true := by
      rcases hcap with hcap | hcap
      · exact capFor_sound C0 h1 hn hea hcap
      · obtain ⟨a, b, -, -⟩ := stack_access C0 h1 hn hea hcap; exact ⟨a, b⟩
    have hr1 : s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true :=
      canRead_of_bytes _ _ _ (fun i hi => C0.mapped _ (hacc.1 i (by omega)))
    have hr2 : s.mem.canRead ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = true :=
      canRead_of_bytes _ _ _ (fun i hi => by
        rw [simdStep_eq, pair_shift]; exact C0.mapped _ (hacc.1 _ (by omega)))
    have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
    rw [exec_ldpSimd_eq hsp hr1 hr2]
    refine ⟨hacc.1, by simp only [State.advancePC, State.writeVReg128, wbState_status]; exact h.run, ?_⟩
    refine lands_next hpc (by simp only [State.advancePC, State.writeVReg128]; rw [wbState_pc]) ?_ hlow
    exact (((h1.wb hq hwb).writeVReg hv1 _).writeVReg hv2 _).advancePC
  · -- str of a vector register
    simp only [Fn.simdMemSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    split at hs
    rotate_left; · cases hs
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hcap, hf⟩, hok⟩ := hc
    obtain ⟨C0, h1, hea, hq, hbase, hwb, hlow⟩ := simdAddr C h ha
    have hn : 0 < sz.bytes := by cases sz <;> decide
    obtain ⟨hP, hM, hout⟩ := capForW_sound C0 h1 hn hea hcap
    have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
    rw [exec_strSimd_eq hsp hM]
    refine ⟨hP, by simp only [State.advancePC, wbState_status]; exact h.run, ?_⟩
    refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_ hlow
    apply Holds.advancePC
    exact (capStore_holds C0 h1 hf hP hout (writeSimd_mono _ _ _ _)
      (fun x hx => writeSimd_out _ _ _ _ x hx)).wb hq hwb
  · -- stp of vector registers
    simp only [Fn.simdMemSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    split at hs
    rotate_left; · cases hs
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hcap, hf⟩, hok⟩ := hc
    obtain ⟨C0, h1, hea, hq, hbase, hwb, hlow⟩ := simdAddr C h ha
    have hn : 0 < 2 * sz.bytes := by cases sz <;> decide
    obtain ⟨hP, -, hout⟩ := capForW_sound C0 h1 hn hea hcap
    have hw1 : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true :=
      canWrite_of_bytes _ _ _ (fun i hi => C0.mappedW _ (hP i (by omega)))
    have hw2 : s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = true :=
      canWrite_of_bytes _ _ _ (fun i hi => by
        rw [simdStep_eq, pair_shift]; exact C0.mappedW _ (hP _ (by omega)))
    have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
    rw [exec_stpSimd_eq hsp hw1 hw2]
    refine ⟨hP, by simp only [State.advancePC, wbState_status]; exact h.run, ?_⟩
    refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_ hlow
    apply Holds.advancePC
    refine (capStore_holds C0 h1 hf hP hout ((writeSimd_mono _ _ _ _).trans (writeSimd_mono _ _ _ _))
      (fun x hx => ?_)).wb hq hwb
    simp only [ea] at hx
    rw [writeSimd_out (sz := sz) _ _ _ x (fun j hj e => hx (sz.bytes + j) (by omega) (by
          rw [e, simdStep_eq, pair_shift])),
      writeSimd_out (sz := sz) _ _ _ x (fun j hj => hx j (by omega))]

end NoCompiler.A64
