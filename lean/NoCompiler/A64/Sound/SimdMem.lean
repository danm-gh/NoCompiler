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
    h.slots, h.slots4, h.run, h.own⟩

/-- Writing a vector register marks it (`Ty.markV`). -/
theorem Holds.writeVRegM {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (j : BitVec 5) (x : BitVec 128) :
    Holds f E (S.markV j) (s.writeVReg128 j x) ι :=
  have h0 := h.markV j
  ⟨fun p hp => h0.regs p hp, h0.facts, h0.flags.of_pstate rfl, h0.prot, h0.mem,
    fun i h1 h2 hi => by
      simp only [State.writeVReg128, VRegFile.read, VRegFile.write, markV_ne h1 h2 hi, ↓reduceIte]
      exact h0.vregs i h1 h2 hi,
    h0.slots, h0.slots4, h0.run, h0.own⟩


theorem wbState_writeVReg (s : Arm64.State) (ev : Option (Arm64.Reg × Word)) (j : BitVec 5)
    (x : BitVec 128) : (wbState s ev).writeVReg128 j x = wbState (s.writeVReg128 j x) ev := by
  cases ev with
  | none => rfl
  | some p => obtain ⟨b, nb⟩ := p; cases b <;> rfl
theorem ofNat_toNat5 (j : BitVec 5) : BitVec.ofNat 5 j.toNat = j := by
  apply BitVec.eq_of_toNat_eq; simp

/-- Writing a vector register its entry low half unmarks it (`Ty.cleanV`). -/
theorem Holds.writeVRegC {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {j : BitVec 5} {x : BitVec 128}
    (hx : x.truncate 64 = (E.s0.vregs.read j).truncate 64) :
    Holds f E (S.cleanV j.toNat) (s.writeVReg128 j x) ι :=
  ⟨fun p hp => h.regs p hp, h.facts, h.flags.of_pstate rfl, h.prot, h.mem,
    fun i h1 h2 hi => by
      by_cases e : BitVec.ofNat 5 i = j
      · subst e
        simp only [State.writeVReg128, VRegFile.read, VRegFile.write, ↓reduceIte]; exact hx
      · simp only [State.writeVReg128, VRegFile.read, VRegFile.write, e, ↓reduceIte]
        refine h.vregs i h1 h2 (fun hm => hi ?_)
        simp only [Ty.cleanV, List.mem_filter, bne_iff_ne, ne_eq, decide_eq_true_eq]
        refine ⟨hm, fun e' => e ?_⟩
        subst e'; exact ofNat_toNat5 j,
    h.slots, h.slots4, h.run, h.own⟩

theorem Holds.markVs {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) : ∀ (j : BitVec 5) (n : Nat), Holds f E (S.markVs j n) s ι
  | _, 0 => h
  | j, n + 1 => (h.markV j).markVs (j + 1#5) n

theorem RuleCtx.ofMem {f : Fn} {E : Env} {P : Perm} {s s' : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (hm : s'.mem = s.mem) : RuleCtx f E P s' ι :=
  ⟨C.struct, C.caps, C.perm, fun x hx => hm ▸ C.mapped x hx, C.permW,
    fun x hx => hm ▸ C.mappedW x hx, C.spv, C.vv, C.spBound, C.stackW, C.capsStack, C.hP0, C.hP⟩

theorem trunc_zext64 (w : BitVec 64) : (w.zeroExtend 128).truncate 64 = w := by
  apply BitVec.eq_of_toNat_eq; simp

/-- A vector load as `Fn.vLoad` says: a d register loaded from a slot holding its entry low half
    is unmarked, any other load marks it. -/
theorem vLoad_holds {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {sz : SimdMemSize} {vt : BitVec 5} {e : IExpr}
    {w : Word} (hea : HasInt ι w e) {x : BitVec 128} (hx : sz = .D64 → x.truncate 64 = s.mem.read64 w) :
    Holds f E (f.vLoad S sz vt e) (s.writeVReg128 vt x) ι := by
  unfold Fn.vLoad
  split
  · rename_i hb
    unfold Fn.vBack at hb
    split at hb
    · rename_i xv v hl hsl
      simp only [Bool.and_eq_true] at hb
      obtain ⟨hst, heq⟩ := hb
      cases hoff : f.offOf e with
      | none => rw [hoff] at hsl; cases hsl
      | some c =>
        rw [hoff] at hsl
        simp only [Option.bind_some] at hsl
        obtain ⟨xs, hxs, hev⟩ := offOf_sound hoff ι
        obtain ⟨-, -, hwe, -⟩ := stackFor_sound C h hea hst
        have haddr := slot_addr C hxs (w := w) (c := c) (by rw [hwe, hev])
        obtain ⟨-, -, hslot⟩ := h.slots (c, v) (lookup_mem hsl)
        rw [← haddr] at hslot
        have h2 : HasInt ι (s.mem.read64 w) (.var xv) :=
          hslot.congr' (by simpa using h.entEqMod C.sigOk C.caps heq)
        have hvv := C.vv (vt.toNat, xv) (lookup_mem hl)
        rw [ofNat_toNat5] at hvv
        apply h.writeVRegC
        rw [hx rfl]
        apply BitVec.eq_of_toNat_eq
        unfold HasInt at h2
        simp only [IExpr.eval_var] at h2
        rw [hvv] at h2
        have := (s.mem.read64 w).isLt
        have := ((E.s0.vregs.read vt).truncate 64).isLt
        omega
    · cases hb
  · exact h.writeVRegM vt x

/-- The 4-byte slots an 8-byte store in the stack misses keep their values. -/
theorem store8_slots4 {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) {S : Ty} {m : Memory}
    (hsl : ∀ p ∈ S.slots4, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      ((m.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 = p.2.eval ι % 2 ^ 32)
    {w : Word} (hhi : w.toNat + 8 ≤ (reg E.s0 Reg.sp).toNat) {e : IExpr}
    (hw : (w.toNat : Int) = e.eval ι) (val : Word) :
    ∀ p ∈ f.slots4After S e 8 none, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      (((m.writeSized .X64 w val).read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) %
        2 ^ 32 = p.2.eval ι % 2 ^ 32 := by
  intro p hp
  unfold Fn.slots4After at hp
  cases hoff : f.offOf e with
  | none => rw [hoff] at hp; cases hp
  | some c =>
    rw [hoff] at hp
    simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp, hd⟩ := hp
    obtain ⟨a1, a2, a3⟩ := hsl p hp
    refine ⟨a1, a2, ?_⟩
    obtain ⟨b1, b2, -⟩ := slot4_byte C a1 a2
    obtain ⟨x, hx, hev⟩ := offOf_sound hoff ι
    have hwc : (w.toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by rw [hw, hev, C.spv x hx]
    rw [read32_congr (fun i hi => read8_writeSized _ _ _ _ _ (fun j hj =>
        ne_of_apart (n := 8) hi (by simpa [MemWidth.bytes] using hj) (by omega)
          (by have := w.isLt; omega) (by omega)))]
    exact a3

/-- An 8-byte store in the stack as `Fn.dStore` says. -/
theorem dStore_holds {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hf : f.fieldless = true) {e : IExpr} {w : Word}
    (hlo : (reg E.s0 Reg.sp).toNat - f.sig.stack ≤ w.toNat)
    (hhi : w.toNat + 8 ≤ (reg E.s0 Reg.sp).toNat) (hwe : (w.toNat : Int) = e.eval ι)
    (hwr : ∀ i < 8, P.writable (w + BitVec.ofNat 64 i))
    (hreg : ∀ i < 8, (Spec.stackRegion E.s0 f.sig.stack).mem (w + BitVec.ofNat 64 i))
    {vopt : Option IExpr} {val : Word} (hv : ∀ v, vopt = some v → HasInt ι val v) :
    Holds f E (f.dStore S e vopt) (s.setMem (s.mem.writeSized .X64 w val)) ι := by
  have hmem := h.mem.store hf (memMono_writeSized s.mem .X64 w val)
    (frame_writeSized _ _ _ _ (fun j hj => C.hP0 _ (hwr j (by simpa [MemWidth.bytes] using hj))))
  exact h.setMemSlots hmem (store8_slots C h.slots hlo hhi hwe hv)
    (store8_slots4 C h.slots4 hhi hwe val)
    (h.ownStore (w := w) (n := 8) (fun i hi => .inr (hreg i hi))
      (fun x hx => read8_writeSized _ _ _ _ _ (fun j hj => hx j (by simpa [MemWidth.bytes] using hj))))

/-- What `Fn.vSaved` stores: the register's low half, which is its entry one. -/
theorem vSaved_val {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (vt : BitVec 5) :
    ∀ v, f.vSaved S vt = some v → HasInt ι ((s.readVReg128 vt).truncate 64) v := by
  intro v hv
  unfold Fn.vSaved at hv
  split at hv
  · cases hv
  rename_i hc
  obtain ⟨xv, hl, rfl⟩ := Option.map_eq_some_iff.1 hv
  simp only [Bool.or_eq_true, not_or] at hc
  obtain ⟨hfree, hnd⟩ := hc
  have h12 : 8 ≤ vt.toNat ∧ vt.toNat < 16 := by
    unfold Fn.vFree at hfree
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfree
    omega
  obtain ⟨h1, h2⟩ := h12
  have hk := h.vregs vt.toNat (by omega) (by omega) (by simpa using hnd)
  rw [ofNat_toNat5] at hk
  have hvv := C.vv (vt.toNat, xv) (lookup_mem hl)
  rw [ofNat_toNat5] at hvv
  unfold HasInt
  simp only [IExpr.eval_var]
  rw [hvv]
  simp only [State.readVReg128] at hk ⊢
  rw [hk]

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
    (hin : ∀ i < n, (∃ d ∈ f.caps, d.cap.exclusive = true ∧ d.cap.fp E.ι0 E.F (w + BitVec.ofNat 64 i)) ∨
      (∃ d ∈ S.own, (∃ b, d.cap.kind = .bytes b) ∧ d.cap.fp ι E.F (w + BitVec.ofNat 64 i)))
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
  exact h1.setMemSlots hmem hsl hsl4 (h1.ownStore (fun i hi => .inl (hin i hi)) hkeep)

/-! ### `ld1`/`st1` (multiple structures, one to four whole registers) -/

theorem vt_shift (vt : BitVec 5) (j : Nat) :
    vt + 1#5 + BitVec.ofNat 5 j = vt + BitVec.ofNat 5 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- Loading the registers `vt, vt+1, …` (none of v8 to v15) keeps the type, the pc, the status. -/
theorem simdLoadRegs_holds {f : Fn} {E : Env} {ι : Val} (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (a : Word) (s : Arm64.State) (S : Ty), Holds f E S s ι →
      Holds f E (S.markVs vt n) (simdLoadRegs sz m n vt a s) ι ∧
        (simdLoadRegs sz m n vt a s).pc = s.pc ∧ (simdLoadRegs sz m n vt a s).status = s.status
  | 0, _, _, _, _, h => ⟨h, rfl, rfl⟩
  | n + 1, vt, a, s, S, h => by
    simp only [simdLoadRegs, Ty.markVs]
    exact simdLoadRegs_holds sz m n (vt + 1#5) _ _ _ (h.writeVRegM vt (m.readSimdSized sz a))

theorem simdStoreRegs_mono (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (n : Nat) (vt : BitVec 5) (a : Word) (m : Memory), MemMono m (simdStoreRegs sz rd n vt a m)
  | 0, _, _, m => MemMono.refl m
  | n + 1, vt, a, m => (writeSimd_mono m sz a (rd vt)).trans (simdStoreRegs_mono sz rd n _ _ _)

/-- Storing the registers changes no byte outside `[a, a + n · bytes)`. -/
theorem simdStoreRegs_out (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (n : Nat) (vt : BitVec 5) (a : Word) (m : Memory) (x : Word),
      (∀ j < n * sz.bytes, x ≠ a + BitVec.ofNat 64 j) →
      (simdStoreRegs sz rd n vt a m).read8 x = m.read8 x
  | 0, _, _, _, _, _ => rfl
  | n + 1, vt, a, m, x, hx => by
    simp only [simdStoreRegs]
    rw [Nat.succ_mul] at hx
    rw [simdStoreRegs_out sz rd n _ _ _ x (fun j hj e => hx (sz.bytes + j) (by omega) (by
          rw [e, pair_shift])),
      writeSimd_out _ _ _ _ x (fun j hj => hx j (by omega))]

/-- What `ld1`/`st1`'s post-index adds: the size, or a register. -/
def ld1Inc (s : Arm64.State) (rm : BitVec 5) (total : Nat) : Word :=
  if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Arm64.Reg.fromZRBits rm)

/-- The end of `ld1`/`st1`: the base's write-back, if post-indexed, and the next pc. -/
def ld1Fin (s s' : Arm64.State) (rn : Arm64.Reg) (post : Bool) (rm : BitVec 5) (total : Nat) :
    Arm64.State :=
  if post then (s'.writeReg64 rn (s.readReg64 rn + ld1Inc s rm total)).advancePC else s'.advancePC

theorem exec_ld1_eq {q : Bool} {size : BitVec 2} {n : Nat} {rn : Arm64.Reg} {post : Bool}
    {rm vt : BitVec 5} {s : Arm64.State} (hb : checkRegSPAligned s rn = true)
    (hr : s.mem.canRead (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true) :
    exec (.simdLdSt1Multi true q size n rn post rm vt) s =
      ld1Fin s (simdLoadRegs (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s) rn post rm
        (n * (SimdMemSize.ofQ q).bytes) := by
  simp only [A64.exec, execInstWithSvc, hb, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem exec_st1_eq {q : Bool} {size : BitVec 2} {n : Nat} {rn : Arm64.Reg} {post : Bool}
    {rm vt : BitVec 5} {s : Arm64.State} (hb : checkRegSPAligned s rn = true)
    (hw : s.mem.canWrite (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true) :
    exec (.simdLdSt1Multi false q size n rn post rm vt) s =
      ld1Fin s (s.setMem (simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 n vt (s.readReg64 rn) s.mem))
        rn post rm (n * (SimdMemSize.ofQ q).bytes) := by
  simp only [A64.exec, execInstWithSvc, hb, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem access_ld1 (isLoad q : Bool) (size : BitVec 2) (n : Nat) (rn : Arm64.Reg) (post : Bool)
    (rm vt : BitVec 5) (s : Arm64.State) :
    access (.simdLdSt1Multi isLoad q size n rn post rm vt) s =
      if isLoad then .rd (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes)
      else .wr (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) := rfl

theorem simdLoadRegs_mem (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (a : Word) (s : Arm64.State), (simdLoadRegs sz m n vt a s).mem = s.mem
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => simdLoadRegs_mem sz m n _ _ _

theorem hasInt_lit64 (ι : Val) (k : Nat) : HasInt ι (BitVec.ofNat 64 k) (.lit k) := by
  unfold HasInt; simp [BitVec.toNat_ofNat]

/-- The end of `ld1`/`st1` lands at the next instruction with the rule's type. -/
theorem ld1_fin {f : Fn} {E : Env} {S T : Ty} {s s' : Arm64.State} {ι : Val} {k : Nat}
    (h : Holds f E S s ι) (h' : Holds f E T s' ι) (hpc : s.pc = f.pcOf k) (hpc' : s'.pc = s.pc)
    (hrun : s'.status = .Running) {rn : Arm64.Reg} {e : IExpr} (hea : HasInt ι (s.readReg64 rn) e)
    {post : Bool} {rm : BitVec 5} {n : Nat} {outs : List (Nat × Ty)}
    (hs : (if post = true then
        (if rm == 31#5 then some (IExpr.lit n) else readTy S (Arm64.Reg.fromZRBits rm)).bind
          fun d => (write T rn (e.add d)).map fun S' => [(k + 1, S')]
      else some [(k + 1, T)]) = some outs) :
    (ld1Fin s s' rn post rm n).status = .Running ∧ Lands f E (ld1Fin s s' rn post rm n) ι outs := by
  cases post
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
    exact ⟨hrun, lands_next hpc (by simp only [ld1Fin, State.advancePC]; rw [hpc']; rfl)
      h'.advancePC (fun _ _ => rfl)⟩
  · simp only [↓reduceIte] at hs
    obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨S', hw, rfl⟩ := Option.map_eq_some_iff.1 hs
    have hinc : HasInt ι (ld1Inc s rm n) d := by
      unfold ld1Inc
      split
      · rename_i hr; simp only [hr, ↓reduceIte, Option.some.injEq] at hd; subst hd
        exact hasInt_lit64 ι n
      · rename_i hr; simp only [hr, Bool.false_eq_true, ↓reduceIte] at hd
        exact readTy_sound h hd
    refine ⟨by simp only [ld1Fin, ↓reduceIte, State.advancePC]; rw [writeReg64_status]; exact hrun,
      lands_next hpc ?_ (h'.write hw (hasInt_add hea hinc)).advancePC (fun _ _ => rfl)⟩
    simp only [ld1Fin, ↓reduceIte, State.advancePC]; rw [writeReg64_pc', hpc']

/-! ### The rule -/

theorem simdMemSuccs_shape {f : Fn} {k : Nat} {S : Ty} {i : Arm64.Instr} {r : List (Nat × Ty)}
    (h : f.simdMemSuccs k S i = some r) :
    (∃ sz vt addr, i = .ldrSimd sz vt addr) ∨ (∃ sz vt1 vt2 addr, i = .ldpSimd sz vt1 vt2 addr) ∨
      (∃ sz vt addr, i = .strSimd sz vt addr) ∨ (∃ sz vt1 vt2 addr, i = .stpSimd sz vt1 vt2 addr) ∨
      (∃ q size rn post rm vt, i = .simdLd1r q size rn post rm vt) ∨
      (∃ isLoad q size n rn post rm vt, i = .simdLdSt1Multi isLoad q size n rn post rm vt) := by
  unfold Fn.simdMemSuccs at h
  split at h
  rotate_left; · cases h
  unfold Fn.simdMemCoreSuccs at h
  split at h
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, rfl⟩))))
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
  have hshape := simdMemSuccs_shape hs
  unfold Fn.simdMemSuccs at hs
  split at hs
  rotate_left; · cases hs
  rename_i hcheck
  rcases hshape with ⟨sz, vt, addr, rfl⟩ | ⟨sz, vt1, vt2, addr, rfl⟩ |
    ⟨sz, vt, addr, rfl⟩ | ⟨sz, vt1, vt2, addr, rfl⟩ | ⟨q, size, rn, post, rm, vt, rfl⟩ |
    ⟨isLoad, q, size, n, rn, post, rm, vt, rfl⟩
  · -- ldr of a vector register
    simp only [Fn.simdMemCoreSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    split at hs
    rotate_left; · cases hs
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨hcap, hok⟩ := hc
    obtain ⟨C0, h1, hea, hq, hbase, hwb, hlow⟩ := simdAddr C h ha
    have hn : 0 < sz.bytes := by cases sz <;> decide
    have hacc : P.canRead (ea s addr) sz.bytes ∧ s.mem.canRead (ea s addr) sz.bytes = true := by
      rcases hcap with hcap | hcap
      · exact capFor_sound C0 h1 hn hea hcap
      · obtain ⟨a, b, -, -⟩ := stack_access C0 h1 hn hea hcap; exact ⟨a, b⟩
    have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
    obtain ⟨hok', hrun'⟩ := Lower.checkedVectorBlock h.run P false sz [vt] addr
      (i := .ldrSimd sz vt addr) rfl hcheck hsp (by simpa [Lower.physicalPerm] using hacc.2) (by simpa using hacc.1)
    refine ⟨hok', hrun', ?_⟩
    rw [exec_ldrSimd_eq hsp hacc.2]
    refine lands_next hpc (by simp only [State.advancePC, State.writeVReg128]; rw [wbState_pc]) ?_ hlow
    have hv := vLoad_holds C0 h1 (sz := sz) (vt := vt) hea
      (x := s.mem.readSimdSized sz (evalAddrMode s addr).1)
      (fun hsz => by subst hsz; exact trunc_zext64 _)
    rw [wbState_writeVReg]
    exact (hv.wb hq hwb).advancePC
  · -- ldp of vector registers
    simp only [Fn.simdMemCoreSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    split at hs
    rotate_left; · cases hs
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨hcap, hok⟩ := hc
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
    obtain ⟨hok', hrun'⟩ := Lower.checkedVectorBlock h.run P false sz [vt1, vt2] addr
      (i := .ldpSimd sz vt1 vt2 addr) rfl hcheck hsp hacc.2 hacc.1
    refine ⟨hok', hrun', ?_⟩
    rw [exec_ldpSimd_eq hsp hr1 hr2]
    refine lands_next hpc (by simp only [State.advancePC, State.writeVReg128]; rw [wbState_pc]) ?_ hlow
    have hv1 := vLoad_holds C0 h1 (sz := sz) (vt := vt1) hea
      (x := s.mem.readSimdSized sz (evalAddrMode s addr).1)
      (fun hsz => by subst hsz; exact trunc_zext64 _)
    have hea2 : HasInt (setVal ι (f.freshAt S) (idxVal s addr)) (ea s addr + simdStep sz)
        (e.add (.lit sz.bytes)) := by
      rw [simdStep_eq]; exact hasInt_add hea (hasInt_lit64 _ _)
    have hv2 := vLoad_holds (C0.ofMem (s' := s.writeVReg128 vt1 _) rfl) hv1 (sz := sz) (vt := vt2)
      hea2 (x := s.mem.readSimdSized sz ((evalAddrMode s addr).1 + simdStep sz))
      (fun hsz => by subst hsz; exact trunc_zext64 _)
    rw [wbState_writeVReg, wbState_writeVReg]
    exact (hv2.wb hq hwb).advancePC
  · -- str of a vector register
    simp only [Fn.simdMemCoreSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    obtain ⟨C0, h1, hea, hq, hbase, hwb, hlow⟩ := simdAddr C h ha
    split at hs
    · -- inside a writable capability
      rename_i hc
      simp only [Option.some.injEq] at hs; subst hs
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcap, hf⟩, hok⟩ := hc
      have hn : 0 < sz.bytes := by cases sz <;> decide
      obtain ⟨hP, hM, hout⟩ := capForW_sound C0 h1 hn hea hcap
      have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
      obtain ⟨hok', hrun'⟩ := Lower.checkedVectorBlock h.run P true sz [vt] addr
        (i := .strSimd sz vt addr) rfl hcheck hsp (by simpa [Lower.physicalPerm] using hM) (by simpa using hP)
      refine ⟨hok', hrun', ?_⟩
      rw [exec_strSimd_eq hsp hM]
      refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_ hlow
      apply Holds.advancePC
      exact (capStore_holds C0 h1 hf hP hout (capForW_caps C0 h1 hn hea hcap) (writeSimd_mono _ _ _ _)
        (fun x hx => writeSimd_out _ _ _ _ x hx)).wb hq hwb
    split at hs
    rotate_left; · cases hs
    -- a d register in the stack
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hsz, hst⟩, hf⟩, hok⟩ := hc
    obtain rfl : sz = .D64 := by revert hsz; cases sz <;> decide
    obtain ⟨hlo, hhi, hwe, hreg⟩ := stackFor_sound C0 h1 hea hst
    have hwr : ∀ i < 8, P.writable (ea s addr + BitVec.ofNat 64 i) := fun i hi =>
      C0.stackW _ (hreg i hi)
    have hcw : s.mem.canWrite (evalAddrMode s addr).1 SimdMemSize.D64.bytes = true :=
      canWrite_of_bytes _ 8 _ (fun i hi => C0.mappedW _ (hwr i hi))
    have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
    obtain ⟨hok', hrun'⟩ := Lower.checkedVectorBlock h.run P true .D64 [vt] addr
      (i := .strSimd .D64 vt addr) rfl hcheck hsp hcw hwr
    refine ⟨hok', hrun', ?_⟩
    rw [exec_strSimd_eq hsp hcw]
    refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_ hlow
    apply Holds.advancePC
    simp only [writeSimd_eq]
    exact (dStore_holds C0 h1 hf hlo hhi hwe hwr hreg (vSaved_val C0 h1 vt)).wb hq hwb
  · -- stp of vector registers
    simp only [Fn.simdMemCoreSuccs] at hs
    cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha, Option.bind_none, Option.bind_some] at hs
    · cases hs
    rename_i t; obtain ⟨base, e, wb, ds⟩ := t
    simp only at hs
    obtain ⟨C0, h1, hea, hq, hbase, hwb, hlow⟩ := simdAddr C h ha
    split at hs
    · -- inside a writable capability
      rename_i hc
      simp only [Option.some.injEq] at hs; subst hs
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hcap, hf⟩, hok⟩ := hc
      have hn : 0 < 2 * sz.bytes := by cases sz <;> decide
      obtain ⟨hP, hM, hout⟩ := capForW_sound C0 h1 hn hea hcap
      have hw1 : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true :=
        canWrite_of_bytes _ _ _ (fun i hi => C0.mappedW _ (hP i (by omega)))
      have hw2 : s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = true :=
        canWrite_of_bytes _ _ _ (fun i hi => by
          rw [simdStep_eq, pair_shift]; exact C0.mappedW _ (hP _ (by omega)))
      have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
      obtain ⟨hok', hrun'⟩ := Lower.checkedVectorBlock h.run P true sz [vt1, vt2] addr
        (i := .stpSimd sz vt1 vt2 addr) rfl hcheck hsp hM hP
      refine ⟨hok', hrun', ?_⟩
      rw [exec_stpSimd_eq hsp hw1 hw2]
      refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_ hlow
      apply Holds.advancePC
      refine (capStore_holds C0 h1 hf hP hout (capForW_caps C0 h1 hn hea hcap) ((writeSimd_mono _ _ _ _).trans (writeSimd_mono _ _ _ _))
        (fun x hx => ?_)).wb hq hwb
      simp only [ea] at hx
      rw [writeSimd_out (sz := sz) _ _ _ x (fun j hj e => hx (sz.bytes + j) (by omega) (by
            rw [e, simdStep_eq, pair_shift])),
        writeSimd_out (sz := sz) _ _ _ x (fun j hj => hx j (by omega))]
    split at hs
    rotate_left; · cases hs
    -- two d registers in the stack
    rename_i hc
    simp only [Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hsz, hst⟩, hf⟩, hok⟩ := hc
    obtain rfl : sz = .D64 := by revert hsz; cases sz <;> decide
    obtain ⟨hlo, hhi, hwe, hreg⟩ := stackFor_sound C0 h1 hea hst
    have hwr : ∀ i < 16, P.writable (ea s addr + BitVec.ofNat 64 i) := fun i hi =>
      C0.stackW _ (hreg i hi)
    have hw1 : s.mem.canWrite (evalAddrMode s addr).1 SimdMemSize.D64.bytes = true :=
      canWrite_of_bytes _ 8 _ (fun i hi => C0.mappedW _ (hwr i (by omega)))
    have hw2 : s.mem.canWrite ((evalAddrMode s addr).1 + simdStep .D64) SimdMemSize.D64.bytes = true :=
      canWrite_of_bytes _ 8 _ (fun i hi => by
        rw [simdStep_eq, pair_shift]; exact C0.mappedW _ (hwr (8 + i) (by omega)))
    have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
    have hM : s.mem.canWrite (ea s addr) 16 = true :=
      canWrite_of_bytes _ _ _ (fun i hi => C0.mappedW _ (hwr i hi))
    obtain ⟨hok', hrun'⟩ := Lower.checkedVectorBlock h.run P true .D64 [vt1, vt2] addr
      (i := .stpSimd .D64 vt1 vt2 addr) rfl hcheck hsp hM hwr
    refine ⟨hok', hrun', ?_⟩
    rw [exec_stpSimd_eq hsp hw1 hw2]
    refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_ hlow
    apply Holds.advancePC
    simp only [writeSimd_eq]
    have hd1 := dStore_holds C0 h1 hf hlo (by omega) hwe (fun i hi => hwr i (by omega))
      (fun i hi => hreg i (by omega))
      (vSaved_val C0 h1 vt1)
    have h8 := add8_toNat (w := ea s addr) (by omega)
    have hd2 := dStore_holds (C0.setMem (memMono_writeSized _ _ _ _)) hd1 hf
      (w := ea s addr + 8#64) (e := e.add (.lit 8)) (by omega) (by omega)
      (by rw [h8, IExpr.eval_add, IExpr.eval_lit, ← hwe]; push_cast; rfl)
      (fun i hi => by rw [bytes_shift]; exact hwr (8 + i) (by omega))
      (fun i hi => by rw [bytes_shift]; exact hreg (8 + i) (by omega))
      (vopt := f.vSaved (S.addFacts ds) vt2) (val := (s.readVReg128 vt2).truncate 64)
      (vSaved_val C0 h1 vt2)
    exact hd2.wb hq hwb
  · -- ld1r reads one element and marks the replicated vector as overwritten
    simp only [Fn.simdMemCoreSuccs] at hs
    cases he : (src? rn).bind S.reg <;> simp only [he] at hs
    · cases hs
    rename_i e
    have hq : (src? rn).isSome = true := by
      cases h' : src? rn <;> simp_all
    have hre : readTy S rn = some e := by
      cases rn with
      | xzr => simp [src?, gpr?] at hq
      | sp => exact he
      | gpr _ => exact he
    have hea := readTy_sound h hre
    split at hs
    rotate_left; · cases hs
    rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨hcap, hsp⟩ := hc
    let sz := MemWidth.ofBits size
    have hal : checkRegSPAligned s rn = true :=
      spOk_aligned (addr := .Offset rn 0) C.sigOk C.caps h hq rfl hsp
    have hn : 0 < sz.bytes := by
      generalize sz = w
      cases w <;> decide
    have hacc : P.canRead (s.readReg64 rn) sz.bytes ∧
        s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
      rcases hcap with hcap | hcap
      · exact capFor_sound C h hn hea hcap
      · obtain ⟨a, b, -, -⟩ := stack_access C h hn hea hcap; exact ⟨a, b⟩
    let elem := (s.mem.readSized sz false (s.readReg64 rn)).zeroExtend 128
    let v := mapSimdLanes q (sz.bytes * 8) 0#128 (fun _ => elem)
    have h' := h.writeVRegM vt v
    obtain ⟨hok', hrun'⟩ := Lower.checkedReplicate h.run P q size rn post rm vt (hpc.symm ▸ hcheck) hal hacc.2 hacc.1
    refine ⟨hok', hrun', ?_⟩
    have hl := (ld1_fin h h' hpc rfl h.run hea hs).2
    simpa only [A64.exec, execInstWithSvc, hal, hacc.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      ld1Fin, ld1Inc, sz, elem, v] using hl
  · -- ld1/st1: the base register's value, one to four whole registers
    simp only [Fn.simdMemCoreSuccs] at hs
    cases he : (src? rn).bind S.reg <;> simp only [he] at hs
    · cases hs
    rename_i e
    have hq : (src? rn).isSome = true := by
      cases h' : src? rn <;> simp_all
    have hre : readTy S rn = some e := by
      cases rn with
      | xzr => simp [src?, gpr?] at hq
      | sp => exact he
      | gpr _ => exact he
    have hea := readTy_sound h hre
    have hbn : 0 < (SimdMemSize.ofQ q).bytes := by cases q <;> decide
    cases isLoad
    · -- st1
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      split at hs
      rotate_left; · cases hs
      rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hcap, hf⟩, hsp⟩, hn⟩ := hc
      have hal : checkRegSPAligned s rn = true :=
        spOk_aligned (addr := .Offset rn 0) C.sigOk C.caps h hq rfl hsp
      have hn' : 0 < n * (SimdMemSize.ofQ q).bytes := Nat.mul_pos hn hbn
      obtain ⟨hP, hM, hout⟩ := capForW_sound C h hn' hea hcap
      obtain ⟨hok', hrun'⟩ := Lower.checkedVectorStructure h.run P false q size n rn post rm vt
        hcheck hal hM hP
      refine ⟨hok', hrun', ?_⟩
      rw [exec_st1_eq hal hM]
      have h' := capStore_holds C h hf hP hout (capForW_caps C h hn' hea hcap) (simdStoreRegs_mono _ s.readVReg128 n vt _ _)
        (fun x hx => simdStoreRegs_out _ s.readVReg128 n vt _ _ x hx)
      exact (ld1_fin h h' hpc rfl h.run hea hs).2
    · -- ld1
      simp only [↓reduceIte] at hs
      split at hs
      rotate_left; · cases hs
      rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hcap, hsp⟩, hn⟩ := hc
      have hal : checkRegSPAligned s rn = true :=
        spOk_aligned (addr := .Offset rn 0) C.sigOk C.caps h hq rfl hsp
      have hn' : 0 < n * (SimdMemSize.ofQ q).bytes := Nat.mul_pos hn hbn
      have hacc : P.canRead (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) ∧
          s.mem.canRead (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true := by
        rcases hcap with hcap | hcap
        · exact capFor_sound C h hn' hea hcap
        · obtain ⟨a, b, -, -⟩ := stack_access C h hn' hea hcap; exact ⟨a, b⟩
      obtain ⟨hok', hrun'⟩ := Lower.checkedVectorStructure h.run P true q size n rn post rm vt
        hcheck hal hacc.2 hacc.1
      refine ⟨hok', hrun', ?_⟩
      rw [exec_ld1_eq hal hacc.2]
      obtain ⟨h', hpc', hst⟩ :=
        simdLoadRegs_holds (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s S h
      exact (ld1_fin h h' hpc hpc' (hst.trans h.run) hea hs).2

end NoCompiler.A64
