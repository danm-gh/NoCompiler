import NoCompiler.A64.Sound.Store

/-!
Register pairs through the stack (`stp`/`ldp` of x registers): the frame's save and restore.
Each word of the pair is a stack slot.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-- The slots hold in memory `m`. -/
def SlotsOk (f : Fn) (E : Env) (ι : Val) (m : Memory) (sl : List (Int × IExpr)) : Prop :=
  ∀ p ∈ sl, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
    HasInt ι (m.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2

theorem RuleCtx.setMem {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) {m : Memory} (hm : MemMono s.mem m) : RuleCtx f E P (s.setMem m) ι :=
  ⟨C.struct, C.caps, C.perm, fun x hx => hm.canRead1 (C.mapped x hx), C.permW,
    fun x hx => hm.canWrite1 (C.mappedW x hx), C.spv, C.vv, C.spBound, C.stackW, C.capsStack, C.hP0, C.hP⟩

/-- An 8-byte store at `w`, inside the stack, as `slotsAfter` says. -/
theorem store8_slots {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) {S : Ty} {m : Memory} (hsl : SlotsOk f E ι m S.slots) {w : Word}
    (hlo : (reg E.s0 Reg.sp).toNat - f.sig.stack ≤ w.toNat)
    (hhi : w.toNat + 8 ≤ (reg E.s0 Reg.sp).toNat) {e : IExpr} (hw : (w.toNat : Int) = e.eval ι)
    {vopt : Option IExpr} {val : Word} (hv : ∀ v, vopt = some v → HasInt ι val v) :
    SlotsOk f E ι (m.writeSized .X64 w val) (f.slotsAfter S e 8 vopt) := by
  unfold Fn.slotsAfter Generic.Typed.Slots.after Generic.Typed.Slots.keep
  cases hoff : f.offOf e with
  | none => intro p hp; simp at hp
  | some c =>
    obtain ⟨x, hx, hev⟩ := offOf_sound hoff ι
    have hspx := C.spv x hx
    have hwc : (w.toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by rw [hw, hev, hspx]
    have hb := C.spBound
    have haddr := slot_addr C hx (w := w) (c := c) (by rw [hw, hev])
    have hkept : ∀ p ∈ S.slots.filter (fun p => decide (p.1 + 8 ≤ c) || decide (c + 8 ≤ p.1)),
        -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
        HasInt ι ((m.writeSized .X64 w val).read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2 := by
      intro p hp
      simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hp, hd⟩ := hp
      obtain ⟨a1, a2, a3⟩ := hsl p hp
      refine ⟨a1, a2, ?_⟩
      obtain ⟨b1, b2, -⟩ := slot_byte C a1 a2
      rw [read64_congr (fun i hi => read8_writeSized _ _ _ _ _ (fun j hj =>
        ne_of_apart hi hj (by omega) (by have := w.isLt; simp [MemWidth.bytes] at hj ⊢; omega)
          (by simp [MemWidth.bytes]; omega)))]
      exact a3
    cases vopt with
    | none => exact hkept
    | some v =>
      intro p hp
      simp only [↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨by omega, by omega, ?_⟩
        rw [← haddr]
        show HasInt ι ((m.write64 w (val.truncate 64)).read64 w) v
        rw [read64_write64]
        simpa using hv v rfl
      · exact hkept p hp

theorem exec_stp_eq {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hw : s.mem.canWrite (evalAddrMode s addr).1 8 = true)
    (hw2 : s.mem.canWrite ((evalAddrMode s addr).1 + 8#64) 8 = true) :
    exec (.stp .W64 rt1 rt2 addr) s =
      (wbState (s.setMem ((s.mem.writeSized .X64 (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
        .X64 ((evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2))) (evalAddrMode s addr).2).advancePC := by
  simp only [A64.exec, execInstWithSvc, execStp, hb, hw, hw2, Bool.not_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]
  cases h : (evalAddrMode s addr).2 <;> simp [h, wbState, MemWidth.bytes] <;> rfl

theorem exec_ldp_eq {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hr : s.mem.canRead (evalAddrMode s addr).1 8 = true)
    (hr2 : s.mem.canRead ((evalAddrMode s addr).1 + 8#64) 8 = true) :
    exec (.ldp .W64 false rt1 rt2 addr) s =
      (((wbState s (evalAddrMode s addr).2).writeReg64 rt1 (s.mem.read64 (evalAddrMode s addr).1)).writeReg64
        rt2 (s.mem.read64 ((evalAddrMode s addr).1 + 8#64))).advancePC := by
  simp only [A64.exec, execInstWithSvc, execLdp, hb, hr, hr2, Bool.not_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]
  cases h : (evalAddrMode s addr).2 <;> simp [h, wbState, State.writeReg, MemWidth.bytes, Memory.readSized] <;> rfl

theorem add8_toNat {w : Word} (h : w.toNat + 16 ≤ 2 ^ 64) : (w + 8#64).toNat = w.toNat + 8 := by
  exact Shared.toNat_add_ofNat (by omega)

theorem bytes_shift (w : Word) (i : Nat) :
    w + 8#64 + BitVec.ofNat 64 i = w + BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- A word that misses both words of a pair store reads as before. -/
theorem read32_pair_apart {m : Memory} {a P : Word} {v1 v2 : Word}
    (hP : P.toNat + 4 ≤ 2 ^ 64) (ha : a.toNat + 16 ≤ 2 ^ 64)
    (hd : P.toNat + 4 ≤ a.toNat ∨ a.toNat + 16 ≤ P.toNat) :
    ((m.writeSized .X64 a v1).writeSized .X64 (a + 8#64) v2).read32 P = m.read32 P := by
  have h8 : (a + 8#64).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  apply read32_congr
  intro i hi
  rw [read8_writeSized _ _ _ _ _ (fun j hj => ne_of_apart (n := 8) hi
      (by simpa [MemWidth.bytes] using hj) hP (by omega) (by omega)),
    read8_writeSized _ _ _ _ _ (fun j hj => ne_of_apart (n := 8) hi
      (by simpa [MemWidth.bytes] using hj) hP (by omega) (by omega))]

theorem stp_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {outs : List (Nat × Ty)}
    (hs : f.pairSuccs k S (.stp .W64 rt1 rt2 addr) = some (some outs)) :
    InstrOk P (.stp .W64 rt1 rt2 addr) s ∧ (exec (.stp .W64 rt1 rt2 addr) s).status = .Running ∧
      Lands f E (exec (.stp .W64 rt1 rt2 addr) s) ι outs := by
  simp only [Fn.pairSuccs, Option.some.injEq] at hs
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
  obtain ⟨⟨⟨⟨hst, hf⟩, hok⟩, -⟩, hcheck⟩ := hc
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  obtain ⟨hlo, hhi, hwe, hreg⟩ := stackFor_sound C0 h1 hea hst
  have hwr : ∀ i < 16, P.writable (ea s addr + BitVec.ofNat 64 i) := fun i hi => C0.stackW _ (hreg i hi)
  have hsp' := (reg E.s0 Reg.sp).isLt
  have hcw1 : s.mem.canWrite (evalAddrMode s addr).1 8 = true :=
    canWrite_of_bytes _ 8 _ (fun i hi => C0.mappedW _ (hwr i (by omega)))
  have hcw2 : s.mem.canWrite ((evalAddrMode s addr).1 + 8#64) 8 = true :=
    canWrite_of_bytes _ 8 _ (fun i hi => by
      rw [bytes_shift]; exact C0.mappedW _ (hwr (8 + i) (by omega)))
  have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
  obtain ⟨hp1, hp2⟩ := (Lower.range_split P.writable (ea s addr) 8 8).mp hwr
  obtain ⟨hp, hrun⟩ := Lower.checkStorePair_sound s h.run P hcheck hsp hcw1 hcw2 hp1 hp2
  refine ⟨hp, hrun, ?_⟩
  rw [exec_stp_eq hsp hcw1 hcw2]
  refine lands_next hpc (by simp only [State.advancePC]; rw [wbState_pc]; rfl) ?_
    (setVal_low (S := S) ι (idxVal s addr))
  apply Holds.advancePC
  have hm1 := memMono_writeSized s.mem .X64 (evalAddrMode s addr).1 (s.readReg64 rt1)
  have hm2 := memMono_writeSized (s.mem.writeSized .X64 (evalAddrMode s addr).1 (s.readReg64 rt1))
    .X64 ((evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2)
  have hmem := h1.mem.store hf (hm1.trans hm2) (fun x hx => by
    rw [frame_writeSized (ea := (evalAddrMode s addr).1 + 8#64) _ _ _ (fun j hj => C.hP0 _ (by
        rw [bytes_shift]; exact hwr (8 + j) (by simp [MemWidth.bytes] at hj; omega))) x hx,
      frame_writeSized (ea := (evalAddrMode s addr).1) _ _ _
        (fun j hj => C.hP0 _ (hwr j (by simp [MemWidth.bytes] at hj; omega))) x hx])
  have hsl1 := store8_slots C0 (S := S.addFacts ds) (m := s.mem) h1.slots (w := ea s addr)
    hlo (by omega) hwe (vopt := readTy S rt1) (val := s.readReg64 rt1)
    (fun v hv => readTy_sound h0 hv)
  have h8 := add8_toNat (w := ea s addr) (by omega)
  have hsl2 := store8_slots C0
    (S := { S.addFacts ds with slots := f.slotsAfter (S.addFacts ds) e 8 (readTy S rt1) }) hsl1 (w := ea s addr + 8#64) (by omega) (by omega)
    (e := e.add (.lit 8)) (by rw [h8, IExpr.eval_add, IExpr.eval_lit, ← hwe]; push_cast; rfl)
    (vopt := readTy S rt2) (val := s.readReg64 rt2) (fun v hv => readTy_sound h0 hv)
  -- the 4-byte slots the pair misses
  have hsl4 : ∀ p ∈ f.slots4After (S.addFacts ds) e 16 none, -(f.sig.stack : Int) ≤ p.1 ∧
      p.1 + 4 ≤ 0 ∧ ((((s.mem.writeSized .X64 (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
        .X64 ((evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2)).read32
          (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
        p.2.eval (setVal ι (f.freshAt S) (idxVal s addr)) % 2 ^ 32 := by
    intro p hp
    unfold Fn.slots4After Generic.Typed.Slots.after Generic.Typed.Slots.keep at hp
    cases hoff : f.offOf e with
    | none => rw [hoff] at hp; cases hp
    | some c =>
      rw [hoff] at hp
      simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hp, hd⟩ := hp
      obtain ⟨a1, a2, a3⟩ := h1.slots4 p hp
      refine ⟨a1, a2, ?_⟩
      obtain ⟨b1, b2, -⟩ := slot4_byte C0 a1 a2
      obtain ⟨x, hx, hev⟩ := offOf_sound hoff (setVal ι (f.freshAt S) (idxVal s addr))
      have hea2 : ((ea s addr).toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by
        rw [hwe, hev, C0.spv x hx]
      have hm' : (((evalAddrMode s addr).1.toNat : Nat) : Int) = (reg E.s0 Reg.sp).toNat + c := hea2
      have hhi' : (evalAddrMode s addr).1.toNat + 16 ≤ (reg E.s0 Reg.sp).toNat := hhi
      rw [read32_pair_apart (by omega) (by omega) (by omega)]
      exact a3
  rw [wbTy_slots]
  have hown := h1.ownStore (m' := (s.mem.writeSized .X64 (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
      .X64 ((evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2)) (w := ea s addr) (n := 16) (fun i hi => .inr (hreg i hi)) (fun x hx => by
    rw [read8_writeSized _ .X64 ((evalAddrMode s addr).1 + 8#64) _ x (fun j hj e => hx (8 + j)
        (by simp [MemWidth.bytes] at hj; omega) (by rw [e, bytes_shift]; rfl)),
      read8_writeSized _ .X64 (evalAddrMode s addr).1 _ x
        (fun j hj => hx j (by simp [MemWidth.bytes] at hj; omega))])
  exact (h1.setMemSlots hmem hsl2 hsl4 hown).wb hq (ldrAddr_wb h1.dropFacts ha)

theorem ldp_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    {rt1 rt2 : Arm64.Reg} {addr : AddrMode} {outs : List (Nat × Ty)}
    (hs : f.pairSuccs k S (.ldp .W64 false rt1 rt2 addr) = some (some outs)) :
    InstrOk P (.ldp .W64 false rt1 rt2 addr) s ∧
      (exec (.ldp .W64 false rt1 rt2 addr) s).status = .Running ∧
      Lands f E (exec (.ldp .W64 false rt1 rt2 addr) s) ι outs := by
  simp only [Fn.pairSuccs, Option.some.injEq] at hs
  cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha] at hs
  · cases hs
  rename_i t
  obtain ⟨base, e, wb, ds⟩ := t
  simp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hst, hok⟩, -⟩, -⟩, hcheck⟩ := hc
  cases h1o : f.offOf e <;> simp only [h1o, Option.bind_none, Option.bind_some] at hs
  · cases hs
  cases h2o : f.offOf (e.add (.lit 8)) <;> simp only [h2o, Option.bind_none, Option.bind_some] at hs
  · simp at hs
  rename_i c1 c2
  cases hv1 : (S.addFacts ds).slots.lookup c1 <;> cases hv2 : (S.addFacts ds).slots.lookup c2 <;>
    simp only [hv1, hv2] at hs
  all_goals first | (simp at hs; done) | skip
  rename_i a b
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  obtain ⟨hlo, hhi, hwe, hreg⟩ := stackFor_sound C0 h1 hea hst
  have hrd : ∀ i < 16, P.readable (ea s addr + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨r, hr', hm⟩ := C0.stackW _ (hreg i hi)
    exact ⟨r, List.mem_append_right _ hr', hm⟩
  have hsp' := (reg E.s0 Reg.sp).isLt
  have hcr1 : s.mem.canRead (evalAddrMode s addr).1 8 = true :=
    canRead_of_bytes _ 8 _ (fun i hi => C0.mapped _ (hrd i (by omega)))
  have hcr2 : s.mem.canRead ((evalAddrMode s addr).1 + 8#64) 8 = true :=
    canRead_of_bytes _ 8 _ (fun i hi => by
      rw [bytes_shift]; exact C0.mapped _ (hrd (8 + i) (by omega)))
  have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
  obtain ⟨hp1, hp2⟩ := (Lower.range_split P.readable (ea s addr) 8 8).mp hrd
  obtain ⟨hp, hrun⟩ := Lower.checkLoadPair_sound s h.run P hcheck hsp hcr1 hcr2 hp1 hp2
  refine ⟨hp, hrun, ?_⟩
  rw [exec_ldp_eq hsp hcr1 hcr2]
  -- the two words are the slots'
  obtain ⟨x1, hx1, hev1⟩ := offOf_sound h1o (setVal ι (f.freshAt S) (idxVal s addr))
  obtain ⟨x2, hx2, hev2⟩ := offOf_sound h2o (setVal ι (f.freshAt S) (idxVal s addr))
  have h8 := add8_toNat (w := ea s addr) (by omega)
  have ha1 := slot_addr C0 hx1 (w := ea s addr) (c := c1) (by rw [hwe, hev1])
  have ha2 := slot_addr C0 hx2 (w := ea s addr + 8#64) (c := c2) (by
    rw [h8]; push_cast; rw [hwe]
    have := hev2; simp only [IExpr.eval_add, IExpr.eval_lit] at this; omega)
  obtain ⟨-, -, hs1⟩ := h1.slots (c1, a) (lookup_mem hv1)
  obtain ⟨-, -, hs2⟩ := h1.slots (c2, b) (lookup_mem hv2)
  rw [← ha1] at hs1
  rw [← ha2] at hs2
  cases hS2 : write (Fn.wbTy (S.addFacts ds) base wb) rt1 a <;> simp only [hS2, Option.bind_none,
    Option.bind_some] at hs
  · cases hs
  rename_i S2
  cases hS' : write S2 rt2 b <;> simp only [hS'] at hs
  · cases hs
  rename_i S'
  simp only [Option.map_some, Option.some.injEq] at hs
  subst hs
  refine lands_next hpc (by simp only [State.advancePC]; rw [writeReg64_pc', writeReg64_pc',
    wbState_pc]) ?_ (setVal_low (S := S) ι (idxVal s addr))
  apply Holds.advancePC
  exact (((h1.wb hq (ldrAddr_wb h1.dropFacts ha)).write hS2 hs1).write hS' hs2)

theorem pairSuccs_shape {f : Fn} {k : Nat} {S : Ty} {i : Arm64.Instr} {r : Option (List (Nat × Ty))}
    (h : f.pairSuccs k S i = some r) :
    (∃ rt1 rt2 addr, i = .stp .W64 rt1 rt2 addr) ∨
      (∃ rt1 rt2 addr, i = .ldp .W64 false rt1 rt2 addr) := by
  unfold Fn.pairSuccs at h
  split at h
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩
  · cases h

end NoCompiler.A64
