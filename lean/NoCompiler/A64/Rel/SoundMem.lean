import NoCompiler.A64.Rel.SoundData

/-!
Loads and stores (single and pair): addresses, write-back, the loaded value as Rel/'s `loadVal`
over the bytes, the stored memory as `writeLE`.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-! ## Addresses -/

/-- A symbolic address and write-back against upstream's. -/
def AddrOk (ρ : Env) (p : Tm × Option (Arm64.Reg × Tm)) (q : Word × Option (Arm64.Reg × Word)) : Prop :=
  p.1.W ρ = q.1 ∧
    match p.2, q.2 with
    | none, none => True
    | some (b, t), some (b', v) => b = b' ∧ t.W ρ = v
    | _, _ => False

theorem addrT_ok {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (addr : AddrMode) :
    AddrOk ρ (addrT σ addr) (evalAddrMode s addr) := by
  cases addr <;> simp only [addrT, evalAddrMode, AddrOk, nf_W, Tm.W_rop, evalR, Tm.W_lit, rd64_W h,
    and_true, true_and]
  rename_i b ix ext amt
  have := extendT_weq (ρ := ρ) .W64 (rd64 σ ix) ext amt
  simp only [WEq] at this
  rw [this, rd64_W h]

/-- The base register's write-back, on the machine. -/
def wbS (s : Arm64.State) : Option (Arm64.Reg × Word) → Arm64.State
  | some (b, v) => s.writeReg64 b v
  | none => s

theorem rep_wb {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Tm × Option (Arm64.Reg × Tm)}
    {q : Word × Option (Arm64.Reg × Word)} (hq : AddrOk ρ p q) : Rep ρ (wb σ p.2) (wbS s q.2) := by
  obtain ⟨_, hw⟩ := hq
  revert hw
  cases p.2 with
  | none => cases q.2 with
    | none => intro; exact h
    | some _ => intro hw; cases hw
  | some bt => cases q.2 with
    | none => intro hw; cases hw
    | some bv =>
      intro hw
      obtain ⟨b, t⟩ := bt
      obtain ⟨b', v⟩ := bv
      obtain ⟨rfl, ht⟩ := hw
      exact rep_wr64 h b ht

theorem wb_mem (σ : Side) (nb : Option (Arm64.Reg × Tm)) : (wb σ nb).mem = σ.mem := by
  cases nb with
  | none => rfl
  | some bt => obtain ⟨b, t⟩ := bt; cases b <;> simp only [wb, wr64] <;> (try split) <;> rfl

theorem wbS_mem (s : Arm64.State) (nb : Option (Arm64.Reg × Word)) : (wbS s nb).mem = s.mem := by
  cases nb with
  | none => rfl
  | some bt => obtain ⟨b, v⟩ := bt; cases b <;> rfl

theorem wbS_pc (s : Arm64.State) (nb : Option (Arm64.Reg × Word)) : (wbS s nb).pc = s.pc := by
  cases nb with
  | none => rfl
  | some bt => obtain ⟨b, v⟩ := bt; cases b <;> rfl

theorem wbS_status (s : Arm64.State) (nb : Option (Arm64.Reg × Word)) :
    (wbS s nb).status = s.status := by
  cases nb with
  | none => rfl
  | some bt => obtain ⟨b, v⟩ := bt; cases b <;> rfl

/-! ## Loaded values -/

theorem readSized_view (m : Memory) (sz : MemWidth) (signed : Bool) (a : Word) :
    m.readSized sz signed a = loadVal (ldOp sz signed) (view m) a := by
  cases sz <;> cases signed <;>
    simp only [Memory.readSized, ldOp, loadVal, NoCompiler.read8, NoCompiler.read16,
      NoCompiler.read32, NoCompiler.read64, readLE_view1, readLE_view2, readLE_view4, readLE_view8,
      BitVec.ofNat_toNat, Bool.false_eq_true, ite_false, ite_true] <;>
    first | rfl | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth])

theorem readSized_lt (m : Memory) (sz : MemWidth) (a : Word) (h : sz ≠ .X64) :
    (m.readSized sz false a).toNat < 2 ^ 32 := by
  cases sz
  · simp only [Memory.readSized, Bool.false_eq_true, ite_false]
    have := (m.read8 a).isLt; simp [BitVec.toNat_setWidth]; omega
  · simp only [Memory.readSized, Bool.false_eq_true, ite_false]
    have := (m.read16 a).isLt; simp [BitVec.toNat_setWidth]; omega
  · simp only [Memory.readSized, Bool.false_eq_true, ite_false]
    have := (m.read32 a).isLt; simp [BitVec.toNat_setWidth]; omega
  · exact absurd rfl h

theorem writeReg32_small (s : Arm64.State) (r : Arm64.Reg) {v : Word} (hv : v.toNat < 2 ^ 32) :
    s.writeReg .W32 r v = s.writeReg64 r v := by
  simp only [State.writeReg]
  congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]; omega

/-- A loaded value written to its register. -/
theorem rep_ldDest {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    (sz : MemWidth) (signed : Bool) (rt : Arm64.Reg) {v : Tm} {m : Memory} {a : Word}
    (hv : v.W ρ = m.readSized sz signed a) :
    Rep ρ (ldDest σ w sz signed rt v) (s.writeReg w rt (m.readSized sz signed a)) := by
  cases w <;> cases sz <;> cases signed <;> simp only [ldDest]
  all_goals first
    | (rw [writeReg32_small s rt (readSized_lt m _ a (by decide))]; exact rep_wr64 h rt hv)
    | exact rep_wrW h _ rt (WEq.of_eq hv)

theorem ld_W {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) {σ : Side} {s : Arm64.State}
    (h : Rep ρ σ s) (sz : MemWidth) (signed : Bool) {ea : Tm} {a : Word} (hea : ea.W ρ = a) :
    (ld (ldOp sz signed) σ.mem ea).W ρ = s.mem.readSized sz signed a := by
  rw [Tm.W, hld, ← Tm.W, Tm.W_ld, h.memEq, hea, readSized_view]

/-! ## Single loads and stores -/

theorem exec_ldr_ok (w : Width) (sz : MemWidth) (signed : Bool) (rt : Arm64.Reg) (addr : AddrMode)
    (s : Arm64.State) (hs : (exec (.ldr w sz signed rt addr) s).status = .Running)
    (hs0 : s.status = .Running) :
    exec (.ldr w sz signed rt addr) s =
      ((wbS s (evalAddrMode s addr).2).writeReg w rt
        (s.mem.readSized sz signed (evalAddrMode s addr).1)).advancePC := by
  simp only [A64.exec, execInstWithSvc, execLdr] at hs ⊢
  split at hs
  · simp [State.setStatus] at hs
  · rename_i ha
    rw [if_neg ha]
    split at hs
    · simp [State.setStatus] at hs
    · rename_i hr
      rw [if_neg hr]
      cases (evalAddrMode s addr).2 <;> rfl

theorem exec_str_ok (sz : MemWidth) (rt : Arm64.Reg) (addr : AddrMode) (s : Arm64.State)
    (hs : (exec (.str sz rt addr) s).status = .Running) (hs0 : s.status = .Running) :
    exec (.str sz rt addr) s =
      (wbS (s.setMem (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)))
        (evalAddrMode s addr).2).advancePC := by
  simp only [A64.exec, execInstWithSvc, execStr] at hs ⊢
  split at hs
  · simp [State.setStatus] at hs
  · rename_i ha
    rw [if_neg ha]
    split at hs
    · simp [State.setStatus] at hs
    · rename_i hr
      rw [if_neg hr]
      cases (evalAddrMode s addr).2 <;> rfl

/-! ## Pairs -/

theorem exec_ldp_ok (w : Width) (signed : Bool) (rt1 rt2 : Arm64.Reg) (addr : AddrMode)
    (s : Arm64.State) (hs : (exec (.ldp w signed rt1 rt2 addr) s).status = .Running)
    (hs0 : s.status = .Running) :
    exec (.ldp w signed rt1 rt2 addr) s =
      ((((wbS s (evalAddrMode s addr).2).writeReg (if signed then .W64 else w) rt1
        (s.mem.readSized (pairSz w signed) signed (evalAddrMode s addr).1)).writeReg
          (if signed then .W64 else w) rt2
        (s.mem.readSized (pairSz w signed) signed ((evalAddrMode s addr).1 + pairStep w signed)))).advancePC := by
  cases signed <;> cases w <;>
    simp only [A64.exec, execInstWithSvc, execLdp, pairSz, pairStep, ite_true, ite_false,
      Bool.false_eq_true] at hs ⊢
  all_goals
    split at hs
    · simp [State.setStatus] at hs
    · rename_i ha
      rw [if_neg ha]
      split at hs
      · simp [State.setStatus] at hs
      · rename_i hr
        rw [if_neg hr]
        cases (evalAddrMode s addr).2 <;> rfl

theorem exec_stp_ok (w : Width) (rt1 rt2 : Arm64.Reg) (addr : AddrMode) (s : Arm64.State)
    (hs : (exec (.stp w rt1 rt2 addr) s).status = .Running) (hs0 : s.status = .Running) :
    exec (.stp w rt1 rt2 addr) s =
      (wbS (s.setMem ((s.mem.writeSized (pairSz w false) (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
          (pairSz w false) ((evalAddrMode s addr).1 + pairStep w false) (s.readReg64 rt2)))
        (evalAddrMode s addr).2).advancePC := by
  cases w <;>
    simp only [A64.exec, execInstWithSvc, execStp, pairSz, pairStep, ite_true, ite_false,
      Bool.false_eq_true] at hs ⊢
  all_goals
    split at hs
    · simp [State.setStatus] at hs
    · rename_i ha
      rw [if_neg ha]
      split at hs
      · simp [State.setStatus] at hs
      · rename_i hr
        rw [if_neg hr]
        cases (evalAddrMode s addr).2 <;> rfl

end NoCompiler.A64.Rel
