import NoCompiler.ISA.AArch64.Typed.Checker

/-
Facts about upstream's AArch64 state and evaluator, in the terms the checker's proofs use:
registers through `A64.reg`, and what each instruction of the profile leaves alone.
-/
namespace NoCompiler.A64
open Arm64

theorem reg_sp (s : Arm64.State) : reg s Reg.sp = s.sp := by
  unfold reg; rw [if_neg (by decide)]

theorem reg_lt {s : Arm64.State} {q : NoCompiler.Reg} (h : q.val < 31) :
    reg s q = s.regs.read (BitVec.ofNat 5 q.val) := by simp [reg, h]

theorem gpr?_some {r : Arm64.Reg} {q : NoCompiler.Reg} (h : gpr? r = some q) :
    ∃ i : BitVec 5, r = .gpr i ∧ i.toNat < 31 ∧ q.val = i.toNat := by
  cases r with
  | gpr i =>
    simp only [gpr?] at h
    split at h
    · cases h; exact ⟨i, rfl, by assumption, rfl⟩
    · cases h
  | sp => simp [gpr?] at h
  | xzr => simp [gpr?] at h

theorem readReg64_gpr? {s : Arm64.State} {r : Arm64.Reg} {q : NoCompiler.Reg}
    (h : gpr? r = some q) : s.readReg64 r = reg s q := by
  obtain ⟨i, rfl, hi, hq⟩ := gpr?_some h
  have hne : (i == 31#5) = false := by
    simp only [beq_eq_false_iff_ne]; intro e; subst e; simp at hi
  have hb : BitVec.ofNat 5 i.toNat = i := by simp
  simp only [State.readReg64, hne, Bool.false_eq_true, ↓reduceIte, reg, hq, hi, hb]

theorem readReg64_src? {s : Arm64.State} {r : Arm64.Reg} {q : NoCompiler.Reg}
    (h : src? r = some q) : s.readReg64 r = reg s q := by
  cases r with
  | sp => simp only [src?] at h; cases h; simp [State.readReg64, reg_sp]
  | gpr i => exact readReg64_gpr? (by simpa [src?] using h)
  | xzr => simp [src?, gpr?] at h

theorem readReg64_xzr (s : Arm64.State) : s.readReg64 .xzr = 0#64 := rfl

theorem reg_writeReg64 {s : Arm64.State} {r : Arm64.Reg} {q : NoCompiler.Reg} (h : gpr? r = some q)
    (v : Word) (p : NoCompiler.Reg) : reg (s.writeReg64 r v) p = if p = q then v else reg s p := by
  obtain ⟨i, rfl, hi, hq⟩ := gpr?_some h
  have hne : (i == 31#5) = false := by
    simp only [beq_eq_false_iff_ne]; intro e; subst e; simp at hi
  simp only [State.writeReg64, hne, Bool.false_eq_true, ↓reduceIte, reg]
  by_cases hp : p.val < 31
  · simp only [hp, ↓reduceIte, RegFile.read, RegFile.write]
    by_cases e : p = q
    · subst e; simp [hq]
    · have : BitVec.ofNat 5 p.val ≠ i := by
        intro h'; apply e; apply Fin.ext; rw [hq, ← h']; simp
      rw [if_neg this, if_neg e]
  · have : p ≠ q := by intro e; subst e; omega
    simp [hp, this]

theorem writeReg64_xzr (s : Arm64.State) (v : Word) : s.writeReg64 .xzr v = s := rfl

/-- What a general-purpose register write leaves alone. -/
theorem writeReg64_gpr_fields {s : Arm64.State} {r : Arm64.Reg} {q : NoCompiler.Reg}
    (h : gpr? r = some q) (v : Word) :
    (s.writeReg64 r v).mem = s.mem ∧ (s.writeReg64 r v).vregs = s.vregs ∧
    (s.writeReg64 r v).sp = s.sp ∧ (s.writeReg64 r v).status = s.status ∧
    (s.writeReg64 r v).pc = s.pc ∧ (s.writeReg64 r v).pstate = s.pstate := by
  obtain ⟨i, rfl, -, -⟩ := gpr?_some h
  simp [State.writeReg64]

end NoCompiler.A64
