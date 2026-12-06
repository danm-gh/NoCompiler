import NoCompiler.Rel.Composition.ImageStep

/-! Relocated immutable data regions and permission-checked loads. The
loader must establish the bytes at each runtime address. Neither ELF byte
equality nor a pointer correspondence grants runtime read permission. -/

namespace NoCompiler.Rel.LinkedData

/-- A mapped byte range. The offset from its base is measured in bytes. -/
def LoadedBytes (m : Word → Byte) (base : Word) (bytes : Array Byte) : Prop :=
  ∀ i (inside : i < bytes.size), m (base + BitVec.ofNat 64 i) = bytes[i]

private theorem readAcross {lm rm : Word → Byte} {l r : Word} {n : Nat}
    (equalBytes : ∀ i, i < n → lm (l + BitVec.ofNat 64 i) = rm (r + BitVec.ofNat 64 i)) :
    readLE lm l n = readLE rm r n := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    have head : lm l = rm r := by simpa using equalBytes 0 (Nat.zero_lt_succ _)
    have tail : readLE lm (l + 1) n = readLE rm (r + 1) n := by
      apply ih
      intro i hi
      have same := equalBytes (1 + i) (by omega)
      change lm (l + 1#64 + BitVec.ofNat 64 i) = rm (r + 1#64 + BitVec.ofNat 64 i)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using same
    unfold readLE
    rw [head, tail]

theorem LoadedBytes.sameLoad {lm rm : Word → Byte} {l r : Word} {bytes : Array Byte}
    (left : LoadedBytes lm l bytes) (right : LoadedBytes rm r bytes)
    (op : LdOp) (fits : op.width ≤ bytes.size) :
    loadVal op lm l = loadVal op rm r := by
  have same : readLE lm l op.width = readLE rm r op.width :=
    readAcross fun i hi => (left i (by omega)).trans (right i (by omega)).symm
  cases op <;> simp only [LdOp.width] at same <;>
    simp [loadVal, read8, read16, read32, read64, same]

/-- Resolve the effective address of a load based on a preceding AUIPC.
The exact decoded load, runtime bytes, and permissions are checked separately. -/
theorem auipcAddress {c : Code} {P : Perm} {s : State} {reg : Reg}
    {high : BitVec 20} (low : BitVec 12)
    (decoded : c.instr s.pc = some (.auipc reg high)) (live : s.exit = none)
    (notZero : reg ≠ 0) :
    ∃ t, Step c P s t ∧ t.pc = s.pc + 4 ∧ t.mem = s.mem ∧
      ea t reg low = s.pc + ((high.setWidth 32 <<< 12).signExtend 64) + low.signExtend 64 := by
  let t := (s.setReg reg (s.pc + ((high.setWidth 32 <<< 12).signExtend 64))).setPc (s.pc + 4)
  refine ⟨t, .exec live decoded trivial (by simp only [exec]; rfl), rfl, by simp [t], ?_⟩
  simp only [t, ea, State.setPc_reg, State.reg_setReg_same _ _ _ notZero]

/-- Paired loads from an evidenced range at independently mapped addresses.
The returned registers contain the same value. The caller still has to show
the instruction's effective address resolves to the start of each range. -/
theorem pairedLoad {L R : Code} {PL PR : Perm} {l r : State}
    {op : LdOp} {rd rs : Reg} {li ri : BitVec 12} {bytes : Array Byte}
    (ld : L.instr l.pc = some (.load op rd rs li))
    (rd' : R.instr r.pc = some (.load op rd rs ri))
    (liveL : l.exit = none) (liveR : r.exit = none)
    (left : LoadedBytes l.mem (ea l rs li) bytes)
    (right : LoadedBytes r.mem (ea r rs ri) bytes)
    (fits : op.width ≤ bytes.size)
    (alignL : aligned (ea l rs li) op.width) (alignR : aligned (ea r rs ri) op.width)
    (permitL : PL.canRead (ea l rs li) op.width) (permitR : PR.canRead (ea r rs ri) op.width) :
    ∃ value, Step L PL l ((l.setReg rd value).setPc (l.pc + 4)) ∧
      Step R PR r ((r.setReg rd value).setPc (r.pc + 4)) := by
  have same := left.sameLoad right op fits
  exact ⟨loadVal op l.mem (ea l rs li),
    .exec liveL ld permitL (by simp only [exec, ite_eq_left alignL]),
    .exec liveR rd' permitR (by simp only [exec, ite_eq_left alignR, ← same])⟩

end NoCompiler.Rel.LinkedData
