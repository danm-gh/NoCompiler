import NoCompiler.Rel.Replacement.Mixed.DeadStack

/-!
# Dead stack after the region: the scan

`DeadStack.simW` takes one fact per step after the region, `DeadWStepHyp`: a state agreeing with
the original's as the dead map `K` and the stack map `S` allow steps to one agreeing as they allow
at the successor. Here it comes from a scan of the original's image, a kernel `decide`
(`stackOk`), with exceptions left to obligations of the original program.

At a pc of `S` the scan follows `sp` (`spStep`: unchanged, or `addi sp, sp, imm`) and the
`sp`-relative accesses:
- a load at `sp + off` must miss the window (`rdOk`);
- a store at `sp + off` of a register that agrees makes its bytes agree: they leave the window
  (`cut`);
- the window after the instruction, moved to the new `sp`, must lie in each static successor's
  (`winLe`).

Exceptions, reported as **H-deadstack** (obligations of the original program):
- `Xr`: an instruction that reads memory through another register: its reads miss the window
  (`DeadStackReadHyp`);
- `Xj`: a dynamic jump (`ret`, an indirect call): where it lands, the window covers the one before
  it (`DeadStackJumpHyp`; with `DeadX.DeadJumpHyp` for the registers).
-/

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)

/-! ## What a step does to `sp` -/

/-- The integer register an instruction writes (none for a branch, a store, `ecall`). -/
def instrDst : Instr → Option NoCompiler.Reg
  | .lui rd _ | .auipc rd _ | .jal rd _ | .jalr rd _ _ | .load _ rd _ _ | .iop _ rd _ _
  | .addiw rd _ _ | .shift _ rd _ _ | .shiftw _ rd _ _ | .rop _ rd _ _ | .rwop _ rd _ _
  | .uop _ rd _ => some rd
  | .branch .. | .store .. | .ecall | .unimp => none

/-- How an operation moves `sp`: by `imm` for `addi sp, sp, imm`, not at all when it writes no
    `sp`; `none` otherwise. -/
def spStep : Operation → Option Word
  | .integer (.iop .addi rd rs1 imm) =>
    if rd = Reg.sp then (if rs1 = Reg.sp then some (imm.signExtend 64) else none) else some 0
  | .integer i => if instrDst i = some Reg.sp then none else some 0
  | .flw .. | .fld .. | .fsw .. | .fsd .. | .fmvToFp .. => some 0
  | .fmvFromFp _ rd _ | .lr _ rd _ | .sc _ rd _ _ | .amo _ _ rd _ _ =>
    if rd = Reg.sp then none else some 0
  | .unmodeled _ => none

theorem reg_setReg_ne {s : NoCompiler.State} {d r : NoCompiler.Reg} {v : Word} (h : d ≠ r) :
    (s.setReg d v).reg r = s.reg r := by
  unfold NoCompiler.State.setReg
  split
  · rfl
  · simp only [NoCompiler.State.reg, NoCompiler.State.upd]; simp [Ne.symm h]

theorem reg_setReg_self {s : NoCompiler.State} {r : NoCompiler.Reg} {v : Word} (h : r ≠ 0) :
    (s.setReg r v).reg r = v := by
  unfold NoCompiler.State.setReg
  simp only [h, ite_false, NoCompiler.State.reg, NoCompiler.State.upd, ite_true]

@[simp] theorem reg_setPc' (s : NoCompiler.State) (p : Word) (r : NoCompiler.Reg) :
    (s.setPc p).reg r = s.reg r := rfl

@[simp] theorem reg_setMem' (s : NoCompiler.State) (m : Word → Byte) (r : NoCompiler.Reg) :
    (s.setMem m).reg r = s.reg r := rfl

theorem sp_ne_zero : (Reg.sp : NoCompiler.Reg) ≠ 0 := by decide

/-- A base step leaves every register it does not write. -/
theorem exec_reg_other {i : Instr} {s s' : NoCompiler.State} {r : NoCompiler.Reg}
    (h : NoCompiler.exec i s = some s') (hd : instrDst i ≠ some r) : s'.reg r = s.reg r := by
  have ne : ∀ {d : NoCompiler.Reg}, instrDst i = some d → d ≠ r := fun e e' => hd (e' ▸ e)
  cases i with
  | branch op rs1 rs2 off =>
    simp only [NoCompiler.exec, NoCompiler.jumpTo] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | load op rd rs1 off =>
    simp only [NoCompiler.exec] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | store op rs1 rs2 off =>
    simp only [NoCompiler.exec] at h
    split at h
    · cases h; rfl
    · cases h
  | jal rd off =>
    simp only [NoCompiler.exec, NoCompiler.jumpTo] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | jalr rd rs1 off =>
    simp only [NoCompiler.exec, NoCompiler.jumpTo] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | ecall => simp [NoCompiler.exec] at h
  | unimp => simp [NoCompiler.exec] at h
  | lui rd _ | auipc rd _ | iop _ rd _ _ | addiw rd _ _ | shift _ rd _ _ | shiftw _ rd _ _
  | rop _ rd _ _ | rwop _ rd _ _ | uop _ rd _ =>
    simp only [NoCompiler.exec, Option.some.injEq] at h
    subst h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)

/-- The mixed step of an integer instruction leaves every register it does not write. -/
theorem execInteger_reg_other {w : Width} {i : Instr} {s s' : NoCompiler.State} {r : NoCompiler.Reg}
    (h : RV64Mixed.execInteger w i s = some s') (hd : instrDst i ≠ some r) : s'.reg r = s.reg r := by
  have ne : ∀ {d : NoCompiler.Reg}, instrDst i = some d → d ≠ r := fun e e' => hd (e' ▸ e)
  cases i with
  | jal rd off =>
    simp only [RV64Mixed.execInteger] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | jalr rd rs1 off =>
    simp only [RV64Mixed.execInteger] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | branch op rs1 rs2 off =>
    simp only [RV64Mixed.execInteger] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | _ =>
    simp only [RV64Mixed.execInteger, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp only [reg_setPc']
    exact exec_reg_other hu hd

/-- **`spStep` is what the step does to `sp`.** -/
theorem spStep_sound {w : Width} {op : Operation} {s s' : RV64Mixed.State} {d : Word}
    (h : RV64Mixed.exec w op s = some s') (hd : spStep op = some d) :
    s'.integer.reg Reg.sp = s.integer.reg Reg.sp + d := by
  cases op with
  | integer i =>
    simp only [RV64Mixed.exec, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    show t.reg Reg.sp = _
    by_cases ha : ∃ rd rs1 imm, i = .iop .addi rd rs1 imm
    · obtain ⟨rd, rs1, imm, rfl⟩ := ha
      simp only [RV64Mixed.execInteger, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      simp only [NoCompiler.exec, Option.some.injEq] at hu
      subst hu
      simp only [reg_setPc']
      simp only [spStep] at hd
      by_cases hr : rd = Reg.sp
      · subst hr
        by_cases h1 : rs1 = Reg.sp
        · subst h1
          simp only [ite_true, Option.some.injEq] at hd
          subst hd
          rw [reg_setReg_self sp_ne_zero]; rfl
        · simp [h1] at hd
      · simp only [hr, ite_false, Option.some.injEq] at hd
        subst hd
        rw [reg_setReg_ne hr]; simp
    · have hd' : instrDst i ≠ some Reg.sp ∧ d = 0 := by
        cases i <;> simp_all [spStep]
      rw [hd'.2, execInteger_reg_other ht hd'.1]; simp
  | flw | fld | fmvToFp =>
    simp only [RV64Mixed.exec] at h
    first | (split at h; (· cases h; simp [spStep] at hd; subst hd; simp); · cases h) |
      (cases h; simp [spStep] at hd; subst hd; simp)
  | fsw | fsd =>
    simp only [RV64Mixed.exec] at h
    split at h
    · cases h; simp [spStep] at hd; subst hd; simp
    · cases h
  | fmvFromFp dd rd fs =>
    simp only [RV64Mixed.exec, Option.some.injEq] at h
    subst h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
  | lr dd rd rs1 =>
    simp only [RV64Mixed.exec] at h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd
      split at h
      · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
      · cases h
  | sc dd rd rs1 rs2 =>
    simp only [RV64Mixed.exec] at h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd
      split at h
      · split at h
        · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
        · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
      · cases h
  | amo aop dd rd rs1 rs2 =>
    simp only [RV64Mixed.exec] at h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd
      split at h
      · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
      · cases h
  | unmodeled => simp [spStep] at hd

end NoCompiler.Rel.ReplaceMixed
