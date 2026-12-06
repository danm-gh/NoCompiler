import NoCompiler.Shared.MOp

/-!
Frame facts of the shared micro-operations, generic in the ISA: writing a register `r` commutes
with every expression, condition and micro-operation that does not mention `r`.

Lowerings use a temporary register (RV64 `jalr` targets and `x0` loads, AArch64/Thumb scratch
values). A checker that does not track the temporary can step the rest of a lowered run as if
the temporary were not there: `MOp.step_setReg_frame`.
-/
namespace NoCompiler.Shared

variable {w : Nat} {R X A : Type} [DecidableEq R]

/-- `e` reads register `r`. -/
def VExp.mentions (r : R) : VExp w R → Bool
  | .reg r' => decide (r' = r)
  | .bin _ a b => a.mentions r || b.mentions r
  | .not a | .zext _ a | .sext _ a => a.mentions r
  | _ => false

/-- `c` reads register `r`. -/
def CExp.mentions (r : R) : CExp w R → Bool
  | .eq a b | .ult a b | .slt a b => a.mentions r || b.mentions r
  | .not c => c.mentions r
  | .and c d | .or c d => c.mentions r || d.mentions r
  | _ => false

/-- `op` reads or writes register `r`, or is one this frame does not cover (`setFlags`,
    `branch`, `sys`, `ite`). -/
def MOp.touches (r : R) : MOp w R X → Bool
  | .setReg d e => decide (d = r) || e.mentions r
  | .load d _ a => decide (d = r) || a.mentions r
  | .store _ a v => a.mentions r || v.mentions r
  | .guard c => c.mentions r
  | .setPc e => e.mentions r
  | .opaque _ ds srcs => ds.contains r || srcs.contains r
  | _ => true

namespace MState

theorem setReg_setReg_same (s : MState w R A) (r : R) (u v : BitVec w) :
    (s.setReg r u).setReg r v = s.setReg r v := by
  simp only [setReg]
  congr 1
  funext x
  by_cases h : x = r <;> simp [h]

theorem setReg_comm (s : MState w R A) {a b : R} (u v : BitVec w) (h : a ≠ b) :
    (s.setReg a u).setReg b v = (s.setReg b v).setReg a u := by
  simp only [setReg]
  congr 1
  funext x
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all

@[simp] theorem setReg_reg_self (s : MState w R A) (r : R) (v : BitVec w) :
    (s.setReg r v).reg r = v := by simp [setReg]

theorem setReg_reg_ne (s : MState w R A) {r x : R} (v : BitVec w) (h : x ≠ r) :
    (s.setReg r v).reg x = s.reg x := by simp [setReg, h]

@[simp] theorem setReg_pc (s : MState w R A) (r : R) (v : BitVec w) : (s.setReg r v).pc = s.pc := rfl
@[simp] theorem setReg_mem (s : MState w R A) (r : R) (v : BitVec w) : (s.setReg r v).mem = s.mem := rfl
@[simp] theorem setReg_flags (s : MState w R A) (r : R) (v : BitVec w) :
    (s.setReg r v).flags = s.flags := rfl
@[simp] theorem setReg_aux (s : MState w R A) (r : R) (v : BitVec w) : (s.setReg r v).aux = s.aux := rfl

theorem setRegs_setReg {r : R} {ds : List R} (hd : ds.contains r = false) :
    ∀ (s : MState w R A) (vs : List (BitVec w)) (v : BitVec w),
      (s.setReg r v).setRegs ds vs = (s.setRegs ds vs).setReg r v := by
  induction ds with
  | nil => intro s vs v; cases vs <;> rfl
  | cons d ds ih =>
    intro s vs v
    have hd' : d ≠ r := by intro h; subst h; simp at hd
    have hds : ds.contains r = false := by simp at hd ⊢; exact hd.2
    cases vs with
    | nil => rfl
    | cons x vs =>
      simp only [setRegs]
      rw [setReg_comm _ v x (Ne.symm hd'), ih hds]

end MState

theorem VExp.eval_setReg {r : R} {e : VExp w R} (h : e.mentions r = false) (s : MState w R A)
    (v : BitVec w) : e.eval (s.setReg r v) = e.eval s := by
  induction e with
  | reg x =>
    have hx : x ≠ r := by simpa [VExp.mentions] using h
    simp [VExp.eval, MState.setReg, hx]
  | bin op a b iha ihb =>
    simp only [VExp.mentions, Bool.or_eq_false_iff] at h
    simp only [VExp.eval, iha h.1, ihb h.2]
  | not a ih => simp only [VExp.mentions] at h; simp only [VExp.eval, ih h]
  | zext _ a ih => simp only [VExp.mentions] at h; simp only [VExp.eval, ih h]
  | sext _ a ih => simp only [VExp.mentions] at h; simp only [VExp.eval, ih h]
  | lit => rfl
  | pc => rfl
  | flag => rfl

theorem CExp.eval_setReg {r : R} {c : CExp w R} (h : c.mentions r = false) (s : MState w R A)
    (v : BitVec w) : c.eval (s.setReg r v) = c.eval s := by
  induction c with
  | eq a b | ult a b | slt a b =>
    simp only [CExp.mentions, Bool.or_eq_false_iff] at h
    simp only [CExp.eval, VExp.eval_setReg h.1, VExp.eval_setReg h.2]
  | not c ih => simp only [CExp.mentions] at h; simp only [CExp.eval, ih h]
  | and c d ihc ihd | or c d ihc ihd =>
    simp only [CExp.mentions, Bool.or_eq_false_iff] at h
    simp only [CExp.eval, ihc h.1, ihd h.2]
  | tt => rfl
  | flag => rfl

/-- A micro-operation that neither reads nor writes `r` steps the same whatever `r` holds. -/
theorem MOp.step_setReg_frame {I : OpSem w R X A} {r : R} {op : MOp w R X} (h : op.touches r = false)
    {s s' : MState w R A} {es : List (Ev w)} (hs : MOp.step I s op = (.ok s', es)) (v : BitVec w) :
    MOp.step I (s.setReg r v) op = (.ok (s'.setReg r v), es) := by
  cases op with
  | setReg d e =>
    simp only [MOp.touches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hs ⊢
    obtain ⟨rfl, rfl⟩ := hs
    rw [VExp.eval_setReg h.2]
    exact ⟨MState.setReg_comm _ _ _ (Ne.symm h.1), rfl⟩
  | load d acc a =>
    simp only [MOp.touches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [MOp.step, VExp.eval_setReg h.2, MState.setReg_aux, MState.setReg_mem] at hs ⊢
    split at hs
    · rename_i hc
      simp only [Prod.mk.injEq, Out.ok.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [hc, ↓reduceIte]
      simp only [Prod.mk.injEq, Out.ok.injEq, and_true]
      exact MState.setReg_comm _ _ _ (Ne.symm h.1)
    · simp at hs
  | store acc a x =>
    simp only [MOp.touches, Bool.or_eq_false_iff] at h
    simp only [MOp.step, VExp.eval_setReg h.1, VExp.eval_setReg h.2, MState.setReg_aux] at hs ⊢
    split at hs
    · rename_i hc
      simp only [Prod.mk.injEq, Out.ok.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [hc, ↓reduceIte]
      rfl
    · simp at hs
  | guard c =>
    simp only [MOp.touches] at h
    simp only [MOp.step, CExp.eval_setReg h] at hs ⊢
    split at hs
    · rename_i hc
      simp only [Prod.mk.injEq, Out.ok.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [hc]
    · simp at hs
  | setPc e =>
    simp only [MOp.touches] at h
    simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hs ⊢
    obtain ⟨rfl, rfl⟩ := hs
    rw [VExp.eval_setReg h]
    exact ⟨rfl, rfl⟩
  | «opaque» x ds srcs =>
    simp only [MOp.touches, Bool.or_eq_false_iff] at h
    simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hs ⊢
    obtain ⟨rfl, rfl⟩ := hs
    have hsrc : srcs.map (s.setReg r v).reg = srcs.map s.reg := by
      apply List.map_congr_left
      intro x hx
      have : x ≠ r := by intro e; subst e; simp [hx] at h
      exact MState.setReg_reg_ne _ _ this
    refine ⟨?_, rfl⟩
    rw [hsrc, MState.setReg_flags, MState.setReg_aux, MState.setRegs_setReg h.1]
    rfl
  | _ => simp [MOp.touches] at h

end NoCompiler.Shared
