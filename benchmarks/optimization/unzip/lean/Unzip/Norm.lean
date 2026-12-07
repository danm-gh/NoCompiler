import Unzip.Steps

/-!
A normal form for the states of a segment: a base state with the pc, the flags and the five
registers the loops write (x8, x9, x10, x19, x20) replaced. Stepping keeps the form, so the
state term does not grow along a segment.
-/
namespace NoCompiler.Unzip

open Arm64

/-- `b` with the pc, the flags and x8, x9, x10, x19, x20 replaced. -/
def St (b : Arm64.State) (pc : BitVec 64) (fl : PState) (x8 x9 x10 x19 x20 : BitVec 64) :
    Arm64.State :=
  (setFl (setR (setR (setR (setR (setR b 8#5 x8) 9#5 x9) 10#5 x10) 19#5 x19) 20#5 x20) fl).setPC pc

section
variable (b : Arm64.State) (pc a : BitVec 64) (fl p : PState) (x8 x9 x10 x19 x20 v : BitVec 64)

@[simp] theorem St_pc : (St b pc fl x8 x9 x10 x19 x20).pc = pc := rfl
@[simp] theorem St_status : (St b pc fl x8 x9 x10 x19 x20).status = b.status := rfl
@[simp] theorem St_mem : (St b pc fl x8 x9 x10 x19 x20).mem = b.mem := rfl
@[simp] theorem St_sp : (St b pc fl x8 x9 x10 x19 x20).sp = b.sp := rfl
@[simp] theorem St_pstate : (St b pc fl x8 x9 x10 x19 x20).pstate = fl := rfl
@[simp] theorem St_rg8 : rg (St b pc fl x8 x9 x10 x19 x20) 8#5 = x8 := rfl
@[simp] theorem St_rg9 : rg (St b pc fl x8 x9 x10 x19 x20) 9#5 = x9 := rfl
@[simp] theorem St_rg10 : rg (St b pc fl x8 x9 x10 x19 x20) 10#5 = x10 := rfl
@[simp] theorem St_rg19 : rg (St b pc fl x8 x9 x10 x19 x20) 19#5 = x19 := rfl
@[simp] theorem St_rg20 : rg (St b pc fl x8 x9 x10 x19 x20) 20#5 = x20 := rfl
theorem St_rg (j : BitVec 5) (h8 : j ≠ 8#5) (h9 : j ≠ 9#5) (h10 : j ≠ 10#5) (h19 : j ≠ 19#5)
    (h20 : j ≠ 20#5) : rg (St b pc fl x8 x9 x10 x19 x20) j = rg b j := by
  simp [St, rg, h8, h9, h10, h19, h20]
@[simp] theorem St_rg0 : rg (St b pc fl x8 x9 x10 x19 x20) 0#5 = rg b 0#5 :=
  St_rg b pc fl x8 x9 x10 x19 x20 _ (by decide) (by decide) (by decide) (by decide) (by decide)
@[simp] theorem St_rg21 : rg (St b pc fl x8 x9 x10 x19 x20) 21#5 = rg b 21#5 :=
  St_rg b pc fl x8 x9 x10 x19 x20 _ (by decide) (by decide) (by decide) (by decide) (by decide)
@[simp] theorem St_rg30 : rg (St b pc fl x8 x9 x10 x19 x20) 30#5 = rg b 30#5 :=
  St_rg b pc fl x8 x9 x10 x19 x20 _ (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem St_advancePC : (St b pc fl x8 x9 x10 x19 x20).advancePC =
    St b (pc + 4#64) fl x8 x9 x10 x19 x20 := rfl
@[simp] theorem St_setPC : (St b pc fl x8 x9 x10 x19 x20).setPC a = St b a fl x8 x9 x10 x19 x20 :=
  rfl
@[simp] theorem St_setFl : setFl (St b pc fl x8 x9 x10 x19 x20) p = St b pc p x8 x9 x10 x19 x20 :=
  rfl

private theorem ne (i j : BitVec 5) (h : i ≠ j := by decide) : i ≠ j := h


@[simp] theorem St_setR8 : setR (St b pc fl x8 x9 x10 x19 x20) 8#5 v = St b pc fl v x9 x10 x19 x20 := by
  simp only [St, setR_setPC, setR_setFl]
  rw [setR_comm _ 20#5 8#5 _ _ (ne _ _), setR_comm _ 19#5 8#5 _ _ (ne _ _),
    setR_comm _ 10#5 8#5 _ _ (ne _ _), setR_comm _ 9#5 8#5 _ _ (ne _ _), setR_setR_same]
@[simp] theorem St_setR9 : setR (St b pc fl x8 x9 x10 x19 x20) 9#5 v = St b pc fl x8 v x10 x19 x20 := by
  simp only [St, setR_setPC, setR_setFl]
  rw [setR_comm _ 20#5 9#5 _ _ (ne _ _), setR_comm _ 19#5 9#5 _ _ (ne _ _),
    setR_comm _ 10#5 9#5 _ _ (ne _ _), setR_setR_same]
@[simp] theorem St_setR10 : setR (St b pc fl x8 x9 x10 x19 x20) 10#5 v = St b pc fl x8 x9 v x19 x20 := by
  simp only [St, setR_setPC, setR_setFl]
  rw [setR_comm _ 20#5 10#5 _ _ (ne _ _), setR_comm _ 19#5 10#5 _ _ (ne _ _), setR_setR_same]
@[simp] theorem St_setR19 : setR (St b pc fl x8 x9 x10 x19 x20) 19#5 v = St b pc fl x8 x9 x10 v x20 := by
  simp only [St, setR_setPC, setR_setFl]
  rw [setR_comm _ 20#5 19#5 _ _ (ne _ _), setR_setR_same]
@[simp] theorem St_setR20 : setR (St b pc fl x8 x9 x10 x19 x20) 20#5 v = St b pc fl x8 x9 x10 x19 v := by
  simp only [St, setR_setPC, setR_setFl, setR_setR_same]

/-- Every state is in the form, over itself. -/
theorem St_self (s : Arm64.State) :
    St s s.pc s.pstate (rg s 8#5) (rg s 9#5) (rg s 10#5) (rg s 19#5) (rg s 20#5) = s := by
  simp only [St, rg, setR_self]
  rfl

/-- Equal forms over a base, compared field by field. -/
theorem St_inj {b : Arm64.State} {pc pc' : BitVec 64} {fl fl' : PState}
    {x8 x9 x10 x19 x20 y8 y9 y10 y19 y20 : BitVec 64}
    (h : St b pc fl x8 x9 x10 x19 x20 = St b pc' fl' y8 y9 y10 y19 y20) :
    pc = pc' ∧ fl = fl' ∧ x8 = y8 ∧ x9 = y9 ∧ x10 = y10 ∧ x19 = y19 ∧ x20 = y20 := by
  refine ⟨congrArg (·.pc) h, congrArg (·.pstate) h, congrArg (rg · 8#5) h, congrArg (rg · 9#5) h,
    congrArg (rg · 10#5) h, congrArg (rg · 19#5) h, congrArg (rg · 20#5) h⟩
end

end NoCompiler.Unzip
