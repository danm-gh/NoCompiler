import NoCompiler.ISA.AArch64.Lower.Control

namespace NoCompiler.A64.Lower

open Shared

def vector (op : VectorOp) : List Op :=
  [.opaque (.vector op) [.scratch] [],
   .guard (.eq (.reg .scratch) (.lit 1#64)),
   .setReg .scratch (.lit 0),
   .setPc nextPc]

private theorem run_vector_eval (op : VectorOp) (s : Arm64.State) :
    let out := op.eval s
    let t := vectorResult s out
    MOp.exec1 sem (view s) (.opaque (.vector op) [.scratch] []) =
      (.ok ((view t).setReg .scratch (if out.status = .Running then 1 else 0)), []) := by
  have he : op.eval { (view s).aux with
      pstate := ⟨(view s).flags.n, (view s).flags.z, (view s).flags.c, (view s).flags.v⟩ } =
        op.eval s := rfl
  simp only [MOp.exec1, MOp.step, List.map_nil, sem, he, MState.setRegs]
  rfl

theorem run_vector_done (s : Arm64.State) (ok : Bool) :
    MOp.run sem [.guard (.eq (.reg .scratch) (.lit 1#64)),
      .setReg .scratch (.lit 0), .setPc nextPc]
      ((view s).setReg .scratch (if ok then 1 else 0)) =
        if ok then (.ok (view s.advancePC), []) else (.fault, []) := by
  have hreg (n : Word) : ((view s).setReg .scratch n).reg .scratch = n := by simp [MState.setReg]
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, MOp.run_cons _ (.guard _),
    MOp.exec1, MOp.step, VExp.eval, CExp.eval, hreg, BitVec.reduceBEq, seqR, List.nil_append]
  simp only [MOp.run_cons _ (.setReg Slot.scratch _), MOp.exec1, MOp.step, VExp.eval,
    seqR, List.nil_append]
  rw [clear_scratch, run_pc]
  rfl

theorem run_vector (op : VectorOp) (s : Arm64.State) (hs : s.status = .Running) :
    MOp.run sem (vector op) (view s) =
      if (A64.exec op.val s).status = .Running then (.ok (view (A64.exec op.val s)), []) else (.fault, []) := by
  rw [vector, MOp.run_cons, run_vector_eval]
  have hp (o : Arm64.State) :
      seqR (.ok ((view (vectorResult s o)).setReg .scratch (if o.status = .Running then 1 else 0)), [])
        (MOp.run sem [.guard (.eq (.reg .scratch) (.lit 1#64)), .setReg .scratch (.lit 0), .setPc nextPc]) =
      if o.status = .Running then (.ok (view (vectorResult s o).advancePC), []) else (.fault, []) := by
    by_cases h : o.status = .Running
    · simp only [h, ↓reduceIte, seqR, List.nil_append]
      have hx := run_vector_done (vectorResult s o) true
      simp only [↓reduceIte] at hx
      rw [hx]
    · simp only [h, ↓reduceIte, seqR, List.nil_append]
      have hx := run_vector_done (vectorResult s o) false
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      rw [hx]
  rw [hp, vector_result op s hs]
  by_cases h : (op.eval s).status = .Running <;>
    simp [h, vectorResult, Arm64.State.advancePC]

theorem vector_perm (op : VectorOp) (s : Arm64.State) (P : Perm) : InstrOk P op.val s := by
  rcases op with ⟨i, h⟩
  cases i <;> simp only [vectorOnly] at h <;> try contradiction
  case simdImmShift q op immh immb opc rn rd =>
    let invalid := (immh = 0 ∧ opc.getLsbD 0 = true) ∨ (immh ≠ 0 ∧ opc = 0b11101)
    change (!decide invalid) = true at h
    have hn : ¬invalid := by
      intro hb
      rw [decide_eq_true hb] at h
      contradiction
    change (match (if invalid then Access.none else Access.pure) with
      | .none => False
      | .pure => True
      | .rd a n => P.canRead a n
      | .wr a n => P.canWrite a n)
    rw [if_neg hn]
    exact True.intro
  all_goals exact True.intro

end NoCompiler.A64.Lower
