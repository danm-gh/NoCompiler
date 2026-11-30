/-
Lean proofs of lemmas in `preshift13.lem`, named there with `(proof lean preshift13.lean THEOREM)`.
`nocompiler-rel lemmas preshift13.lem --lean-check` (or `check … --lean-check`) has Lean check
each named theorem at its lemma's statement (variables, then the bound hypotheses, in order).
-/
import NoCompiler.Machine

open NoCompiler

/-- Products modulo 2^64 are bilinear: (64·x)·(128·y) = 8192·(x·y). The SMT solvers time out
    on this one (a 64-bit multiplication on each side). -/
theorem mul_pre13 (x y : BitVec 64) :
    (((64 : BitVec 64) * x) * ((128 : BitVec 64) * y)) = ((8192 : BitVec 64) * (x * y)) := by
  rw [BitVec.mul_assoc, ← BitVec.mul_assoc x, BitVec.mul_comm x 128, BitVec.mul_assoc 128,
    ← BitVec.mul_assoc]
  rfl
