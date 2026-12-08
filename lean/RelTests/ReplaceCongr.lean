import NoCompiler.Rel.Replacement.Composition.Congr

/-!
Tests of `Rel.ReplaceCongr` on a 4-register, 8-bit toy lowering.

Positive: the agreeing set is computed by `decide`, and `run_congr` transfers agreement.
Negative: each rejection (`postList = none`) or each register leaving the set is needed:
two states agreeing on the input set give runs that differ.
-/
namespace RelTests.ReplaceCongr
open NoCompiler.Shared NoCompiler.Rel.Replace

abbrev R := Fin 4
def I : OpSem 8 R Empty Unit := { opSem := fun x => x.elim }

/-- `r2 := r0 + r1; r3 := load8 [r2]` -/
def prog : List (MOp 8 R Empty) :=
  [.setReg 2 (.bin .add (.reg 0) (.reg 1)), .load 3 { bytes := 1 } (.reg 2)]

def V01 : R → Bool := fun r => r.val < 2
def Fnone : FlagBit → Bool := fun _ => false

/-- Positive: from `{r0, r1}` the agreeing set after `prog` is all four registers. -/
theorem prog_post : ((postList (X := Empty) (fun _ => 0) true V01 Fnone prog).map fun a =>
    (List.finRange 4).map a.1) = some [true, true, true, true] := by decide

theorem prog_congr {Z : BitVec 8 → Prop} {s t : MState 8 R Unit} {a}
    (hp : postList (fun _ => 0) true V01 Fnone prog = some a)
    (h : MAgree V01 Fnone Z s t) (miss : ∀ e ∈ (MOp.run I prog s).2, MissesRd Z e) :
    (MOp.run I prog t).2 = (MOp.run I prog s).2 ∧
      OutRel (MAgree a.1 a.2 Z) (MOp.run I prog s).1 (MOp.run I prog t).1 :=
  let ⟨e, r, _⟩ := run_congr I (fun _ => 0) (fun x => x.elim) true prog hp h miss; ⟨e, r⟩

/-- Negative: the address register `r2` not agreeing is rejected. -/
def loadVia2 : List (MOp 8 R Empty) := [.load 3 { bytes := 1 } (.reg 2)]
theorem loadVia2_rejected : postList (X := Empty) (fun _ => 0) true V01 Fnone loadVia2 = none := by decide

def st (r : R → BitVec 8) (m : BitVec 8 → Byte) : MState 8 R Unit := ⟨r, m, {}, 0, ()⟩
def m0 : BitVec 8 → Byte := fun a => if a = 5 then 7 else 0

/-- …and the rejection is needed: agreeing on `{r0, r1}` and all memory, the loads differ. -/
theorem loadVia2_differs :
    (MOp.run I loadVia2 (st (fun r => if r = 2 then 5 else 0) m0)).1.toOption.map (·.reg 3) ≠
    (MOp.run I loadVia2 (st (fun _ => 0) m0)).1.toOption.map (·.reg 3) := by decide

/-- Negative: a load from `Z` is not covered: the premise `MissesRd` is needed. Two states
    agreeing on every register and outside `Z = {5}`, loading address 5, end apart. -/
def load5 : List (MOp 8 R Empty) := [.load 3 { bytes := 1 } (.lit 5)]
theorem load5_differs :
    (MOp.run I load5 (st (fun _ => 0) m0)).1.toOption.map (·.reg 3) ≠
    (MOp.run I load5 (st (fun _ => 0) (fun _ => 0))).1.toOption.map (·.reg 3) := by decide

/-- Negative: an operand outside the set takes the destination out (`r1 := r2`): `r1` was
    agreeing and is no longer. -/
def mov12 : List (MOp 8 R Empty) := [.setReg 1 (.reg 2)]
theorem mov12_drops : ((postList (X := Empty) (fun _ => 0) true V01 Fnone mov12).map fun a =>
    (List.finRange 4).map a.1) = some [true, false, false, false] := by decide

/-- Negative: `sys` is admitted only last. -/
theorem sys_mid_rejected :
    postList (X := Empty) (fun _ => 0) true V01 Fnone ([.sys, .setReg 0 (.lit 0)] : List (MOp 8 R Empty)) = none := by
  decide
theorem sys_last_ok :
    (postList (X := Empty) (fun _ => 0) true V01 Fnone ([.setReg 0 (.lit 0), .sys] : List (MOp 8 R Empty))).isSome := by
  decide

end RelTests.ReplaceCongr
