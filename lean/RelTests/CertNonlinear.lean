import NoCompiler.Rel.Checker.Soundness

/-! # Nonlinear lemma hints in certificates (docs/implementation/relational-checker.md)

A row-major loop: `for p < P: acc += p·D + oc`. The left function checks the index against
`P·D` and returns `-1` when it is out of bounds; the right one does not check. They agree exactly
when the check always passes, `p·D + oc < P·D` from `p < P` and `oc < D`: a nonlinear goal the
linear arithmetic cannot decide. The hint `use rowMajor p, a1, a2, a3, 2**16, 2**16` lets the
checker prove the lemma's premises (the loop condition, the entry facts, the bounds that keep
`P·D` from overflowing) and add `p·D + oc <u P·D` as a fact.

Registers: `a1 = P`, `a2 = oc`, `a3 = D`, result `a0`.
-/

namespace RelTests.CertNonlinear
open NoCompiler NoCompiler.Rel

/-- ```
  li t0, 0; li a0, 0
loop: bgeu t0, a1, done
  mul t1, t0, a3; add t1, t1, a2      # p·D + oc
  mul t2, a1, a3; bgeu t1, t2, bad    # bounds check against P·D
  add a0, a0, t1; addi t0, t0, 1; j loop
bad: li a0, -1; ret
done: ret
``` -/
def checked : Code := ⟨0x1000#64, #[0x00000293#32, 0x00000513#32, 0x02b2f463#32, 0x02d28333#32,
  0x00c30333#32, 0x02d583b3#32, 0x00737863#32, 0x00650533#32, 0x00128293#32, 0xfe5ff06f#32,
  0xfff00513#32, 0x00008067#32, 0x00008067#32]⟩
def Dc : Dom := [(0x1000, 52)]

/-- The same loop without the check. -/
def unchecked : Code := ⟨0x2000#64, #[0x00000293#32, 0x00000513#32, 0x00b2fc63#32, 0x02d28333#32,
  0x00c30333#32, 0x00650533#32, 0x00128293#32, 0xfedff06f#32, 0x00008067#32]⟩
def Du : Dom := [(0x2000, 36)]

def le (a b : Tm) : Tm := .br .bgeu b a
def lt (a b : Tm) : Tm := .br .bltu a b

/-- `oc < D`, `P ≤ 2^16`, `D ≤ 2^16`. -/
def entryFacts : List Tm := [lt (.var 12) (.var 13), le (.var 11) (.lit 0x10000), le (.var 13) (.lit 0x10000)]

/-- The registers the loop keeps at their entry values (all but `t0`, `t1`, `t2`, `a0`). -/
def kept : List Reg :=
  [1, 2, 3, 4, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
   30, 31]

/-- The loop heads: `t0 = p`, `a0 = acc`, the other registers kept (`t1`, `t2` free). -/
def loopCut (facts : List Tm) : Cut :=
  let regs : List (Reg × Tm) := (5, .var 32) :: (10, .var 33) :: kept.map fun r => (r, .var r.val)
  { pcL := 0x1008, pcR := 0x2008, vars := [32, 33], regsL := regs, regsR := regs, facts := facts }

/-- `use rowMajor p, a1, a2, a3, 2**16, 2**16` -/
def rowMajor : Hint := ⟨.rowMajor, [.var 32, .var 11, .var 12, .var 13, .lit 0x10000, .lit 0x10000]⟩

def X : Cert :=
  { outs := [10], zone := 0, pre := entryFacts, cuts := [loopCut entryFacts], lemmas := [rowMajor] }

theorem row_major : check checked Dc 0x1000 unchecked Du 0x2000 X = true := by native_decide

/-- The theorem's precondition is the entry facts. -/
theorem row_major_equiv : PartialEquiv checked Dc 0x1000 unchecked Du 0x2000 X.Pre X.obs :=
  check_sound row_major

-- Rejections, evaluated (`#guard`).
/- Without the hint the bounds check is undecided. -/
#guard check checked Dc 0x1000 unchecked Du 0x2000 { X with lemmas := [] } = false
/- A wrong instantiation (`oc` and `D` swapped): the premise `D < oc` is not proved. -/
#guard check checked Dc 0x1000 unchecked Du 0x2000
  { X with lemmas := [⟨.rowMajor, [.var 32, .var 11, .var 13, .var 12, .lit 0x10000, .lit 0x10000]⟩] } = false
/- A missing premise: without the entry fact `oc < D` the lemma does not apply. -/
#guard let fs := entryFacts.drop 1
  check checked Dc 0x1000 unchecked Du 0x2000 { X with pre := fs, cuts := [loopCut fs] } = false
/- Overflow: bounds whose product is `2^64` are refused (`NLemma.bounds`). -/
#guard check checked Dc 0x1000 unchecked Du 0x2000
  { X with lemmas := [⟨.rowMajor, [.var 32, .var 11, .var 12, .var 13, .lit 0x100000000, .lit 0x100000000]⟩] } = false
/- A bound the path does not prove (`D ≤ 2^8`): the lemma does not apply. -/
#guard check checked Dc 0x1000 unchecked Du 0x2000
  { X with lemmas := [⟨.rowMajor, [.var 32, .var 11, .var 12, .var 13, .lit 0x10000, .lit 0x100]⟩] } = false

end RelTests.CertNonlinear
