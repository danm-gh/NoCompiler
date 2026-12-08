import NoCompiler.ISA.RV64.Rel.Lowered

/-!
Result shapes of the RV64 symbolic step read off the lowering (`Rel.Lowered.stepL`) on the
instructions it treats as unsupported, dead, returning or forking. (Its parity with the former
hand-written `symStep` on 255 instruction cases was checked by kernel reduction at cd163f11, before
`symStep` was removed.)
-/
open NoCompiler NoCompiler.Rel

namespace RelTests.RV64Lowered
def ldD : LdOp → Tm → Tm → Tm := fun op m a => nf (.ld op m a)
/-- The entry side. -/
def σ0 (p : Word) : Side := { pc := some p, regs := fun r => .var r, mem := .mvar 0 }
def kind : Res → Nat
  | .next a => if a.pc.isSome then 0 else 1
  | .fork .. => 2
  | .dead => 3
  | .stuck => 4
def new (σ : Side) (p : Word) (i : Instr) : Res := Lowered.stepL ldD p i σ

def r (n : Nat) : Reg := BitVec.ofNat 5 n |>.toFin

/-- Instructions the step treats as unsupported or as having no successor. -/
theorem shapes :
    [kind (new (σ0 0) 0 .ecall), kind (new (σ0 0) 0 .unimp),
      kind (new (σ0 0) 0 (.jalr (r 0) (r 5) 0)), kind (new (σ0 0) 0 (.jalr (r 0) (r 1) 0)),
      kind (new (σ0 0) 0 (.branch .beq (r 5) (r 6) 8)), kind (new (σ0 0) 0 (.jal (r 0) 2))] =
      [4, 3, 4, 1, 2, 3] := by decide +kernel

end RelTests.RV64Lowered
