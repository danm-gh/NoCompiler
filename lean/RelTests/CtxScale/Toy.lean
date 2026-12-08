import NoCompiler.Rel.Replacement.Context.Seg

/-!
A 32-bit toy ISA lowered to `Shared.MOp` (8 registers, 4-byte instructions), for the scaling
measurement of the segmented context table (`Rel/ReplaceCtxSeg`, RelTests/CtxScale/Gen*).
-/
namespace RelTests.CtxScale
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace

abbrev R := Fin 8
abbrev St := MState 32 R Unit
def I : OpSem 32 R Empty Unit := { opSem := fun x => x.elim }

inductive TI
  | addi (rd rs : R) (k : BitVec 32)
  | jmp (k : BitVec 32)
  | jr (rs : R)
  deriving DecidableEq

def nextPc : MOp 32 R Empty := .setPc (.bin .add .pc (.lit 4))

def lowerT : TI → List (MOp 32 R Empty)
  | .addi rd rs k => [.setReg rd (.bin .add (.reg rs) (.lit k)), nextPc]
  | .jmp k => [.setPc (.lit k)]
  | .jr rs => [.setPc (.reg rs)]

def toy : IsaLowering 32 where
  State := St
  Instr := TI
  R := R
  X := Empty
  A := Unit
  I := I
  view := id
  unview := id
  unview_view := fun _ => rfl
  exec i s := (MOp.run I (lowerT i) s).1.toOption
  InstrOk P i s := ∀ e ∈ (MOp.run I (lowerT i) s).2, e.allowedBy P
  handoff _ _ := none
  lower i := some (lowerT i)
  lower_exact i ops s h := by cases h; simp
  lower_access i ops s P h _ := by cases h; simp
  lower_sys i ops s h := by
    cases h
    cases i <;> simp only [lowerT, nextPc, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step, seqR,
      Nat.mod_one, ↓reduceIte] <;> (try split) <;> simp [Out.handoff]

instance : DecidableEq toy.Instr := inferInstanceAs (DecidableEq TI)

def regs : List R := List.finRange 8
def allAb : Ab R := (fun _ => true, fun _ => false)

/-- A segment's code: its instructions by index. -/
def codeOf (base : BitVec 32) (t : ITree TI) : BitVec 32 → Option TI := fun p =>
  let off := (p - base).toNat
  if off % 4 == 0 then t.get (off / 4) else none

end RelTests.CtxScale
