import NoCompiler.Armv7em.Rel.Main

namespace RelTests.Armv7emRelFlow
open NoCompiler NoCompiler.Armv7em
open NoCompiler.Armv7em.Rel

private def symbolic (p : Word) : NoCompiler.Rel.Side :=
  { pc := some p, regs := fun r => .var r, mem := .mvar 0 }

example : nopViaLowering .base 2 (symbolic 0xfffffffe) =
    .next (setIT { symbolic 0xfffffffe with pc := some 0 } 0) := rfl

example : nopViaLowering .withDsp 4 (symbolic 0xfffffffe) =
    .next (setIT { symbolic 0xfffffffe with pc := some 2 } 0) := rfl

example (prof : Profile) (σ : NoCompiler.Rel.Side) (pc : Word) (width : Nat)
    (hp : σ.pc = some pc) :
    nopViaLowering prof width σ =
      .next (setIT { σ with pc := some ((pc.truncate 32 + BitVec.ofNat 32 width).zeroExtend 64) }
        (if ((itOf σ).toNat &&& 0xF) != 0 then State.itAdvance (itOf σ) else itOf σ)) := by
  cases prof <;>
    simp only [nopViaLowering, Generic.Rel.sym, Lower.isa, Lower.lowerFor, Instr.feature,
      Profile.allowsFeature, ↓reduceIte, Lower.lower, Lower.fallthrough,
      Generic.Rel.Symbolic.run, symbolicFlow, flowStep, hp, Option.map_some, itOf,
      Generic.Rel.Result.finish] <;> rfl

#print axioms NoCompiler.Armv7em.Rel.check_sound
#print axioms NoCompiler.Armv7em.Rel.sym_sound
end RelTests.Armv7emRelFlow
