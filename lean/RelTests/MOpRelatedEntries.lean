import NoCompiler.Generic.Rel.Entries
import NoCompiler.Armv7em.Rel.Main

namespace RelTests.MOpRelatedEntries

open NoCompiler NoCompiler.Rel NoCompiler.Generic.Rel

private def cert : Cert where
  outs := [⟨0, by decide⟩]
  zone := 0

private def shared : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 13, 14]

private def overwrite : Armv7em.Code := ⟨0x1000, #[0x2007, 0x4770]⟩
private def preserve : Armv7em.Code := ⟨0x1000, #[0xbf00, 0x4770]⟩
private def dom : Armv7em.Dom32 := [(0x1000, 4)]

private def checkEntries (c : Armv7em.Code) (regs : List Nat) : Bool :=
  checkRelated (Armv7em.Rel.isa .base) (decArithWith (refutesT cert.table cert.search))
    Armv7em.Rel.keepRegs c dom 0x1000 c dom 0x1000 cert regs

example : checkEntries overwrite shared = true := by decide +kernel
example : checkEntries preserve shared = false := by decide +kernel
example : checkEntries preserve (0 :: shared) = true := by decide +kernel

example :
    (relatedRightEntry { cert with entryMemR := 1 } shared 0x1000).mem = .mvar 1 := rfl

private def resultEquality : Tm :=
  .br .beq (.var 0) (.hv true 0)

private def extendResult (_left _right : Side) (path : Path) : Path :=
  (resultEquality, true) :: path

private theorem extendResult_sound (ρ : Env) (left right : Side) (path : Path)
    (hentry : ρ.h true 0 = ρ.w 0) (hp : path.Holds ρ) :
    (extendResult left right path).Holds ρ := by
  intro fact hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp [resultEquality, Tm.B, Tm.eval, evalBr, hentry]
  · exact hp fact hmem

example :
    checkRelatedUsing (Armv7em.Rel.isa .base) (decArithWith (refutesT cert.table cert.search))
      extendResult Armv7em.Rel.keepRegs preserve dom 0x1000 preserve dom 0x1000 cert shared =
      true := by decide +kernel

private def loadCode : Armv7em.Code :=
  ⟨0x1000, #[0x2100, 0x6808, 0x4770]⟩

private def loadDom : Armv7em.Dom32 := [(0x1000, 6)]

private def splitCert : Cert := { cert with entryMemR := 1 }

private def readWord (memory : Nat) : Tm := .ld .lwu (.mvar memory) (.lit 0)

private def extendMemory (_left _right : Side) (path : Path) : Path :=
  (.br .beq (readWord 0) (readWord 1), true) :: path

private theorem extendMemory_sound (ρ : Env) (left right : Side) (path : Path)
    (hentry : (readWord 0).W ρ = (readWord 1).W ρ) (hp : path.Holds ρ) :
    (extendMemory left right path).Holds ρ := by
  intro fact hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · change evalBr .beq ((readWord 0).W ρ) ((readWord 1).W ρ) = true
    simp [evalBr, hentry]
  · exact hp fact hmem

example :
    checkRelated (Armv7em.Rel.isa .base) (decArithWith (refutesT splitCert.table splitCert.search))
      Armv7em.Rel.keepRegs loadCode loadDom 0x1000 loadCode loadDom 0x1000 splitCert shared =
      false := by decide +kernel

example :
    checkRelatedUsing (Armv7em.Rel.isa .base) (decArithWith (refutesT splitCert.table splitCert.search))
      extendMemory Armv7em.Rel.keepRegs loadCode loadDom 0x1000 loadCode loadDom 0x1000 splitCert shared =
      true := by decide +kernel

#print axioms NoCompiler.Generic.Rel.checkRelatedUsing_sound
#print axioms NoCompiler.Generic.Rel.checkRelated_sound
#print axioms NoCompiler.Generic.Rel.regionRefines_of_checkRelated

end RelTests.MOpRelatedEntries
