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

#print axioms NoCompiler.Generic.Rel.checkRelated_sound

end RelTests.MOpRelatedEntries
