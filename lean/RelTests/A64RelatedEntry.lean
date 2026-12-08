import NoCompiler.ISA.AArch64.Rel.Main

namespace RelTests.A64RelatedEntry
open NoCompiler NoCompiler.Rel NoCompiler.A64.Rel

private def overwrite : Code := ⟨0x1000, #[0xd2800020, 0xd65f03c0]⟩
private def leave : Code := ⟨0x1000, #[0xd65f03c0]⟩
private def cert : Cert := { outs := [0], zone := 0 }
private def shared : List Nat := 30 :: A64.preservedRegs.map (·.val)

-- The inputs may disagree on x0. Writing a common constant makes the returns agree.
example : checkRelatedV overwrite [(0x1000, 8)] 0x1000 overwrite [(0x1000, 8)] 0x1000
    cert shared = true := by decide +kernel

example : checkRelatedV leave [(0x1000, 4)] 0x1000 leave [(0x1000, 4)] 0x1000
    cert shared = false := by decide +kernel

end RelTests.A64RelatedEntry
