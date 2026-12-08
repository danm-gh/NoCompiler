import NoCompiler.ISA.AArch64.Lower.AccessFlow

namespace TypedTests.A64LoweringAccessFlow

open NoCompiler.A64

private def indexed : Arm64.AddrMode := .RegOffset (.gpr 1) (.gpr 2) .SXTW 2

example :
    Lower.checkAccess (.ldr .W64 .W32 true (.gpr 0) indexed)
      0x1000 false (Lower.accessSize .W32 true) indexed = true := by decide +kernel

example :
    Lower.checkAccess (.str .X64 (.gpr 0) (.PostIndex .sp 8))
      0x1000 true (Lower.accessSize .X64) (.PostIndex .sp 8) = true := by decide +kernel

-- A narrower range or the opposite access direction cannot justify the lowered operation.
example :
    Lower.checkAccess (.ldr .W64 .W32 true (.gpr 0) indexed)
      0x1000 false (Lower.accessSize .H16 true) indexed = false := by decide +kernel

example :
    Lower.checkAccess (.str .X64 (.gpr 0) (.Offset .sp 8))
      0x1000 false (Lower.accessSize .X64) (.Offset .sp 8) = false := by decide +kernel

#print axioms Lower.checkAccess_sound

end TypedTests.A64LoweringAccessFlow
