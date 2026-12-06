import NoCompiler.Crc.Arm64

/-! The CRC lemmas (NoCompiler/Crc) are kernel proofs: no `Lean.ofReduceBool`. -/

/-- info: 'NoCompiler.Crc.evalCrc32_eq_crcLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Crc.evalCrc32_eq_crcLE

/-- info: 'NoCompiler.Crc.crc32x_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Crc.crc32x_eq

/-- info: 'NoCompiler.Crc.crc32b_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Crc.crc32b_eq

/-- info: 'NoCompiler.Crc.crcByte_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Crc.crcByte_table

/-! Known answers: CRC-32("123456789") = 0xCBF43926, CRC-32C("123456789") = 0xE3069283. -/

def check9 : List (BitVec 8) := "123456789".toList.map fun c => BitVec.ofNat 8 c.toNat

example : ~~~ NoCompiler.Crc.crcBytes (~~~ 0#32) check9 = 0xCBF43926#32 := by decide +kernel

example : ~~~ (check9.foldl (NoCompiler.Crc.crcByteP NoCompiler.Crc.castagnoli) (~~~ 0#32)) =
    0xE3069283#32 := by decide +kernel
