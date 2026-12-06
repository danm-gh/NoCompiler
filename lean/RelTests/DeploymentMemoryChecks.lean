import RelTests.DeploymentMemoryCopyCertificates

namespace NoCompiler.Deployment.Fixtures.Memory

section
set_option maxRecDepth 32000

private def binds (page : PageRules) (machine : Nat) (bytes : ByteArray) (c : Code) : Bool :=
  match parseElfWith page machine bytes with
  | some elf => (elf.entry == c.base) && codeCheck elf c
  | none => false

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-sum-left.elf") rvSumL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-sum-right.elf") rvSumR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-sum-left.elf") armSumL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-sum-right.elf") armSumR = true := by decide +kernel

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-copy-left.elf") rvCopyL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-copy-right.elf") rvCopyR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-copy-left.elf") armCopyL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-copy-right.elf") armCopyR = true := by decide +kernel

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-memcpy-left.elf") rvMemcpyL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-memcpy-right.elf") rvMemcpyR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-memcpy-left.elf") armMemcpyL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-memcpy-right.elf") armMemcpyR = true := by
  decide +kernel

end

theorem rvSumChecked :
    Rel.PartialEquiv rvSumL (body rvSumL) leftBase rvSumR (body rvSumR) rightBase
      rvSumCert.Pre rvSumCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armSumChecked :
    A64.Rel.PartialEquiv armSumL (body armSumL) leftBase armSumR (body armSumR) rightBase
      (A64.Rel.Pre armSumCert) (A64.Rel.obsOf armSumCert) :=
  A64.Rel.check_sound (by decide +kernel)

theorem rvCopyChecked :
    Rel.PartialEquiv rvCopyL (body rvCopyL) leftBase rvCopyR (body rvCopyR) rightBase
      rvCopyCert.Pre rvCopyCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armCopyChecked :
    A64.Rel.PartialEquiv armCopyL (body armCopyL) leftBase armCopyR (body armCopyR) rightBase
      (A64.Rel.Pre armCopyCert) (A64.Rel.obsOf armCopyCert) :=
  A64.Rel.check_sound (by decide +kernel)

-- Semantic negative: the RV64 candidate writes to a different destination.
example : Rel.check rvCopyL (body rvCopyL) leftBase
    { rvCopyR with words := rvCopyR.words.set! 1 0x00d53423 }
    (body rvCopyR) rightBase rvCopyCert = false := by decide +kernel

-- Semantic negative: the AArch64 candidate writes to a different destination.
example : A64.Rel.check armCopyL (body armCopyL) leftBase
    { armCopyR with words := armCopyR.words.set! 1 0xf9000403 }
    (body armCopyR) rightBase armCopyCert = false := by decide +kernel

/-- The independent input windows represent the same logical sum array.
    This premise can be reused at every load offset of either implementation. -/
theorem sumArrayInputs {left right : Word → Byte} {baseL baseR : Word} {xs : List Word}
    (data : arr64 left baseL xs) (same : BytesAgree left right baseL baseR (8 * xs.length)) :
    arr64 right baseR xs := by
  intro i hi
  rw [← data i hi]
  exact congrArg (BitVec.ofNat 64) (same.readLE_at (offset := 8*i) (width := 8) (by omega)).symm

end NoCompiler.Deployment.Fixtures.Memory
