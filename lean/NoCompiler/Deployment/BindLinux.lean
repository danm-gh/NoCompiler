import NoCompiler.Deployment.BindA64
import NoCompiler.Deployment.BindThumb
import NoCompiler.Deployment.BindRV64C
import NoCompiler.Deployment.LinuxA64

/-!
# The code-image binding under the Linux loader model (`ET_EXEC`, load base 0)

`linuxCheck elf cb`: every code byte is an executable byte of the Linux model's `Elf` with the same
value. Then the bytes are in `Linux.memory elf input layout` (and executable in the AArch64
`LinuxA64.memory`), for every input and layout: the same `InMem`/`ExecMem` the ELF-image binding
gives under `Holds`, so each ISA's `Loaded` follows from one lemma per ISA (`rvBytes_loaded`,
`a64Bytes_loaded`, `thumbBytes_loaded`, `rvcBytes_loaded`) whichever loader description is used.
This is `codeCheck` for any instruction width.
-/
namespace NoCompiler.Deployment.Image
open NoCompiler

/-- Every code byte is an executable byte of the Linux model's image, with the same value. -/
def linuxCheck (elf : Elf) (cb : CodeBytes) : Bool :=
  (List.range cb.bytes.size).all fun i =>
    elf.executable (BitVec.ofNat 64 (cb.base + i)) &&
      elf.byte (BitVec.ofNat 64 (cb.base + i)) == some (cb.bytes[i]?.getD 0).toBitVec

theorem linuxCheck_byte {elf : Elf} {cb : CodeBytes} (ok : linuxCheck elf cb = true) {i : Nat}
    (hi : i < cb.bytes.size) :
    elf.executable (BitVec.ofNat 64 (cb.base + i)) = true ∧
      elf.byte (BitVec.ofNat 64 (cb.base + i)) = some cb.bytes[i].toBitVec := by
  have := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1, by rw [this.2, Array.getElem?_eq_getElem hi, Option.getD_some]⟩

/-- **The code bytes are in the Linux model's memory** (load base 0). -/
theorem linuxCheck_inMem {elf : Elf} {cb : CodeBytes} (ok : linuxCheck elf cb = true)
    (input : Linux.Input) (layout : Linux.Layout) : InMem cb 0 (Linux.memory elf input layout) := by
  intro i hi
  have ⟨_, b⟩ := linuxCheck_byte ok hi
  simp only [Nat.zero_add, Linux.memory, Elf.overlay, b, Option.getD_some]

/-- … and executable in the AArch64 Linux memory. -/
theorem linuxCheck_execMem {elf : Elf} {cb : CodeBytes} (ok : linuxCheck elf cb = true)
    (input : Linux.Input) (layout : Linux.Layout) : ExecMem cb 0 (LinuxA64.memory elf input layout) := by
  intro i hi
  have ⟨e, _⟩ := linuxCheck_byte ok hi
  rw [Nat.zero_add]
  exact LinuxA64.canExecByte e

theorem view_linuxA64 (elf : Elf) (input : Linux.Input) (layout : Linux.Layout) :
    A64.Rel.view (LinuxA64.memory elf input layout) = Linux.memory elf input layout := by
  funext a
  simp [A64.Rel.view, LinuxA64.memory, Arm64.Memory.ofFn, Arm64.Memory.read8]

/-- RV64 under the Linux model. -/
theorem rvLinux_loaded {elf : Elf} {c : Code} (ok : linuxCheck elf (rvBytes c.base.toNat c) = true)
    (input : Linux.Input) (layout : Linux.Layout) : c.Loaded (Linux.memory elf input layout) :=
  rvBytes_loaded (linuxCheck_inMem ok input layout) (by simp)

/-- AArch64 under the Linux model. -/
theorem a64Linux_loaded {elf : Elf} {c : Code} (ok : linuxCheck elf (rvBytes c.base.toNat c) = true)
    (al : aligned c.base 4) (input : Linux.Input) (layout : Linux.Layout) :
    c.LoadedA (LinuxA64.memory elf input layout) :=
  a64Bytes_loaded (by rw [view_linuxA64]; exact linuxCheck_inMem ok input layout)
    (linuxCheck_execMem ok input layout) al (by simp)

end NoCompiler.Deployment.Image
