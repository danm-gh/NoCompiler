import NoCompiler.Deployment.InPlace
import NoCompiler.Deployment.L2

/-! In-place replacement (`Deployment.InPlace`) on the `verify --in-place` fixtures
(examples/deploy/inplace_*.s): add3 in the 16-byte slot [0x100080, 0x100090), then unchanged code
(`twice`) and data (`k`). Checked by the kernel: the replacement is the same file outside the slot,
and its coupled handoffs (`coupled_inplace`) start with memories equal outside the slot; the files
changing `k`, `twice`, or the entry are not the same outside the slot, and a slot that leaves out
a changed byte is rejected. -/
set_option maxRecDepth 100000

namespace RelTests.InPlace
open NoCompiler NoCompiler.Deployment

def parse (b : ByteArray) : Elf := (parseElf 243 b).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩

def eL : Elf := parse (elf_file "../../examples/deploy/rv64-inplace_l.elf")
def eR : Elf := parse (elf_file "../../examples/deploy/rv64-inplace_r.elf")
def eRodata : Elf := parse (elf_file "../../examples/deploy/rv64-inplace_rodata.elf")
def eCode : Elf := parse (elf_file "../../examples/deploy/rv64-inplace_code.elf")
def eEntry : Elf := parse (elf_file "../../examples/deploy/rv64-inplace_entry.elf")

theorem same : eL.sameOutside eR 0x100080 0x100090 = true := by decide +kernel

example : eL.sameOutside eRodata 0x100080 0x100090 = false := by decide +kernel
example : eL.sameOutside eCode 0x100080 0x100090 = false := by decide +kernel
example : eL.sameOutside eEntry 0x100080 0x100090 = false := by decide +kernel
-- the replacement writes 0x100080 … 0x10008b: a slot ending at 0x100088 misses a changed byte
example : eL.sameOutside eR 0x100080 0x100088 = false := by decide +kernel

/-! Coupled handoffs of the two files (the layout of `RelTests.Coupled`, auxv from the ELF). -/

def base : Linux.Layout := ⟨0x700000, 0x701000, 0x700100, 0x700400, 0x700380, [], fun _ => 0, []⟩
def choice (e : Elf) : LinuxRV64.Choice :=
  ⟨{ base with auxiliary := [(16, 0), (17, 100)] ++ Linux.requiredAux e base }, fun _ => 0⟩
def input : Linux.Input := ⟨[[112], [97]], [], 42⟩

theorem fields : ∀ c ∈ [choice eL, choice eR], c.stackLo = 0x700000 ∧ c.stackHi = 0x701000 ∧
    c.sp = 0x700100 ∧ c.strings = 0x700400 ∧ c.random = 0x700380 ∧ c.slack = (fun _ => 0) ∧
    c.mappings = [] ∧ c.registers = (fun _ => 0) := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux : (choice eL).auxiliary = (choice eR).auxiliary := by decide +kernel

theorem coupled : Linux.Coupled input input (choice eL) (choice eR) :=
  have l := fields (choice eL) (by simp)
  have r := fields (choice eR) (by simp)
  { input := rfl
    registers := l.2.2.2.2.2.2.2.trans r.2.2.2.2.2.2.2.symm
    stackLo := l.1.trans r.1.symm
    stackHi := l.2.1.trans r.2.1.symm
    sp := l.2.2.1.trans r.2.2.1.symm
    strings := l.2.2.2.1.trans r.2.2.2.1.symm
    random := l.2.2.2.2.1.trans r.2.2.2.2.1.symm
    slack := l.2.2.2.2.2.1.trans r.2.2.2.2.2.1.symm
    mappings := l.2.2.2.2.2.2.1.trans r.2.2.2.2.2.2.1.symm
    auxTags := by rw [aux]
    auxValues := by intro j _ h; rw [aux] at h; exact absurd rfl h }

/-- The two processes start equal outside the slot. -/
example := Linux.coupled_inplace coupled same aux

-- … and do differ inside it (0x100080: `addi a0, a0, 3` against `addi a0, a0, 1`).
example : (LinuxRV64.initial eL input (choice eL)).mem 0x100082 ≠
    (LinuxRV64.initial eR input (choice eR)).mem 0x100082 := by decide +kernel

#print axioms Linux.coupled_inplace

end RelTests.InPlace

/-! AArch64 `ET_EXEC` (a64_inplace_*.s): the same slot, coupled handoffs (`coupled_inplace_a64`). -/
namespace RelTests.InPlaceA64
open NoCompiler NoCompiler.Deployment
open RelTests.InPlace (base input)

def parse (b : ByteArray) : Elf :=
  (parseElfWith LinuxA64.pageRules 183 b).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩

def eL : Elf := parse (elf_file "../../examples/deploy/a64-inplace_l.elf")
def eR : Elf := parse (elf_file "../../examples/deploy/a64-inplace_r.elf")
def eRodata : Elf := parse (elf_file "../../examples/deploy/a64-inplace_rodata.elf")

theorem same : eL.sameOutside eR 0x100080 0x100090 = true := by decide +kernel
example : eL.sameOutside eRodata 0x100080 0x100090 = false := by decide +kernel

def choice (e : Elf) : LinuxA64.Choice :=
  ⟨{ base with auxiliary := [(16, 0), (17, 100)] ++ Linux.requiredAux e base }, {}⟩

theorem fields : ∀ c ∈ [choice eL, choice eR], c.stackLo = 0x700000 ∧ c.stackHi = 0x701000 ∧
    c.sp = 0x700100 ∧ c.strings = 0x700400 ∧ c.random = 0x700380 ∧ c.slack = (fun _ => 0) ∧
    c.mappings = [] ∧ c.machineState = {} := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux : (choice eL).auxiliary = (choice eR).auxiliary := by decide +kernel

theorem coupled : Linux.CoupledA64 input input (choice eL) (choice eR) :=
  have l := fields (choice eL) (by simp)
  have r := fields (choice eR) (by simp)
  { input := rfl
    machineState := l.2.2.2.2.2.2.2.trans r.2.2.2.2.2.2.2.symm
    stackLo := l.1.trans r.1.symm
    stackHi := l.2.1.trans r.2.1.symm
    sp := l.2.2.1.trans r.2.2.1.symm
    strings := l.2.2.2.1.trans r.2.2.2.1.symm
    random := l.2.2.2.2.1.trans r.2.2.2.2.1.symm
    slack := l.2.2.2.2.2.1.trans r.2.2.2.2.2.1.symm
    mappings := l.2.2.2.2.2.2.1.trans r.2.2.2.2.2.2.1.symm
    auxTags := by rw [aux]
    auxValues := by intro j _ h; rw [aux] at h; exact absurd rfl h }

example := Linux.coupled_inplace_a64 coupled same aux

-- inside the slot the bytes differ (0x100081: `add x0, x0, #3` against `#1`)
example : (LinuxA64.initial eL input (choice eL)).mem.read8 0x100081 ≠
    (LinuxA64.initial eR input (choice eR)).mem.read8 0x100081 := by decide +kernel

#print axioms Linux.coupled_inplace_a64

end RelTests.InPlaceA64
