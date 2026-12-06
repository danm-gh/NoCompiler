import NoCompiler.Deployment.CoupledA64
import RelTests.Coupled

/-! Coupled `execve` handoffs on AArch64 (`Deployment.CoupledA64`) on the AArch64 deployment
fixtures (code at 0x100078 and 0x180078), the same input and layout as `RelTests.Coupled`, auxv from
each ELF. Checked by the kernel: the choices are coupled; the AT_ENTRY value word differs; argv
and the page permissions of the stack agree, the code page's permission differs (0x180000 is
executable only on the right); a different machine state is not coupled. -/
set_option maxRecDepth 100000

namespace RelTests.CoupledA64
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.Fixtures
open RelTests.Coupled (base auxOf)

def aL : LinuxA64.Choice := ⟨{ base with auxiliary := auxOf armLeft }, {}⟩
def aR : LinuxA64.Choice := ⟨{ base with auxiliary := auxOf armRight }, {}⟩

theorem fields : ∀ c ∈ [aL, aR], c.stackLo = 0x700000 ∧ c.stackHi = 0x701000 ∧ c.sp = 0x700100 ∧
    c.strings = 0x700400 ∧ c.random = 0x700380 ∧ c.slack = (fun _ => 0) ∧ c.mappings = [] ∧
    c.machineState = {} := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem coupled : Linux.CoupledA64 sample sample aL aR :=
  have l := fields aL (by simp)
  have r := fields aR (by simp)
  { input := rfl
    machineState := l.2.2.2.2.2.2.2.trans r.2.2.2.2.2.2.2.symm
    stackLo := l.1.trans r.1.symm
    stackHi := l.2.1.trans r.2.1.symm
    sp := l.2.2.1.trans r.2.2.1.symm
    strings := l.2.2.2.1.trans r.2.2.2.1.symm
    random := l.2.2.2.2.1.trans r.2.2.2.2.1.symm
    slack := l.2.2.2.2.2.1.trans r.2.2.2.2.2.1.symm
    mappings := l.2.2.2.2.2.2.1.trans r.2.2.2.2.2.2.1.symm
    auxTags := by decide +kernel
    auxValues := by decide +kernel }

example := Linux.coupled_initial_a64 (elfL := armLeft) (elfR := armRight) coupled

-- The AT_ENTRY value word (auxBase + 16·7 + 8, byte 2) differs; argv agrees.
example : (LinuxA64.initial armLeft sample aL).mem.read8 (0x700100 + 8 + 32 + 16 * 7 + 8 + 2) = 0x10 := by
  decide +kernel
example : (LinuxA64.initial armRight sample aR).mem.read8 (0x700100 + 8 + 32 + 16 * 7 + 8 + 2) = 0x18 := by
  decide +kernel
example : (LinuxA64.initial armLeft sample aL).mem.read8 0x700400 =
    (LinuxA64.initial armRight sample aR).mem.read8 0x700400 := by decide +kernel
-- Permissions: the stack agrees; 0x180078 is code only in the right file.
example : ((LinuxA64.initial armLeft sample aL).mem.rawPerm 0x700400).map (fun p => (p.r, p.w, p.x)) =
    some (true, true, false) := by decide +kernel
example : ((LinuxA64.initial armRight sample aR).mem.rawPerm 0x700400).map (fun p => (p.r, p.w, p.x)) =
    some (true, true, false) := by decide +kernel
example : ((LinuxA64.initial armLeft sample aL).mem.rawPerm 0x180078).isSome = false := by
  decide +kernel
example : ((LinuxA64.initial armRight sample aR).mem.rawPerm 0x180078).map Arm64.Perm.x = some true := by
  decide +kernel

/-- A different machine state (a nonzero `fpsr`) is not coupled. -/
example : ¬ Linux.CoupledA64 sample sample aL { aR with machineState := { fpsr := 1 } } := fun h => by
  have := congrArg Arm64.State.fpsr ((fields aL (by simp)).2.2.2.2.2.2.2.symm.trans h.machineState)
  exact absurd this (by decide)

#print axioms Linux.coupled_initial_a64

end RelTests.CoupledA64
