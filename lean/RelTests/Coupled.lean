import NoCompiler.Deployment.Coupled
import RelTests.DeploymentFixtures

/-! Coupled `execve` handoffs (`Deployment.Coupled`, L4) on the RV64 deployment fixtures: the left
ELF (code at 0x100078) and the right ELF (code at 0x180078) started with the same input and the
same layout, their auxiliary vectors built from each ELF (`requiredAux`: AT_PHDR, AT_ENTRY differ).
Checked by the kernel: the choices are coupled; the initial memories really differ in the AT_ENTRY
value word (so `AuxValueWord` cannot be dropped) and agree on a byte of `argv`; non-coupled choices
(another argv, other random bytes, another `sp`, an auxv value differing at a tag the ELF does not
determine) are rejected. -/
set_option maxRecDepth 100000

namespace RelTests.Coupled
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.Fixtures

/-- The layout both processes get (DeploymentFixtures.lowerStack without its auxv). -/
def base : Linux.Layout := ⟨0x700000, 0x701000, 0x700100, 0x700400, 0x700380, [], fun _ => 0, []⟩
def auxOf (elf : Elf) : List (Word × Word) := [(16, 0), (17, 100)] ++ Linux.requiredAux elf base

def cL : LinuxRV64.Choice := ⟨{ base with auxiliary := auxOf rvLeft }, fun _ => 0⟩
def cR : LinuxRV64.Choice := ⟨{ base with auxiliary := auxOf rvRight }, fun _ => 0⟩

-- Each field against its value (comparing `cL.f` with `cR.f` directly makes the kernel unfold
-- the two parsed ELFs).
theorem lo : ∀ c ∈ [cL, cR], c.stackLo = 0x700000 ∧ c.stackHi = 0x701000 ∧ c.sp = 0x700100 ∧
    c.strings = 0x700400 ∧ c.random = 0x700380 ∧ c.slack = (fun _ => 0) ∧ c.mappings = [] ∧
    c.registers = (fun _ => 0) := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem coupled : Linux.Coupled sample sample cL cR :=
  have l := lo cL (by simp)
  have r := lo cR (by simp)
  { input := rfl
    registers := l.2.2.2.2.2.2.2.trans r.2.2.2.2.2.2.2.symm
    stackLo := l.1.trans r.1.symm
    stackHi := l.2.1.trans r.2.1.symm
    sp := l.2.2.1.trans r.2.2.1.symm
    strings := l.2.2.2.1.trans r.2.2.2.1.symm
    random := l.2.2.2.2.1.trans r.2.2.2.2.1.symm
    slack := l.2.2.2.2.2.1.trans r.2.2.2.2.2.1.symm
    mappings := l.2.2.2.2.2.2.1.trans r.2.2.2.2.2.2.1.symm
    auxTags := by decide +kernel
    auxValues := by decide +kernel }

/-- The L4 entry pair: equal registers, each at its entry, memories agreeing off the images and
    the differing auxv value words. -/
example := Linux.coupled_initial (elfL := rvLeft) (elfR := rvRight) coupled

-- argv, NULL, envp (empty), NULL: 32 bytes above argc. AT_ENTRY is the 8th auxv entry (after two
-- platform entries and AT_PHDR … AT_BASE); its value word starts at auxBase + 16·7 + 8. The entries differ (0x100078, 0x180078) in byte 2.
example : Linux.auxBase sample cL.toLayout = 0x700100 + 8 + 32 := by decide +kernel
example : (LinuxRV64.initial rvLeft sample cL).mem (0x700100 + 8 + 32 + 16 * 7 + 8 + 2) = 0x10 := by
  decide +kernel
example : (LinuxRV64.initial rvRight sample cR).mem (0x700100 + 8 + 32 + 16 * 7 + 8 + 2) = 0x18 := by
  decide +kernel
-- … and agree on argv[0]'s byte (`p` at the string area).
example : (LinuxRV64.initial rvLeft sample cL).mem 0x700400 =
    (LinuxRV64.initial rvRight sample cR).mem 0x700400 := by decide +kernel

/-! Not coupled. -/

example : ¬ Linux.Coupled sample ⟨[[113],[97]],[],42⟩ cL cR := fun h => by
  have := h.input; simp [sample] at this
example : ¬ Linux.Coupled sample ⟨[[112],[97]],[],43⟩ cL cR := fun h => by
  have := h.input; simp [sample] at this
example : ¬ Linux.Coupled sample sample cL { cR with sp := 0x700200 } := fun h => by
  have := (lo cL (by simp)).2.2.1.symm.trans h.sp
  revert this
  decide +kernel
/-- AT_PAGESZ (6) is not determined by the ELF: a different value is not coupled. -/
def cPage : LinuxRV64.Choice :=
  { cR with auxiliary := cR.auxiliary.map fun p => if p.1 = 6 then (6, 0x4000) else p }
example : ¬ Linux.Coupled sample sample cL cPage := fun h => by
  have := h.auxValues
  revert this
  decide +kernel

#print axioms Linux.coupled_initial
#print axioms Linux.auxValueWord_tag

end RelTests.Coupled
