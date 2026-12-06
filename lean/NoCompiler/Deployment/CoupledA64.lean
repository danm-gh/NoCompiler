import NoCompiler.Deployment.Coupled
import NoCompiler.Deployment.LinuxA64

/-!
# Coupled Linux `execve` handoffs on AArch64 (L4 entry; Deployment/Coupled.lean for the layout part)

The AArch64 handoff (`LinuxA64.initial`) also fixes the integer registers, NZCV, `TPIDR_EL0` and
the status, takes the rest of the machine state from the choice, and maps each byte with the page
permissions of the ELF, the stack and the platform mappings (`bytePerm`). Coupled choices have
coupled layouts (`LayoutCoupled`) and the same machine state. `coupled_initial_a64`: the two initial
states are equal except `pc` (each ELF's entry) and memory; the bytes agree as on RV64 (wherever
the ELF images agree, except differing auxv value words), and the permissions agree wherever the
two ELFs give the same page permissions.
-/
namespace NoCompiler.Deployment.Linux
open NoCompiler

/-- Coupled inputs and choices of two AArch64 handoffs. -/
structure CoupledA64 (inL inR : Input) (cL cR : LinuxA64.Choice) : Prop
    extends LayoutCoupled inL inR cL.toLayout cR.toLayout where
  machineState : cL.machineState = cR.machineState

theorem bytePerm_coupled {elfL elfR : Elf} {inL inR : Input} {lL lR : Layout}
    (h : LayoutCoupled inL inR lL lR) {x : Word} (hr : elfL.readable x = elfR.readable x)
    (hw : elfL.writable x = elfR.writable x) (hx : elfL.executable x = elfR.executable x) :
    LinuxA64.bytePerm elfL lL x = LinuxA64.bytePerm elfR lR x := by
  unfold LinuxA64.bytePerm pageRead pageWrite pageExec stackContains Layout.mappingAt
  rw [h.stackLo, h.stackHi, h.mappings, hr, hw, hx]

/-- **L4 entry (AArch64)**: coupled handoffs start in states equal except `pc` and memory; `pc` is
    each ELF's entry; the bytes agree wherever the ELF images agree, except differing auxv value
    words; the permissions agree wherever the ELFs' page permissions agree. -/
theorem coupled_initial_a64 {elfL elfR : Elf} {inL inR : Input} {cL cR : LinuxA64.Choice}
    (h : CoupledA64 inL inR cL cR) :
    (∀ m, { LinuxA64.initial elfL inL cL with pc := 0, mem := m } =
      { LinuxA64.initial elfR inR cR with pc := 0, mem := m }) ∧
    (LinuxA64.initial elfL inL cL).pc = elfL.entry ∧
    (LinuxA64.initial elfR inR cR).pc = elfR.entry ∧
    (∀ x, elfL.byte x = elfR.byte x → ¬ AuxValueWord inL cL.toLayout cR.toLayout x →
      (LinuxA64.initial elfL inL cL).mem.read8 x = (LinuxA64.initial elfR inR cR).mem.read8 x) ∧
    (∀ x, elfL.readable x = elfR.readable x → elfL.writable x = elfR.writable x →
      elfL.executable x = elfR.executable x →
      (LinuxA64.initial elfL inL cL).mem.rawPerm x = (LinuxA64.initial elfR inR cR).mem.rawPerm x) := by
  refine ⟨fun m => ?_, rfl, rfl, fun x hb hx => ?_, fun x hr hw he => ?_⟩
  · simp only [LinuxA64.initial, h.machineState, h.sp]
  · simp only [LinuxA64.initial, LinuxA64.memory, Arm64.Memory.ofFn, Arm64.Memory.read8]
    exact memory_coupled h.toLayoutCoupled hb hx
  · simp only [LinuxA64.initial, LinuxA64.memory, Arm64.Memory.ofFn, Arm64.Memory.rawPerm]
    exact bytePerm_coupled h.toLayoutCoupled hr hw he

end NoCompiler.Deployment.Linux
