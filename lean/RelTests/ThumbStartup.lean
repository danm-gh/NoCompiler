import RelTests.DeploymentElf
import NoCompiler.Deployment.ThumbStartup
import NoCompiler.Deployment.ThumbFlash

set_option maxRecDepth 32000

namespace NoCompiler.Deployment.ThumbReset.Fixture

open Armv7em

def bytes : ByteArray := deployment_elf "thumb-reset.elf"

def img : Image.Image :=
  (Image.parse bytes).getD ⟨ByteArray.empty, .elf32, .exec, 0, 0, []⟩

def board : Board := ⟨0x08000000, 0x20000000, 0x20004000⟩

def seed : Armv7em.State :=
  ⟨fun _ => 0, 0, false, false, false, false, false, 0, fun _ => 0, false⟩

def bootBody : Dom32 := [(0x08000008, 4)]
def leafBody : Dom32 := [(0x0800000e, 2)]
def leaf : Armv7em.Code := ⟨0x0800000e, #[0x4770]⟩

theorem legal : (target board img).legal bytes seed := by
  change Image.parse bytes = some img ∧ check board img = true
  exact ⟨rfl, by decide +kernel⟩

theorem bound : Image.thumbBind img 0x0800000e leaf = true := by decide +kernel

/-- The actual vector pair reaches the leaf and supplies its AAPCS32 entry. -/
theorem reaches_leaf :
    ∃ s, CallHandoff Profile.base bootBody leafBody (initial board img seed) leaf.base leaf s ∧
      leaf.Loaded s.mem := by
  obtain ⟨s, handoff⟩ := directCallHandoff (prof := Profile.base) (c := leaf)
    (bootBody := bootBody) (body := leafBody) (callee := leaf.base)
    (raw := .wide 0xf000 0xf801) (imm := 2) (seed := seed)
    legal.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨s, handoff, handoff.codePreserved (loaded legal bound rfl)⟩

def flashBoard : ThumbFlash.Board :=
  ⟨board, 0x08000000, 0x08010000, 0x20000000, 0x20004000, 256⟩

theorem coldChecked : ThumbFlash.check flashBoard img = true := by decide +kernel

/-- The Flash image contains the initializer at its LMA, and SRAM still holds
the power-on bytes at both the .data and .bss virtual addresses. -/
theorem coldMemory (powerOn : Addr32 → Armv7em.Byte) :
    Armv7em.read32 (ThumbFlash.memory img seed.mem) 0x08000010 = 0x12345678 ∧
    (∀ a : Addr32, 0x20000000 ≤ a.toNat → a.toNat < 0x20004000 →
      ThumbFlash.memory img powerOn a = powerOn a) := by
  exact ⟨by decide +kernel, fun _ lo hi =>
    ThumbFlash.memory_in_sram (ThumbFlash.layout_of_check coldChecked) powerOn lo hi⟩

theorem cold_reaches_leaf :
    ∃ s, CallHandoff Profile.base bootBody leafBody
      (ThumbFlash.initial flashBoard img seed) leaf.base leaf s ∧ leaf.Loaded s.mem := by
  obtain ⟨s, handoff⟩ := callHandoffOfBL (prof := Profile.base) (c := leaf)
    (bootBody := bootBody) (body := leafBody) (callee := leaf.base)
    (boot := ThumbFlash.initial flashBoard img seed) (raw := .wide 0xf000 0xf801) (imm := 2)
    ⟨by decide +kernel, rfl⟩ rfl (ThumbFlash.stack_aligned coldChecked)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨s, handoff, handoff.codePreserved
    (ThumbFlash.loaded (ThumbFlash.layout_of_check coldChecked) bound rfl)⟩

end NoCompiler.Deployment.ThumbReset.Fixture
