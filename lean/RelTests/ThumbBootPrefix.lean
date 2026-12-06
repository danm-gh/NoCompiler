import RelTests.DeploymentElf
import NoCompiler.Deployment.ThumbBootPrefix
import NoCompiler.Deployment.ThumbFlash

set_option maxRecDepth 32000

namespace NoCompiler.Deployment.ThumbBootPrefix.Fixture

open Armv7em

def bytes : ByteArray := deployment_elf "thumb-init.elf"

def img : Image.Image :=
  (Image.parse bytes).getD ⟨ByteArray.empty, .elf32, .exec, 0, 0, []⟩

def board : ThumbFlash.Board :=
  ⟨⟨0x08000000, 0x20000000, 0x20004000⟩, 0x08000000, 0x08010000, 0x20000000, 0x20004000, 256⟩

def seed : Armv7em.State :=
  ⟨fun _ => 0, 0, false, false, false, false, false, 0, fun _ => 0xa5, false⟩

def boot : Armv7em.State := ThumbFlash.initial board img seed

def code : Armv7em.Code :=
  ⟨0x08000008, #[0x4804, 0x4905, 0x6802, 0x600a, 0x2200, 0x604a, 0xf000, 0xf801,
    0xe7fe, 0x4770]⟩

def bootBody : Dom32 := [(0x08000008, 16)]
def leafBody : Dom32 := [(0x0800001a, 2)]

def perm : Perm32 := ⟨[⟨0x0800001c, 12⟩], [⟨0x20000000, 8⟩]⟩

def replay : Option Armv7em.State := run Profile.base code perm bootBody 7 boot
def out : Armv7em.State := replay.getD boot

theorem replay_ok : replay = some out := by
  have accepted : replay.isSome = true := by decide +kernel
  unfold out
  cases h : replay with
  | none => simp [h] at accepted
  | some _ => rfl

theorem protectedCode : Armv7em.Protected code perm := by
  intro a hwrite hcode
  obtain ⟨r, hr, hmem⟩ := hwrite
  have eq : r = (⟨0x20000000, 8⟩ : Region32) := by simpa [perm] using hr
  subst r
  simp only [Shared.Region.mem] at hmem
  change (a - 0x08000008#32).toNat < 20 at hcode
  bv_omega

theorem hw_run : Armv7em.HwRun Profile.base bootBody boot out ∧ code.Loaded out.mem := by
  have checked : ThumbFlash.check board img = true := by decide +kernel
  have bound : Image.thumbBind img 0x08000008 code = true := by decide +kernel
  exact (sound replay_ok).2 protectedCode
    (ThumbFlash.loaded (ThumbFlash.layout_of_check checked) bound rfl)

theorem initialized :
    Armv7em.read32 out.mem 0x20000000 = 0x12345678 ∧
    Armv7em.read32 out.mem 0x20000004 = 0 := by decide +kernel

theorem leaf_entry : Armv7em.Entry leafBody 0x0800001a out :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end NoCompiler.Deployment.ThumbBootPrefix.Fixture
