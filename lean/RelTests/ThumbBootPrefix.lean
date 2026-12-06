import RelTests.DeploymentElf
import NoCompiler.Deployment.ThumbBootPrefix
import NoCompiler.Deployment.ThumbFlash

set_option maxRecDepth 32000

namespace NoCompiler.Deployment.ThumbBootPrefix.Fixture

open Armv7em

def bytes : ByteArray := deployment_elf "thumb-init.elf"

def candidateBytes : ByteArray := deployment_elf "thumb-replacement.elf"

def imageOf (input : ByteArray) : Image.Image :=
  (Image.parse input).getD ⟨ByteArray.empty, .elf32, .exec, 0, 0, []⟩

def img : Image.Image := imageOf bytes

def board : ThumbFlash.Board :=
  ⟨⟨0x08000000, 0x20000000, 0x20004000⟩, 0x08000000, 0x08010000, 0x20000000, 0x20004000, 256⟩

def seed : Armv7em.State :=
  ⟨fun _ => 0, 0, false, false, false, false, false, 0, fun _ => 0xa5, false⟩

def boot : Armv7em.State := ThumbFlash.initial board img seed

def codeOf (replacement : Halfword) : Armv7em.Code :=
  ⟨0x08000008, #[0x4805, 0x4906, 0x6802, 0x600a, 0x2200, 0x604a, 0xf000, 0xf801,
    0xe7fe, replacement, 0x4770]⟩

def code : Armv7em.Code := codeOf 0xbf00

def bootBody : Dom32 := [(0x08000008, 16)]
def leafBody : Dom32 := [(0x0800001a, 4)]

def perm : Perm32 := ⟨[⟨0x08000020, 12⟩], [⟨0x20000000, 8⟩]⟩

def replay : Option Armv7em.State := run Profile.base code perm bootBody 7 boot
def out : Armv7em.State := replay.getD boot

theorem replay_ok : replay = some out := by
  have accepted : replay.isSome = true := by decide +kernel
  unfold out
  cases h : replay with
  | none => simp [h] at accepted
  | some _ => rfl

theorem protectedCode (replacement : Halfword) : Armv7em.Protected (codeOf replacement) perm := by
  intro a hwrite hcode
  obtain ⟨r, hr, hmem⟩ := hwrite
  have eq : r = (⟨0x20000000, 8⟩ : Region32) := by simpa [perm] using hr
  subst r
  simp only [Shared.Region.mem] at hmem
  change (a - 0x08000008#32).toNat < 22 at hcode
  bv_omega

theorem hw_run : Armv7em.HwRun Profile.base bootBody boot out ∧ code.Loaded out.mem := by
  have checked : ThumbFlash.check board img = true := by decide +kernel
  have bound : Image.thumbBind img 0x08000008 code = true := by decide +kernel
  exact (sound replay_ok).2 (protectedCode _)
    (ThumbFlash.loaded (ThumbFlash.layout_of_check checked) bound rfl)

theorem initialized :
    Armv7em.read32 out.mem 0x20000000 = 0x12345678 ∧
    Armv7em.read32 out.mem 0x20000004 = 0 := by decide +kernel

theorem leaf_entry : Armv7em.Entry leafBody 0x0800001a out :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The two PT_LOAD headers agree. In their contiguous file payload the only
change is in the leaf instruction. -/
theorem in_place :
    img.loads = (imageOf candidateBytes).loads ∧
    (bytes.data.extract 0x74 0xa0).set! 27 0x46 = candidateBytes.data.extract 0x74 0xa0 := by
  decide +kernel

def completeBody : Dom32 := bootBody ++ leafBody

def variant (candidate : Bool) : Image.Image × Armv7em.Code :=
  if candidate then (imageOf candidateBytes, codeOf 0x4600) else (img, code)

def completeBoot (candidate : Bool) : Armv7em.State :=
  ThumbFlash.initial board (variant candidate).1 seed

def completeRun (candidate : Bool) : Option Armv7em.State :=
  run Profile.base (variant candidate).2 perm completeBody 9 (completeBoot candidate)

def completeOut (candidate : Bool) : Armv7em.State :=
  (completeRun candidate).getD (completeBoot candidate)

theorem complete_ok (candidate : Bool) : completeRun candidate = some (completeOut candidate) := by
  have accepted : (completeRun candidate).isSome = true := by
    cases candidate <;> decide +kernel
  unfold completeOut
  cases h : completeRun candidate with
  | none => simp [h] at accepted
  | some _ => rfl

theorem complete_hardware (candidate : Bool) :
    Armv7em.HwRun Profile.base completeBody (completeBoot candidate) (completeOut candidate) ∧
    (∀ s, Armv7em.HwRun Profile.base completeBody (completeBoot candidate) s →
      ¬ Armv7em.InD completeBody s → s = completeOut candidate) := by
  have checked : ThumbFlash.check board (variant candidate).1 = true := by
    cases candidate <;> decide +kernel
  have bound : Image.thumbBind (variant candidate).1 0x08000008 (variant candidate).2 = true := by
    cases candidate <;> decide +kernel
  have base : (variant candidate).2.base = 0x08000008 := by cases candidate <;> rfl
  have hprot : Armv7em.Protected (variant candidate).2 perm := by
    cases candidate <;> exact protectedCode _
  have loaded : (variant candidate).2.Loaded (completeBoot candidate).mem :=
    ThumbFlash.loaded (ThumbFlash.layout_of_check checked) bound base
  have replay := sound (complete_ok candidate)
  exact ⟨(replay.2 hprot loaded).1, (Armv7em.Exec.hw_all replay.1 hprot loaded).2.1⟩

/-- This fixture observes the return PC, r0 and both initialized global words.
The theorem covers all hardware exits for the specified board and power-on seed. -/
def observation (s : Armv7em.State) : Addr32 × Word32 × Word32 × Word32 :=
  (s.pc, s.reg 0, Armv7em.read32 s.mem 0x20000000, Armv7em.read32 s.mem 0x20000004)

theorem replacement_observations {left right : Armv7em.State}
    (runL : Armv7em.HwRun Profile.base completeBody (completeBoot false) left)
    (runR : Armv7em.HwRun Profile.base completeBody (completeBoot true) right)
    (exitL : ¬ Armv7em.InD completeBody left) (exitR : ¬ Armv7em.InD completeBody right) :
    observation left = observation right := by
  rw [(complete_hardware false).2 left runL exitL, (complete_hardware true).2 right runR exitR]
  decide +kernel

#print axioms hw_run
#print axioms replacement_observations

end NoCompiler.Deployment.ThumbBootPrefix.Fixture
