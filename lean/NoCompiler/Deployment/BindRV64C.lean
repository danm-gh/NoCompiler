import NoCompiler.Deployment.CodeBytes
import NoCompiler.ISA.RV64.Mixed

/-!
# RV64 with compressed instructions: code-image binding to an ELF image

`Rel.RV64Mixed.Image` is already bytes (16- and 32-bit instructions, 2-aligned fetch); the binding
puts each of them in memory at its run-time address, the conclusion of `mixedCodeCheck_loaded`
(Linux loader model), now over any image `Holds` describes, `ET_DYN` included.
-/
namespace NoCompiler.Deployment.Image
open NoCompiler

def rvcBytes (L : Nat) (image : Rel.RV64Mixed.Image) : CodeBytes :=
  ⟨L, image.bytes.map fun b => UInt8.ofNat b.toNat⟩

/-- The RV64C binding check: the bytes are the image's executable bytes, the base is 2-aligned. -/
def rvcBind (img : Image) (L : Nat) (image : Rel.RV64Mixed.Image) : Bool :=
  decide (aligned image.base 2) && bindCheck img (rvcBytes L image)

theorem rvcBytes_loaded {L lb : Nat} {image : Rel.RV64Mixed.Image} {m : Word → Byte}
    (hin : InMem (rvcBytes L image) lb m) (hb : image.base = BitVec.ofNat 64 (lb + L)) {i : Nat}
    (hi : i < image.bytes.size) : m (image.base + BitVec.ofNat 64 i) = image.bytes[i] := by
  have hk : i < (rvcBytes L image).bytes.size := by simpa [rvcBytes] using hi
  have := hin _ hk
  simp only [rvcBytes, Array.getElem_map] at this
  rw [hb, ← BitVec.ofNat_add, this]
  apply BitVec.eq_of_toNat_eq
  simp [UInt8.ofNat]

/-- **RV64C code-image binding**: every byte of the mixed-width image is in memory. -/
theorem rvcBind_loaded {img : Image} {L lb : Nat} {image : Rel.RV64Mixed.Image} {m : Word → Byte}
    (ok : rvcBind img L image = true) (h : Holds img lb m)
    (hb : image.base = BitVec.ofNat 64 (lb + L)) {i : Nat} (hi : i < image.bytes.size) :
    m (image.base + BitVec.ofNat 64 i) = image.bytes[i] ∧ aligned image.base 2 := by
  simp only [rvcBind, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨rvcBytes_loaded (bindCheck_sound ok.2 h) hb hi, ok.1⟩

end NoCompiler.Deployment.Image
