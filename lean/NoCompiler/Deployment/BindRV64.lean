import NoCompiler.Deployment.CodeBytes
import NoCompiler.Deployment.Binding

/-!
# RV64 code-image binding (32-bit words) to an ELF image

`rvBytes L c` is the RV64 code image `c` (32-bit words, little-endian) as bytes at link-time base
`L`; when `bindCheck` accepts them against a parsed ELF image, any memory that holds the image at
load base `lb` holds `c` at run-time base `lb + L` (`Code.Loaded`). Alignment is RV64's: the
run-time base is 4-aligned (`rvBind`).
-/
namespace NoCompiler.Deployment.Image
open NoCompiler

/-- The words of `c`, little-endian, at link-time base `L`. -/
def rvBytes (L : Nat) (c : Code) : CodeBytes :=
  ⟨L, Array.ofFn (n := 4 * c.words.size) fun k =>
    UInt8.ofNat ((c.words[k.val / 4]?.getD 0).toNat / 256 ^ (k.val % 4))⟩

/-- The RV64 binding check: the bytes are the image's executable bytes, the base is 4-aligned. -/
def rvBind (img : Image) (L : Nat) (c : Code) : Bool :=
  decide (aligned c.base 4) && bindCheck img (rvBytes L c)

theorem addr_eq (base : Nat) (i j : Nat) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j =
      BitVec.ofNat 64 (base + (4 * i + j)) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]

/-- The words of `c` are in memory when its bytes are. -/
theorem rvBytes_loaded {L lb : Nat} {c : Code} {m : Word → Byte} (hin : InMem (rvBytes L c) lb m)
    (hb : c.base = BitVec.ofNat 64 (lb + L)) : c.Loaded m := by
  intro pc w fetch
  obtain ⟨i, hi, rfl, hw⟩ := fetch_index fetch
  have hv : (c.words[i]?.getD 0).toNat < 256 ^ 4 := (c.words[i]?.getD 0).isLt
  have read : Shared.readLE m (c.base + BitVec.ofNat 64 (4 * i)) 4 = (c.words[i]?.getD 0).toNat := by
    apply readLE_unitBytes hv
    intro j hj
    have hk : 4 * i + j < (rvBytes L c).bytes.size := by simp [rvBytes]; omega
    have := hin _ hk
    simp only [rvBytes, Array.getElem_ofFn] at this
    rw [hb, addr_eq]
    rw [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega] at this
    exact this
  unfold read32
  rw [read, ← hw]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := (c.words[i]?.getD 0).isLt
  omega

/-- **RV64 code-image binding.** -/
theorem rvBind_loaded {img : Image} {L lb : Nat} {c : Code} {m : Word → Byte}
    (ok : rvBind img L c = true) (h : Holds img lb m) (hb : c.base = BitVec.ofNat 64 (lb + L)) :
    c.Loaded m ∧ aligned c.base 4 := by
  simp only [rvBind, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨rvBytes_loaded (bindCheck_sound ok.2 h) hb, ok.1⟩

end NoCompiler.Deployment.Image
