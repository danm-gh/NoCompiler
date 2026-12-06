import NoCompiler.Deployment.Image
import NoCompiler.Shared.Mem

/-!
# Code images as bytes, bound to an ELF image (ISA-free part of the code-image binding)

Each ISA's code image (RV64 words, RV64C bytes, AArch64 words, Thumb-2 halfwords) is turned into
bytes at a link-time base (`CodeBytes`); `bindCheck` compares them with the executable bytes of an
ELF image (`Deployment.Image`), and `bindCheck_sound` puts them into any memory that holds the
image's executable bytes at their run-time addresses (`Holds`). The ISA layers turn that into
their `Loaded` predicates (docs/deployment/elf-image.md).

`Holds img lb m` is what a loader establishes: the image's executable file bytes are in memory at
`lb + a`. For `ET_EXEC`, `lb = 0`; for `ET_DYN`, `lb` is the load base the loader chose, and
`Holds` also says no relocation changed those bytes: an L2 theorem states it as its run-time
relocation assumption (statement-audit category `l2-relocation`) or proves it.
-/
namespace NoCompiler.Deployment.Image
open NoCompiler.Shared (Byte)

/-- Code bytes at a link-time base address. -/
structure CodeBytes where
  base : Nat
  bytes : Array UInt8

/-- Every code byte is an executable byte of the image, with the same value. -/
def bindCheck (img : Image) (cb : CodeBytes) : Bool :=
  (List.range cb.bytes.size).all fun i =>
    img.executable (cb.base + i) && img.byte (cb.base + i) == cb.bytes[i]?

/-- Memory holds the image's executable bytes at load base `lb` (addresses wrap at `2^w`). -/
def Holds (img : Image) (lb : Nat) (m : BitVec w → Byte) : Prop :=
  ∀ a b, img.executable a = true → img.byte a = some b → m (BitVec.ofNat w (lb + a)) = b.toBitVec

theorem bindCheck_byte {img : Image} {cb : CodeBytes} (ok : bindCheck img cb = true) {i : Nat}
    (hi : i < cb.bytes.size) :
    img.executable (cb.base + i) = true ∧ img.byte (cb.base + i) = some cb.bytes[i] := by
  have := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1, by rw [this.2, Array.getElem?_eq_getElem hi]⟩

/-- The code bytes are in memory `m` at run-time address `lb + base + i`: what each ISA turns
into its `Loaded` predicate, whichever loader description it comes from (`Holds` of an ELF image
here, the Linux loader model in `BindLinux`). -/
def InMem (cb : CodeBytes) (lb : Nat) (m : BitVec w → Byte) : Prop :=
  ∀ i (hi : i < cb.bytes.size), m (BitVec.ofNat w (lb + cb.base + i)) = cb.bytes[i].toBitVec

/-- **The code bytes are in memory**, at run-time address `lb + base + i`. -/
theorem bindCheck_sound {img : Image} {cb : CodeBytes} {lb : Nat} {m : BitVec w → Byte}
    (ok : bindCheck img cb = true) (h : Holds img lb m) : InMem cb lb m := by
  intro i hi
  have ⟨ex, by_⟩ := bindCheck_byte ok hi
  rw [Nat.add_assoc]
  exact h _ _ ex by_

/-- The same through a parsed file: the code bytes are the file's bytes at their offsets. -/
theorem bindCheck_file {bytes : ByteArray} {img : Image} {cb : CodeBytes}
    (hp : parse bytes = some img) (ok : bindCheck img cb = true) {i : Nat} (hi : i < cb.bytes.size) :
    ∃ p ∈ img.loads, p.executable = true ∧
      (p.vaddr ≤ cb.base + i ∧ cb.base + i < p.vaddr + p.filesz →
        bytes.data[p.offset + (cb.base + i - p.vaddr)]? = some cb.bytes[i]) := by
  have ⟨ex, by_⟩ := bindCheck_byte ok hi
  simp only [Image.executable, Option.any_eq_true] at ex
  obtain ⟨p, hs, pex⟩ := ex
  have hp' : p ∈ img.loads := List.mem_of_find?_eq_some hs
  refine ⟨p, hp', pex, fun ⟨lo, hi'⟩ => ?_⟩
  obtain ⟨hb, eq⟩ := parse_byte_file hp hp' lo hi'
  rw [eq] at by_
  have hb' : p.offset + (cb.base + i - p.vaddr) < bytes.data.size := hb
  rw [Array.getElem?_eq_getElem hb']
  exact congrArg some (Option.some.inj by_)

/-- Little-endian bytes of `n`-byte units. -/
def unitBytes (n : Nat) (v : Nat) : List UInt8 :=
  (List.range n).map fun j => UInt8.ofNat (v / 256 ^ j)

theorem unitBytes_length (n v : Nat) : (unitBytes n v).length = n := by simp [unitBytes]

/-- Reading back `n` little-endian bytes of `v < 256^n` gives `v`. -/
theorem readLE_unitBytes {m : BitVec w → Byte} {a : BitVec w} :
    ∀ {n v : Nat}, v < 256 ^ n →
      (∀ j < n, m (a + BitVec.ofNat w j) = (UInt8.ofNat (v / 256 ^ j)).toBitVec) →
      NoCompiler.Shared.readLE m a n = v
  | 0, v, hv, _ => by simp at hv; simp [NoCompiler.Shared.readLE, hv]
  | n + 1, v, hv, h => by
    simp only [NoCompiler.Shared.readLE]
    have h0 := h 0 (by omega)
    rw [show BitVec.ofNat w 0 = 0 from rfl, Nat.pow_zero, Nat.div_one] at h0
    rw [show a + (0 : BitVec w) = a from by simp] at h0
    have rest : NoCompiler.Shared.readLE m (a + 1) n = v / 256 := by
      apply readLE_unitBytes (by rw [Nat.pow_succ] at hv; omega)
      intro j hj
      have := h (j + 1) (by omega)
      rw [NoCompiler.Shared.add_one_add_ofNat, Nat.add_comm 1 j, this, Nat.div_div_eq_div_mul,
        Nat.mul_comm, ← Nat.pow_succ]
    rw [h0, rest]
    show (UInt8.ofNat v).toNat + 256 * (v / 256) = v
    have : (UInt8.ofNat v).toNat = v % 256 := by simp [UInt8.toNat, UInt8.ofNat]
    omega

end NoCompiler.Deployment.Image
