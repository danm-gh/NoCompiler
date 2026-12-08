import NoCompiler.Rel.Composition.RegionSlice
import NoCompiler.Rel.Spec.Equiv
import NoCompiler.ISA.AArch64.Rel.Spec

/-!
# Proof transport between a slice and a whole code image (from archive/2026-12-06/bench/unzip-elf
`Rel/ElfSlice.lean`, plan v4 P1-B 2: "ElfSlice's transport of proofs between regions becomes a lemma")

Equivalence proved on the function's own range of a linked image, read in the whole image.
With the code-image binding (`Deployment.Bind*`), the whole image is in turn bound to the ELF file.

`nocompiler equiv verify --replacement` on two linked ELFs (the original and a patched copy that
differs only inside one function) proves the relational theorem on a *slice*: the words of the
function's address range, `⟨start, words⟩`, nothing else of the image. The images themselves are
never written as Lean terms (a whole unzip text is about 25,000 words). Here: whatever an image
fetches inside the slice's range is what the slice fetches, as soon as the image holds the
slice's words at their addresses (`Code.Binds part.entries`, the judgement `typed image-proof`
and `Slice` use). So a run inside the domain is the same run in the slice and in the image, and
`PartialEquiv` of the slices is `PartialEquiv` of every pair of images that hold them
(`Rel.PartialEquiv.ofBinds` for RV64, `A64.Rel.PartialEquiv.ofBinds` for AArch64).

ISA-independent except for the two transfer theorems at the end; no trust is added: `Binds`
of the actual ELF bytes is checked by the tool (and by `Deployment.codeCheck` where a Lean
`Elf` is available), the theorem quantifies over the image.
-/
namespace NoCompiler

namespace Code

/-- An image holding a slice's words fetches, at every address of the slice's range, exactly
    what the slice fetches: the words themselves at aligned addresses, nothing in between
    (the first word fixes the image's alignment). -/
theorem fetch_eq_of_binds {image part : Code} (hb : image.Binds part.entries)
    (hne : 0 < part.words.size) {p : Word}
    (hp : part.mem p) : image.fetch p = part.fetch p := by
  unfold Code.mem at hp
  have entry : ∀ i (hi : i < part.words.size),
      image.fetch (part.base + BitVec.ofNat 64 (4 * i)) = some part.words[i] := fun i hi =>
    hb.fetch (List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩)
  by_cases h4 : (p - part.base).toNat % 4 = 0
  · have hi : (p - part.base).toNat / 4 < part.words.size := by omega
    have e : part.base + BitVec.ofNat 64 (4 * ((p - part.base).toNat / 4)) = p := by
      rw [show 4 * ((p - part.base).toNat / 4) = (p - part.base).toNat by omega,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← e, entry _ hi, e]
    unfold Code.fetch
    simp only [h4, ↓reduceIte, Array.getElem?_eq_getElem hi]
  · have e0 := entry 0 hne
    simp only [Nat.mul_zero, BitVec.add_zero] at e0
    have hk : (part.base - image.base).toNat % 4 = 0 := by
      unfold Code.fetch at e0
      simp only at e0
      split at e0
      · assumption
      · cases e0
    have split : p - image.base = (p - part.base) + (part.base - image.base) := by bv_omega
    have hmod : (p - image.base).toNat % 4 ≠ 0 := by
      rw [split, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
      omega
    unfold Code.fetch
    simp only [hmod, h4, ↓reduceIte]

/-- The same, decided per range: `D` lies in the slice's range. -/
def coversB (part : Code) (D : Dom) : Bool :=
  decide (0 < part.words.size) && D.subB [(part.base, 4 * part.words.size)]

theorem mem_of_coversB {part : Code} {D : Dom} (h : part.coversB D = true) {p : Word}
    (hp : D.mem p) : part.mem p := by
  simp only [coversB, Bool.and_eq_true, decide_eq_true_eq] at h
  -- `Dom.mem` unfolded by definition (it lives in `Shared` once the layered ISA lands)
  have h2 : ([(part.base, 4 * part.words.size)] : List (Word × Nat)).any
      (fun r => decide ((p - r.1).toNat < r.2)) = true := Dom.sub_of_subB h.2 p hp
  simpa [Code.mem] using h2

theorem fetch_eq_of_coversB {image part : Code} {D : Dom} (hb : image.Binds part.entries)
    (h : part.coversB D = true) {p : Word} (hp : D.mem p) : image.fetch p = part.fetch p := by
  have h' := h
  simp only [coversB, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact fetch_eq_of_binds hb h'.1 (mem_of_coversB h hp)

end Code

namespace Rel

/-- RV64: inside `D`, a run of an image holding the slice is a run of the slice and back. -/
theorem Run.ofBinds {image part : Code} {D : Dom} (hb : image.Binds part.entries)
    (hc : part.coversB D = true) {s s' : State} : Run image D s s' ↔ Run part D s s' := by
  have same : ∀ {s t}, D.mem s.pc → (Step image Perm.top s t ↔ Step part Perm.top s t) :=
    fun hd => step_iff_of_same_decode (by unfold Code.instr; rw [Code.fetch_eq_of_coversB hb hc hd])
  constructor
  · intro h
    induction h with
    | done hf => exact .done hf
    | step hd hs _ ih => exact .step hd ((same hd).1 hs) ih
  · intro h
    induction h with
    | done hf => exact .done hf
    | step hd hs _ ih => exact .step hd ((same hd).2 hs) ih

/-- RV64: equivalence of the slices is equivalence of any two images that hold them. -/
theorem PartialEquiv.ofBinds {cL cR iL iR : Code} {DL DR : Dom} {eL eR : Word}
    {pre : State → Prop} {o : Obs} (h : PartialEquiv cL DL eL cR DR eR pre o)
    (bL : iL.Binds cL.entries) (bR : iR.Binds cR.entries)
    (kL : cL.coversB DL = true) (kR : cR.coversB DR = true) :
    PartialEquiv iL DL eL iR DR eR pre o :=
  fun s sL sR hpc he hp rL rR =>
    h s sL sR hpc he hp ((Run.ofBinds bL kL).1 rL) ((Run.ofBinds bR kR).1 rR)

end Rel

namespace A64.Rel

/-- AArch64: inside `D`, a run of an image holding the slice is a run of the slice and back. -/
theorem Run.ofBinds {image part : Code} {D : Dom} (hb : image.Binds part.entries)
    (hc : part.coversB D = true) {s s' : Arm64.State} : Run image D s s' ↔ Run part D s s' := by
  have same : ∀ {s t : Arm64.State}, InD D s → (Step image Perm.top s t ↔ Step part Perm.top s t) :=
    fun hd => step_iff_of_same_decode
      (by unfold instrAt; rw [Code.fetch_eq_of_coversB hb hc hd.1])
      (by unfold extAt; rw [Code.fetch_eq_of_coversB hb hc hd.1])
  constructor
  · intro h
    induction h with
    | done hf => exact .done hf
    | step hd hs _ ih => exact .step hd ((same hd).1 hs) ih
  · intro h
    induction h with
    | done hf => exact .done hf
    | step hd hs _ ih => exact .step hd ((same hd).2 hs) ih

/-- AArch64: equivalence of the slices is equivalence of any two images that hold them. -/
theorem PartialEquiv.ofBinds {cL cR iL iR : Code} {DL DR : Dom} {eL eR : Word}
    {pre : Arm64.State → Prop} {o : Obs} (h : PartialEquiv cL DL eL cR DR eR pre o)
    (bL : iL.Binds cL.entries) (bR : iR.Binds cR.entries)
    (kL : cL.coversB DL = true) (kR : cR.coversB DR = true) :
    PartialEquiv iL DL eL iR DR eR pre o :=
  fun s sL sR hp rL rR =>
    h s sL sR hp ((Run.ofBinds bL kL).1 rL) ((Run.ofBinds bR kR).1 rR)

end A64.Rel

end NoCompiler
