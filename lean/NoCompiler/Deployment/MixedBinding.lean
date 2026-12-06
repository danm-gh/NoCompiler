import NoCompiler.Deployment.Binding
import NoCompiler.ISA.RV64.Mixed

namespace NoCompiler.Deployment
open NoCompiler.Rel.RV64Mixed in
/-- Bind a mixed-width image's bytes to their executable ELF mappings. -/
def mixedCodeCheck (elf : Elf) (image : Image) : Bool :=
  decide (aligned image.base 2) &&
  (List.range image.bytes.size).all fun i =>
    let addr := image.base + BitVec.ofNat 64 i
    elf.executable addr && (elf.byte addr == image.bytes[i]?)

theorem mixedCodeCheck_loaded {elf : Elf} {image : NoCompiler.Rel.RV64Mixed.Image}
    (ok : mixedCodeCheck elf image = true) (other : Word → Byte) {i : Nat}
    (inside : i < image.bytes.size) :
    elf.executable (image.base + BitVec.ofNat 64 i) = true ∧
    elf.overlay other (image.base + BitVec.ofNat 64 i) = image.bytes[i] := by
  simp only [mixedCodeCheck, Bool.and_eq_true] at ok
  have item := List.all_eq_true.mp ok.2 i (List.mem_range.mpr inside)
  simp only [Bool.and_eq_true] at item
  obtain ⟨exec, byte⟩ := item
  refine ⟨exec, ?_⟩
  unfold Elf.overlay
  rw [beq_iff_eq.mp byte, Array.getElem?_eq_getElem inside]
  rfl


open NoCompiler.Rel.RV64Mixed in
/-- Check every fetch the component can perform within its domain.
The linked image may extend a truncated fetch at the end of a component. -/
def mixedFetchCheck (component linked : Image) (domain : Dom) : Bool :=
  domain.all fun r => (List.range r.2).all fun i =>
    let pc := r.1 + BitVec.ofNat 64 i
    match component.fetch pc with
    | none => true
    | some raw => linked.fetch pc == some raw

open NoCompiler.Rel.RV64Mixed in
theorem mixedFetchCheck_sound {component linked : Image} {domain : Dom}
    (ok : mixedFetchCheck component linked domain = true)
    {pc : Word} (inside : domain.mem pc) {raw : Width × BitVec 32}
    (fetch : component.fetch pc = some raw) : linked.fetch pc = some raw := by
  obtain ⟨r, member, index⟩ := List.any_eq_true.mp inside
  let i := (pc-r.1).toNat
  have fits : i < r.2 := of_decide_eq_true index
  have rOk := List.all_eq_true.mp ok r member
  have good := List.all_eq_true.mp rOk i (List.mem_range.mpr fits)
  change (match component.fetch (r.1 + BitVec.ofNat 64 i) with
    | none => true
    | some raw => linked.fetch (r.1 + BitVec.ofNat 64 i) == some raw) = true at good
  have address : r.1 + BitVec.ofNat 64 i = pc := by
    dsimp only [i]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  rw [address, fetch] at good
  exact beq_iff_eq.mp good

open NoCompiler.Rel.RV64Mixed in
/-- Reuse a checked component proof in the linked image. At each
stepping state the component supplies a real fetch and a successor.
The checked binding preserves that fetch, and determinism identifies all
linked successors with the one accounted for by the component proof. -/
theorem mixedFetchCheck_lift {component linked : Image} {D E : Dom} {P : Perm}
    {Q : NoCompiler.Rel.RV64Mixed.State → Prop} {s : NoCompiler.Rel.RV64Mixed.State}
    (ok : mixedFetchCheck component linked D = true) (incl : D.sub E)
    (run : NoCompiler.Rel.RV64Mixed.Reach component P D Q s) :
    NoCompiler.Rel.RV64Mixed.Reach linked P E Q s := by
  induction run with
  | done final => exact .done final
  | @step source inside successor _ ih =>
    obtain ⟨t, small⟩ := successor
    have big : NoCompiler.Rel.RV64Mixed.Step linked P source t := by
      cases small with
      | exec fetch decode live access step =>
        exact .exec (mixedFetchCheck_sound ok inside fetch) decode live access step
    refine .step (incl _ inside) ⟨t,big⟩ ?_
    intro u other
    cases big.deterministic other
    exact ih t small

end NoCompiler.Deployment
