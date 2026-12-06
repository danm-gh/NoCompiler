import NoCompiler.Deployment.ThumbFlash

namespace NoCompiler.Deployment.ThumbFlash

open Image (Phdr)

/-- Two ELF images flash the same bytes outside a physical replacement slot. -/
def sameOutside (left right : Image.Image) (lo hi : Nat) : Bool :=
  decide (left.loads = right.loads) && left.loads.all fun p =>
    (List.range p.filesz).all fun i =>
      decide (lo ≤ p.paddr + i ∧ p.paddr + i < hi) ||
      left.bytes.data[p.offset + i]? == right.bytes.data[p.offset + i]?

theorem sameOutside_sound {left right : Image.Image} {lo hi : Nat}
    (ok : sameOutside left right lo hi = true)
    (a : Nat) (outside : ¬ (lo ≤ a ∧ a < hi)) :
    flashByte left a = flashByte right a := by
  obtain ⟨loads, bytes⟩ := Bool.and_eq_true_iff.mp ok
  have sameLoads : left.loads = right.loads := of_decide_eq_true loads
  have samePayloads : payloads left = payloads right := by simp only [payloads, sameLoads]
  unfold flashByte
  rw [← samePayloads]
  cases h : (payloads left).find? (fun p => lmaContains p a) with
  | none => rfl
  | some p =>
    have segment := List.mem_of_find?_eq_some h
    have contains := List.find?_some (p := fun p : Phdr => lmaContains p a) h
    simp only [lmaContains, decide_eq_true_eq] at contains
    have fileOffset : a - p.paddr < p.filesz := by omega
    have member : p ∈ left.loads := (List.mem_filter.mp segment).1
    have compared := List.all_eq_true.mp (List.all_eq_true.mp bytes p member)
      (a - p.paddr) (List.mem_range.mpr fileOffset)
    have address : p.paddr + (a - p.paddr) = a := by omega
    rw [address, decide_eq_false outside, Bool.false_or] at compared
    simp only [Option.map_some, beq_iff_eq.mp compared]

end NoCompiler.Deployment.ThumbFlash
