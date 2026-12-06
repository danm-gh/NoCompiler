import NoCompiler.Core.CallProof
import NoCompiler.Shared.Mem

namespace NoCompiler.Core

open NoCompiler.Shared

/-- Integer register convention for call entry and return. Additional ISA state
    may have separate preservation obligations in a callee's postcondition. -/
structure Abi (w : Nat) (R : Type) where
  sp : R
  link : R
  preserved : List R
  stackAlignment : Nat
  linkTarget : BitVec w → BitVec w
  linkOk : BitVec w → Bool

namespace Abi

/-- Check that one available region covers the requested region. -/
def covers (available : List (Region w)) (need : Region w) : Bool :=
  available.any fun r => decide ((need.base - r.base).toNat + need.size ≤ r.size)

theorem covers_sound {available : List (Region w)} {need : Region w}
    (h : covers available need = true) : ∃ r ∈ available, need.within r := by
  simpa only [covers, Region.within, List.any_eq_true, decide_eq_true_eq] using h

/-- Check that a frame below the entry stack pointer is writable. -/
def checkStack (parent : Perm w) (sp : BitVec w) (bytes : Nat) : Bool :=
  bytes == 0 || covers parent.wr ⟨sp - BitVec.ofNat w bytes, bytes⟩

theorem checkStack_sound {parent : Perm w} {sp : BitVec w} {bytes : Nat}
    (h : checkStack parent sp bytes = true) :
    parent.canWrite (sp - BitVec.ofNat w bytes) bytes := by
  rcases Bool.or_eq_true_iff.mp h with hempty | hcovered
  · rw [eq_of_beq hempty]
    exact Perm.canWrite_zero _ _
  · obtain ⟨r, hr, hwithin⟩ := covers_sound hcovered
    exact Perm.canWrite_of_covers hr hwithin

/-- Check that delegated regions are covered by the parent permission. -/
def checkLoans (loans parent : Perm w) : Bool :=
  loans.rd.all (covers (parent.rd ++ parent.wr)) && loans.wr.all (covers parent.wr)

theorem checkLoans_sound {loans parent : Perm w} (h : checkLoans loans parent = true) :
    loans.le parent := by
  obtain ⟨hr, hw⟩ := Bool.and_eq_true_iff.mp h
  exact Perm.le_of (fun r hm => covers_sound (List.all_eq_true.mp hr r hm))
    (fun r hm => covers_sound (List.all_eq_true.mp hw r hm))

/-- Check stack alignment, validity and exclusion of the return target, and frame permissions. -/
def checkEntry (abi : Abi w R) (callee : Dom w) (parent : Perm w) (bytes : Nat)
    (sp link : BitVec w) : Bool :=
  decide (sp.toNat % abi.stackAlignment = 0) &&
    abi.linkOk link && !decide (callee.mem (abi.linkTarget link)) &&
    checkStack parent sp bytes

structure Entry (abi : Abi w R) (callee : Dom w) (parent : Perm w) (bytes : Nat)
    (sp link : BitVec w) : Prop where
  stackAligned : sp.toNat % abi.stackAlignment = 0
  linkValid : abi.linkOk link = true
  linkOutside : ¬ callee.mem (abi.linkTarget link)
  writable : parent.canWrite (sp - BitVec.ofNat w bytes) bytes

theorem checkEntry_sound {abi : Abi w R} {callee : Dom w} {parent : Perm w} {bytes : Nat}
    {sp link : BitVec w} (h : abi.checkEntry callee parent bytes sp link = true) :
    abi.Entry callee parent bytes sp link := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hsp, hlink⟩, hout⟩, hwrite⟩ := h
  exact ⟨hsp, hlink, hout, checkStack_sound hwrite⟩

/-- Integer callee-saved registers have their entry values on return. -/
def preserves (abi : Abi w R) {S : Type} (read : S → R → BitVec w) (s t : S) : Prop :=
  ∀ r ∈ abi.preserved, read t r = read s r

end Abi

end NoCompiler.Core
