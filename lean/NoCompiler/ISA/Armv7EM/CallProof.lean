import NoCompiler.ISA.Armv7EM.ImageStep
import NoCompiler.ISA.Armv7EM.Spec
import NoCompiler.Core.Abi

/-!
ARMv7E-M Thumb-2 adapter for the shared `Core.CallTarget` / `Core.CallContract` interface.

Only the ISA/ABI-specific parts live here: 32-bit words and regions, the mixed-width `Step`
relation for a fixed `Profile`, and the AAPCS call-entry conditions:

* `sp` is 8-byte aligned at the public interface (AAPCS §6.2.1.2), and the callee's frame
  `[sp - stackBytes, sp)` is writable under the parent permission;
* `lr` carries the Thumb bit (a `bx lr` to it is an interworking return, not a fault), its
  target `lr & ~1` is below the `EXC_RETURN` range `0xF0000000..` that `bxWritePC` refuses, and
  that target lies outside the callee's code;
* delegated read/write loans are covered by the parent permission.

Contract checking, the soundness of the check, entry/return composition and the
`checkedCallReturn` rule all come from `Core.CallProof` unchanged.
-/
namespace NoCompiler.Armv7em

/-- Decidable check that one region in `available` covers `need`. -/
def coversRegion32 (available : List Region32) (need : Region32) : Bool :=
  Core.Abi.covers available need

/-- Decidable check that `stackBytes` below `sp` are writable under `parent`. -/
def checkStack32 (parent : Perm32) (sp : Addr32) (stackBytes : Nat) : Bool :=
  Core.Abi.checkStack parent sp stackBytes

/-- Decidable check that every read/write loan in `loans` is covered by `parent`. -/
def checkLoans32 (loans parent : Perm32) : Bool :=
  Core.Abi.checkLoans loans parent

theorem coversRegion32_sound {available : List Region32} {q : Region32}
    (h : coversRegion32 available q = true) :
    ∃ r ∈ available, (q.base - r.base).toNat + q.size ≤ r.size :=
  Core.Abi.covers_sound h

theorem checkStack32_sound {parent : Perm32} {sp : Addr32} {stackBytes : Nat}
    (h : checkStack32 parent sp stackBytes = true) :
    parent.canWrite (sp - BitVec.ofNat 32 stackBytes) stackBytes :=
  Core.Abi.checkStack_sound h

theorem checkLoans32_sound {loans parent : Perm32}
    (h : checkLoans32 loans parent = true) : loans.le parent :=
  Core.Abi.checkLoans_sound h

/-- The address a Thumb `bx lr` returns to: `lr` with the Thumb bit cleared. -/
def linkTarget (lr : Word32) : Addr32 := lr &&& 0xFFFFFFFE#32

/-- AAPCS32 register and return-link conventions. -/
def thumbAbi : Core.Abi 32 Reg4 where
  sp := Reg4.sp
  link := Reg4.lr
  preserved := preservedRegs
  stackAlignment := 8
  linkTarget := linkTarget
  linkOk := fun lr => lr.getLsbD 0 && decide (lr.toNat < 0xF0000000)

theorem thumbAbi_preserves (s t : State) :
    thumbAbi.preserves State.reg s t ↔ Preserved s t :=
  Iff.rfl

/-- Decidable AAPCS call-entry check for Thumb-2 (see the module docstring). -/
def abiThumbOk (callee : Dom32) (parent : Perm32) (stackBytes : Nat) (sp lr : Word32) : Bool :=
  thumbAbi.checkEntry callee parent stackBytes sp lr

theorem abiThumbOk_eq (callee : Dom32) (parent : Perm32) (stackBytes : Nat) (sp lr : Word32) :
    abiThumbOk callee parent stackBytes sp lr =
      (decide (aligned32 sp 8) && lr.getLsbD 0 && decide (lr.toNat < 0xF0000000) &&
        !decide (callee.mem (linkTarget lr)) && checkStack32 parent sp stackBytes) := by
  simp only [abiThumbOk, thumbAbi, Core.Abi.checkEntry, checkStack32, aligned32,
    Bool.and_assoc] <;> rfl

/-- Propositional AAPCS call-entry obligations guaranteed by `abiThumbOk`. -/
structure AbiThumbHolds (callee : Dom32) (parent : Perm32) (stackBytes : Nat)
    (sp lr : Word32) : Prop where
  stackAligned : aligned32 sp 8
  thumbBit : lr.getLsbD 0 = true
  notExcReturn : lr.toNat < 0xF0000000
  linkOutside : ¬ callee.mem (linkTarget lr)
  stack : parent.canWrite (sp - BitVec.ofNat 32 stackBytes) stackBytes

theorem abiThumb_sound {callee : Dom32} {parent : Perm32} {stackBytes : Nat} {sp lr : Word32}
    (h : abiThumbOk callee parent stackBytes sp lr = true) :
    AbiThumbHolds callee parent stackBytes sp lr := by
  have entry := Core.Abi.checkEntry_sound (abi := thumbAbi) h
  have valid := entry.linkValid
  simp only [thumbAbi, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact ⟨entry.stackAligned, valid.1, valid.2, entry.linkOutside, entry.writable⟩

/-- A typed callee's entry and delegated stack region establish the AAPCS boundary. -/
theorem Entry.abiThumbHolds {callee : Dom32} {target : Addr32} {s : State}
    {loans parent : Perm32} {stackBytes : Nat}
    (entry : Entry callee target s)
    (frame : Spec.stackRegion s stackBytes ∈ loans.wr)
    (permissions : loans.le parent) :
    AbiThumbHolds callee parent stackBytes (s.reg Reg4.sp) (s.reg Reg4.lr) := by
  refine ⟨entry.spAligned, entry.lrThumb, entry.lrNotExc, entry.retOutside, ?_⟩
  exact Shared.Perm.canWrite_mono permissions
    (Shared.Perm.canWrite_of_covers frame (Shared.Region.within_refl _))

/-- On a checked entry, `bx lr` returns exactly to the contract's link target. -/
theorem AbiThumbHolds.bxReturn {callee : Dom32} {parent : Perm32} {stackBytes : Nat}
    {sp lr : Word32} (h : AbiThumbHolds callee parent stackBytes sp lr) :
    bxWritePC lr = some (linkTarget lr) := by
  have hge : ¬ lr.toNat ≥ 0xF0000000 := by have := h.notExcReturn; omega
  simp [bxWritePC, hge, h.thumbBit, linkTarget]

/-- The ARMv7E-M Thumb-2 call target for one `Profile` (`base` = ARMv7-M, `withDsp` =
    ARMv7E-M with the DSP extension, as on Cortex-M4/M7). -/
@[reducible] def thumbTarget (prof : Profile) : Core.CallTarget where
  State := State
  Image := Code
  Perm := Perm32
  Dom := Dom32
  Word := Word32
  Reg := Reg4
  decWord := inferInstance
  step := Step prof
  inD := InD
  domSub := Shared.Dom.sub
  permLe := Shared.Perm.le
  pc := State.pc
  live := fun s => s.halted = false
  liveOk := fun s => !s.halted
  live_sound := fun h => by simpa using h
  sp := fun s => s.reg Reg4.sp
  link := fun s => linkTarget (s.reg Reg4.lr)
  reg := State.reg
  abiOk := fun callee P stackBytes s =>
    abiThumbOk callee P stackBytes (s.reg Reg4.sp) (s.reg Reg4.lr)
  AbiHolds := fun callee P stackBytes s =>
    AbiThumbHolds callee P stackBytes (s.reg Reg4.sp) (s.reg Reg4.lr)
  abi_sound := abiThumb_sound
  loansOk := checkLoans32
  loans_sound := checkLoans32_sound
  inD_mono := fun sub h => ⟨sub _ h.1, h.2⟩
  step_mono := fun le h => Step.mono le h
  step_restrict := fun _ h h' => Step.restrict h h'

/-- Checked Thumb-2 call with a return contract: the callee exits at the checked `lr & ~1`, and
    the caller continues from there. This is `Core.CallTarget.checkedCallReturn` at
    `thumbTarget prof`. -/
theorem checkedCallReturn {prof : Profile} {c : Code} {P : Perm32} {caller : Dom32}
    {contract : Core.CallContract (thumbTarget prof)} {ra : Addr32}
    {extra : State → Prop} {returned : State → State → Prop} {post : State → Prop} {s : State}
    (ret : contract.returnAddr = some ra)
    (transfer : Reach prof c P caller (fun u => contract.check P u = true ∧ extra u) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → extra u →
      Exec prof c contract.loans contract.callee (fun v => v.pc = ra ∧ returned u v) u)
    (resume : ∀ u v, contract.Holds P u → extra u → linkTarget (u.reg Reg4.lr) = ra →
      v.pc = ra → returned u v → Reach prof c P caller post v) :
    Reach prof c P caller post s :=
  (thumbTarget prof).checkedCallReturn ret transfer inside body resume

end NoCompiler.Armv7em
