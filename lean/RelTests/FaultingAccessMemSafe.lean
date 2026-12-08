import NoCompiler.ISA.AArch64.Lower
import NoCompiler.Rel.Replacement.Composition.Safe

namespace RelTests.FaultingAccessMemSafe

open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace.Safe

private def start : Arm64.State := {}
private def load : Arm64.Instr := .ldr .W64 .X64 false .x1 (.Offset .x0 8)
private def code : BitVec 64 → Option Arm64.Instr := fun _ => some load
private def perm : Perm 64 := ⟨[], []⟩
private abbrev isa := NoCompiler.A64.Lower.isa
private def expected := (isa.lower load).getD []

-- The load starts at an unmapped address and never completes.
example : (isa.exec load start).isNone = true := by decide +kernel

-- The instruction at the initial PC must still satisfy the permission check.
example : ¬ MemSafeEv isa code perm (fun _ => True) start := by
  intro h
  obtain ⟨ops, hl, events, _⟩ := h start (.refl _) trivial load rfl
  have he : isa.lower load = some expected := rfl
  have hop : ops = expected := Option.some.inj (hl.symm.trans he)
  subst ops
  have hm : Ev.rd 8#64 8 ∈ (isa.runAt load expected start).2 := by decide +kernel
  have hr : perm.readable (8#64 + BitVec.ofNat 64 0) :=
    events (.rd 8#64 8) hm 0 (by decide)
  simp [Perm.readable, perm] at hr

end RelTests.FaultingAccessMemSafe
