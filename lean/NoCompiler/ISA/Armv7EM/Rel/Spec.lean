import NoCompiler.ISA.Armv7EM.Spec
import NoCompiler.Core.Equiv

/-!
# Functional equivalence of two ARMv7E-M / Thumb-2 functions

The ARMv7E-M instance of `NoCompiler.Core.Equiv`, matching `NoCompiler/A64/Rel/Spec.lean` and
`NoCompiler/Rel/Spec.lean`.

Part of the trusted base of an ARMv7E-M equivalence result:
* `Run prof c D s s'`: a finished execution of the mixed-width Thumb-2 code image `c` from `s`,
  inside the 32-bit code domain `D`, under architectural profile `prof` and `Perm32.top`, ending
  at the first state `s'` outside `InD D`.
* `Obs.Eq o s0 sL sR`: what an AAPCS32 caller entered in `s0` observes on return — equal `pc`,
  equal `halted` status, both outside any IT block (`itState = 0#8`), equal result registers
  `o.outs` and AAPCS32 callee-saved registers (`r4..r11`, `sp`), and equal memory bytes everywhere
  outside the `o.zone` stack bytes below entry `sp`.
* `PartialEquiv`: started in the same entry state (with `pc` at each side's entry), any two
  finished runs are observably equal. With both functions' unary termination/safety (`Exec` /
  `Meets`), `Core.equiv_of_exec` lifts this to total equivalence.
-/
namespace NoCompiler.Armv7em.Rel

/-- A finished ARMv7E-M execution inside `D` under `prof`, every memory access allowed. -/
abbrev Run (prof : Profile) (c : Code) (D : Dom32) : State → State → Prop :=
  Core.Run (Step prof c Perm32.top) (InD D)

/-- What is compared when both runs finish. -/
structure Obs where
  /-- Core registers compared on return besides AAPCS32's callee-saved registers. -/
  outs : List Reg4
  /-- Stack bytes below entry `sp` that are dead on return and not compared. -/
  zone : Nat
  deriving Repr

/-- Observable equality of two finished ARMv7E-M states for a call entered in `s0`. -/
def Obs.Eq (o : Obs) (s0 sL sR : State) : Prop :=
  sL.pc = sR.pc ∧ sL.halted = sR.halted ∧ sL.itState = 0#8 ∧ sR.itState = 0#8 ∧
    (∀ r ∈ o.outs ++ preservedRegs, sL.reg r = sR.reg r) ∧
    (∀ x : Addr32, ¬ (Spec.stackRegion s0 o.zone).mem x → sL.mem x = sR.mem x)

/-- Shared AAPCS32 entry conditions: running, outside an IT block, `lr` is a valid non-`EXC_RETURN`
    Thumb link whose cleared return PC lies outside both code domains, and the stack zone does not
    wrap below address 0. -/
structure RelEntry (DL DR : Dom32) (zone : Nat) (s : State) : Prop where
  live : s.halted = false
  itClear : s.itState = 0#8
  lrThumb : (s.reg Reg4.lr).getLsbD 0 = true
  lrNotExc : (s.reg Reg4.lr).toNat < 0xF0000000
  retL : ¬ DL.mem (returnPc (s.reg Reg4.lr))
  retR : ¬ DR.mem (returnPc (s.reg Reg4.lr))
  spNoWrap : zone ≤ (s.reg Reg4.sp).toNat

/-- Partial equivalence of `cL` at `eL` (in `DL`) and `cR` at `eR` (in `DR`) under profile `prof`
    for entry states satisfying `pre`. -/
def PartialEquiv (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (pre : State → Prop) (o : Obs) : Prop :=
  Core.PartialEquiv (Step prof cL Perm32.top) (InD DL) (Step prof cR Perm32.top) (InD DR)
    (fun s => s) (fun s => s.setPc eR)
    (fun s => s.pc = eL ∧ RelEntry DL DR o.zone s ∧ pre s) o.Eq

end NoCompiler.Armv7em.Rel
