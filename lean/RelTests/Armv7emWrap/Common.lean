import NoCompiler.Armv7em.Rel.Main

/-!
Shared scaffolding for the 32-bit wraparound tests of the Thumb-2 relational checker
(`Armv7em.Rel.check`, the shared `Rel.Gen` instantiated for ARMv7E-M).

Each test is a pair of tiny hand-assembled Thumb-2 functions (encodings from
`llvm-mc -triple=thumbv7em-none-eabi -mcpu=cortex-m4 -show-encoding`) at the same base address,
compared on `r0`, the AAPCS32 callee-saved registers and every memory byte (`zone = 0`). The
checker's `Bool` result is evaluated by the kernel (`decide +kernel`) on these small terms; every
test module holds a few theorems only, so elaboration stays far below the 8 GiB cap.

The symbolic state keeps 32-bit registers zero-extended in 64-bit terms, so each test pins one
place where 64-bit reasoning would differ from the ARMv7E-M machine (`Armv7em.Machine`).
-/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

def base : Addr32 := 0x1000#32

/-- A code image of the given halfwords at `base`. -/
def code (hws : List Halfword) : Armv7em.Code := ⟨base, hws.toArray⟩

/-- The code domain of `hws` at `base`. -/
def dom (hws : List Halfword) : Dom32 := [(base, 2 * hws.length)]

/-- Compare `r0` (plus callee-saved registers) and all memory. -/
def cert : NoCompiler.Rel.Cert := { outs := [⟨0, by decide⟩], zone := 0 }

/-- The relational checker on two functions entered at `base`. -/
def relCheck (L R : List Halfword) : Bool :=
  Armv7em.Rel.check Profile.base (code L) (dom L) base (code R) (dom R) base cert

/-- What an accepted pair proves (`Armv7em.Rel.check_sound`). -/
abbrev Equiv (L R : List Halfword) : Prop :=
  Armv7em.Rel.PartialEquiv Profile.base (code L) (dom L) base (code R) (dom R) base
    (Armv7em.Rel.Pre Profile.base cert) (Armv7em.Rel.obsOf cert)

theorem equiv_of_check {L R : List Halfword} (h : relCheck L R = true) : Equiv L R :=
  Armv7em.Rel.check_sound h

end RelTests.Armv7emWrap
