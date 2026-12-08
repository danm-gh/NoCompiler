import RelTests.Elf.CortexM4Kernels
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

/-!
Thumb-2 struct fields (M1 of `docs/implementation/isa.md`) on the linked Cortex-M4 `copy_pair`
(`ldrd r2, r1, [r1]`; `strd r2, r1, [r0]`; `bx lr`, 0x800000c).

The read-only borrow at `r1` carries a word field `x` at offset 0; the writable borrow at
`r0` must come back with the same word at offset 0 (`outFields`). The load reads the field
fact, the store sets it in the writable borrow, and the return checks it.

Negative cases: the exit field claims offset 4 of the source (a different word), and the
source field is missing.
-/
namespace RelTests.Armv7emFields
open NoCompiler NoCompiler.Armv7em
open NoCompiler.Typed (Sig IExpr Constr)

def regVar : List (Reg4 × Typed.Var) :=
  [(14, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8), (10, 9), (11, 10), (13, 11)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)

def v (x : Typed.Var) : IExpr := ⟨0, [(1, x)]⟩

def aligned2 : Constr := .and (.dvd 4 (v 0)) (.dvd 4 (v 1))

/-- `dst`: 8 writable bytes at `r0`, returned with word `x` (var 12) at offset 0.
    `src`: 8 read-only bytes at `r1` whose word at offset `srcOff` is `x`. -/
def sigCopy (srcOff outOff : Nat) (srcFields : Bool := true) : Sig :=
  { params := [0, 1, 12], inRegs := [(0, v 0), (1, v 1)],
    borrow :=
      [⟨⟨.tt, .bytes ⟨v 0, ⟨8, []⟩, .rw, false, []⟩⟩, [⟨outOff, v 12, false, false⟩]⟩,
       ⟨⟨.tt, .bytes ⟨v 1, ⟨8, []⟩, .ro, false,
          if srcFields then [⟨srcOff, v 12, false, false⟩] else []⟩⟩, []⟩],
    pre := aligned2 }

def fnCopy (σ : Sig) : Fn where
  sig := σ
  entry := 0x800000c#32
  offsets := [0, 4, 8, 10]
  regVar := regVar
  fresh := 13
  types :=
    [(0, { regs := kept ++ [(0, v 0), (1, v 1)], facts := [σ.pre],
           fld := [⟨1, 0, v 12, false⟩] }),
     (1, { regs := kept ++ [(0, v 0), (2, v 12)], facts := [σ.pre] }),
     (2, { regs := kept ++ [(0, v 0)], facts := [σ.pre], fld := [⟨0, 0, v 12, false⟩] })]

theorem copy_field : (fnCopy (sigCopy 0 0)).check Profile.base CortexM4Kernels.image = true := by
  decide +kernel

theorem copy_field_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image [(0x800000c#32, (fnCopy (sigCopy 0 0)).byteSize)]
      0x800000c#32 T (sigCopy 0 0) :=
  Fn.check_sound (fnCopy (sigCopy 0 0)) _ T copy_field

/-! ### Rejected -/

theorem wrong_offset :
    (fnCopy (sigCopy 0 4)).check Profile.base CortexM4Kernels.image = false := by decide +kernel

theorem no_source_field :
    (fnCopy (sigCopy 0 0 false)).check Profile.base CortexM4Kernels.image = false := by
  decide +kernel

/-! ### Guarded borrows (M2)

`dst` is borrowed only when `n ≥ 1` (var 13). The copy is accepted when the precondition gives
`n ≥ 1`, and rejected without it (the store's borrow is not usable). -/

def sigGuard (preN : Bool) : Sig :=
  { params := [0, 1, 13], inRegs := [(0, v 0), (1, v 1)],
    borrow :=
      [⟨⟨.le (.lit 1) (v 13), .bytes ⟨v 0, ⟨8, []⟩, .rw, false, []⟩⟩, []⟩,
       ⟨⟨.tt, .bytes ⟨v 1, ⟨8, []⟩, .ro, false, []⟩⟩, []⟩],
    pre := if preN then .and aligned2 (.le (.lit 1) (v 13)) else aligned2 }

def fnGuard (σ : Sig) : Fn where
  sig := σ
  entry := 0x800000c#32
  offsets := [0, 4, 8, 10]
  regVar := regVar
  fresh := 14
  types :=
    [(0, { regs := kept ++ [(0, v 0), (1, v 1)], facts := [σ.pre] }),
     (1, { regs := kept ++ [(0, v 0)], facts := [σ.pre] }),
     (2, { regs := kept ++ [(0, v 0)], facts := [σ.pre] })]

theorem copy_guarded :
    (fnGuard (sigGuard true)).check Profile.base CortexM4Kernels.image = true := by decide +kernel

theorem copy_guarded_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image [(0x800000c#32, (fnGuard (sigGuard true)).byteSize)]
      0x800000c#32 T (sigGuard true) :=
  Fn.check_sound (fnGuard (sigGuard true)) _ T copy_guarded

theorem guard_not_entailed :
    (fnGuard (sigGuard false)).check Profile.base CortexM4Kernels.image = false := by decide +kernel

#print axioms copy_field_meets
#print axioms copy_guarded_meets

end RelTests.Armv7emFields
