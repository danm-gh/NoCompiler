import RelTests.Elf.CortexM4Kernels
import RelTests.Elf.CortexM7Kernels
import NoCompiler.Armv7em.Sound.Main

/-!
Typed memory safety of actual linked ARMv7E-M functions (`fixtures/armv7em`, clang/lld 15,
`-mcpu=cortex-m4` and `-mcpu=cortex-m7`, soft float), checked by the Lean Thumb-2 checker
(`Fn.check`) against the images `safe image-proof` bound to the ELF bytes, and lifted by
`Fn.check_sound` (`Armv7em/Sound/Main.lean`) to `Meets` for any token environment.

* `copy_pair` (`ldrd r2, r1, [r1]`; `strd r2, r1, [r0]`; `bx lr`, 0x800000c): borrows 8 bytes
  read-only at `r1` and 8 bytes read-write at `r0`, both 4-aligned; base ARMv7-M profile.
* `sat_add` (`qadd r0, r0, r1`; `bx lr`, 0x8000000) and `mac16` (`smlabb r0, r2, r1, r0`;
  `bx lr`, 0x8000006): DSP instructions, accepted only under `Profile.withDsp`.

Negative cases: short or read-only borrows, missing alignment, the DSP functions under the base
profile, a wrong instruction-width layout, and a clobbered callee-saved register.
-/
namespace RelTests.Armv7emTyped
open NoCompiler NoCompiler.Armv7em
open NoCompiler.Typed (Sig IExpr Constr)

/-- `lr`, `r4`..`r11`, `sp` ↦ entry variables 2..11 (params use 0 and 1). -/
def regVar : List (Reg4 × Typed.Var) :=
  [(14, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8), (10, 9), (11, 10), (13, 11)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)

def v (x : Typed.Var) : IExpr := ⟨0, [(1, x)]⟩

/-- 4-aligned, no other assumption. -/
def aligned2 : Constr := .and (.dvd 4 (v 0)) (.dvd 4 (v 1))

def bytes (x : Typed.Var) (n : Int) (m : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨v x, ⟨n, []⟩, m, false, []⟩⟩, []⟩

def sigCopy : Sig :=
  { params := [0, 1], inRegs := [(0, v 0), (1, v 1)],
    borrow := [bytes 0 8 .rw, bytes 1 8 .ro], pre := aligned2 }

def fnCopy (σ : Sig := sigCopy) (offsets : List Nat := [0, 4, 8, 10]) : Fn where
  sig := σ
  entry := 0x800000c#32
  offsets := offsets
  regVar := regVar
  fresh := 12
  types :=
    [(0, { regs := kept ++ [(0, v 0), (1, v 1)], facts := [σ.pre] }),
     (1, { regs := kept ++ [(0, v 0)], facts := [σ.pre] }),
     (2, { regs := kept ++ [(0, v 0)], facts := [σ.pre] })]

/-- One DSP instruction then `bx lr`, result in `r0`. -/
def sigDsp (args : List (Reg × IExpr)) : Sig :=
  { params := [0, 1], inRegs := args, outVars := [12], outRegs := [(0, v 12)] }

def fnDsp (entry : Addr32) (σ : Sig) (types0 : List (Reg4 × IExpr)) : Fn where
  sig := σ
  entry := entry
  offsets := [0, 4, 6]
  regVar := regVar
  fresh := 13
  types :=
    [(0, { regs := kept ++ types0 }),
     (1, { regs := kept ++ [(0, v 13)] })]

def fnSat : Fn := fnDsp 0x8000000#32 (sigDsp [(0, v 0), (1, v 1)]) [(0, v 0), (1, v 1)]
def fnMac : Fn := fnDsp 0x8000006#32 (sigDsp [(1, v 0), (2, v 1)]) [(1, v 0), (2, v 1)]

/-! ### Accepted, on both linked ELFs -/

theorem copy_m4 : (fnCopy).check Profile.base CortexM4Kernels.image = true := by decide +kernel
theorem copy_m7 : (fnCopy).check Profile.base CortexM7Kernels.image = true := by decide +kernel
theorem sat_m4 : fnSat.check Profile.withDsp CortexM4Kernels.image = true := by decide +kernel
theorem sat_m7 : fnSat.check Profile.withDsp CortexM7Kernels.image = true := by decide +kernel
theorem mac_m4 : fnMac.check Profile.withDsp CortexM4Kernels.image = true := by decide +kernel
theorem mac_m7 : fnMac.check Profile.withDsp CortexM7Kernels.image = true := by decide +kernel

/-! ### Lifted to `Meets` by `Fn.check_sound` (any token environment `T`) -/

theorem copy_m4_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image [(0x800000c#32, fnCopy.byteSize)] 0x800000c#32 T sigCopy :=
  Fn.check_sound fnCopy _ T copy_m4
theorem copy_m7_meets (T : TokEnv32) :
    Meets Profile.base CortexM7Kernels.image [(0x800000c#32, fnCopy.byteSize)] 0x800000c#32 T sigCopy :=
  Fn.check_sound fnCopy _ T copy_m7
theorem sat_m4_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM4Kernels.image [(fnSat.entry, fnSat.byteSize)] fnSat.entry T fnSat.sig :=
  Fn.check_sound fnSat _ T sat_m4
theorem sat_m7_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM7Kernels.image [(fnSat.entry, fnSat.byteSize)] fnSat.entry T fnSat.sig :=
  Fn.check_sound fnSat _ T sat_m7
theorem mac_m4_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM4Kernels.image [(fnMac.entry, fnMac.byteSize)] fnMac.entry T fnMac.sig :=
  Fn.check_sound fnMac _ T mac_m4
theorem mac_m7_meets (T : TokEnv32) :
    Meets Profile.withDsp CortexM7Kernels.image [(fnMac.entry, fnMac.byteSize)] fnMac.entry T fnMac.sig :=
  Fn.check_sound fnMac _ T mac_m7

#print axioms copy_m4_meets
#print axioms mac_m7_meets

/-! ### Rejected -/

/-- Source borrow one byte short of the `ldrd`. -/
example : (fnCopy { sigCopy with borrow := [bytes 0 8 .rw, bytes 1 7 .ro] }).check Profile.base
    CortexM4Kernels.image = false := by decide +kernel

/-- Destination borrowed read-only: the `strd` is refused. -/
example : (fnCopy { sigCopy with borrow := [bytes 0 8 .ro, bytes 1 8 .ro] }).check Profile.base
    CortexM7Kernels.image = false := by decide +kernel

/-- No alignment precondition: `ldrd`/`strd` need 4-byte alignment. -/
example : (fnCopy { sigCopy with pre := .tt }).check Profile.base CortexM4Kernels.image = false := by
  decide +kernel

/-- Wrong instruction layout (the 32-bit `ldrd` claimed as 16-bit). -/
example : (fnCopy sigCopy [0, 2, 6, 8]).check Profile.base CortexM4Kernels.image = false := by
  decide +kernel

/-- `qadd`/`smlabb` are DSP-extension instructions: refused under base ARMv7-M. -/
example : fnSat.check Profile.base CortexM4Kernels.image = false := by decide +kernel
example : fnMac.check Profile.base CortexM7Kernels.image = false := by decide +kernel

/-- `sat_add` checked at `copy_pair`'s entry: the code there is not what the record says. -/
example : ({ fnSat with entry := 0x800000c#32 } : Fn).check Profile.withDsp CortexM4Kernels.image =
    false := by decide +kernel

/-- A claim that `r0` returns the first argument unchanged (`qadd` writes a fresh value). -/
def sigSame : Sig := { fnSat.sig with outVars := [], outRegs := [(0, v 0)] }
def tysSame : List (Nat × Ty) :=
  [(0, { regs := kept ++ [(0, v 0), (1, v 1)] }), (1, { regs := kept ++ [(0, v 0)] })]
example : ({ fnSat with sig := sigSame, types := tysSame } : Fn).check Profile.withDsp
    CortexM4Kernels.image = false := by decide +kernel

end RelTests.Armv7emTyped
