import NoCompiler.Tactic.Armv7EM

/-!
# `nocompiler_safe` on ARMv7E-M (Thumb-2), with a residual goal

`copy_pair` of `fixtures/armv7em/kernels-cortex-m4.elf` (0x800000c): `ldrd r2, r1, [r1]`;
`strd r2, r1, [r0]`; `bx lr`. It copies 8 bytes from `r1` to `r0`, and `ldrd`/`strd` need both
addresses 4-aligned. The record is the one `nocompiler safe check --export-lean` writes
(`examples/typed/thumb/copy_pair.lean`), with one change: the caller does not promise `4 ∣ dst`
directly, only `4 ∣ 3·dst`.

1. The Thumb-2 checker's arithmetic does not derive `4 ∣ dst` from `4 ∣ 3·dst` (that takes the
   inverse of 3 mod 4), so `fn.check` rejects the record.
2. That entailment is the residual `Query` (`residuals`). `nocompiler_obligations` turns it into
   the goal `residual_0` in integer arithmetic (`∀ ι, 3 * ι 0 % 4 = 0 → ι 0 % 4 = 0`), closed by
   `omega` once `v 0` is evaluated: `residuals_valid`.
3. `nocompiler_safe fn assuming residuals using residuals_valid` checks the record with the
   residual as a lemma (a fact at every point) and gives `Meets` (`Armv7em.Fn.check_sound_assuming`).
-/
namespace LeanExamples.ThumbSafe
open NoCompiler NoCompiler.Armv7em
open NoCompiler.Typed (Sig IExpr Constr Query)

/-- `lr`, `r4`..`r11`, `sp` ↦ entry variables 2..11 (the parameters are 0 and 1). -/
def regVar : List (Reg4 × Typed.Var) :=
  [(14, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8), (10, 9), (11, 10), (13, 11)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)

def v (x : Typed.Var) : IExpr := ⟨0, [(1, x)]⟩

def bytes (x : Typed.Var) (n : Int) (m : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨v x, ⟨n, []⟩, m, false, []⟩⟩, []⟩

/-- `4 ∣ 3·dst` and `4 ∣ src`. -/
def pre : Constr := .and (.dvd 4 ⟨0, [(3, 0)]⟩) (.dvd 4 (v 1))

def sig : Sig :=
  { params := [0, 1], inRegs := [(0, v 0), (1, v 1)],
    borrow := [bytes 0 8 .rw, bytes 1 8 .ro], pre := pre }

def fn : Fn where
  sig := sig
  entry := 0x800000c#32
  offsets := [0, 4, 8, 10]
  regVar := regVar
  fresh := 12
  types :=
    [(0, { regs := kept ++ [(0, v 0), (1, v 1)], facts := [pre] }),
     (1, { regs := kept ++ [(0, v 0)], facts := [pre] }),
     (2, { regs := kept ++ [(0, v 0)], facts := [pre] })]

/-- The five halfwords of `copy_pair` at 0x800000c. -/
def code : Armv7em.Code :=
  ⟨0x800000c#32, #[0xe9d1#16, 0x2100#16, 0xe9c0#16, 0x2100#16, 0x4770#16]⟩

/-- Without the residual the checker rejects the record. -/
theorem fn_rejected : fn.check Profile.base code = false := by decide +kernel

/-- The residual: `4 ∣ 3·dst` gives `4 ∣ dst`. -/
def residuals : List Query := [⟨[.dvd 4 ⟨0, [(3, 0)]⟩], .dvd 4 (v 0)⟩]

theorem residuals_valid : Query.AllValid residuals := by
  nocompiler_obligations
  case residual_0 =>
    intro ι h
    have : IExpr.eval ι (v 0) = ι 0 := by simp [v, IExpr.eval]
    omega

/-- `copy_pair` meets its signature, from the record and the proved residual. -/
theorem copy_meets (T : TokEnv32) :
    Meets Profile.base code [(fn.entry, fn.byteSize)] fn.entry T sig := by
  nocompiler_safe fn assuming residuals using residuals_valid

/-- The total meaning (`ISA.Armv7EM.Typed.MeetsTotal`), by the same tactic. -/
theorem copy_meetsF (T : TokEnv32) :
    MeetsF Profile.base code [(fn.entry, fn.byteSize)] fn.entry T sig := by
  nocompiler_safe fn assuming residuals using residuals_valid

end LeanExamples.ThumbSafe
