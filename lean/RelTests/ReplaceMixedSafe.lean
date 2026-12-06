import RelTests.ReplaceMain
import NoCompiler.Rel.ReplaceMixedSafe

/-!
H-safe and H-term **derived from the typed check** (docs/implementation/replacement-notes.md §14, option (b)) on a
small typed program: the original of `RelTests/ReplaceMain` (`examples/rel/replace_main_l.s`,
`main` calling `f` and `g`), placed in a mixed image (`codeImage`). Its closed typed program
`Left.prog` is checked on the image, and `main`'s environment domain covers the three functions.
For every environment, floating-point registers and entry `main`'s signature admits, the mixed
process is fault free and terminates in that domain: the hypotheses `refineM` takes as H-safe
and H-term, here not assumed.

Negative: the candidate's image does not bind the original's code (`bindB` fails), so the glue
does not apply to a mismatched image.
-/
namespace RelTests.ReplaceMixedSafe
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open RelTests.ReplaceMain

/-- The original's code in a mixed image. -/
def img : RV64Mixed.Image := codeImage F.codeL

/-- `main`'s domain in the typed program's environment: `main`, `f`, `g`. -/
def D : Dom := [(0x11120, 48), (0x11150, 8), (0x11158, 8)]

theorem bind_ok : bindB img F.codeL = true := by decide +kernel

theorem prog_ok : Typed.Prog.check F.codeL [] Left.prog = true := by decide +kernel

theorem main_env : (Left.fn_main.entry, Left.fn_main.sig, D) ∈ Typed.Prog.env [] Left.prog := by
  decide +kernel

/-- **H-safe and H-term of a typed original, derived.** -/
theorem safe_term (E : SysEnv) (fp : NoCompiler.Reg → Word) {T : Typed.TokEnv}
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry D Left.fn_main.entry s0)
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    FaultFreeS (stepM E img) (inP D) { integer := s0, fp := fp } ∧ TermS (stepM E img) (inP D) { integer := s0, fp := fp } :=
  safe_term_of_prog bind_ok prog_ok main_env he hpre E fp

#print axioms safe_term

/-! Negatives -/

/-- The candidate's image does not bind the original's code. -/
example : bindB (codeImage F.codeR) F.codeL = false := by decide +kernel

end RelTests.ReplaceMixedSafe
