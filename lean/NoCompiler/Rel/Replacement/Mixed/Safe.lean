import NoCompiler.Rel.Replacement.Mixed
import NoCompiler.Rel.Replacement.Composition.SafeRV64

/-!
H-safe and H-term **derived from nocompiler's typed check** on the mixed machine
(docs/implementation/replacement-notes.md §14, option (b)).

A closed typed program accepted by `Typed.Prog.check`, its code bound in the mixed image
(`bindB`: every word fetched as an ordinary instruction decoding as in the fixed-width model, none
an `ecall`), is fault free (`FaultFreeS`) and terminates (`TermS`) on the mixed process
`stepM E img` inside its `main` domain, from every entry `main`'s signature admits, for every
environment `E` and floating-point registers. Chain: `Typed.Prog.check_sound_closed` (`Meets`),
`ReplaceSafeRV64.safe_of_meets` (`Exec` on `stepOf c`), `exec_lift` (`Exec` on the mixed
process), `exec_iff_safe_term`.
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceSafeRV64
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.Rel.RV64Mixed (Image)

/-- **H-safe and H-term from a function meeting its signature**, on the mixed process. -/
theorem safe_term_of_meets {img : Image} {c : Code} (hb : bindB img c = true) {D : Dom}
    {entry : Word} {T : Typed.TokEnv} {σ : Typed.Sig} (hM : Typed.Meets c D entry T σ)
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry D entry s0)
    (hpre : (σ.spec T).pre a s0) (E : SysEnv) (fp : NoCompiler.Reg → Word) :
    FaultFreeS (stepM E img) (inP D) { integer := s0, fp := fp } ∧ TermS (stepM E img) (inP D) { integer := s0, fp := fp } :=
  exec_iff_safe_term.mp
    (Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_lift (E := E) hb { integer := s0, fp := fp } (safe_of_meets hM he hpre).2.2))

/-- **H-safe and H-term from a closed typed program** whose `main` record has domain `D`. -/
theorem safe_term_of_prog {img : Image} {c : Code} (hb : bindB img c = true) {fs : List Typed.Fn}
    (hP : Typed.Prog.check c [] fs = true) {fM : Typed.Fn} {D : Dom}
    (hmain : (fM.entry, fM.sig, D) ∈ Typed.Prog.env [] fs) {T : Typed.TokEnv}
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry D fM.entry s0)
    (hpre : (fM.sig.spec T).pre a s0) (E : SysEnv) (fp : NoCompiler.Reg → Word) :
    FaultFreeS (stepM E img) (inP D) { integer := s0, fp := fp } ∧ TermS (stepM E img) (inP D) { integer := s0, fp := fp } :=
  safe_term_of_meets hb (Typed.Prog.check_sound_closed hP _ hmain) he hpre E fp

end NoCompiler.Rel.ReplaceMixed
