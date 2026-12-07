import NoCompiler.Typed.Checker.Assuming
import NoCompiler.ISA.AArch64.Typed.Api

/-!
# Residual obligations on AArch64

As on RV64 (`NoCompiler/Typed/Checker/Assuming.lean`): the queries `qs` are proved outside the
checker and become lemmas of the function (`Fn.lemmas`, used by every entailment through
`STy.byLemma`); `Fn.check_sound*_assuming` hold for every proof of the queries, so the check is
evaluated before they are proved (`nocompiler_safe … assuming qs`).
-/
namespace NoCompiler.A64
open NoCompiler.Typed (Query Lemma TokEnv)

/-- `f` with the lemmas `ls`. Signature, entry, size, callees and record are `f`'s. -/
def Fn.assuming (f : Fn) (ls : List Lemma) : Fn := { f with lemmas := f.lemmas ++ ls }

/-- `Fn.check_sound` (a leaf, `Meets`) with residual obligations. -/
theorem Fn.check_sound_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hn : f.callees = []) (hp : f.sig.isPartial = false) :
    Meets c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  Fn.check_sound (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hn hp

/-- `Fn.check_soundF` (a leaf, `MeetsF` = `ISA.AArch64.Typed.MeetsTotal`) with residual
    obligations. -/
theorem Fn.check_soundF_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hn : f.callees = []) (hp : f.sig.isPartial = false) :
    MeetsF c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  Fn.check_soundF (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hn hp

/-- `Fn.check_soundP0` (a leaf, `MeetsFP` = `MeetsPartial`) with residual obligations. -/
theorem Fn.check_soundP0_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hn : f.callees = []) :
    MeetsFP c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  Fn.check_soundP0 (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hn

/-- `Fn.check_soundIn` (with callees, `MeetsF`) with residual obligations. -/
theorem Fn.check_soundIn_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) {D : Dom} (hp : f.sig.isPartial = false)
    (hD : Shared.Dom.sub [(f.entry, 4 * f.size)] D) (hcall : f.CalleesOk c D T) :
    MeetsF c D f.entry T f.sig :=
  Fn.check_soundIn (f.assuming (Lemma.ofValid qs hv)) c T hp hD hcall (h hv)

/-- `Fn.check_soundP` (with callees, `MeetsFP`) with residual obligations. -/
theorem Fn.check_soundP_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) {D : Dom}
    (hD : Shared.Dom.sub [(f.entry, 4 * f.size)] D) (hcall : f.CalleesOk c D T) :
    MeetsFP c D f.entry T f.sig :=
  Fn.check_soundP (f.assuming (Lemma.ofValid qs hv)) c T hD hcall (h hv)

end NoCompiler.A64
