import NoCompiler.A64.Adequacy
import TypedTests.A64Sum

/-
B-13 on a verified function (docs/typed/decisions.md, A64-T3): the kernel-checked AArch64 `sum` of
TypedTests/A64Sum.lean, seen on the machine (`A64.HwStep`, upstream's step relation without
hooks). From an entry state with the code loaded executable and not writable under the
signature's permission, under a supervisor-call handler that keeps to the system-call contract, every machine execution steps only
as the permission allows while in the code, returns with the signature's exit conditions, and
terminates. Standard axioms only.
-/
namespace TypedTests.A64Adequacy
open NoCompiler NoCompiler.A64 TypedTests.A64Sum

theorem sum_hw (T : Typed.TokEnv) (svc : Arm64.State → Arm64.State) (hsvc : Adequacy.HandlerOk svc)
    {a : Typed.Val × Typed.TokFp}
    {s : Arm64.State}
    (he : Entry [(fn.entry, 4 * fn.size)] fn.entry s) (hpre : (Sig.spec sig T).pre a s)
    (hm : Mapped ((Sig.spec sig T).perm a s) s.mem)
    (hp : A64.Protected code ((Sig.spec sig T).perm a s)) (hl : code.LoadedA s.mem) :
    (∀ t, HwRun svc [(fn.entry, 4 * fn.size)] s t → InD [(fn.entry, 4 * fn.size)] t →
      (∃ t', HwStep svc t t') ∧
        ∀ t', HwStep svc t t' → A64.Step code ((Sig.spec sig T).perm a s) t t') ∧
    (∀ t, HwRun svc [(fn.entry, 4 * fn.size)] s t → ¬ InD [(fn.entry, 4 * fn.size)] t →
      (Sig.spec sig T).Done a s t) ∧
    ¬ ∃ f : Nat → Arm64.State, f 0 = s ∧
      ∀ n, InD [(fn.entry, 4 * fn.size)] (f n) ∧ HwStep svc (f n) (f (n + 1)) :=
  VerifiedImg.hw (sum_meets T) svc hsvc he hpre hm hp hl

/-- info: 'TypedTests.A64Adequacy.sum_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_hw

end TypedTests.A64Adequacy
