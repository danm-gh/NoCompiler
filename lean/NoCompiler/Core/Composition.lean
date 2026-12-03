import NoCompiler.Core.Reach

/-!
Composing verified replacement regions with unchanged machine steps. A common derivation
makes each side reach the same exact intermediate state at every replacement boundary.
The caller supplies the legal domains, the proof of a shared step, and each region's
permission-checked reachability theorem.
-/
namespace NoCompiler.Core

variable {σ : Type}

namespace Reach

/-- Reuse a proof for a smaller code domain with the same machine and permissions. -/
theorem widen {step : σ → σ → Prop} {small large post : σ → Prop} {s : σ}
    (run : Reach step small post s) (inside : ∀ u, small u → large u) :
    Reach step large post s :=
  run.lift inside (fun _ _ h => h) (fun _ _ _ _ h => h)

/-- Enter a callee, execute it in its own domain, then resume in the caller.
    The entry contract supplies the callee's permissions and register facts via
    `entry`. The continuation receives both the return contract and the fact
    that execution left the callee domain. -/
theorem call {step : σ → σ → Prop} {caller callee entry returned post : σ → Prop} {s : σ}
    (transfer : Reach step caller entry s)
    (inside : ∀ u, callee u → caller u)
    (body : ∀ u, entry u → Exec step callee returned u)
    (resume : ∀ u, ¬ callee u → returned u → Reach step caller post u) :
    Reach step caller post s :=
  transfer.trans fun u hu => ((body u hu).widen inside).trans
    fun v ⟨outside, result⟩ => resume v outside result

/-- A branch region may establish different entry facts for each continuation. -/
theorem branch {step : σ → σ → Prop} {dom yes no post : σ → Prop} {s : σ}
    (test : Reach step dom (fun u => yes u ∨ no u) s)
    (taken : ∀ u, yes u → Reach step dom post u)
    (fallthrough : ∀ u, no u → Reach step dom post u) :
    Reach step dom post s :=
  test.trans fun u h => h.elim (taken u) (fallthrough u)

end Reach

/-- Both images can continue together after either a shared instruction or an exact-state
    replacement. Each replacement may use a different number of machine steps. -/
inductive CommonReach (left right : σ → σ → Prop) (inLeft inRight : σ → Prop)
    (Q : σ → Prop) : σ → Prop
  | done {s : σ} : Q s → CommonReach left right inLeft inRight Q s
  | shared {s : σ} : inLeft s → inRight s →
      (∀ t, left s t ↔ right s t) → (∃ t, left s t) →
      (∀ t, left s t → CommonReach left right inLeft inRight Q t) →
      CommonReach left right inLeft inRight Q s
  | replacement {s t : σ} :
      Reach left inLeft (· = t) s → Reach right inRight (· = t) s →
      CommonReach left right inLeft inRight Q t →
      CommonReach left right inLeft inRight Q s

theorem CommonReach.sound {left right : σ → σ → Prop} {inLeft inRight Q : σ → Prop}
    {s : σ} (h : CommonReach left right inLeft inRight Q s) :
    Reach left inLeft Q s ∧ Reach right inRight Q s := by
  induction h with
  | done hq => exact ⟨.done hq, .done hq⟩
  | shared hL hR same hex _ ih =>
    obtain ⟨t, ht⟩ := hex
    exact ⟨.step hL ⟨t, ht⟩ (fun u hu => (ih u hu).1),
           .step hR ⟨t, (same t).mp ht⟩ (fun u hu => (ih u ((same u).mpr hu)).2)⟩
  | replacement hL hR _ ih =>
    exact ⟨hL.trans (fun _ e => e.symm ▸ ih.1), hR.trans (fun _ e => e.symm ▸ ih.2)⟩

/-- When the shared goal is a state outside both domains, each image establishes it at exit. -/
theorem CommonReach.exec {left right : σ → σ → Prop} {inLeft inRight Q : σ → Prop}
    {s : σ} (h : CommonReach left right inLeft inRight Q s)
    (exit : ∀ t, Q t → ¬ inLeft t ∧ ¬ inRight t) :
    Exec left inLeft Q s ∧ Exec right inRight Q s :=
  ⟨h.sound.1.mono (fun t hq => ⟨(exit t hq).1, hq⟩),
   h.sound.2.mono (fun t hq => ⟨(exit t hq).2, hq⟩)⟩

/-- Compose bounded loop iterations with different machine states on the two sides.
    The invariant can relate any part of those states. Exact boundary witnesses let
    each unary reachability proof cover every execution of its own iteration. -/
theorem pairedLoop {left right : σ → σ → Prop} {inLeft inRight : σ → Prop}
    (inv : Nat → σ → σ → Prop)
    (iteration : ∀ n l r, inv (n + 1) l r →
      ∃ l' r', Reach left inLeft (· = l') l ∧
        Reach right inRight (· = r') r ∧ inv n l' r') :
    ∀ n l r, inv n l r →
      ∃ l' r', Reach left inLeft (· = l') l ∧
        Reach right inRight (· = r') r ∧ inv 0 l' r' := by
  intro n
  induction n with
  | zero =>
    intro l r h
    exact ⟨l, r, .done rfl, .done rfl, h⟩
  | succ n ih =>
    intro l r h
    obtain ⟨lm, rm, hl, hr, hm⟩ := iteration n l r h
    obtain ⟨lf, rf, hlf, hrf, hf⟩ := ih lm rm hm
    exact ⟨lf, rf, hl.trans (fun _ eq => eq.symm ▸ hlf),
      hr.trans (fun _ eq => eq.symm ▸ hrf), hf⟩

end NoCompiler.Core
