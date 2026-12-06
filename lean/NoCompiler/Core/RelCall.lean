import NoCompiler.Core.CallProof
import NoCompiler.Core.RelComposition

/-!
Relational call contracts on the shared call model (`Core.CallProof`; agreed with D in
v4/coord.md, 2026-12-06 04:54; docs/implementation/replacement-notes.md §5).

There is one call model. `CallContract` describes the shape of one call (target, return
address, callee domain, argument values, stack bytes, delegated permissions `loans`), and an ISA
establishes its `Holds` through `CallTarget.abi_sound` (D's M7). A relational contract adds, on
top of one shape per side, a relation between the two entry states (`Rin`) and a relation
between the two exit states that also sees the entries (`Rout`).

- `RelContract.Refines`: the callee pair meets the contract. It is `Core.RegionRefines` of the
  two callees, each run under its own delegated permission in its own domain, from entries where
  both shapes hold and `Rin` relates them. A checker supplies it from its public theorem.
- `RelContract.seg`: inside a caller (permission `P ≥ loans`), every finished left run through
  the callee is matched by a finished right run with `Rout`, given the left callee run is total
  under its loans (the original's totality, e.g. from its typed certificate).
- `RelSim.ofCalls`: the one composition theorem. A caller relation whose every running pair
  either takes a segment of its own (shared code, as in `RelSim.seg`) or sits at a callee entry
  with a met contract whose `Rout` gives the relation back is a `RelSim` of the two programs.

Nothing here depends on an ISA. ISA instances supply concrete `Rin`/`Rout` (e.g. agreement on
registers and on memory outside a zone).
-/
namespace NoCompiler.Core

/-- A relational call contract: the call shape on each side and the relational pre/post. -/
structure RelContract (T : CallTarget) where
  left : CallContract T
  right : CallContract T
  /-- The two entry states. -/
  Rin : T.State → T.State → Prop
  /-- The two entry states, then the two exit states. -/
  Rout : T.State → T.State → T.State → T.State → Prop

namespace RelContract
variable {T : CallTarget}

/-- The region contract of the call under the parent permissions `PL`, `PR`: both shapes hold at
    the entries and `Rin` relates them; the exits meet `Rout`. -/
def region (k : RelContract T) (PL PR : T.Perm) : RegionContract T.State where
  Rin l r := k.left.Holds PL l ∧ k.right.Holds PR r ∧ k.Rin l r
  Rout := k.Rout

/-- **The callee pair meets the contract**: `RegionRefines` of the two callees, each under its
    delegated permission in its domain. -/
def Refines (k : RelContract T) (imgL imgR : T.Image) (PL PR : T.Perm) : Prop :=
  RegionRefines (T.step imgL k.left.loans) (T.step imgR k.right.loans) (T.inD k.left.callee)
    (T.inD k.right.callee) (k.region PL PR)

/-- A run under a larger permission, from a state whose run under the smaller permission is
    total in the domain, is a run under the smaller permission (`CallTarget.step_restrict` at each
    step). -/
theorem run_restrict {img : T.Image} {P Q : T.Perm} {D : T.Dom} (hPQ : T.permLe P Q)
    {s f : T.State} (run : Run (T.step img Q) (T.inD D) s f)
    (tot : Reach (T.step img P) (T.inD D) (fun u => ¬ T.inD D u) s) :
    Run (T.step img P) (T.inD D) s f := by
  induction run with
  | done hn => exact .done hn
  | step hin hst _ ih =>
    cases tot with
    | done hn => exact absurd hin hn
    | step _ hex hall =>
      obtain ⟨s', hs'⟩ := hex
      have hP := T.step_restrict hPQ hs' hst
      exact .step hin hP (ih (hall _ hP))

/-- A run under a smaller permission is a run under a larger one. -/
theorem run_mono {img : T.Image} {P Q : T.Perm} {D : T.Dom} (hPQ : T.permLe P Q)
    {s f : T.State} (run : Run (T.step img P) (T.inD D) s f) : Run (T.step img Q) (T.inD D) s f := by
  induction run with
  | done hn => exact .done hn
  | step hin hst _ ih => exact .step hin (T.step_mono hPQ hst) ih

/-- **A met contract inside the callers.** From entries where both shapes hold and `Rin` relates
    them, with the left callee run total under its loans: every finished left run through the
    callee (under the caller's `PL`) is matched by a finished right run (under `PR`) with
    `Rout`. -/
theorem seg (k : RelContract T) {imgL imgR : T.Image} {PL PR : T.Perm}
    (h : k.Refines imgL imgR PL PR) (lowL : T.permLe k.left.loans PL)
    (lowR : T.permLe k.right.loans PR) {l r : T.State} (hl : k.left.Holds PL l)
    (hr : k.right.Holds PR r) (hin : k.Rin l r)
    (tot : Exec (T.step imgL k.left.loans) (T.inD k.left.callee) (fun _ => True) l) :
    ∀ l', Run (T.step imgL PL) (T.inD k.left.callee) l l' →
      ∃ r', Run (T.step imgR PR) (T.inD k.right.callee) r r' ∧ k.Rout l r l' r' := by
  intro l' run
  have tot' : Reach (T.step imgL k.left.loans) (T.inD k.left.callee)
      (fun u => ¬ T.inD k.left.callee u) l := Reach.mono (fun _ h => h.1) tot
  obtain ⟨r', hr', hout⟩ :=
    RegionRefines.matchRun h ⟨hl, hr, hin⟩ tot l' (run_restrict lowL run tot')
  exact ⟨r', run_mono lowR hr', hout⟩

end RelContract

/-- A callee entry of a related pair: a contract the callee pair meets, delegated within the
    callers' permissions and domains, holding at the two states, with the left callee run total,
    and whose `Rout` gives the callers' relation `Inv` back. -/
def AtCall {T : CallTarget} (imgL imgR : T.Image) (PL PR : T.Perm) (domL domR : T.Dom)
    (Inv : T.State → T.State → Prop) (l r : T.State) : Prop :=
  ∃ k : RelContract T, k.Refines imgL imgR PL PR ∧
    T.permLe k.left.loans PL ∧ T.permLe k.right.loans PR ∧
    T.domSub k.left.callee domL ∧ T.domSub k.right.callee domR ∧
    T.inD k.left.callee l ∧ k.left.Holds PL l ∧ k.right.Holds PR r ∧ k.Rin l r ∧
    Exec (T.step imgL k.left.loans) (T.inD k.left.callee) (fun _ => True) l ∧
    ∀ l' r', k.Rout l r l' r' → Inv l' r'

/-- **The composition theorem of calls.** A relation `Inv` of the two programs (images `imgL`,
    `imgR`, permissions `PL`, `PR`, domains `domL`, `domR`) whose running pairs each either take a
    segment of their own (`own`: shared code, as in `RelSim.seg`) or are at a callee entry with a
    met contract (`AtCall`) is a `RelSim`. -/
theorem RelSim.ofCalls {T : CallTarget} {imgL imgR : T.Image} {PL PR : T.Perm}
    {domL domR : T.Dom} {Inv obs : T.State → T.State → Prop}
    (dom : ∀ l r, Inv l r → (T.inD domL l ↔ T.inD domR r))
    (final : ∀ l r, Inv l r → ¬ T.inD domL l → obs l r)
    (step : ∀ l r, Inv l r → T.inD domL l →
      (∃ DL DR : T.State → Prop, DL l ∧ (∀ u, DL u → T.inD domL u) ∧
        (∀ u, DR u → T.inD domR u) ∧
        ∀ l', Run (T.step imgL PL) DL l l' → ∃ r', Run (T.step imgR PR) DR r r' ∧ Inv l' r') ∨
      AtCall imgL imgR PL PR domL domR Inv l r) :
    RelSim (T.step imgL PL) (T.step imgR PR) (T.inD domL) (T.inD domR) Inv obs where
  dom := dom
  final := final
  seg := by
    intro l r inv hl
    rcases step l r inv hl with own | ⟨k, href, lowL, lowR, subL, subR, hin, hHl, hHr, hR, tot, back⟩
    · exact own
    · refine ⟨T.inD k.left.callee, T.inD k.right.callee, hin, fun u hu => T.inD_mono subL hu,
        fun u hu => T.inD_mono subR hu, fun l' run => ?_⟩
      obtain ⟨r', hr', hout⟩ := k.seg href lowL lowR hHl hHr hR tot l' run
      exact ⟨r', hr', back l' r' hout⟩

end NoCompiler.Core
