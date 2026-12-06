import NoCompiler.Rel.Composition
import NoCompiler.Rel.Composition.ImageStep

/-! Transport an existing proof between linked images at shared addresses.
The theorem keeps the entry state, permissions, domain and postcondition
intact. An exit into a changed region still needs a continuation proof. -/

namespace NoCompiler.Code

/-- A domain containing only the recorded instruction entry addresses. -/
def entryDomain (entries : List (Word × BitVec 32)) : Dom :=
  entries.map fun (pc, _) => (pc, 1)

theorem entryDomain_contains {entries : List (Word × BitVec 32)} {pc : Word}
    (inside : (entryDomain entries).mem pc) :
    ∃ word, (pc, word) ∈ entries := by
  unfold entryDomain Shared.Dom.mem at inside
  rw [List.any_eq_true] at inside
  obtain ⟨region, member, yes⟩ := inside
  obtain ⟨⟨a,w⟩, inside, eq⟩ := List.mem_map.mp member
  subst region
  have delta : (pc-a).toNat < 1 := of_decide_eq_true yes
  have same : pc = a := by bv_omega
  exact ⟨w, same.symm ▸ inside⟩

theorem entryDomain_fetch {L R : Code} {entries : List (Word × BitVec 32)}
    (left : L.Binds entries) (right : R.Binds entries) {pc : Word}
    (inside : (entryDomain entries).mem pc) : L.fetch pc = R.fetch pc := by
  obtain ⟨word, member⟩ := entryDomain_contains inside
  rw [left.fetch member, right.fetch member]

end NoCompiler.Code

namespace NoCompiler.Rel

theorem reuseDecodedRegion {L R : Code} {P : Perm} {D : Dom}
    {Q : State → Prop} {s : State}
    (agree : ∀ pc, D.mem pc → L.instr pc = R.instr pc)
    (proof : Exec L P D Q s) : Exec R P D Q s := by
  have transport : ∀ {u}, Reach L P D (fun t => Final D t ∧ Q t) u →
      Reach R P D (fun t => Final D t ∧ Q t) u := by
    intro u run
    induction run with
    | done h => exact .done h
    | @step u inside path _ rest =>
      have eqStep (v : State) : Step L P u v ↔ Step R P u v :=
        step_iff_of_same_decode (agree u.pc inside)
      obtain ⟨v, move⟩ := path
      exact .step inside ⟨v, (eqStep v).mp move⟩ (fun v move => rest v ((eqStep v).mpr move))
  exact transport proof

theorem reuseLinkedEntries {L R : Code} {P : Perm} {entries : List (Word × BitVec 32)}
    {Q : State → Prop} {s : State}
    (left : L.Binds entries) (right : R.Binds entries)
    (proof : Exec L P (Code.entryDomain entries) Q s) :
    Exec R P (Code.entryDomain entries) Q s :=
  reuseDecodedRegion (fun _ inside => by
    unfold Code.instr
    rw [Code.entryDomain_fetch left right inside]) proof

end NoCompiler.Rel

namespace NoCompiler.A64.Rel

theorem reuseDecodedRegion {L R : Code} {P : Perm} {D : Dom}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (agree : ∀ pc, D.mem pc → instrAt L pc = instrAt R pc ∧ extAt L pc = extAt R pc)
    (proof : Exec L P D Q s) : Exec R P D Q s := by
  induction proof with
  | done h => exact .done h
  | @step u inside path _ rest =>
    obtain ⟨same, ext⟩ := agree u.pc inside.1
    have eqStep (v : Arm64.State) : Step L P u v ↔ Step R P u v :=
      step_iff_of_same_decode same ext
    obtain ⟨v, move⟩ := path
    exact .step inside ⟨v, (eqStep v).mp move⟩ (fun v move => rest v ((eqStep v).mpr move))

theorem reuseLinkedEntries {L R : Code} {P : Perm} {entries : List (Word × BitVec 32)}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (left : L.Binds entries) (right : R.Binds entries)
    (proof : Exec L P (Code.entryDomain entries) Q s) :
    Exec R P (Code.entryDomain entries) Q s :=
  reuseDecodedRegion (fun _ inside => by
    have same := Code.entryDomain_fetch left right inside
    exact ⟨by unfold instrAt; rw [same], by unfold extAt; rw [same]⟩) proof

end NoCompiler.A64.Rel
