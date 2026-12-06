import NoCompiler.ISA.Armv7EM.Adequacy

/-! Execute a bounded startup prefix using the typed proof machine's access
predicate. Successful replay proves termination at the boot-domain exit and
lifts to hardware execution when the code is loaded and protected. -/
namespace NoCompiler.Deployment.ThumbBootPrefix

open Armv7em

private def permits (rs : List Region32) (a : Addr32) (n : Nat) : Bool :=
  (List.range n).all fun i => rs.any fun r =>
    decide ((a + BitVec.ofNat 32 i - r.base).toNat < r.size)

private theorem permits_sound {rs : List Region32} {a : Addr32} {n : Nat}
    (ok : permits rs a n = true) :
    ∀ i < n, ∃ r ∈ rs, r.mem (a + BitVec.ofNat 32 i) := by
  intro i hi
  obtain ⟨r, hr, allow⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  refine ⟨r, hr, ?_⟩
  unfold Shared.Region.mem
  exact of_decide_eq_true allow

private def allowed (prof : Profile) (P : Perm32) (i : Instr) (s : State) : Bool :=
  match access prof i s with
  | .none => false
  | .pure => true
  | .rd a n => permits (P.rd ++ P.wr) a n
  | .wr a n => permits P.wr a n

private theorem allowed_sound {prof : Profile} {P : Perm32} {i : Instr} {s : State}
    (ok : allowed prof P i s = true) : InstrOk prof P i s := by
  cases h : access prof i s with
  | none => simp [allowed, h] at ok
  | pure => simp [InstrOk, h]
  | rd | wr =>
    simp only [allowed, h] at ok
    simpa only [InstrOk, h, Shared.Perm.canRead, Shared.Perm.canWrite,
      Shared.Perm.readable, Shared.Perm.writable] using permits_sound ok

private def inside (D : Dom32) (s : State) : Bool :=
  decide (D.mem s.pc ∧ s.halted = false)

def run (prof : Profile) (c : Code) (P : Perm32) (D : Dom32) : Nat → State → Option State
  | 0, s => if inside D s then none else some s
  | n + 1, s => do
    if !(inside D s) then none else
      let i ← c.instr s.pc
      if !(allowed prof P i s) then none else
        let s' ← Armv7em.exec prof i s
        run prof c P D n s'

theorem sound {prof : Profile} {c : Code} {P : Perm32} {D : Dom32}
    {n : Nat} {s out : State} (ok : run prof c P D n s = some out) :
    Armv7em.Exec prof c P D (· = out) s ∧
    (Armv7em.Protected c P → c.Loaded s.mem →
      Armv7em.HwRun prof D s out ∧ c.Loaded out.mem) := by
  induction n generalizing s with
  | zero =>
    simp only [run] at ok
    split at ok
    · contradiction
    · rename_i outside
      cases Option.some.inj ok
      exact ⟨.done ⟨by simpa [inside, Armv7em.InD] using outside, rfl⟩,
        fun _ loaded => ⟨.refl _, loaded⟩⟩
  | succ n ih =>
    have hd : Armv7em.InD D s := by
      by_cases h : Armv7em.InD D s
      · exact h
      · have no : inside D s = false := decide_eq_false h
        simp [run, no] at ok
    have yes : inside D s = true := decide_eq_true hd
    cases decoded : c.instr s.pc with
    | none => simp [run, yes, decoded] at ok
    | some i =>
      cases permit : allowed prof P i s with
      | false => simp [run, yes, decoded, permit] at ok
      | true =>
        cases executed : Armv7em.exec prof i s with
        | none => simp [run, yes, decoded, permit, executed] at ok
        | some next =>
          have hs : Armv7em.Step prof c P s next :=
            .exec hd.2 decoded (allowed_sound permit) executed
          have tail : run prof c P D n next = some out := by
            simpa [run, yes, decoded, permit, executed] using ok
          obtain ⟨execTail, hwTail⟩ := ih tail
          refine ⟨.step hd ⟨next, hs⟩ (fun _ other => ?_), fun hprot loaded => ?_⟩
          · cases Armv7em.Step.det hs other
            exact execTail
          · obtain ⟨hrun, hloaded⟩ := hwTail hprot (Armv7em.Loaded.of_step loaded hprot hs)
            exact ⟨.step hd (Armv7em.Step.toHw loaded hs) hrun, hloaded⟩

end NoCompiler.Deployment.ThumbBootPrefix
