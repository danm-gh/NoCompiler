import NoCompiler.Rel.Composition.Point

namespace NoCompiler.Rel

/-- Range containment for linked function domains, including addresses near word wraparound. -/
theorem replacementDom_sub {l r : Word} {nL nR : Nat}
    (h : (r - l).toNat + nR ≤ nL) : Shared.Dom.sub [(r, nR)] [(l, nL)] := by
  intro x hx
  change Shared.Dom.mem [(r, nR)] x at hx
  change Shared.Dom.mem [(l, nL)] x
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hx ⊢
  have e : x - l = (x - r) + (r - l) := by bv_omega
  rw [e, BitVec.toNat_add]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- Moving to the replacement entry keeps the original caller domain if its code range is
    contained in the original range. -/
theorem replacementEntry {DL DR : Dom} {eL eR : Word} {s : State}
    (h : DR.sub DL) (he : Entry DL eL s) : Entry DR eR (s.setPc eR) :=
  ⟨rfl, he.live, fun hr => he.ret (h _ hr), he.retAligned, he.sp⟩

/-- Input-register bindings and the pure precondition do not affect the exit contract. -/
theorem replacementDone {σL σR : Typed.Sig} {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp}
    {s s' : State} (h : {σR with inRegs := σL.inRegs, pre := σL.pre} = σL)
    (hd : (σR.spec T).Done a s s') : (σL.spec T).Done a s s' := by
  rw [← h]
  exact hd

/-- The same input-only changes also leave the permitted execution unchanged. -/
theorem replacementExec {σL σR : Typed.Sig} {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp}
    {c : Code} {D : Dom} {s : State} (h : {σR with inRegs := σL.inRegs, pre := σL.pre} = σL)
    (hex : Exec c ((σR.spec T).perm a s) D ((σR.spec T).Done a s) s) :
    Exec c ((σL.spec T).perm a s) D ((σL.spec T).Done a s) s := by
  rw [← h]
  exact hex

/-- RV64's primary ABI result plus all explicitly declared output registers. -/
def replacementObs (σ : Typed.Sig) : Obs :=
  ⟨([10] ++ σ.outRegs.map Prod.fst).eraseDups, σ.stack⟩

end NoCompiler.Rel
