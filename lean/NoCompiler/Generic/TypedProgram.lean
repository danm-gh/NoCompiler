import NoCompiler.Shared.Mem

namespace NoCompiler.Generic.Typed
open Shared

/-- A program point belongs to its function's extent or to a resolved callee's domain. -/
abbrev programDomain {w : Nat} {Sig : Type} (extent : BitVec w × Nat)
    (callees : List (BitVec w × Sig)) (lookup : BitVec w → Option (Sig × Dom w)) : Dom w :=
  extent :: callees.flatMap fun p =>
    match lookup p.1 with
    | some (_, domain) => domain
    | none => []

theorem extent_sub_program {w : Nat} {Sig : Type} {extent : BitVec w × Nat}
    {callees : List (BitVec w × Sig)} {lookup : BitVec w → Option (Sig × Dom w)} :
    Dom.sub [extent] (programDomain extent callees lookup) := by
  intro pc h
  obtain ⟨r, member, test⟩ := List.any_eq_true.1 h
  simp only [List.mem_singleton] at member
  subst r
  exact List.any_eq_true.2 ⟨extent, List.mem_cons_self .., test⟩

theorem callee_sub_program {w : Nat} {Sig : Type} {extent : BitVec w × Nat}
    {callees : List (BitVec w × Sig)} {lookup : BitVec w → Option (Sig × Dom w)}
    {p : BitVec w × Sig} {sig : Sig} {domain : Dom w}
    (member : p ∈ callees) (found : lookup p.1 = some (sig, domain)) :
    Dom.sub domain (programDomain extent callees lookup) := by
  intro pc inside
  obtain ⟨r, mem, test⟩ := List.any_eq_true.1 inside
  refine List.any_eq_true.2 ⟨r, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, member, ?_⟩), test⟩
  rw [found]
  exact mem

/-- Project a linked table to the signature-and-domain library used by the checker. -/
def frameLibrary {Fn Sig : Type} {w : Nat} (entry : Fn → BitVec w) (sig : Fn → Sig)
    (table : List (Fn × Dom w)) : List (BitVec w × Sig × Dom w) :=
  table.map fun (f, domain) => (entry f, sig f, domain)

theorem frameLibrary_member {Fn Sig : Type} {w : Nat} {entry : Fn → BitVec w}
    {sig : Fn → Sig} {table : List (Fn × Dom w)} {pc : BitVec w} {σ : Sig} {domain : Dom w}
    (member : (pc, σ, domain) ∈ frameLibrary entry sig table) :
    ∃ f, (f, domain) ∈ table ∧ entry f = pc ∧ sig f = σ := by
  obtain ⟨⟨f, d⟩, hf, eq⟩ := List.mem_map.1 member
  have ⟨pcEq, rest⟩ := Prod.mk.inj eq
  have ⟨sigEq, domainEq⟩ := Prod.mk.inj rest
  subst d
  exact ⟨f, hf, pcEq, sigEq⟩

/-- Check definitions in callee-first order, extending the checked environment at each body. -/
def checkProgram {Fn Env : Type} (checkBody : Env → Fn → Bool) (extend : Env → Fn → Env)
    (prior : Env) : List Fn → Bool
  | [] => true
  | f :: fs => checkBody prior f && checkProgram checkBody extend (extend prior f) fs

end NoCompiler.Generic.Typed
