import Unzip.Prog.Cert

/-!
# Every word of `.text` is an instruction of the profile

The kernel decodes each of the 25 335 words of the domain (`ProfN.lean`, generated: ten ranges)
and checks it is an instruction of the profile (`A64.access ≠ none`; so not `svc`). With it the
machine's step in `.text` is the lowered step wherever it does not fault (`Proc.lean`): the
obligation H-step shrinks to "no fault".
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.A64

def accNone : Access → Bool
  | .none => true
  | _ => false

/-- `i` is an instruction of the profile (at every state: `access_none_iff`). -/
def profOk (i : Arm64.Instr) : Bool := !accNone (access i default)

set_option maxHeartbeats 4000000 in
theorem access_none_iff (i : Arm64.Instr) (s s' : Arm64.State) :
    accNone (access i s) = accNone (access i s') := by
  cases i
  case simdLdSt1Multi isLoad _ _ _ _ _ _ _ => cases isLoad <;> rfl
  all_goals rfl

theorem access_ne_of_prof {i : Arm64.Instr} (h : profOk i = true) (s : Arm64.State) :
    access i s ≠ .none := by
  intro e
  have := access_none_iff i s default
  rw [e] at this
  simp only [profOk] at h
  rw [← this] at h
  simp [accNone] at h

/-- The domain's pcs, from `main`. -/
def domPc (k : Nat) : Word := BitVec.ofNat 64 (0x21b404 + 4 * k)

/-- The words `lo ..< lo + n` of the domain decode to instructions of the profile. -/
def profRange (lo n : Nat) : Bool :=
  (List.range n).all fun k => match cWL (domPc (lo + k)) with
    | some i => profOk i
    | none => false

theorem profRange_spec {lo n : Nat} (h : profRange lo n = true) {k : Nat} (hk : lo ≤ k)
    (hk' : k < lo + n) : ∃ i, cWL (domPc k) = some i ∧ profOk i = true := by
  have := List.all_eq_true.mp h (k - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (k - lo) = k by omega] at this
  revert this
  cases cWL (domPc k) with
  | none => intro h; cases h
  | some i => intro h; exact ⟨i, rfl, h⟩

/-- An aligned pc of the domain is one of `domPc k`, `k < 25 335`. -/
theorem domPc_of {p : Word} (ht : inText p = true) (ha : p.toNat % 4 = 0) :
    ∃ k, k < 25335 ∧ p = domPc k := by
  simp only [inText, decide_eq_true_eq] at ht
  refine ⟨(p.toNat - 0x21b404) / 4, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [domPc, BitVec.toNat_ofNat]
  omega

end NoCompiler.Unzip.Prog
