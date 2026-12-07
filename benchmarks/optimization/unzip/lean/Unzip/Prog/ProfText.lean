import Unzip.Prog.Cert
import Unzip.Prog.Prof

/-!
# The profile check carried to `cWL`

`ProfSeg s`: the segment's code is words that pass `profW` (`ProfAll`, per segment, kernel).
Every aligned pc of `.text` is in a segment (`cover`, kernel), so `cWL` there is an instruction
of the profile.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Rel.Replace

def ProfSeg (s : Seg L Nat) : Prop :=
  ∃ ws : Array (BitVec 32), s.codeL = A64.instrAt ⟨s.base, ws⟩ ∧ profW s.base ws s.n = true

/-- The domain's pcs, from `main`. -/
def domPc (k : Nat) : Word := BitVec.ofNat 64 (0x21b404 + 4 * k)

/-- An aligned pc of the domain is one of `domPc k`, `k < 25 335`. -/
theorem domPc_of {p : Word} (ht : inText p = true) (ha : p.toNat % 4 = 0) :
    ∃ k, k < 25335 ∧ p = domPc k := by
  simp only [inText, decide_eq_true_eq] at ht
  refine ⟨(p.toNat - 0x21b404) / 4, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [domPc, BitVec.toNat_ofNat]
  omega

def coverOk : Bool := (List.range 25335).all fun k => (tree.find 4 (domPc k)).isSome

/-- Every pc of the domain is in a segment. -/
theorem cover : coverOk = true := by decide +kernel

theorem prof_text_of (hall : tree.All ProfSeg) {p : Word} (ht : inText p = true)
    (ha : p.toNat % 4 = 0) : ∃ i, cWL p = some i ∧ profOk i = true := by
  obtain ⟨k, hk, rfl⟩ := domPc_of ht ha
  have hc := List.all_eq_true.mp cover k (List.mem_range.mpr hk)
  rw [Option.isSome_iff_exists] at hc
  obtain ⟨⟨s, j⟩, hf⟩ := hc
  obtain ⟨⟨ws, hcode, hp⟩, hi⟩ := STree.find_some hall hf
  obtain ⟨hoff, hj⟩ := Seg.idx_some hi
  have hpe : domPc k = s.base + BitVec.ofNat 64 (4 * j) := by
    have hlt : 4 * j < 2 ^ 64 := by
      have := BitVec.isLt (domPc k - s.base)
      omega
    have e : domPc k - s.base = BitVec.ofNat 64 (4 * j) := by
      apply BitVec.eq_of_toNat_eq
      rw [hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [← e, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨i, hi', hpi⟩ := profW_spec hp hj
  refine ⟨i, ?_, hpi⟩
  unfold cWL
  rw [hf]
  dsimp only
  rw [hcode, hpe]
  exact hi'

end NoCompiler.Unzip.Prog
