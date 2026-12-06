import NoCompiler.Deployment.ELF
import NoCompiler.ISA.RV64.Spec

/-! Finite image checks, following the `codeAgree`/fetch-index split from
NoCompiler's historical `LPS.Bridge.Image`. The check is consumed by Lean
and binds actual executable bytes independently of other initial memory. -/
namespace NoCompiler.Deployment

def Elf.overlay (elf : Elf) (other : Word → Byte) (a : Word) : Byte :=
  (elf.byte a).getD (other a)

def Elf.execByte (elf : Elf) (a : Word) : Bool :=
  elf.executable a && (elf.byte a).isSome

def codeCheck (elf : Elf) (c : Code) : Bool :=
  decide (aligned c.base 4) &&
  (List.range c.words.size).all (fun i =>
    fetchMem (elf.overlay (fun _ => 0)) (c.base + BitVec.ofNat 64 (4*i)) ==
      c.words[i]?.getD 0) &&
  (List.range (4*c.words.size)).all (fun i => elf.execByte (c.base + BitVec.ofNat 64 i))

theorem fetch_index {c : Code} {pc : Word} {w : BitVec 32} (h : c.fetch pc = some w) :
    ∃ i, i < c.words.size ∧ pc = c.base + BitVec.ofNat 64 (4*i) ∧ c.words[i]?.getD 0 = w := by
  unfold Code.fetch at h
  dsimp only at h
  split at h
  · rename_i hm
    have hi : (pc - c.base).toNat / 4 < c.words.size := by
      rcases Nat.lt_or_ge ((pc - c.base).toNat / 4) c.words.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at h
        cases h
    refine ⟨_, hi, ?_, ?_⟩
    · have e : 4 * ((pc - c.base).toNat / 4) = (pc - c.base).toNat := by omega
      rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    · rw [h]
      rfl
  · cases h

theorem fetch_byte_mem {c : Code} {pc : Word} {w : BitVec 32} (fetch : c.fetch pc = some w)
    {j : Nat} (hj : j < 4) : c.mem (pc + BitVec.ofNat 64 j) := by
  obtain ⟨i, hi, eq, _⟩ := fetch_index fetch
  unfold Code.mem
  rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm c.base, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem codeCheck_exec {elf : Elf} {c : Code} (ok : codeCheck elf c = true)
    {a : Word} (inside : c.mem a) : elf.execByte a = true := by
  have hi : (a-c.base).toNat < 4*c.words.size := inside
  simp only [codeCheck, Bool.and_eq_true] at ok
  have bytes := ok.2
  have item := List.all_eq_true.mp bytes _ (List.mem_range.mpr hi)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at item

theorem codeCheck_loaded {elf : Elf} {c : Code} (ok : codeCheck elf c = true)
    (other : Word → Byte) : c.Loaded (elf.overlay other) := by
  intro pc w fetch
  obtain ⟨i,hi,rfl,hw⟩ := fetch_index fetch
  simp only [codeCheck, Bool.and_eq_true] at ok
  have words := ok.1.2
  have exactWord := beq_iff_eq.mp (List.all_eq_true.mp words i (List.mem_range.mpr hi))
  have agree : readLE (elf.overlay (fun _ => 0)) (c.base+BitVec.ofNat 64 (4*i)) 4 =
      readLE (elf.overlay other) (c.base+BitVec.ofNat 64 (4*i)) 4 := by
    apply readLE_congr
    intro j hj
    have h := List.all_eq_true.mp ok.2 (4*i+j)
      (List.mem_range.mpr (by omega))
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    simp only [Elf.execByte, Bool.and_eq_true] at h
    have byte := h.2
    unfold Elf.overlay
    cases hval : elf.byte (c.base + BitVec.ofNat 64 (4*i) + BitVec.ofNat 64 j) <;>
      simp [hval] at byte ⊢
  unfold read32
  rw [← agree]
  exact exactWord.trans hw

theorem codeCheck_aligned {elf : Elf} {c : Code} (ok : codeCheck elf c = true) :
    aligned c.base 4 := by
  simp only [codeCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1

end NoCompiler.Deployment
