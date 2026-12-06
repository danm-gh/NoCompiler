import NoCompiler.Rel.Replacement.Mixed

/-!
H-miss of the table-free mixed replacement (docs/implementation/replacement-notes.md §15) split by the load's base
register.

- **H-sp** (`SpHypM`): at a reached running state outside the region, `sp` lies at least 2048
  bytes above the zone `Z` (bounded by `zhi`) and at least 2055 bytes below the top of the address
  space. A load with base `sp` (12-bit offset, at most 8 bytes) then reads above `Z`
  (`sp_miss`). This is a stack property of the original: its stack stays above its code.
- **H-miss-rest** (`MissRestM`): every other load (base register not `sp`) misses `Z`.

`missHypM_of_sp`: H-sp and H-miss-rest give `MissHypM`. Only loads read memory (`evs`: integer
loads, `flw`, `fld`); stores and other operations have no read events.
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv)

/-- The base register, offset and width of an operation that reads memory. -/
def loadBase : Operation → Option (Reg × BitVec 12 × Nat)
  | .integer (.load op _ rs1 off) => some (rs1, off, op.width)
  | .flw _ rs1 off => some (rs1, off, 4)
  | .fld _ rs1 off => some (rs1, off, 8)
  | .lr d _ rs1 => some (rs1, 0, RV64Mixed.amoBytes d)
  | .amo _ d _ rs1 _ => some (rs1, 0, RV64Mixed.amoBytes d)
  | _ => none

/-- Every read event of an operation is its load's access. -/
theorem evs_rd {w : Width} {op : Operation} {s : RV64Mixed.State} {a : Word} {n : Nat}
    (h : Ev.rd a n ∈ RV64MixedLower.evs (w, op) s) :
    ∃ rs1 off, loadBase op = some (rs1, off, n) ∧ a = ea s.integer rs1 off := by
  cases op with
  | integer i =>
    cases i <;> simp [RV64MixedLower.evs, RV64.Lower.evs] at h
    case load op rd rs1 off =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rs1, off, rfl, rfl⟩
  | flw _ rs1 off =>
    simp [RV64MixedLower.evs] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rs1, off, rfl, rfl⟩
  | fld _ rs1 off =>
    simp [RV64MixedLower.evs] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rs1, off, rfl, rfl⟩
  | lr d _ rs1 =>
    simp [RV64MixedLower.evs] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rs1, 0, rfl, by simp [ea]⟩
  | amo _ d _ rs1 _ =>
    simp only [RV64MixedLower.evs] at h
    split at h <;> simp at h
    all_goals (obtain ⟨rfl, rfl⟩ := h; exact ⟨rs1, 0, rfl, by simp [ea]⟩)
  | sc d _ rs1 _ =>
    simp only [RV64MixedLower.evs] at h
    split at h <;> simp at h
  | _ => simp [RV64MixedLower.evs] at h

/-- A read of at most 8 bytes at `sp` plus a 12-bit offset misses everything below `zhi` when
    `sp` is at least `zhi + 2048` and at least 2055 below the top. -/
theorem sp_miss {sp : Word} {off : BitVec 12} {zhi : Nat} (h1 : zhi + 2048 ≤ sp.toNat)
    (h2 : sp.toNat + 2055 < 2 ^ 64) {i : Nat} (hi : i < 8) :
    zhi ≤ (sp + off.signExtend 64 + BitVec.ofNat 64 i).toNat := by
  have ho := off.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_signExtend]
  simp only [BitVec.msb_eq_decide]
  split <;> simp_all <;> omega

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-sp** (input contract): at a reached running state outside the region `D`, `sp` lies at
    least 2048 above `zhi` and 2055 below the top of the address space. **The original program's
    stack stays above the replaced code.** -/
def SpHypM (D : Dom) (zhi : Nat) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.integer.pc →
    zhi + 2048 ≤ (l.integer.reg Reg.sp).toNat ∧ (l.integer.reg Reg.sp).toNat + 2055 < 2 ^ 64

/-- **H-miss-rest** (input contract): at a reached running state outside the region `D`, a load
    whose base is not `sp` misses `Z`. For a replacement, `Z` is the replaced code: **the original
    program never reads the replaced function's code as data.** -/
def MissRestM (D : Dom) (Z : Word → Prop) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.integer.pc → ∀ raw op,
    imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
    ∀ rs1 off n, loadBase op = some (rs1, off, n) → rs1 ≠ Reg.sp →
      ∀ i < n, ¬ Z (ea l.integer rs1 off + BitVec.ofNat 64 i)

variable {E imgL P s0}

theorem loadBase_width {op : Operation} {rs1 : Reg} {off : BitVec 12} {n : Nat}
    (h : loadBase op = some (rs1, off, n)) : n ≤ 8 := by
  cases op with
  | integer i =>
    cases i <;> simp [loadBase] at h
    case load lop _ _ _ =>
      obtain ⟨_, _, rfl⟩ := h
      cases lop <;> decide
  | flw | fld => simp [loadBase] at h; omega
  | lr d | amo _ d =>
    simp [loadBase] at h
    obtain ⟨_, _, rfl⟩ := h
    cases d <;> decide
  | _ => simp [loadBase] at h

/-- **H-miss from H-sp and H-miss-rest**, for a zone below `zhi`. -/
theorem missHypM_of_sp {D : Dom} {Z : Word → Prop} {zhi : Nat} (hZ : ∀ x, Z x → x.toNat < zhi)
    (hsp : SpHypM E imgL P s0 D zhi) (hrest : MissRestM E imgL P s0 D Z) :
    MissHypM E imgL P s0 D Z := by
  intro l reach hl hD raw op hf hd e he
  cases e with
  | wr => trivial
  | rd a n =>
    obtain ⟨rs1, off, hb, rfl⟩ := evs_rd he
    intro i hi
    by_cases hs : rs1 = Reg.sp
    · subst hs
      obtain ⟨h1, h2⟩ := hsp l reach hl hD
      intro hz
      have := hZ _ hz
      have := sp_miss (off := off) h1 h2 (i := i) (by have := loadBase_width hb; omega)
      simp only [ea] at *
      omega
    · exact hrest l reach hl hD raw op hf hd rs1 off n hb hs i hi

end

end NoCompiler.Rel.ReplaceMixed
