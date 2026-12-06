import NoCompiler.Shared.MOp
import NoCompiler.Rel.Symbolic.NormSound

/-! Relational load and store terms over the shared 64-bit little-endian memory. -/
namespace NoCompiler.Generic.Rel

open NoCompiler.Rel (Tm Env nf)
open Shared (Access)

private def loadOp (a : Access) : Option LdOp :=
  match a.bytes, a.signed with
  | 1, false => some .lbu
  | 1, true => some .lb
  | 2, false => some .lhu
  | 2, true => some .lh
  | 4, false => some .lwu
  | 4, true => some .lw
  | 8, _ => some .ld
  | _, _ => none

private theorem loadOp_sound {acc : Access} {op : LdOp} (h : loadOp acc = some op)
    (mem : Word → Byte) (addr : Word) :
    NoCompiler.loadVal op mem addr = Shared.loadVal mem acc addr := by
  rcases acc with ⟨bytes, align, signed⟩
  rcases bytes with _ | _ | _ | _ | _ | _ | _ | _ | _ | bytes <;>
    cases signed <;> simp [loadOp] at h
  all_goals
    subst op
    simp [NoCompiler.loadVal, Shared.loadVal, read8, read16, read32, read64]

/-- Apply Gen's current path-specific resolver to a supported access. The resolver supplies
    the value. The lowering's access guard and alignment still govern whether a load succeeds. -/
def loadTerm (resolve : LdOp → Tm → Tm → Tm) (acc : Access) (mem addr : Tm) : Option Tm :=
  (loadOp acc).map fun op => resolve op mem addr

theorem loadTerm_sound {resolve : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hresolve : ∀ op m a, (resolve op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {acc : Access} {mem addr value : Tm} (h : loadTerm resolve acc mem addr = some value) :
    value.W ρ = Shared.loadVal (mem.M ρ) acc (addr.W ρ) := by
  obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (congrArg NoCompiler.Rel.V.W (hresolve op mem addr)).trans
    (loadOp_sound hop (mem.M ρ) (addr.W ρ))

theorem loadTerm_unsigned_bound {resolve : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hresolve : ∀ op m a, (resolve op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {acc : Access} {mem addr value : Tm} (h : loadTerm resolve acc mem addr = some value)
    (unsigned : acc.signed = false) : (value.W ρ).toNat < 2 ^ (8 * acc.bytes) := by
  rw [loadTerm_sound hresolve h, Shared.loadVal, unsigned]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by simpa [Nat.pow_mul] using Shared.readLE_lt (mem.M ρ) (addr.W ρ) acc.bytes)

/-- A store of the low bytes of its source, with native 64-bit address wraparound. -/
def storeTerm (acc : Access) (mem addr value : Tm) : Tm :=
  nf (.st acc.bytes mem addr value)

theorem storeTerm_sound (ρ : Env) (acc : Access) (mem addr value : Tm) :
    (storeTerm acc mem addr value).M ρ =
      Shared.writeLE (mem.M ρ) (addr.W ρ) (value.W ρ).toNat acc.bytes := by
  change ((nf (Tm.st acc.bytes mem addr value)).eval ρ).M = _
  rw [NoCompiler.Rel.nf_eval]
  exact Tm.M_st ρ _ _ _ _


private theorem widenSucc {w : Nat} (hw : w ≤ 64) (addr : BitVec w)
    (hnext : addr.toNat + 1 < 2 ^ w) :
    (addr + 1).setWidth 64 = addr.setWidth 64 + 1 ∧
      (addr + 1).toNat = addr.toNat + 1 := by
  have hcap : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
  have ha : addr.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le addr.isLt hcap
  have hn : (addr + 1).toNat = addr.toNat + 1 := by
    have hone : 1 < 2 ^ w := by omega
    rw [BitVec.toNat_add, show (1 : BitVec w).toNat = 1 by
      change 1 % 2 ^ w = 1
      exact Nat.mod_eq_of_lt hone, Nat.mod_eq_of_lt hnext]
  refine ⟨BitVec.eq_of_toNat_eq ?_, hn⟩
  rw [BitVec.toNat_setWidth, hn, Nat.mod_eq_of_lt (by omega), BitVec.toNat_add,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, show (1 : Word).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

/-- A 64-bit memory view agrees with a narrower view on a span that fits within the
    narrower address space. The input byte at each narrow address is identified by
    its unsigned 64-bit embedding. -/
theorem readLE_lowWidth {w : Nat} (hw : w ≤ 64) {mem : BitVec w → Byte}
    {wide : Word → Byte} (hmem : ∀ x, wide (x.setWidth 64) = mem x)
    {addr : BitVec w} {bytes : Nat} (span : addr.toNat + bytes ≤ 2 ^ w) :
    Shared.readLE wide (addr.setWidth 64) bytes = Shared.readLE mem addr bytes := by
  induction bytes generalizing addr with
  | zero => rfl
  | succ bytes ih =>
    simp only [Shared.readLE, hmem]
    cases bytes with
    | zero => rfl
    | succ bytes =>
      obtain ⟨haddr, hn⟩ := widenSucc hw addr (by omega)
      have hspan : (addr + 1).toNat + (bytes + 1) ≤ 2 ^ w := by rw [hn]; omega
      rw [← haddr, ih hspan]

private theorem narrowSignExtend {n w : Nat} (hw : w ≤ 64) (v : BitVec n) :
    (v.signExtend 64).setWidth w = v.signExtend w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hw
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, decide_eq_true hi,
    decide_eq_true hi64, Bool.true_and]

/-- The same path-local resolver can load from a narrower address space when the
    architectural access checks prove that the byte span fits. -/
theorem loadTerm_lowWidth {w : Nat} (hw : w ≤ 64)
    {resolve : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hresolve : ∀ op m a, (resolve op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {acc : Access} {mem addr value : Tm} (h : loadTerm resolve acc mem addr = some value)
    {bytes : BitVec w → Byte} {a : BitVec w}
    (hmem : ∀ x, mem.M ρ (x.setWidth 64) = bytes x)
    (ha : addr.W ρ = a.setWidth 64) (span : a.toNat + acc.bytes ≤ 2 ^ w) :
    (value.W ρ).setWidth w = Shared.loadVal bytes acc a := by
  rw [loadTerm_sound hresolve h, ha]
  unfold Shared.loadVal
  rw [readLE_lowWidth hw hmem span]
  split
  · exact narrowSignExtend hw _
  · exact BitVec.setWidth_ofNat_of_le hw _


/-- A successful store whose span fits in a narrower address space preserves the memory
    embedding on that space. The proof is bytewise and uses the shared modular write. -/
theorem writeLE_lowWidth {w : Nat} (hw : w ≤ 64) {mem : BitVec w → Byte}
    {wide : Word → Byte} (hmem : ∀ x, wide (x.setWidth 64) = mem x)
    {addr : BitVec w} {bytes : Nat} (span : addr.toNat + bytes ≤ 2 ^ w)
    (value : Nat) (x : BitVec w) :
    Shared.writeLE wide (addr.setWidth 64) value bytes (x.setWidth 64) =
      Shared.writeLE mem addr value bytes x := by
  induction bytes generalizing addr value with
  | zero => exact hmem x
  | succ bytes ih =>
    by_cases hx : x = addr
    · simp [Shared.writeLE, hx]
    · have hwx : x.setWidth 64 ≠ addr.setWidth 64 := by
        intro eq
        apply hx
        simpa [BitVec.setWidth_setWidth_of_le _ hw] using congrArg (BitVec.setWidth w) eq
      simp only [Shared.writeLE, hx, hwx, ↓reduceIte]
      cases bytes with
      | zero => exact hmem x
      | succ bytes =>
        obtain ⟨haddr, hn⟩ := widenSucc hw addr (by omega)
        have hspan : (addr + 1).toNat + (bytes + 1) ≤ 2 ^ w := by rw [hn]; omega
        rw [← haddr, ih hspan]

theorem storeTerm_lowWidth {w : Nat} (hw : w ≤ 64) {ρ : Env} (acc : Access)
    {mem addr value : Tm} {bytes : BitVec w → Byte} {a v : BitVec w}
    (hmem : ∀ x, mem.M ρ (x.setWidth 64) = bytes x)
    (ha : addr.W ρ = a.setWidth 64) (hv : value.W ρ = v.setWidth 64)
    (span : a.toNat + acc.bytes ≤ 2 ^ w) (x : BitVec w) :
    (storeTerm acc mem addr value).M ρ (x.setWidth 64) =
      Shared.writeLE bytes a v.toNat acc.bytes x := by
  rw [storeTerm_sound, ha, hv, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hw))]
  exact writeLE_lowWidth hw hmem span v.toNat x


/-- Bytes outside the narrow address space retain their wide-memory value. -/
theorem writeLE_outsideWidth {w : Nat} (hw : w ≤ 64) (mem : Word → Byte)
    {a : BitVec w} {bytes : Nat} (span : a.toNat + bytes ≤ 2 ^ w)
    (value : Nat) {x : Word} (outside : 2 ^ w ≤ x.toNat) :
    Shared.writeLE mem (a.setWidth 64) value bytes x = mem x := by
  apply Shared.writeLE_other
  have haNat : (a.setWidth 64).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw))]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, haNat]; omega), haNat]
  omega

theorem storeTerm_outsideWidth {w : Nat} (hw : w ≤ 64) {ρ : Env} (acc : Access)
    {mem addr value : Tm} {a : BitVec w}
    (ha : addr.W ρ = a.setWidth 64) (span : a.toNat + acc.bytes ≤ 2 ^ w)
    {x : Word} (outside : 2 ^ w ≤ x.toNat) :
    (storeTerm acc mem addr value).M ρ x = mem.M ρ x := by
  rw [storeTerm_sound, ha]
  exact writeLE_outsideWidth hw _ span _ outside


/-- Check whether a symbolic address differs from a known aligned address by a
    constant multiple of the alignment. -/
def alignedOffset (align : Nat) (base addr : Tm) : Bool :=
  ((NoCompiler.Rel.lin addr).sub (NoCompiler.Rel.lin base)).const?.any fun off =>
    off.toNat % align == 0

theorem alignedOffset_mod {w align : Nat} {base addr : Tm}
    (narrow : align ∣ 2 ^ w) (wide : align ∣ 2 ^ 64)
    (h : alignedOffset align base addr = true) (ρ : Env) :
    ((addr.W ρ).setWidth w).toNat % align = ((base.W ρ).setWidth w).toNat % align := by
  unfold alignedOffset at h
  cases hoff : ((NoCompiler.Rel.lin addr).sub (NoCompiler.Rel.lin base)).const? with
  | none => simp [hoff] at h
  | some off =>
  have hmod : off.toNat % align == 0 := by simpa [hoff] using h
  have hd := NoCompiler.Rel.LinW.const?_eval ρ hoff
  rw [NoCompiler.Rel.LinW.eval_sub, NoCompiler.Rel.lin_eval, NoCompiler.Rel.lin_eval] at hd
  have haddr : addr.W ρ = off + base.W ρ := by
    simpa only [BitVec.sub_add_cancel] using congrArg (· + base.W ρ) hd
  simp only [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ narrow]
  rw [haddr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ wide, Nat.add_mod,
    eq_of_beq hmod, Nat.zero_add, Nat.mod_mod]

end NoCompiler.Generic.Rel
