import NoCompiler.Shared.Cap

/-!
M6 (docs/implementation/layered-soundness.md): the typed store rule for byte capabilities with
fields, stated and proved once for every address width `w` and field word of `k` bytes.

A store of `n` bytes at `a` keeps a field of a capability when it misses the field's bytes, or
when it overwrites exactly the field with a value of the field's type (`fieldStoreOk`). A
capability all of whose fields pass the check stays valid after the store (`valid_store`); the
ISA checkers decide the check with their own entailment and get the capability's validity in
the new memory from `fieldsStoreOk_valid`.
-/
namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Shared

/-- The bytes a field covers when a field word has `k` bytes. -/
def fieldWidth (k : Nat) (f : Field) : Nat := if f.byte then 1 else k

/-- The address of a field. -/
def fieldAddr (b : BytesCap) (f : Field) : IExpr := b.base.add (.lit f.off)

/-- A store of `n` bytes at `a` of the value `v` (`none`: unknown) keeps the field `f` of `b`:
    it lies before or after the field, or it is the field's own store of a value of its type. -/
def fieldStoreOk (ent : Constr → Bool) (k : Nat) (b : BytesCap) (a : IExpr) (n : Nat)
    (v : Option IExpr) (f : Field) : Bool :=
  ent (.le (a.add (.lit n)) (fieldAddr b f)) ||
  ent (.le ((fieldAddr b f).add (.lit (fieldWidth k f))) a) ||
  (n == fieldWidth k f && ent (.eq a (fieldAddr b f)) &&
    v.any fun e => ent (.eq e f.ty) &&
      (!f.byte || (ent (.le (.lit 0) f.ty) && ent (Constr.lt f.ty (.lit 256)))))

/-- Every field of `b` is kept by the store. -/
def fieldsStoreOk (ent : Constr → Bool) (k : Nat) (b : BytesCap) (a : IExpr) (n : Nat)
    (v : Option IExpr) : Bool :=
  b.fields.all (fieldStoreOk ent k b a n v)

variable {w : Nat}

/-- What `fieldStoreOk` means under a valuation: the store at `A` (as an integer) of `n` bytes
    of a word `V` misses the field or writes exactly the field's value. -/
def FieldStoreCase (k : Nat) (ι : Val) (b : BytesCap) (A : Int) (n : Nat) (V : BitVec w)
    (f : Field) : Prop :=
  A + n ≤ b.base.eval ι + f.off ∨ b.base.eval ι + f.off + fieldWidth k f ≤ A ∨
    (n = fieldWidth k f ∧ A = b.base.eval ι + f.off ∧ (V.toNat : Int) % 2 ^ w = f.ty.eval ι % 2 ^ w ∧
      (f.byte = true → 0 ≤ f.ty.eval ι ∧ f.ty.eval ι < 256))

theorem fieldStoreOk_case {ent : Constr → Bool} {ι : Val} (hent : ∀ p, ent p = true → p.holds ι)
    {k : Nat} {b : BytesCap} {a : IExpr} {n : Nat} {v : Option IExpr} {V : BitVec w}
    (hV : ∀ e, v = some e → HasIntW w ι V e) {f : Field} (h : fieldStoreOk ent k b a n v f = true) :
    FieldStoreCase k ι b (a.eval ι) n V f := by
  have hh : ∀ p, ent p = true → p.eval ι = true := hent
  unfold fieldStoreOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
  rcases h with (h | h) | ⟨⟨hn, heq⟩, e, rfl, hty, hb⟩
  · left; have := hh _ h; simp [Constr.eval, fieldAddr] at this; omega
  · right; left; have := hh _ h; simp [Constr.eval, fieldAddr] at this; omega
  · right; right
    have h1 := hh _ heq; have h2 := hh _ hty
    simp [Constr.eval, fieldAddr] at h1 h2
    refine ⟨hn, by omega, ?_, fun hby => ?_⟩
    · have := hV e rfl; unfold HasIntW at this; rw [this, h2]
    · have hb' : ent (.le (.lit 0) f.ty) = true ∧ ent (Constr.lt f.ty (.lit 256)) = true := by
        simpa [hby] using hb
      have h3 := hh _ hb'.1; have h4 := hh _ hb'.2
      simp [Constr.eval, Constr.lt] at h3 h4; omega

/-- A field holds after a change of memory that keeps its bytes. -/
theorem fieldHolds_of_agree {k : Nat} {ι : Val} {b : BytesCap} {f : Field} {m m' : BitVec w → Byte}
    (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w)
    (hf : CapW.fieldHolds k ι m b f)
    (hm : ∀ j < fieldWidth k f, m (BitVec.ofInt w (b.base.eval ι + f.off) + BitVec.ofNat w j) =
      m' (BitVec.ofInt w (b.base.eval ι + f.off) + BitVec.ofNat w j)) :
    CapW.fieldHolds k ι m' b f := by
  unfold CapW.fieldHolds at hf ⊢
  unfold fieldWidth at hm
  split at hf
  · rename_i hby
    rw [if_pos hby]
    refine ⟨hf.1, ?_⟩
    have := hm 0 (by simp [hby])
    simp only [BitVec.add_zero] at this
    rw [← this]; exact hf.2
  · rename_i hby
    rw [if_neg hby]
    obtain ⟨k1, k2, k3⟩ := hf
    refine ⟨k1, k2, ?_⟩
    have : readW w k m' (BitVec.ofInt w (b.base.eval ι + f.off)) =
        readW w k m (BitVec.ofInt w (b.base.eval ι + f.off)) := by
      unfold readW
      rw [readLE_congr (n := k) (fun j hj => (hm j (by simp [hby]; exact hj)).symm)]
    rw [this]; exact k3

/-- A store keeps a field it misses or overwrites with a value of the field's type
    (`8 * k = w`: a field word is a machine word). -/
theorem fieldHolds_store {k : Nat} (hk : 0 < k) (hkw : 8 * k = w) {ι : Val} {b : BytesCap}
    {f : Field} {m : BitVec w → Byte} {addr V : BitVec w} {n : Nat}
    (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w)
    (hAn : (addr.toNat : Int) + n ≤ 2 ^ w)
    (hf : CapW.fieldHolds k ι m b f) (hc : FieldStoreCase k ι b addr.toNat n V f) :
    CapW.fieldHolds k ι (writeLE m addr V.toNat n) b f := by
  have e2 := natCast_two_pow w
  have hoff := Int.natCast_nonneg f.off
  -- the field's bytes are inside the capability
  have hin : (f.off : Int) + fieldWidth k f ≤ b.len.eval ι := by
    unfold CapW.fieldHolds at hf; unfold fieldWidth
    split at hf <;> simp_all
  have hfw : 0 < fieldWidth k f := by unfold fieldWidth; split <;> omega
  have hFA := toNat_ofInt_of (w := w) (a := b.base.eval ι + f.off) (by omega) (by omega)
  rcases hc with hc | hc | ⟨hn, hA, hV, hby⟩
  · apply fieldHolds_of_agree h0 h1 h2 hf
    intro j hj
    refine (writeLE_other m addr V.toNat n _ ?_).symm
    have hx := toNat_add_ofNat (A := BitVec.ofInt w (b.base.eval ι + f.off)) (i := j) (by omega)
    rw [BitVec.toNat_sub]
    have := addr.isLt
    have hxlt := (BitVec.ofInt w (b.base.eval ι + f.off) + BitVec.ofNat w j).isLt
    generalize (BitVec.ofInt w (b.base.eval ι + f.off) + BitVec.ofNat w j).toNat = X at *
    generalize 2 ^ w = N at *
    rw [show N - addr.toNat + X = (X - addr.toNat) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · apply fieldHolds_of_agree h0 h1 h2 hf
    intro j hj
    refine (writeLE_other m addr V.toNat n _ ?_).symm
    have hx := toNat_add_ofNat (A := BitVec.ofInt w (b.base.eval ι + f.off)) (i := j) (by omega)
    rw [BitVec.toNat_sub]
    have := addr.isLt
    have hxlt := (BitVec.ofInt w (b.base.eval ι + f.off) + BitVec.ofNat w j).isLt
    generalize (BitVec.ofInt w (b.base.eval ι + f.off) + BitVec.ofNat w j).toNat = X at *
    generalize 2 ^ w = N at *
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · -- the store is the field's own
    have haddr : addr = BitVec.ofInt w (b.base.eval ι + f.off) :=
      BitVec.eq_of_toNat_eq (by omega)
    subst haddr
    have hVlt := V.isLt
    have hVn : (V.toNat : Int) % 2 ^ w = V.toNat := Int.emod_eq_of_lt (by omega) (by omega)
    unfold CapW.fieldHolds at hf ⊢
    split at hf
    · rename_i hb
      rw [if_pos hb]
      have hn1 : n = 1 := by simpa [fieldWidth, hb] using hn
      subst hn1
      refine ⟨hf.1, ?_⟩
      obtain ⟨t0, t1⟩ := hby hb
      have h8 : (256 : Int) ≤ 2 ^ w := by
        have : (2 : Nat) ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
        have : ((2 ^ 8 : Nat) : Int) ≤ ((2 ^ w : Nat) : Int) := by exact_mod_cast this
        rw [e2] at this; simpa using this
      have hty : f.ty.eval ι % 2 ^ w = f.ty.eval ι := Int.emod_eq_of_lt t0 (by omega)
      rw [hVn, hty] at hV
      simp only [writeLE, ite_true, BitVec.toNat_ofNat]
      have : (V.toNat : Int) < 256 := by omega
      rw [Nat.mod_eq_of_lt (by omega)]; exact hV
    · rename_i hb
      rw [if_neg hb]
      have hnk : n = k := by simpa [fieldWidth, hb] using hn
      subst hnk
      obtain ⟨k1, k2, _⟩ := hf
      refine ⟨k1, k2, ?_⟩
      have hpow : (256 : Nat) ^ n = 2 ^ w := by
        rw [← hkw, Nat.pow_mul]
      have hnle : n ≤ 2 ^ w := by
        have := Nat.lt_two_pow_self (n := w); omega
      unfold readW HasIntW
      rw [readLE_writeLE_same _ _ _ hnle, hpow, Nat.mod_eq_of_lt hVlt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hVlt]
      exact hV

/-- A byte capability stays valid after a store that keeps each of its fields. -/
theorem valid_store {k : Nat} (hk : 0 < k) (hkw : 8 * k = w) {T : TokEnvW w} {ι : Val}
    {F : TokFpW w} {m : BitVec w → Byte} {c : Cap} {b : BytesCap} (hck : c.kind = .bytes b)
    {addr V : BitVec w} {n : Nat} (hAn : (addr.toNat : Int) + n ≤ 2 ^ w)
    (hv : CapW.valid k T ι F m c) (hc : ∀ f ∈ b.fields, FieldStoreCase k ι b addr.toNat n V f) :
    CapW.valid k T ι F (writeLE m addr V.toNat n) c := by
  intro hg
  have hv := hv hg
  rw [hck] at hv ⊢
  obtain ⟨h0, h1, h2, hf, hu⟩ := hv
  exact ⟨h0, h1, h2, fun f hf' => fieldHolds_store hk hkw h0 h1 h2 hAn (hf f hf') (hc f hf'), hu⟩

/-- The checker's rule: a store whose fields pass `fieldsStoreOk` keeps the capability valid. -/
theorem fieldsStoreOk_valid {k : Nat} (hk : 0 < k) (hkw : 8 * k = w) {ent : Constr → Bool}
    {T : TokEnvW w} {ι : Val} (hent : ∀ p, ent p = true → p.holds ι) {F : TokFpW w}
    {m : BitVec w → Byte} {c : Cap} {b : BytesCap} (hck : c.kind = .bytes b)
    {a : IExpr} {v : Option IExpr} {addr V : BitVec w} {n : Nat}
    (ha : (addr.toNat : Int) = a.eval ι) (hAn : (addr.toNat : Int) + n ≤ 2 ^ w)
    (hV : ∀ e, v = some e → HasIntW w ι V e) (hok : fieldsStoreOk ent k b a n v = true)
    (hv : CapW.valid k T ι F m c) :
    CapW.valid k T ι F (writeLE m addr V.toNat n) c := by
  refine valid_store hk hkw hck hAn hv fun f hf => ?_
  have := fieldStoreOk_case hent hV (List.all_eq_true.1 hok f hf)
  rwa [← ha] at this

end NoCompiler.Generic.Typed
