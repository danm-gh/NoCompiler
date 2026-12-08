import NoCompiler.Shared.Cap
import NoCompiler.Shared.MOp
import NoCompiler.Typed.Checker.Presburger

/-!
M6 (docs/implementation/soundness.md): the typed store rule for byte capabilities with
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
def fieldWidth (k : Nat) (f : Field) : Nat := if f.byte then 1 else if f.w4 then 4 else k

/-- The address of a field. -/
def fieldAddr (b : BytesCap) (f : Field) : IExpr := b.base.add (.lit f.off)

/-- A store of `n` bytes at `a` of the value `v` (`none`: unknown) keeps the field `f` of `b`:
    it lies before or after the field, or it is the field's own store of a value of its type. -/
def fieldStoreOk (ent : Constr → Bool) (k : Nat) (b : BytesCap) (a : IExpr) (n : Nat)
    (v : Option IExpr) (f : Field) : Bool :=
  ent (.le (a.add (.lit n)) (fieldAddr b f)) ||
  ent (.le ((fieldAddr b f).add (.lit (fieldWidth k f))) a) ||
  (!f.w4 && n == fieldWidth k f && ent (.eq a (fieldAddr b f)) &&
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
    (f.w4 = false ∧ n = fieldWidth k f ∧ A = b.base.eval ι + f.off ∧
      (f.byte = false → (V.toNat : Int) % 2 ^ w = f.ty.eval ι % 2 ^ w) ∧
      (f.byte = true → ((V.toNat % 256 : Nat) : Int) = f.ty.eval ι))

/-- The low byte of a word that is `e` modulo `2^w` (`8 ≤ w`) is `e` modulo 256. -/
theorem lowByte_of_hasInt {ι : Val} {V : BitVec w} {e : IExpr} (hw : 8 ≤ w) (h : HasIntW w ι V e) :
    ((V.toNat % 256 : Nat) : Int) = e.eval ι % 256 := by
  unfold HasIntW at h
  have hd : (256 : Int) ∣ 2 ^ w := by
    have : (2 : Int) ^ w = 2 ^ 8 * 2 ^ (w - 8) := by rw [← Int.pow_add]; congr 1; omega
    rw [this]; exact Int.dvd_mul_right _ _
  have : (V.toNat : Int) % 2 ^ w % 256 = e.eval ι % 2 ^ w % 256 := by rw [h]
  rw [Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd] at this
  rw [Int.natCast_emod]; exact this

theorem fieldStoreOk_case {k : Nat} (hk : 0 < k) (hkw : 8 * k = w) {ent : Constr → Bool} {ι : Val}
    (hent : ∀ p, ent p = true → p.holds ι)
    {b : BytesCap} {a : IExpr} {n : Nat} {v : Option IExpr} {V : BitVec w}
    (hV : ∀ e, v = some e → HasIntW w ι V e) {f : Field} (h : fieldStoreOk ent k b a n v f = true) :
    FieldStoreCase k ι b (a.eval ι) n V f := by
  have hh : ∀ p, ent p = true → p.eval ι = true := hent
  unfold fieldStoreOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
  rcases h with (h | h) | ⟨⟨⟨h4, hn⟩, heq⟩, e, rfl, hty, hb⟩
  · left; have := hh _ h; simp [Constr.eval, fieldAddr] at this; omega
  · right; left; have := hh _ h; simp [Constr.eval, fieldAddr] at this; omega
  · right; right
    have h1 := hh _ heq; have h2 := hh _ hty
    simp [Constr.eval, fieldAddr] at h1 h2
    refine ⟨by simpa using h4, hn, by omega, fun _ => ?_, fun hby => ?_⟩
    · have := hV e rfl; unfold HasIntW at this; rw [this, h2]
    · have hb' : ent (.le (.lit 0) f.ty) = true ∧ ent (Constr.lt f.ty (.lit 256)) = true := by
        simpa [hby] using hb
      have h3 := hh _ hb'.1; have h4 := hh _ hb'.2
      simp [Constr.eval, Constr.lt] at h3 h4
      rw [lowByte_of_hasInt (by omega) (hV e rfl), h2]; omega

/-- A field holds after a change of memory that keeps its bytes. -/
theorem fieldHolds_of_agree {k : Nat} {ι : Val} {b : BytesCap} {f : Field} {m m' : BitVec w → Byte}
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
    split at hf
    · rename_i h4
      rw [if_pos h4]
      obtain ⟨k1, k2, k3, k4, k5⟩ := hf
      refine ⟨k1, k2, k3, k4, ?_⟩
      rw [readLE_congr (n := 4) (fun j hj => (hm j (by simp [hby, h4]; exact hj)).symm)]
      exact k5
    · rename_i h4
      rw [if_neg h4]
      obtain ⟨k1, k2, k3⟩ := hf
      refine ⟨k1, k2, ?_⟩
      have : readW w k m' (BitVec.ofInt w (b.base.eval ι + f.off)) =
          readW w k m (BitVec.ofInt w (b.base.eval ι + f.off)) := by
        unfold readW
        rw [readLE_congr (n := k) (fun j hj => (hm j (by simp [hby, h4]; exact hj)).symm)]
      rw [this]; exact k3

/-- The field's own store: a field inside the range (aligned, for a word field) holds after
    a store of exactly its bytes of a value of its type. -/
theorem fieldHolds_write {k : Nat} (hkw : 8 * k = w) {ι : Val} {b : BytesCap}
    {f : Field} {m : BitVec w → Byte} {V : BitVec w}
    (h0 : 0 ≤ b.base.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w)
    (h4 : f.w4 = false) (hin : (f.off : Int) + fieldWidth k f ≤ b.len.eval ι)
    (hal : f.byte = false → (b.base.eval ι + f.off) % k = 0)
    (hw : f.byte = false → (V.toNat : Int) % 2 ^ w = f.ty.eval ι % 2 ^ w)
    (hb : f.byte = true → ((V.toNat % 256 : Nat) : Int) = f.ty.eval ι) :
    CapW.fieldHolds k ι (writeLE m (BitVec.ofInt w (b.base.eval ι + f.off)) V.toNat
      (fieldWidth k f)) b f := by
  have hVlt := V.isLt
  unfold CapW.fieldHolds
  unfold fieldWidth at hin ⊢
  split
  · rename_i hby
    simp only [hby, ite_true] at hin ⊢
    refine ⟨hin, ?_⟩
    simp only [writeLE, ite_true, BitVec.toNat_ofNat]
    exact hb hby
  · rename_i hby
    have hby' : f.byte = false := by simpa using hby
    simp only [hby', h4, Bool.false_eq_true, ite_false] at hin ⊢
    refine ⟨hin, hal hby', ?_⟩
    have hpow : (256 : Nat) ^ k = 2 ^ w := by rw [← hkw, Nat.pow_mul]
    have hnle : k ≤ 2 ^ w := by have := Nat.lt_two_pow_self (n := w); omega
    unfold readW HasIntW
    rw [readLE_writeLE_same _ _ _ hnle, hpow, Nat.mod_eq_of_lt hVlt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hVlt]
    exact hw hby'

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
  have hin : (f.off : Int) + fieldWidth k f ≤ b.len.eval ι := by
    unfold CapW.fieldHolds at hf; unfold fieldWidth
    split at hf
    · simp_all
    · split at hf <;> simp_all
  have hfw : 0 < fieldWidth k f := by unfold fieldWidth; split <;> (try split) <;> omega
  have hFA := toNat_ofInt_of (w := w) (a := b.base.eval ι + f.off) (by omega) (by omega)
  rcases hc with hc | hc | ⟨h4, hn, hA, hV, hby⟩
  · apply fieldHolds_of_agree hf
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
  · apply fieldHolds_of_agree hf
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
  · have haddr : addr = BitVec.ofInt w (b.base.eval ι + f.off) :=
      BitVec.eq_of_toNat_eq (by omega)
    subst haddr hn
    have hal : f.byte = false → (b.base.eval ι + f.off) % k = 0 := by
      intro hb; unfold CapW.fieldHolds at hf; simp [hb, h4] at hf; exact hf.2.1
    exact fieldHolds_write hkw h0 h2 h4 hin hal hV hby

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
  have := fieldStoreOk_case hk hkw hent hV (List.all_eq_true.1 hok f hf)
  rwa [← ha] at this

/-! ### Flow-sensitive fields: what a store leaves known -/

/-- The constant offset of `a` from `base`, when the difference has no variables. -/
def constOffset (a base : IExpr) : Option Int :=
  if (a.sub base).toLin.t.isEmpty then some (a.sub base).toLin.c else none

theorem constOffset_eval {a base : IExpr} {c : Int} (h : constOffset a base = some c) (ι : Val) :
    a.eval ι = base.eval ι + c := by
  unfold constOffset at h
  split at h
  · rename_i ht
    cases h
    have := IExpr.eval_toLin ι (a.sub base)
    simp only [Lin.eval, List.isEmpty_iff] at this ht
    rw [ht] at this
    simp [Lin.evalT] at this
    omega
  · cases h

/-- The field a store of `n` bytes of `v` at `a` creates in `b`: a word (`n = k`, aligned) or
    a constant byte, at a constant offset inside the range. -/
def newField (ent : Constr → Bool) (k : Nat) (b : BytesCap) (a : IExpr) (n : Nat)
    (v : Option IExpr) : Option Field :=
  match v, constOffset a b.base with
  | some e, some off =>
    if 0 ≤ off && ent (.le (a.add (.lit n)) (b.base.add b.len)) then
      if n == k && ent (.dvd k a) then some ⟨off.toNat, e, false, false⟩
      else if n == 1 then
        match constOffset e (.lit 0) with
        | some c => some ⟨off.toNat, .lit (c % 256), true, false⟩
        | none => none
      else none
    else none
  | _, _ => none

/-- The fields of `b` after a store of `n` bytes of `v` at `a`: those the store provably misses,
    and the one it writes. -/
def storeFields (ent : Constr → Bool) (k : Nat) (b : BytesCap) (a : IExpr) (n : Nat)
    (v : Option IExpr) : List Field :=
  let keep := b.fields.filter fun g =>
    ent (.le (a.add (.lit n)) (fieldAddr b g)) ||
    ent (.le ((fieldAddr b g).add (.lit (fieldWidth k g))) a)
  match newField ent k b a n v with
  | some g => g :: keep
  | none => keep

/-- The field a store creates holds after it. -/
theorem newField_holds {k : Nat} (hk : 0 < k) (hkw : 8 * k = w) {ent : Constr → Bool}
    {ι : Val} (hent : ∀ p, ent p = true → p.holds ι) {b : BytesCap}
    (h0 : 0 ≤ b.base.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w)
    {m : BitVec w → Byte} {a : IExpr} {v : Option IExpr} {addr V : BitVec w} {n : Nat}
    (ha : (addr.toNat : Int) = a.eval ι)
    (hV : ∀ e, v = some e → HasIntW w ι V e) {g : Field} (hng : newField ent k b a n v = some g) :
    CapW.fieldHolds k ι (writeLE m addr V.toNat n) b g := by
  have hh : ∀ p, ent p = true → p.eval ι = true := hent
  have e2 := natCast_two_pow w
  have hw8 : 8 ≤ w := by omega
  unfold newField at hng
  cases hv : v with
  | none => simp [hv] at hng
  | some e =>
    cases ho : constOffset a b.base with
    | none => simp [hv, ho] at hng
    | some off =>
      simp only [hv, ho] at hng
      have hA := constOffset_eval ho ι
      by_cases hc : (decide (0 ≤ off) && ent (.le (a.add (.lit n)) (b.base.add b.len))) = true
      · rw [if_pos hc] at hng
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hpos, hcov⟩ := hc
        have hcov := hh _ hcov
        simp [Constr.eval] at hcov
        have hoffnat : ((off.toNat : Nat) : Int) = off := Int.toNat_of_nonneg hpos
        have haddr : addr = BitVec.ofInt w (b.base.eval ι + ((off.toNat : Nat) : Int)) := by
          apply BitVec.eq_of_toNat_eq
          have := toNat_ofInt_of (w := w) (a := b.base.eval ι + ((off.toNat : Nat) : Int))
            (by omega) (by have := addr.isLt; omega)
          omega
        by_cases hwd : (n == k && ent (.dvd k a)) = true
        · rw [if_pos hwd] at hng
          simp only [Bool.and_eq_true, beq_iff_eq] at hwd
          obtain ⟨hnk, hdvd⟩ := hwd
          have hdvd := hh _ hdvd
          simp [Constr.eval] at hdvd
          cases hng
          subst hnk
          have hfw : fieldWidth n (⟨off.toNat, e, false, false⟩ : Field) = n := by simp [fieldWidth]
          rw [haddr, ← hfw]
          refine fieldHolds_write hkw h0 h2 rfl ?_ ?_ ?_ (by simp)
          · simp [fieldWidth]; omega
          · intro _; rw [hoffnat, ← hA]; exact_mod_cast hdvd
          · intro _; have := hV e hv; unfold HasIntW at this; exact this
        · rw [if_neg hwd] at hng
          by_cases hn1 : (n == 1) = true
          · rw [if_pos hn1] at hng
            simp only [beq_iff_eq] at hn1
            subst hn1
            cases hcc : constOffset e (.lit 0) with
            | none => simp [hcc] at hng
            | some c =>
              simp only [hcc, Option.some.injEq] at hng
              subst hng
              have hc0 := constOffset_eval hcc ι
              simp at hc0
              have hfw : fieldWidth k (⟨off.toNat, .lit (c % 256), true, false⟩ : Field) = 1 := by
                simp [fieldWidth]
              rw [haddr, ← hfw]
              refine fieldHolds_write hkw h0 h2 rfl ?_ (by simp) (by simp) ?_
              · simp [fieldWidth]; omega
              · intro _
                rw [lowByte_of_hasInt hw8 (hV e hv), hc0]; simp
          · rw [if_neg hn1] at hng; cases hng
      · rw [if_neg hc] at hng; cases hng

/-- Every field `storeFields` leaves holds in the memory after the store. -/
theorem storeFields_holds {k : Nat} (hk : 0 < k) (hkw : 8 * k = w) {ent : Constr → Bool}
    {ι : Val} (hent : ∀ p, ent p = true → p.holds ι) {b : BytesCap}
    (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w)
    {m : BitVec w → Byte} {a : IExpr} {v : Option IExpr} {addr V : BitVec w} {n : Nat}
    (ha : (addr.toNat : Int) = a.eval ι) (hAn : (addr.toNat : Int) + n ≤ 2 ^ w)
    (hV : ∀ e, v = some e → HasIntW w ι V e) (hf : ∀ g ∈ b.fields, CapW.fieldHolds k ι m b g) :
    ∀ g ∈ storeFields ent k b a n v, CapW.fieldHolds k ι (writeLE m addr V.toNat n) b g := by
  have hh : ∀ p, ent p = true → p.eval ι = true := hent
  have hkeep : ∀ g ∈ b.fields.filter (fun g =>
      ent (.le (a.add (.lit n)) (fieldAddr b g)) ||
      ent (.le ((fieldAddr b g).add (.lit (fieldWidth k g))) a)),
      CapW.fieldHolds k ι (writeLE m addr V.toNat n) b g := by
    intro g hg
    rw [List.mem_filter] at hg
    obtain ⟨hgm, hg⟩ := hg
    refine fieldHolds_store hk hkw h0 h1 h2 hAn (hf g hgm) ?_
    simp only [Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · left; have := hh _ hg; simp [Constr.eval, fieldAddr] at this; omega
    · right; left; have := hh _ hg; simp [Constr.eval, fieldAddr] at this; omega
  unfold storeFields
  split
  · rename_i g hng
    intro g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact newField_holds hk hkw hent h0 h2 ha hV hng
    · exact hkeep g' hg'
  · exact hkeep

/-! ### Loads of known fields -/

/-- A load of a field's bytes at the field's address reads the field's value: a word field
    by a word load (signed or not: the word is the machine width), a byte field by an
    unsigned byte load. -/
theorem fieldHolds_load {k : Nat} (hk : 0 < k) (hkw : 8 * k = w) {ι : Val} {b : BytesCap}
    {f : Field} {m : BitVec w → Byte} {acc : Shared.Access} {addr : BitVec w}
    (hf : CapW.fieldHolds k ι m b f) (haddr : addr = BitVec.ofInt w (b.base.eval ι + f.off))
    (hn : acc.bytes = fieldWidth k f) (hs : acc.signed = false ∨ f.byte = false)
    (h4 : f.w4 = true → acc.signed = true ∧ 32 ≤ w) :
    HasIntW w ι (Shared.loadVal m acc addr) f.ty := by
  subst haddr
  unfold CapW.fieldHolds at hf
  unfold fieldWidth at hn
  split at hf
  · rename_i hby
    have hs' : acc.signed = false := by simpa [hby] using hs
    simp only [hby, ite_true] at hn
    apply HasIntW.of_toNat
    have hlt := (m (BitVec.ofInt w (b.base.eval ι + f.off))).isLt
    have h8 : 256 ≤ 2 ^ w := by
      have : (2 : Nat) ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    simp only [Shared.loadVal, hs', hn, Bool.false_eq_true, ite_false, readLE, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    have := hf.2; push_cast; omega
  rename_i hby
  split at hf
  · -- a 4-byte field: the signed 32-bit word, sign-extended
    rename_i hw4
    obtain ⟨hsg, h32⟩ := h4 hw4
    have hn' : acc.bytes = 4 := by simpa [hby, hw4] using hn
    obtain ⟨_, _, hlo, hhi, hx⟩ := hf
    generalize hv : readLE m (BitVec.ofInt w (b.base.eval ι + f.off)) 4 = v at hx
    have hvlt : v < 2 ^ 32 := by
      have := readLE_lt m (BitVec.ofInt w (b.base.eval ι + f.off)) 4
      rw [hv] at this; simpa using this
    unfold Shared.loadVal HasIntW
    simp only [hn', hsg, ite_true, hv]
    have hti : ((BitVec.ofNat (8 * 4) v).signExtend w).toInt = (BitVec.ofNat 32 v).toInt :=
      BitVec.toInt_signExtend_of_le h32
    have hmod : ∀ (n : Nat) (V : BitVec n), ((V.toNat : Int)) % 2 ^ n = V.toInt % 2 ^ n := by
      intro n V; rw [BitVec.toInt_eq_toNat_cond]; split <;> simp
    rw [hmod, hn', hti]
    have hx32 := hmod 32 (BitVec.ofNat 32 v)
    have hl := BitVec.le_toInt (BitVec.ofNat 32 v)
    have hu := BitVec.toInt_lt (x := BitVec.ofNat 32 v)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt] at hx32
    have he : (BitVec.ofNat 32 v).toInt = f.ty.eval ι := by
      simp only [Nat.add_one_sub_one] at hl hu
      omega
    rw [he]
  · rename_i hw4
    have hn' : acc.bytes = k := by simpa [hby, hw4] using hn
    have h3 := hf.2.2
    unfold readW at h3
    have hlt : readLE m (BitVec.ofInt w (b.base.eval ι + f.off)) k < 2 ^ w := by
      have := readLE_lt m (BitVec.ofInt w (b.base.eval ι + f.off)) k
      rwa [show (256 : Nat) ^ k = 2 ^ w by rw [← hkw, Nat.pow_mul]] at this
    unfold Shared.loadVal
    simp only [hn']
    split
    · subst hkw
      rw [hn', BitVec.signExtend_eq]; exact h3
    · exact h3

end NoCompiler.Generic.Typed
