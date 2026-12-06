import NoCompiler.ISA.RV64.Machine

/-!
# Arithmetic behind the normal forms of `Rel/DagN.lean`

Sums of words split at bit `n` (`col_split`, `and_split`, from `split_div`/`split_mod` on natural
numbers), a low part folded back into its sum (`srl_fold`, `and_fold`), the disjoint `or`
(`or_eq_add`), and the carry of an addition of two sums of words (`carry_ovf`).
-/
namespace NoCompiler.Rel.DagN
open NoCompiler

/-- The sum of a list of words, modulo 2^64. -/
def wsum (ws : List Word) : Word := ws.foldr (· + ·) 0

/-- The sum of a list of words, as natural numbers. -/
def nsum (ws : List Word) : Nat := (ws.map BitVec.toNat).sum

theorem nsum_cons (w : Word) (ws : List Word) : nsum (w :: ws) = w.toNat + nsum ws := by
  simp [nsum]

theorem nsum_append (a b : List Word) : nsum (a ++ b) = nsum a + nsum b := by
  simp [nsum]

theorem wsum_cons (w : Word) (ws : List Word) : wsum (w :: ws) = w + wsum ws := rfl

theorem wsum_append (a b : List Word) : wsum (a ++ b) = wsum a + wsum b := by
  induction a with
  | nil => simp [wsum]
  | cons w r ih => simp only [List.cons_append, wsum_cons, ih, BitVec.add_assoc]

theorem wsum_toNat : ∀ ws : List Word, (wsum ws).toNat = nsum ws % 2 ^ 64
  | [] => by simp [wsum, nsum]
  | w :: r => by
    rw [wsum_cons, BitVec.toNat_add, wsum_toNat r, nsum_cons]
    omega

/-- `split_div`/`split_mod` (on natural numbers): a sum's quotient by `2^k` is the sum of the
    quotients plus the quotient of the sum of the remainders. -/
theorem sum_split (k : Nat) : ∀ xs : List Nat,
    xs.sum = (xs.map (· / 2 ^ k)).sum * 2 ^ k + (xs.map (· % 2 ^ k)).sum
  | [] => by simp
  | y :: ys => by
    simp only [List.sum_cons, List.map_cons]
    have := Nat.div_add_mod' y (2 ^ k)
    rw [sum_split k ys, Nat.add_mul]; omega

theorem split_div (k : Nat) (xs : List Nat) :
    xs.sum / 2 ^ k = (xs.map (· / 2 ^ k)).sum + (xs.map (· % 2 ^ k)).sum / 2 ^ k := by
  rw [sum_split k xs, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_comm]

theorem split_mod (k : Nat) (xs : List Nat) :
    xs.sum % 2 ^ k = (xs.map (· % 2 ^ k)).sum % 2 ^ k := by
  rw [sum_split k xs, Nat.add_comm, Nat.add_mul_mod_self_right]

theorem and_mask_toNat (w : Word) {n : Nat} (hn : n < 64) :
    (w &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat = w.toNat % 2 ^ n := by
  have : (BitVec.ofNat 64 (2 ^ n - 1)).toNat = 2 ^ n - 1 := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := Nat.pow_lt_pow_right (a := 2) (by omega) hn
    omega
  rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]

theorem nsum_map_srl (ws : List Word) (n : Nat) :
    nsum (ws.map (fun w : Word => w >>> n)) = ((ws.map BitVec.toNat).map (· / 2 ^ n)).sum := by
  simp [nsum, List.map_map, Function.comp_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem nsum_map_and (ws : List Word) {n : Nat} (hn : n < 64) :
    nsum (ws.map (· &&& BitVec.ofNat 64 (2 ^ n - 1))) = ((ws.map BitVec.toNat).map (· % 2 ^ n)).sum := by
  simp only [nsum, List.map_map, Function.comp_def, and_mask_toNat _ hn]

theorem sum_mod_le (n : Nat) : ∀ xs : List Nat, (xs.map (· % 2 ^ n)).sum ≤ xs.length * (2 ^ n - 1)
  | [] => by simp
  | y :: ys => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := sum_mod_le n ys
    have : y % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- The column split of `(Σ ws) >> n`. -/
theorem col_split (ws : List Word) {n : Nat} (hn0 : 0 < n) (hn : n < 64) (hlen : ws.length * 2 ^ n < 2 ^ 64) :
    wsum ws >>> n = wsum (ws.map (fun w : Word => w >>> n)) + (wsum (ws.map (· &&& BitVec.ofNat 64 (2 ^ n - 1)))) >>> n
      - BitVec.twoPow 64 (64 - n) * BitVec.ofNat 64 (nsum ws / 2 ^ 64) := by
  rw [eq_comm, BitVec.sub_eq_iff_eq_add]
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ n * 2 ^ (64 - n) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hlo := sum_mod_le n (ws.map BitVec.toNat)
  simp only [List.length_map] at hlo
  have hle : ws.length * (2 ^ n - 1) ≤ ws.length * 2 ^ n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hlo' : ((ws.map BitVec.toNat).map (· % 2 ^ n)).sum < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hlo hle) hlen
  have hsd := split_div n (ws.map BitVec.toNat)
  have hQ : 2 ^ (64 - n) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have L1 : (wsum ws >>> n).toNat = nsum ws % 2 ^ 64 / 2 ^ n := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, wsum_toNat]
  have L2 : (BitVec.twoPow 64 (64 - n) * BitVec.ofNat 64 (nsum ws / 2 ^ 64)).toNat =
      2 ^ (64 - n) * (nsum ws / 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_twoPow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQ, Nat.mul_mod_mod]
  have R1 : (wsum (ws.map (fun w : Word => w >>> n))).toNat = ((ws.map BitVec.toNat).map (· / 2 ^ n)).sum % 2 ^ 64 := by
    rw [wsum_toNat, nsum_map_srl]
  have R2 : (wsum (ws.map (· &&& BitVec.ofNat 64 (2 ^ n - 1))) >>> n).toNat =
      ((ws.map BitVec.toNat).map (· % 2 ^ n)).sum / 2 ^ n := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, wsum_toNat, nsum_map_and _ hn,
      Nat.mod_eq_of_lt hlo']
  rw [BitVec.toNat_add, BitVec.toNat_add, L1, L2, R1, R2]
  have hX : nsum ws = (ws.map BitVec.toNat).sum := rfl
  rw [← hX] at hsd
  generalize ((ws.map BitVec.toNat).map (· / 2 ^ n)).sum = H at *
  generalize ((ws.map BitVec.toNat).map (· % 2 ^ n)).sum = Lo at *
  generalize nsum ws = X at *
  generalize hp : 2 ^ n = p at *
  generalize hq : 2 ^ (64 - n) = q at *
  have hp0 : 0 < p := by rw [← hp]; exact Nat.two_pow_pos n
  have hd : X / p = X % 2 ^ 64 / p + q * (X / 2 ^ 64) := by
    have e : X = X % 2 ^ 64 + p * (q * (X / 2 ^ 64)) := by
      rw [← Nat.mul_assoc, hP]; exact (Nat.mod_add_div X (2 ^ 64)).symm
    conv => lhs; rw [e]
    rw [Nat.add_mul_div_left _ _ hp0]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, ← hd, hsd]

/-- `(Σ ws) mod 2^n = (Σ (w mod 2^n)) mod 2^n`, as words. -/
theorem and_split (ws : List Word) {n : Nat} (hn : n < 64) :
    wsum ws &&& BitVec.ofNat 64 (2 ^ n - 1) =
      wsum (ws.map (· &&& BitVec.ofNat 64 (2 ^ n - 1))) &&& BitVec.ofNat 64 (2 ^ n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have l1 : (wsum ws &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat = (ws.map BitVec.toNat).sum % 2 ^ n := by
    rw [and_mask_toNat _ hn, wsum_toNat, Nat.mod_mod_of_dvd _ hd]; rfl
  have l2 : (wsum (ws.map (· &&& BitVec.ofNat 64 (2 ^ n - 1))) &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat =
      ((ws.map BitVec.toNat).map (· % 2 ^ n)).sum % 2 ^ n := by
    rw [and_mask_toNat _ hn, wsum_toNat, Nat.mod_mod_of_dvd _ hd, nsum_map_and _ hn]
  rw [l1, l2]
  exact split_mod n _

/-- A multiple of `2^n` added: the low `n` bits stay. -/
theorem and_add_mul (x k : Word) {n : Nat} (hn : n < 64) :
    (x + BitVec.twoPow 64 n * k) &&& BitVec.ofNat 64 (2 ^ n - 1) = x &&& BitVec.ofNat 64 (2 ^ n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_mask_toNat _ hn, and_mask_toNat _ hn, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_twoPow]
  have hd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hn : 2 ^ n < 2 ^ 64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ hd, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- `w − (w mod 2^n) = 2^n · (w >> n)`. -/
theorem sub_and_eq (w : Word) {n : Nat} (hn : n < 64) :
    w - (w &&& BitVec.ofNat 64 (2 ^ n - 1)) = BitVec.twoPow 64 n * (w >>> n) := by
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  have hpn : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
  rw [BitVec.toNat_sub, and_mask_toNat _ hn, BitVec.toNat_mul, BitVec.toNat_twoPow, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hpn]
  have e := Nat.div_add_mod w.toNat (2 ^ n)
  have hm : w.toNat % 2 ^ n ≤ w.toNat := Nat.mod_le _ _
  have : 2 ^ n * (w.toNat / 2 ^ n) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

/-- The disjoint `or`: `x < 2^b` and `y ≡ 0 (mod 2^b)` give `x | y = x + y`. -/
theorem or_eq_add (x y : Word) {b : Nat} (hx : x.toNat < 2 ^ b) (hy : y.toNat % 2 ^ b = 0) :
    x ||| y = x + y := by
  have hand : x &&& y = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0 : Word).toNat = 0 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < b
    · have : y.toNat.testBit i = false := by
        have e : y.toNat = 2 ^ b * (y.toNat / 2 ^ b) := by
          have := Nat.div_add_mod y.toNat (2 ^ b); omega
        rw [e, Nat.mul_comm, Nat.testBit_mul_two_pow]
        simp [show ¬ (b ≤ i) by omega]
      simp [this]
    · have : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]

/-- The carry out of `q + d` from the sums of their words. -/
theorem carry_nat (Q D : Nat) :
    (Q % 2 ^ 64 + D % 2 ^ 64) / 2 ^ 64 = (Q + D) / 2 ^ 64 - Q / 2 ^ 64 - D / 2 ^ 64 ∧
      Q / 2 ^ 64 + D / 2 ^ 64 ≤ (Q + D) / 2 ^ 64 := by
  constructor <;> omega

theorem ofNat_sub_sub {a b c : Nat} (h : b + c ≤ a) :
    BitVec.ofNat 64 (a - b - c) = BitVec.ofNat 64 a - BitVec.ofNat 64 b - BitVec.ofNat 64 c := by
  have e : a = (a - b - c) + b + c := by omega
  conv => rhs; rw [e]
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 b),
    ← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_sub_cancel]

end NoCompiler.Rel.DagN
