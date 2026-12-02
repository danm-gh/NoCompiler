/-
Prototype (docs/typed/fp-equivalence.md, section 6): rounding-error bounds over the rationals.

Not part of the trusted base and not imported by `NoCompiler`. Everything here is proved; the
only floating-point fact it uses is the rounding model `Near`, which appears as a hypothesis
(`Comp`): each operation's result `r` of an exact value `x` satisfies `|r - x| ≤ u·|x| + η`.

* `Ex`: straight-line sums of products, `fl(x_i·y_i)`, `fl(a + b)` and `fl(x_i·y_i + c)` (FMA):
  every order of a dot product, pairwise (vector) reductions, FMA chains.
* `coef`: an error bound `α·Σ|x_i·y_i| + β·η` for each expression, computed by structural
  recursion (a forward error analysis in a magnitude domain).
* `comp_sound`: every rounded execution is within `coef` of the exact value.
* `approx_of_perm`: two expressions over the same products, in any order and grouping, give
  results within the sum of their bounds of each other.
-/
namespace NoCompiler.FP

/-! ## Absolute values -/

theorem abs_le_iff {x b : Rat} : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs; split <;> grind

theorem le_abs (x : Rat) : x ≤ x.abs := by unfold Rat.abs; split <;> grind

theorem neg_le_abs (x : Rat) : -x ≤ x.abs := by unfold Rat.abs; split <;> grind

theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

theorem abs_nonneg (x : Rat) : 0 ≤ x.abs := Rat.abs_nonneg

/-- `|x - z| ≤ |x - y| + |y - z|`. -/
theorem abs_sub_tri (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have := abs_add_le (x - y) (y - z)
  have e : x - y + (y - z) = x - z := by grind
  rw [e] at this; exact this

theorem mul_le_mul_l {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul_r {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

/-! ## The rounding model -/

/-- An error model: unit roundoff `u` (2^-24 for binary32 round-to-nearest) and the absolute
    term `η` of the subnormal range (2^-150 for binary32). -/
structure Model where
  u : Rat
  η : Rat
  hu : 0 ≤ u
  hη : 0 ≤ η

/-- `r` is a rounding of the exact value `x`: `|r - x| ≤ u·|x| + η`. -/
def Near (m : Model) (x r : Rat) : Prop := (r - x).abs ≤ m.u * x.abs + m.η

/-! ## Expressions -/

/-- A summand: the product `x_i·y_i` or the input `z_i`. -/
inductive Leaf where
  | p (i : Nat)
  | v (i : Nat)
  deriving Repr, DecidableEq

/-- Straight-line floating-point expressions over products of inputs `x_i·y_i` and inputs `z_i`. -/
inductive Ex where
  /-- `z_i`, exact (an input, no operation) -/
  | var (i : Nat)
  /-- `fl(x_i · y_i)` -/
  | prod (i : Nat)
  /-- `fl(a + b)` -/
  | add (a b : Ex)
  /-- `fl(x_i · y_i + c)`, one rounding (FMA) -/
  | fma (i : Nat) (c : Ex)
  deriving Repr, DecidableEq

namespace Ex

/-- The exact value, `q (.p i)` the exact product `x_i·y_i`, `q (.v i)` the input `z_i`. -/
def exact (q : Leaf → Rat) : Ex → Rat
  | var i => q (.v i)
  | prod i => q (.p i)
  | add a b => a.exact q + b.exact q
  | fma i c => q (.p i) + c.exact q

/-- The products an expression sums, with repetition. -/
def leaves : Ex → List Leaf
  | var i => [.v i]
  | prod i => [.p i]
  | add a b => a.leaves ++ b.leaves
  | fma i c => .p i :: c.leaves

/-- Sum of `f` over the leaves. -/
def sumOver (f : Leaf → Rat) (l : List Leaf) : Rat := l.foldr (fun i s => f i + s) 0

theorem sumOver_append (f : Leaf → Rat) (l l' : List Leaf) :
    sumOver f (l ++ l') = sumOver f l + sumOver f l' := by
  induction l with
  | nil => simp [sumOver]; grind
  | cons i l ih => simp only [sumOver, List.cons_append, List.foldr_cons] at *; rw [ih]; grind

theorem sumOver_perm (f : Leaf → Rat) {l l' : List Leaf} (h : l.Perm l') :
    sumOver f l = sumOver f l' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver, List.foldr_cons] at *; rw [ih]
  | swap => simp only [sumOver, List.foldr_cons]; grind
  | trans _ _ i1 i2 => rw [i1, i2]

theorem sumOver_nonneg (f : Leaf → Rat) (hf : ∀ i, 0 ≤ f i) (l : List Leaf) : 0 ≤ sumOver f l := by
  induction l with
  | nil => simp [sumOver]
  | cons i l ih => simp only [sumOver, List.foldr_cons] at *; have := hf i; grind

theorem exact_eq (q : Leaf → Rat) (e : Ex) : e.exact q = sumOver q e.leaves := by
  induction e with
  | var i => simp [exact, leaves, sumOver]; grind
  | prod i => simp [exact, leaves, sumOver]; grind
  | add a b iha ihb => simp only [exact, leaves, sumOver_append, iha, ihb]
  | fma i c ih => simp only [exact, leaves, sumOver, List.foldr_cons] at *; rw [ih]

/-- The magnitude `Σ |x_i·y_i|` over the leaves, `Q l = |q l|`. -/
def mag (Q : Leaf → Rat) (e : Ex) : Rat := sumOver Q e.leaves

theorem mag_add (Q : Leaf → Rat) (a b : Ex) : (add a b).mag Q = a.mag Q + b.mag Q := by
  simp [mag, leaves, sumOver_append]

theorem mag_fma (Q : Leaf → Rat) (i : Nat) (c : Ex) : (fma i c).mag Q = Q (.p i) + c.mag Q := by
  simp [mag, leaves, sumOver]

theorem abs_exact_le (q : Leaf → Rat) (e : Ex) : (e.exact q).abs ≤ e.mag (fun l => (q l).abs) := by
  induction e with
  | var i => simp [exact, mag, leaves, sumOver]; grind
  | prod i => simp [exact, mag, leaves, sumOver]; grind
  | add a b iha ihb =>
    rw [mag_add]; have := abs_add_le (a.exact q) (b.exact q); simp only [exact]; grind
  | fma i c ih =>
    rw [mag_fma]; have := abs_add_le (q (.p i)) (c.exact q); simp only [exact]; grind

/-- A rounded execution: `Comp m q e r` when `r` is a result of `e` with every operation
    rounded as the model allows. -/
def Comp (m : Model) (q : Leaf → Rat) : Ex → Rat → Prop
  | var i, r => r = q (.v i)
  | prod i, r => Near m (q (.p i)) r
  | add a b, r => ∃ ra rb, Comp m q a ra ∧ Comp m q b rb ∧ Near m (ra + rb) r
  | fma i c, r => ∃ rc, Comp m q c rc ∧ Near m (q (.p i) + rc) r

/-- The error coefficients `(α, β)`: `|r - exact| ≤ α·mag + β·η`. -/
def coef (u : Rat) : Ex → Rat × Rat
  | var _ => (0, 0)
  | prod _ => (u, 1)
  | add a b =>
    let ca := coef u a
    let cb := coef u b
    ((1 + u) * max ca.1 cb.1 + u, (1 + u) * (ca.2 + cb.2) + 1)
  | fma _ c =>
    let cc := coef u c
    ((1 + u) * cc.1 + u, (1 + u) * cc.2 + 1)

theorem coef_nonneg {u : Rat} (hu : 0 ≤ u) (e : Ex) : 0 ≤ (coef u e).1 ∧ 0 ≤ (coef u e).2 := by
  induction e with
  | var i => simp only [coef]; exact ⟨by decide, by decide⟩
  | prod i => simp only [coef]; exact ⟨hu, by decide⟩
  | add a b iha ihb =>
    simp only [coef]
    have h1 : 0 ≤ max (coef u a).1 (coef u b).1 := by rw [Rat.max_def]; split <;> grind
    have h2 := Rat.mul_nonneg (show 0 ≤ 1 + u by grind) h1
    have h3 := Rat.mul_nonneg (show 0 ≤ 1 + u by grind) (show 0 ≤ (coef u a).2 + (coef u b).2 by grind)
    constructor <;> grind
  | fma i c ih =>
    simp only [coef]
    have h2 := Rat.mul_nonneg (show 0 ≤ 1 + u by grind) ih.1
    have h3 := Rat.mul_nonneg (show 0 ≤ 1 + u by grind) ih.2
    constructor <;> grind

/-- **Soundness of the error analysis**: every rounded execution of `e` is within
    `α·Σ|x_i·y_i| + β·η` of the exact value. -/
theorem comp_sound (m : Model) (q : Leaf → Rat) (e : Ex) (r : Rat) (h : Comp m q e r) :
    (r - e.exact q).abs ≤ (coef m.u e).1 * e.mag (fun l => (q l).abs) + (coef m.u e).2 * m.η := by
  have hu := m.hu
  have hη := m.hη
  have hQ : ∀ l, 0 ≤ (fun l => (q l).abs) l := fun l => abs_nonneg (q l)
  induction e generalizing r with
  | var i =>
    simp only [Comp] at h
    subst h
    simp only [exact, coef]
    have := abs_nonneg (0 : Rat)
    simp only [Rat.zero_mul, Rat.sub_self, Rat.add_zero]
    exact this
  | prod i =>
    simp only [Comp, Near] at h
    simp only [exact, coef, mag, leaves, sumOver, List.foldr_cons, List.foldr_nil]
    grind
  | add a b iha ihb =>
    obtain ⟨ra, rb, ha, hb, hr⟩ := h
    simp only [Near] at hr
    have ea := iha ra ha
    have eb := ihb rb hb
    have ma := abs_exact_le q a
    have mb := abs_exact_le q b
    have na := coef_nonneg hu a
    have nb := coef_nonneg hu b
    have pa := sumOver_nonneg _ hQ a.leaves
    have pb := sumOver_nonneg _ hQ b.leaves
    simp only [mag] at ea eb ma mb
    rw [mag_add]; simp only [exact, coef, mag]
    generalize hA : sumOver (fun l => (q l).abs) a.leaves = A at *
    generalize hB : sumOver (fun l => (q l).abs) b.leaves = B at *
    generalize hM : max (coef m.u a).1 (coef m.u b).1 = M
    have hMa : (coef m.u a).1 ≤ M := by rw [← hM, Rat.max_def]; split <;> grind
    have hMb : (coef m.u b).1 ≤ M := by rw [← hM, Rat.max_def]; split <;> grind
    -- |ra + rb| ≤ A + B + Ea + Eb
    have s1 : (ra + rb).abs ≤ A + B + ((coef m.u a).1 * A + (coef m.u a).2 * m.η)
        + ((coef m.u b).1 * B + (coef m.u b).2 * m.η) := by
      have t1 := abs_add_le (ra - a.exact q) (a.exact q)
      have t2 := abs_add_le (rb - b.exact q) (b.exact q)
      have t3 := abs_add_le ra rb
      have e1 : ra - a.exact q + a.exact q = ra := by grind
      have e2 : rb - b.exact q + b.exact q = rb := by grind
      rw [e1] at t1; rw [e2] at t2
      grind
    have s2 := mul_le_mul_l s1 hu
    -- |r - (a + b)| ≤ |r - (ra + rb)| + |ra - a| + |rb - b|
    have s3 : (r - (a.exact q + b.exact q)).abs ≤
        (r - (ra + rb)).abs + (ra - a.exact q).abs + (rb - b.exact q).abs := by
      have t1 := abs_sub_tri r (ra + rb) (a.exact q + b.exact q)
      have t2 := abs_add_le (ra - a.exact q) (rb - b.exact q)
      have e1 : ra + rb - (a.exact q + b.exact q) = ra - a.exact q + (rb - b.exact q) := by grind
      rw [e1] at t1; grind
    have k1 := mul_le_mul_r hMa pa
    have k2 := mul_le_mul_r hMb pb
    have k3 := mul_le_mul_l k1 hu
    have k4 := mul_le_mul_l k2 hu
    simp only [Rat.mul_add, Rat.add_mul, Rat.one_mul, Rat.mul_assoc] at *
    grind
  | fma i c ih =>
    obtain ⟨rc, hc, hr⟩ := h
    simp only [Near] at hr
    have ec := ih rc hc
    have mc := abs_exact_le q c
    have nc := coef_nonneg hu c
    have pc := sumOver_nonneg _ hQ c.leaves
    have qi := abs_nonneg (q (.p i))
    simp only [mag] at ec mc
    rw [mag_fma]; simp only [exact, coef, mag]
    generalize hC : sumOver (fun l => (q l).abs) c.leaves = C at *
    have s1 : (q (.p i) + rc).abs ≤ (q (.p i)).abs + C + ((coef m.u c).1 * C + (coef m.u c).2 * m.η) := by
      have t1 := abs_add_le (rc - c.exact q) (c.exact q)
      have t3 := abs_add_le (q (.p i)) rc
      have e1 : rc - c.exact q + c.exact q = rc := by grind
      rw [e1] at t1
      grind
    have s2 := mul_le_mul_l s1 hu
    have s3 : (r - (q (.p i) + c.exact q)).abs ≤ (r - (q (.p i) + rc)).abs + (rc - c.exact q).abs := by
      have t1 := abs_sub_tri r (q (.p i) + rc) (q (.p i) + c.exact q)
      have e1 : q (.p i) + rc - (q (.p i) + c.exact q) = rc - c.exact q := by grind
      rw [e1] at t1; exact t1
    have k1 := mul_le_mul_l (mul_le_mul_l qi nc.1) hu
    have k2 := Rat.mul_nonneg nc.1 qi
    simp only [Rat.mul_add, Rat.add_mul, Rat.one_mul, Rat.mul_assoc] at *
    grind

/-- **Two orders, one bound.** Expressions over the same products (`leaves` a permutation of
    each other: any reassociation, reordering, pairwise reduction, FMA contraction) have the
    same exact value; any two rounded executions differ by at most the sum of their bounds. -/
theorem approx_of_perm (m : Model) (q : Leaf → Rat) (eL eR : Ex)
    (hp : eL.leaves.isPerm eR.leaves = true) (rL rR : Rat)
    (hL : Comp m q eL rL) (hR : Comp m q eR rR) :
    (rL - rR).abs ≤ ((coef m.u eL).1 + (coef m.u eR).1) * eL.mag (fun l => (q l).abs)
      + ((coef m.u eL).2 + (coef m.u eR).2) * m.η := by
  have hp' := List.isPerm_iff.mp hp
  have sL := comp_sound m q eL rL hL
  have sR := comp_sound m q eR rR hR
  have ex : eL.exact q = eR.exact q := by rw [exact_eq, exact_eq, sumOver_perm q hp']
  have mg : eL.mag (fun l => (q l).abs) = eR.mag (fun l => (q l).abs) := by
    simp only [mag]; rw [sumOver_perm _ hp']
  rw [← ex] at sR; rw [← mg] at sR
  have t := abs_sub_tri rL (eL.exact q) rR
  have e1 : (eL.exact q - rR).abs = (rR - eL.exact q).abs := Rat.abs_sub_comm
  simp only [Rat.add_mul] at *
  grind

end Ex
end NoCompiler.FP
