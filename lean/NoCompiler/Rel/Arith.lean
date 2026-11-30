import NoCompiler.Rel.SoundExplore
import NoCompiler.Typed.Search

/-
Conditions decided by arithmetic: a path's literals as Presburger constraints over the
integers, refuted by the type checker's decision procedure (`Typed.Query.decide`, whose
answers are checked cutting-plane certificates: `Query.decide_sound`).

Every word atom `a` of the literals' operands (Rel/Norm.lean's linear forms) is an integer
variable `X_a = a.toNat ∈ [0, 2^64)`; an operand `c + Σ k·a` is the integer `E = c + Σ k·X_a`,
equal to the word modulo 2^64. For an operand compared unsigned or signed, variables
`Y = toNat`, `Z = toInt` with `Y ≡ Z ≡ E (mod 2^64)` and their ranges. Then
* `x = y` is `2^64 ∣ E_x − E_y`,
* `x <ᵤ y` is `Y_x < Y_y`, `x < y` is `Z_x < Z_y`.
A condition is decided `true` when the path and its negation are refuted, `false` when the
path and the condition are.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

def two64 : Int := 2 ^ 64

/-- The operands of a condition (through disjunctions `ite c true d`). -/
def opsT : Tm → List Tm
  | .br _ x y => [x, y]
  | .ite c (.blit true) d => opsT c ++ opsT d
  | .bnot c => opsT c
  | _ => []

/-- The operands of a literal. -/
def opsOf (q : Tm × Bool) : List Tm := opsT q.1

def atomsOf (t : Tm) : List Tm := (lin t).ts.map (·.2)

/-- The summands of a linear form as integer terms, through the atom table `A`. -/
def encTs (A : List Tm) : List (Word × Tm) → Option (List (Int × Nat))
  | [] => some []
  | (k, a) :: r =>
    match A.idxOf? a, encTs A r with
    | some j, some r' => some ((k.toInt, j) :: r')
    | _, _ => none

def encE (A : List Tm) (t : Tm) : Option IExpr :=
  (encTs A (lin t).ts).map fun ts => ⟨(lin t).c.toInt, ts⟩

/-- The tables of a list of literals: atoms, then operands. -/
structure Tables where
  A : List Tm
  T : List Tm

/-- The operand inside a sign extension or low-bit mask (whose atoms also get variables). -/
def inner : Tm → List Tm
  | .rwop .addw u (.lit 0) => atomsOf u
  | .rop .and u (.lit _) | .rop .and (.lit _) u => atomsOf u
  | _ => []

def tables (L : List (Tm × Bool)) : Tables :=
  let T := (L.flatMap opsOf).eraseDups
  let A0 := (T.flatMap atomsOf).eraseDups
  let A1 := (A0 ++ A0.flatMap inner).eraseDups
  ⟨(A1 ++ A1.flatMap inner).eraseDups, T⟩

/-- The first index past the unsigned/signed operand variables; then one signed variable per
    atom (`W_j`, for the sign extensions). -/
def Tables.base (K : Tables) : Nat := K.A.length + 2 * K.T.length
def Tables.size (K : Tables) : Nat := K.base + K.A.length

/-- `Y` (unsigned) and `Z` (signed) variables of operand `t`. -/
def yIdx (K : Tables) (t : Tm) : Option Nat := (K.T.idxOf? t).map fun j => K.A.length + 2 * j
def zIdx (K : Tables) (t : Tm) : Option Nat := (K.T.idxOf? t).map fun j => K.A.length + 2 * j + 1

def cLe (a b : IExpr) : Constr := .le a b
def cLt (a b : IExpr) : Constr := .le (a.add (.lit 1)) b
def cDvd (e : IExpr) : Constr := .dvd (2 ^ 64) e

def defU (e : IExpr) (i : Nat) : Constr :=
  .and (cLe (.lit 0) (.var i)) (.and (cLe (.var i) (.lit (two64 - 1))) (cDvd (e.sub (.var i))))
def defS (e : IExpr) (i : Nat) : Constr :=
  .and (cLe (.lit (-2 ^ 63)) (.var i)) (.and (cLe (.var i) (.lit (2 ^ 63 - 1))) (cDvd (e.sub (.var i))))

/-- One literal as constraints (none for a literal it does not understand). -/
def encLit (K : Tables) : Tm × Bool → List Constr
  | (.br .beq x y, b) =>
    match encE K.A x, encE K.A y with
    | some ex, some ey => [if b then cDvd (ex.sub ey) else .not (cDvd (ex.sub ey))]
    | _, _ => []
  | (.br .bltu x y, b) =>
    match encE K.A x, encE K.A y, yIdx K x, yIdx K y with
    | some ex, some ey, some ix, some iy =>
      [defU ex ix, defU ey iy, if b then cLt (.var ix) (.var iy) else cLe (.var iy) (.var ix)]
    | _, _, _, _ => []
  | (.br .blt x y, b) =>
    match encE K.A x, encE K.A y, zIdx K x, zIdx K y with
    | some ex, some ey, some ix, some iy =>
      [defS ex ix, defS ey iy, if b then cLt (.var ix) (.var iy) else cLe (.var iy) (.var ix)]
    | _, _, _, _ => []
  | _ => []

/-- A literal as constraints, disjunctions `ite c true d` included (`c ∨ d`, and its negation
    `¬c ∧ ¬d`). -/
def encF (K : Tables) : Tm → Bool → List Constr
  | .ite c a d, b =>
    if a = .blit true then
      if b then [.or (Constr.all (encF K c true)) (Constr.all (encF K d true))]
      else encF K c false ++ encF K d false
    else []
  | .bnot c, b => encF K c (!b)
  | t, b => encLit K (t, b)

def ranges (K : Tables) : List Constr :=
  (List.range K.A.length).map fun j => .and (cLe (.lit 0) (.var j)) (cLe (.var j) (.lit (two64 - 1)))

/-- `k` when `m = 2^k − 1` (`1 ≤ k ≤ 32`): `u & m` is `u` modulo `2^k`. -/
def maskBits (m : Word) : Option Nat :=
  (List.range 33).find? fun k => decide (0 < k) && m == BitVec.ofNat 64 (2 ^ k - 1)

/-- What an atom's own form says: `sext32 u` is `u`'s low 32 bits as a signed value, a mask
    `u & (2^k − 1)` is `u` modulo `2^k`. -/
def extOf (K : Tables) (a : Tm) (j : Nat) : List Constr :=
  let w := K.base + j
  let mask := fun (u : Tm) (m : Word) =>
    match maskBits m, encE K.A u with
    | some k, some eu => [cLe (.var j) (.lit (2 ^ k - 1)), .dvd (2 ^ k) (eu.sub (.var j))]
    | _, _ => []
  match a with
  | .rwop .addw u (.lit 0) =>
    match encE K.A u with
    | some eu => [cLe (.lit (-2 ^ 31)) (.var w), cLe (.var w) (.lit (2 ^ 31 - 1)),
        .dvd (2 ^ 32) (eu.sub (.var w)), cDvd ((IExpr.var j).sub (.var w))]
    | none => []
  | .rop .and u (.lit m) => mask u m
  | .rop .and (.lit m) u => mask u m
  | _ => []

def exts (K : Tables) : List Constr := K.A.zipIdx.flatMap fun (a, j) => extOf K a j

/-- The Presburger query refuting a list of literals. -/
def refuteQuery (L : List (Tm × Bool)) : Query :=
  let K := tables L
  ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2), .ff⟩

/-- The literals are contradictory (checked by the Presburger procedure). -/
def refutes (L : List (Tm × Bool)) : Bool := Query.decide (refuteQuery L)

/-- Certificates found beforehand (untrusted): the literals refuted and one cutting-plane
    certificate per branch of the query. -/
abbrev RefTable := List (List (Tm × Bool) × List Cert)

/-- A refutation by a certificate from the table, else by the search. The kernel then checks
    certificates instead of running the search. -/
def refutesT (tbl : RefTable) (search : Bool) (L : List (Tm × Bool)) : Bool :=
  -- an entry refutes some of the literals (then all of them are contradictory)
  match tbl.find? (fun e => e.1.all (L.contains ·)) with
  | some e => (refuteQuery e.1).check e.2
  | none => search && refutes L

def litAtoms (q : Tm × Bool) : List Tm := (opsOf q).flatMap atomsOf

/-- The atoms connected to `as` through the literals of `P` (`n` rounds). -/
def closeAtoms (P : Path) : Nat → List Tm → List Tm
  | 0, as => as
  | n + 1, as =>
    closeAtoms P n (as ++ (P.filter fun q => (litAtoms q).any (as.contains ·)).flatMap litAtoms)

/-- The path literals connected to the goal through shared atoms. -/
def relevant (P : Path) (g : Tm × Bool) : Path :=
  let as := closeAtoms P P.length (litAtoms g)
  P.filter fun q => (litAtoms q).any (as.contains ·)

/-! ## Linear algebra modulo 2^64 -/

/-- The 2-adic valuation (64 for zero). -/
def val2 (x : Word) : Nat := if x = 0 then 64 else (List.range 64).find? (fun i => x.getLsbD i) |>.getD 64

/-- The inverse of an odd word (Newton's iteration). -/
def invOdd (u : Word) : Word := Id.run do
  let mut x := u
  for _ in [0:7] do x := x * (2 - u * x)
  return x

/-- Solve `A x = b` over ℤ/2^64: some solution, or none. Rows are `coeffs ++ [rhs]`. -/
def solveMod (n : Nat) (rows : List (Array Word)) : Option (Array Word) := Id.run do
  let mut rs := rows.toArray
  let mut piv : Array (Nat × Nat) := #[]   -- (row, column)
  let mut r := 0
  for c in [0:n] do
    -- the remaining row with the least valuation in column c
    let mut best : Option Nat := none
    for i in [r:rs.size] do
      let v := val2 (rs[i]!.getD c 0)
      if v < 64 then
        match best with
        | none => best := some i
        | some j => if v < val2 (rs[j]!.getD c 0) then best := some i
    match best with
    | none => pure ()
    | some i =>
      let tmp := rs[i]!; rs := (rs.set! i rs[r]!).set! r tmp
      let p := rs[r]!.getD c 0
      let v := val2 p
      let u := invOdd (p >>> v)
      for j in [0:rs.size] do
        if j != r then
          let e := rs[j]!.getD c 0
          if e != 0 then
            let f := (e >>> v) * u
            rs := rs.set! j ((rs[j]!.zip rs[r]!).map fun (a, b) => a - f * b)
      piv := piv.push (r, c)
      r := r + 1
  -- consistency: zero rows have zero right-hand side
  for i in [r:rs.size] do
    if rs[i]!.getD n 0 != 0 then return none
  let mut x : Array Word := Array.replicate n 0
  for (i, c) in piv.reverse do
    let row := rs[i]!
    let mut rhs := row.getD n 0
    for c' in [c+1:n] do rhs := rhs - row.getD c' 0 * x[c']!
    let p := row.getD c 0
    let v := val2 p
    if v > 0 && rhs.toNat % 2 ^ v != 0 then return none
    x := x.set! c ((rhs >>> v) * invOdd (p >>> v))
  return some x

/-- The linear forms of a register in the samples, as coefficient rows over a common atom list. -/
def coeffOf (l : LinW) (a : Option Tm) : Word :=
  match a with
  | none => l.c
  | some t => ((l.ts.find? (·.2 == t)).map (·.1)).getD 0

/-! ## Equalities modulo 2^64 -/

/-- The equalities (`x = y` as `x − y`) and disequalities of a path. -/
def eqsOf (P : Path) : List LinW := P.filterMap fun q =>
  match q with
  | (.br .beq x y, true) => some ((lin x).sub (lin y))
  | _ => none
def neqsOf (P : Path) : List LinW := P.filterMap fun q =>
  match q with
  | (.br .beq x y, false) => some ((lin x).sub (lin y))
  | _ => none

/-- `Σ c_i · e_i`. -/
def combine (es : List LinW) (cs : List Word) : LinW :=
  (es.zip cs).foldl (fun acc ec => acc.add (ec.1.smul ec.2)) (.lit 0)

/-- `p` is the combination (checked by normal forms). -/
def spanCheck (es : List LinW) (cs : List Word) (p : LinW) : Bool :=
  ((combine es cs).sub p).const? == some 0

/-- Coefficients expressing `p` through `es` (untrusted: `spanCheck` checks them). -/
def inSpan (es : List LinW) (p : LinW) : Option (List Word) := do
  let atoms : List (Option Tm) := none :: ((p :: es).flatMap fun l => l.ts.map (some ·.2)).eraseDups
  let rows := atoms.map fun a => (es.map (coeffOf · a) ++ [coeffOf p a]).toArray
  let x ← solveMod es.length rows
  pure x.toList

def spans (es : List LinW) (p : LinW) : Bool :=
  match inSpan es p with
  | some cs => spanCheck es cs p
  | none => false

/-- An equality decided by the path's equalities modulo 2^64: it follows from them, or with them
    it makes one of the path's disequalities fail. -/
def decLin (P : Path) (c : Tm) : Option Bool :=
  let l := litOf c
  match l.1 with
  | .br .beq x y =>
    let d := (lin x).sub (lin y)
    let es := eqsOf P
    if spans es d then some l.2
    else if (neqsOf P).any (spans (d :: es)) then some (!l.2)
    else none
  | _ => none

/-- A literal whose encoding is a disjunction (`ite c true d`, or its negation). -/
def isDisj (q : Tm × Bool) : Bool :=
  match q.1 with
  | .ite .. => true
  | _ => false

/-- The hypotheses tried in turn: without the disjunctive literals, with one of them, with all
    (each disjunction multiplies the branches a refutation needs). -/
def hypSets (R : Path) : List Path :=
  let nd := R.filter (!isDisj ·)
  let ds := R.filter isDisj
  if ds.isEmpty then [R] else nd :: ds.map (fun d => nd ++ [d]) ++ [R]

theorem hypSets_sub (R : Path) : ∀ R' ∈ hypSets R, ∀ q ∈ R', q ∈ R := by
  intro R' hR' q hq
  by_cases hds : (R.filter isDisj).isEmpty = true
  · simp only [hypSets, hds, if_true, List.mem_singleton] at hR'; subst hR'; exact hq
  · simp only [hypSets, hds, Bool.false_eq_true, if_false, List.mem_cons, List.mem_append,
      List.mem_map, List.mem_singleton, List.not_mem_nil, or_false] at hR'
    rcases hR' with (rfl | ⟨d, hd, rfl⟩) | rfl
    · exact (List.mem_filter.1 hq).1
    · rcases List.mem_append.1 hq with hq | hq
      · exact (List.mem_filter.1 hq).1
      · simp only [List.mem_singleton] at hq; subst hq; exact (List.mem_filter.1 hd).1
    · exact hq

/-- Arithmetic decision: the syntactic lookup first, then refutation. -/
def decArithWith (ref : List (Tm × Bool) → Bool) (P : Path) (c : Tm) : Option Bool :=
  match Path.lookup P c with
  | some b => some b
  | none =>
  match decLin P c with
  | some b => some b
  | none =>
    let l := litOf c
    if (opsOf l).isEmpty then none else
    -- one query with the relevant literals (the table keeps minimal cores of them, which the
    -- kernel's lookup `refutesV` accepts for any superset)
    let Rs := [relevant P l]
    if Rs.any (fun R => ref ((l.1, !l.2) :: R)) then some true
    else if Rs.any (fun R => ref ((l.1, l.2) :: R)) then some false
    else none

def decArith : Path → Tm → Option Bool := decArithWith refutes

/-! ## Soundness -/

/-- The integer valuation of the tables under `ρ`; variables past the tables take `fb`'s values
    (shifted down), so other constraints can be added above them. -/
def ival (ρ : Env) (K : Tables) (fb : Val) : Val := fun v =>
  if v < K.A.length then
    match K.A[v]? with | some a => ((a.W ρ).toNat : Int) | none => 0
  else if v < K.base then
    match K.T[(v - K.A.length) / 2]? with
    | some t => if (v - K.A.length) % 2 = 0 then ((t.W ρ).toNat : Int) else (t.W ρ).toInt
    | none => 0
  else if v < K.size then
    match K.A[v - K.base]? with | some a => (a.W ρ).toInt | none => 0
  else fb (v - K.size)

def sumN (ρ : Env) : List (Word × Tm) → Nat
  | [] => 0
  | (k, a) :: r => k.toNat * (a.W ρ).toNat + sumN ρ r

theorem evalT_toNat (ρ : Env) : ∀ ts : List (Word × Tm),
    (LinW.evalT ρ ts).toNat = sumN ρ ts % 2 ^ 64
  | [] => by simp [LinW.evalT, sumN]
  | (k, a) :: r => by
    simp only [LinW.evalT, sumN, BitVec.toNat_add, BitVec.toNat_mul, evalT_toNat ρ r]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]

theorem idx_get {A : List Tm} {a : Tm} {j : Nat} (h : A.idxOf? a = some j) : A[j]? = some a := by
  obtain ⟨hj, e, _⟩ := List.idxOf?_eq_some_iff.1 h
  rw [List.getElem?_eq_getElem hj, e]

theorem idx_lt {A : List Tm} {a : Tm} {j : Nat} (h : A.idxOf? a = some j) : j < A.length := by
  obtain ⟨hj, _, _⟩ := List.idxOf?_eq_some_iff.1 h; exact hj

/-- A word's signed value differs from its unsigned one by a multiple of 2^64 (coefficients and
    constants are encoded signed: `−8`, not `2^64 − 8`, which keeps the search's numbers small). -/
theorem toInt_toNat (k : Word) : ∃ c : Int, k.toInt = (k.toNat : Int) - two64 * c := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · exact ⟨0, by simp⟩
  · exact ⟨1, by unfold two64; simp⟩

theorem encTs_eval (ρ : Env) {fb : Val} (K : Tables) : ∀ (ts : List (Word × Tm)) (r : List (Int × Nat)),
    encTs K.A ts = some r →
      ∃ c : Int, (r.map fun t => t.1 * ival ρ K fb t.2).sum = (sumN ρ ts : Int) + two64 * c
  | [], r, h => by simp [encTs] at h; subst h; exact ⟨0, by simp [sumN]⟩
  | (k, a) :: ts, r, h => by
    simp only [encTs] at h
    split at h
    · rename_i j r' hj hr
      cases h
      have hv : ival ρ K fb j = ((a.W ρ).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj]
      obtain ⟨c, hc⟩ := encTs_eval ρ (fb := fb) K ts r' hr
      obtain ⟨c0, hc0⟩ := toInt_toNat k
      refine ⟨c - c0 * ((a.W ρ).toNat : Int), ?_⟩
      simp only [List.map_cons, List.sum_cons, hv, hc, hc0, sumN]
      push_cast; grind
    · cases h

theorem encE_eval (ρ : Env) {fb : Val} (K : Tables) {t : Tm} {e : IExpr} (h : encE K.A t = some e) :
    e.eval (ival ρ K fb) % two64 = ((t.W ρ).toNat : Int) % two64 := by
  unfold encE at h
  cases hts : encTs K.A (lin t).ts with
  | none => rw [hts] at h; cases h
  | some r =>
    rw [hts] at h; cases h
    obtain ⟨c, hc⟩ := encTs_eval ρ (fb := fb) K _ r hts
    obtain ⟨c0, hc0⟩ := toInt_toNat (lin t).c
    have h1 : IExpr.eval (ival ρ K fb) ⟨(lin t).c.toInt, r⟩ =
        (((lin t).c.toNat + sumN ρ (lin t).ts : Nat) : Int) + two64 * (c - c0) := by
      unfold IExpr.eval; rw [hc, hc0]; push_cast; grind
    have h2 : (t.W ρ).toNat = ((lin t).c.toNat + sumN ρ (lin t).ts) % 2 ^ 64 := by
      rw [← lin_eval, LinW.eval, BitVec.toNat_add, evalT_toNat, Nat.add_mod_mod]
    rw [h1, h2, Int.add_mul_emod_self_left, Int.natCast_emod]; unfold two64
    rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 from rfl, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem idx_T {K : Tables} {t : Tm} {j : Nat} (h : K.T.idxOf? t = some j) : K.T[j]? = some t :=
  idx_get h

theorem yIdx_val (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {i : Nat} (h : yIdx K t = some i) :
    ival ρ K fb i = ((t.W ρ).toNat : Int) := by
  unfold yIdx at h
  cases hj : K.T.idxOf? t with
  | none => rw [hj] at h; cases h
  | some j =>
    rw [hj] at h; cases h
    have e1 : (K.A.length + 2 * j - K.A.length) / 2 = j := by omega
    have e2 : (K.A.length + 2 * j - K.A.length) % 2 = 0 := by omega
    have hn : ¬ (K.A.length + 2 * j < K.A.length) := by omega
    have hb : K.A.length + 2 * j < K.base := by have := idx_lt hj; unfold Tables.base; omega
    simp only [ival, hn, if_false, hb, e1, e2, idx_T hj, if_true]

theorem zIdx_val (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {i : Nat} (h : zIdx K t = some i) :
    ival ρ K fb i = (t.W ρ).toInt := by
  unfold zIdx at h
  cases hj : K.T.idxOf? t with
  | none => rw [hj] at h; cases h
  | some j =>
    rw [hj] at h; cases h
    have e1 : (K.A.length + 2 * j + 1 - K.A.length) / 2 = j := by omega
    have e2 : (K.A.length + 2 * j + 1 - K.A.length) % 2 = 1 := by omega
    have hn : ¬ (K.A.length + 2 * j + 1 < K.A.length) := by omega
    have hb : K.A.length + 2 * j + 1 < K.base := by have := idx_lt hj; unfold Tables.base; omega
    simp only [ival, hn, if_false, hb, if_true, e1, e2, idx_T hj]; rfl

theorem dvd_ev (ι : Val) (e : IExpr) : (cDvd e).holds ι ↔ e.eval ι % two64 = 0 := by
  unfold cDvd Constr.holds Constr.eval two64
  rw [decide_eq_true_iff]; rfl
theorem le_ev (ι : Val) (a b : IExpr) : (cLe a b).holds ι ↔ a.eval ι ≤ b.eval ι := by
  unfold cLe Constr.holds Constr.eval
  rw [decide_eq_true_iff]
theorem lt_ev (ι : Val) (a b : IExpr) : (cLt a b).holds ι ↔ a.eval ι < b.eval ι := by
  unfold cLt Constr.holds Constr.eval
  rw [decide_eq_true_iff, IExpr.eval_add, IExpr.eval_lit]; omega
theorem and_ev (ι : Val) (a b : Constr) : (Constr.and a b).holds ι ↔ a.holds ι ∧ b.holds ι := by
  unfold Constr.holds; simp only [Constr.eval, Bool.and_eq_true]
theorem not_ev (ι : Val) (a : Constr) : (Constr.not a).holds ι ↔ ¬ a.holds ι := by
  unfold Constr.holds; simp only [Constr.eval, Bool.not_eq_true']; cases a.eval ι <;> simp

theorem defU_holds (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {e : IExpr} {i : Nat} (he : encE K.A t = some e)
    (hi : yIdx K t = some i) : (defU e i).holds (ival ρ K fb) := by
  have h1 := encE_eval ρ (fb := fb) K he
  have h2 := yIdx_val ρ (fb := fb) hi
  have hl := (t.W ρ).isLt
  unfold defU
  rw [and_ev, and_ev, le_ev, le_ev, dvd_ev, IExpr.eval_sub, IExpr.eval_var, IExpr.eval_lit,
    IExpr.eval_lit, h2]
  unfold two64 at *
  refine ⟨by omega, by omega, by omega⟩

theorem defS_holds (ρ : Env) {fb : Val} {K : Tables} {t : Tm} {e : IExpr} {i : Nat} (he : encE K.A t = some e)
    (hi : zIdx K t = some i) : (defS e i).holds (ival ρ K fb) := by
  have h1 := encE_eval ρ (fb := fb) K he
  have h2 := zIdx_val ρ (fb := fb) hi
  have hl := (t.W ρ).isLt
  have hz := BitVec.toInt_eq_toNat_cond (t.W ρ)
  unfold defS
  rw [and_ev, and_ev, le_ev, le_ev, dvd_ev, IExpr.eval_sub, IExpr.eval_var, IExpr.eval_lit,
    IExpr.eval_lit, h2]
  unfold two64 at *
  split at hz <;> (refine ⟨by omega, by omega, by omega⟩)

theorem word_eq_iff (x y : Word) : x = y ↔ ((x.toNat : Int) - y.toNat) % two64 = 0 := by
  have := x.isLt; have := y.isLt
  unfold two64
  constructor
  · intro h; subst h; simp
  · intro h; apply BitVec.eq_of_toNat_eq; omega

theorem encLit_holds (ρ : Env) {fb : Val} (K : Tables) (q : Tm × Bool) (hq : q.1.B ρ = q.2) :
    ∀ p ∈ encLit K q, p.holds (ival ρ K fb) := by
  intro p hp
  rcases q with ⟨t, b⟩
  cases t with
  | br op x y =>
    simp only [Tm.B_br] at hq
    cases op with
    | beq =>
      simp only [encLit] at hp
      cases hx : encE K.A x with
      | none => simp [hx] at hp
      | some ex =>
      cases hy : encE K.A y with
      | none => simp [hx, hy] at hp
      | some ey =>
      simp only [hx, hy, List.mem_singleton] at hp; subst hp
      have h1 := encE_eval ρ (fb := fb) K hx; have h2 := encE_eval ρ (fb := fb) K hy
      simp only [evalBr] at hq
      have key : (x.W ρ = y.W ρ) ↔ (cDvd (ex.sub ey)).holds (ival ρ K fb) := by
        rw [word_eq_iff, dvd_ev, IExpr.eval_sub]; unfold two64 at *; omega
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [not_ev, ← key]; intro hc; simp [hc] at hq
      · simp only [ite_true]
        rw [← key]; simpa using hq
    | bltu =>
      simp only [encLit] at hp
      cases hx : encE K.A x with
      | none => simp [hx] at hp
      | some ex =>
      cases hy : encE K.A y with
      | none => simp [hx, hy] at hp
      | some ey =>
      cases hix : yIdx K x with
      | none => simp [hx, hy, hix] at hp
      | some ix =>
      cases hiy : yIdx K y with
      | none => simp [hx, hy, hix, hiy] at hp
      | some iy =>
      simp only [hx, hy, hix, hiy, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact defU_holds ρ hx hix
      · exact defU_holds ρ hy hiy
      · simp only [evalBr] at hq
        have vx := yIdx_val ρ (fb := fb) hix; have vy := yIdx_val ρ (fb := fb) hiy
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          rw [le_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.ult] at hq; omega
        · simp only [ite_true]
          rw [lt_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.ult] at hq; omega
    | blt =>
      simp only [encLit] at hp
      cases hx : encE K.A x with
      | none => simp [hx] at hp
      | some ex =>
      cases hy : encE K.A y with
      | none => simp [hx, hy] at hp
      | some ey =>
      cases hix : zIdx K x with
      | none => simp [hx, hy, hix] at hp
      | some ix =>
      cases hiy : zIdx K y with
      | none => simp [hx, hy, hix, hiy] at hp
      | some iy =>
      simp only [hx, hy, hix, hiy, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact defS_holds ρ hx hix
      · exact defS_holds ρ hy hiy
      · simp only [evalBr] at hq
        have vx := zIdx_val ρ (fb := fb) hix; have vy := zIdx_val ρ (fb := fb) hiy
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          rw [le_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.slt] at hq; omega
        · simp only [ite_true]
          rw [lt_ev, IExpr.eval_var, IExpr.eval_var, vx, vy]
          simp [BitVec.slt] at hq; omega
    | _ => simp [encLit] at hp
  | _ => simp [encLit] at hp

theorem encF_holds (ρ : Env) {fb : Val} (K : Tables) :
    ∀ (t : Tm) (b : Bool), t.B ρ = b → ∀ p ∈ encF K t b, p.holds (ival ρ K fb) := by
  intro t
  induction t with
  | ite c a d ic _ id =>
    intro b hb p hp
    simp only [encF] at hp
    split at hp
    · rename_i ha; subst ha
      have hv : (Tm.ite c (.blit true) d).B ρ = (c.B ρ || d.B ρ) := by
        unfold Tm.B; simp only [Tm.eval]; split
        · rename_i h; rw [h]; rfl
        · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl
      rw [hv] at hb
      cases b
      · simp only [Bool.false_eq_true, ite_false, List.mem_append] at hp
        simp only [Bool.or_eq_false_iff] at hb
        rcases hp with hp | hp
        · exact ic false hb.1 p hp
        · exact id false hb.2 p hp
      · simp only [ite_true, List.mem_singleton] at hp; subst hp
        unfold Constr.holds; simp only [Constr.eval, Bool.or_eq_true]
        rcases Bool.or_eq_true_iff.1 hb with h | h
        · exact .inl (Query.all_holds (ic true h))
        · exact .inr (Query.all_holds (id true h))
    · simp at hp
  | bnot c ic =>
    intro b hb p hp
    simp only [encF] at hp
    exact ic (!b) (by simp only [Tm.B_bnot] at hb; rw [← hb]; simp) p hp
  | _ => intro b hb p hp; simp only [encF] at hp; exact encLit_holds ρ K (_, b) hb p hp

theorem ranges_holds (ρ : Env) {fb : Val} (K : Tables) : ∀ p ∈ ranges K, p.holds (ival ρ K fb) := by
  intro p hp
  simp only [ranges, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have hv : ival ρ K fb j = ((K.A[j].W ρ).toNat : Int) := by
    simp only [ival, hj, if_true, List.getElem?_eq_getElem hj]
  have := (K.A[j].W ρ).isLt
  rw [and_ev, le_ev, le_ev, IExpr.eval_var, IExpr.eval_lit, IExpr.eval_lit, hv]
  unfold two64; omega

theorem sext_toInt (u : Word) :
    (evalRW .addw u 0).toInt = ((u.toNat : Int)).bmod (2 ^ 32) := by
  simp only [evalRW, w32]
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp [BitVec.toInt_setWidth]

theorem extOf_holds (ρ : Env) {fb : Val} (K : Tables) (a : Tm) (j : Nat) (hj : K.A[j]? = some a) :
    ∀ p ∈ extOf K a j, p.holds (ival ρ K fb) := by
  have hjl : j < K.A.length := by
    rcases Nat.lt_or_ge j K.A.length with h | h
    · exact h
    · rw [List.getElem?_eq_none_iff.2 h] at hj; cases hj
  have ea : K.A[j] = a := by simpa [List.getElem?_eq_getElem hjl] using hj
  have hX : ival ρ K fb j = ((a.W ρ).toNat : Int) := by simp [ival, hjl, ea]
  have hWv : ival ρ K fb (K.base + j) = (a.W ρ).toInt := by
    have h1 : ¬ (K.base + j < K.A.length) := by unfold Tables.base; omega
    have h2 : ¬ (K.base + j < K.base) := by omega
    have h3 : K.base + j < K.size := by unfold Tables.size; omega
    have e4 : K.base + j - K.base = j := by omega
    simp [ival, h1, h2, h3, e4, hj]
  have hmask : ∀ u m, a = .rop .and u (.lit m) ∨ a = .rop .and (.lit m) u →
      ∀ p ∈ (match maskBits m, encE K.A u with
        | some k, some eu => [cLe (.var j) (.lit (2 ^ k - 1)), .dvd (2 ^ k) (eu.sub (.var j))]
        | _, _ => []), p.holds (ival ρ K fb) := by
    intro u m ha p hp
    have hval : a.W ρ = u.W ρ &&& m := by
      rcases ha with rfl | rfl
      · simp [evalR]
      · simp [evalR, BitVec.and_comm]
    cases hk : maskBits m with
    | none => simp [hk] at hp
    | some k =>
    cases he : encE K.A u with
    | none => simp [hk, he] at hp
    | some eu =>
    simp only [hk, he, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hm : m = BitVec.ofNat 64 (2 ^ k - 1) ∧ k ≤ 32 := by
      unfold maskBits at hk
      have h1 := List.find?_some hk
      have h2 := List.mem_of_find?_eq_some hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      simp only [List.mem_range] at h2
      exact ⟨h1.2, by omega⟩
    obtain ⟨hm, hk32⟩ := hm
    have hand : (a.W ρ).toNat = (u.W ρ).toNat % 2 ^ k := by
      rw [hval, hm, BitVec.toNat_and, BitVec.toNat_ofNat]
      have : (2 ^ k - 1) % 2 ^ 64 = 2 ^ k - 1 := Nat.mod_eq_of_lt (by
        have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk32
        omega)
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    have h1 := encE_eval ρ (fb := fb) K he
    have hpos : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
    have hdv : (2 ^ k : Int) ∣ two64 := by
      unfold two64
      exact ⟨2 ^ (64 - k), by rw [← Int.pow_add]; congr 1; omega⟩
    rcases hp with rfl | rfl
    · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hX, hand]
      have := Nat.mod_lt (u.W ρ).toNat hpos
      push_cast; omega
    · unfold Constr.holds Constr.eval
      rw [decide_eq_true_iff, IExpr.eval_sub, IExpr.eval_var, hX, hand]
      have h2 : (IExpr.eval (ival ρ K fb) eu) % (2 ^ k : Int) = ((u.W ρ).toNat : Int) % (2 ^ k : Int) := by
        rw [← Int.emod_emod_of_dvd _ hdv, h1, Int.emod_emod_of_dvd _ hdv]
      push_cast
      rw [Int.sub_emod, h2, Int.emod_emod, Int.sub_self, Int.zero_emod]
  intro p hp
  unfold extOf at hp
  split at hp
  · rename_i u
    cases he : encE K.A u with
    | none => simp [he] at hp
    | some eu =>
    simp only [he, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hs : ((Tm.rwop .addw u (.lit 0#64)).W ρ).toInt = ((u.W ρ).toNat : Int).bmod (2 ^ 32) := by
      simp only [Tm.W_rwop, Tm.W_lit]; exact sext_toInt _
    have h1 := encE_eval ρ (fb := fb) K he
    have hlo2 := Int.le_bmod (x := ((u.W ρ).toNat : Int)) (m := 2 ^ 32) (by decide)
    have hlt := Int.bmod_lt (x := ((u.W ρ).toNat : Int)) (m := 2 ^ 32) (by decide)
    have hcong := (Int.bmod_emod (x := ((u.W ρ).toNat : Int)) (m := 2 ^ 32))
    have hz := BitVec.toInt_eq_toNat_cond ((Tm.rwop .addw u (.lit 0#64)).W ρ)
    have hdv : (2 ^ 32 : Int) ∣ two64 := ⟨2 ^ 32, by unfold two64; decide⟩
    rcases hp with rfl | rfl | rfl | rfl
    · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hWv, hs]
      generalize Int.bmod _ _ = B at *; omega
    · rw [le_ev, IExpr.eval_var, IExpr.eval_lit, hWv, hs]
      generalize Int.bmod _ _ = B at *; omega
    · unfold Constr.holds Constr.eval
      rw [decide_eq_true_iff, IExpr.eval_sub, IExpr.eval_var, hWv, hs]
      have h2 : (IExpr.eval (ival ρ K fb) eu) % (2 ^ 32 : Int) = ((u.W ρ).toNat : Int) % (2 ^ 32 : Int) := by
        rw [← Int.emod_emod_of_dvd _ hdv, h1, Int.emod_emod_of_dvd _ hdv]
      generalize Int.bmod _ _ = B at *
      generalize IExpr.eval (ival ρ K fb) eu = E at *
      omega
    · rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, IExpr.eval_var, hX, hWv]
      unfold two64; split at hz <;> omega
  · exact hmask _ _ (.inl rfl) p hp
  · exact hmask _ _ (.inr rfl) p hp
  · simp at hp

theorem exts_holds (ρ : Env) {fb : Val} (K : Tables) : ∀ p ∈ exts K, p.holds (ival ρ K fb) := by
  intro p hp
  simp only [exts, List.mem_flatMap] at hp
  obtain ⟨⟨a, j⟩, hm, hp⟩ := hp
  have : K.A[j]? = some a := by
    rw [List.mem_zipIdx_iff_getElem?] at hm; simpa using hm
  exact extOf_holds ρ K a j this p hp

/-- The query's hypotheses hold when the literals do. -/
theorem refuteQuery_hyps {L : List (Tm × Bool)} (ρ : Env) (hL : ∀ q ∈ L, q.1.B ρ = q.2) :
    ∀ p ∈ (refuteQuery L).hyps, p.holds (ival ρ (tables L) (fun _ => 0)) := by
    intro p hp
    simp only [refuteQuery] at hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact ranges_holds ρ _ p hp
      · exact exts_holds ρ _ p hp
    · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
      exact encF_holds ρ _ q.1 q.2 (hL q hq) p hp

/-- A refuter is sound: what it refutes never holds. -/
def RefSound (ref : List (Tm × Bool) → Bool) : Prop :=
  ∀ L, ref L = true → ∀ ρ : Env, (∀ q ∈ L, q.1.B ρ = q.2) → False

theorem refutes_sound' : RefSound refutes := by
  intro L h ρ hL
  have := Query.decide_sound h (ival ρ (tables L) (fun _ => 0)) (refuteQuery_hyps ρ hL)
  simp [refuteQuery, Constr.holds, Constr.eval] at this

theorem refutesT_sound (tbl : RefTable) (search : Bool) : RefSound (refutesT tbl search) := by
  intro L h ρ hL
  unfold refutesT at h
  split at h
  · rename_i e he
    have hsub := List.find?_some he
    have hL' : ∀ q ∈ e.1, q.1.B ρ = q.2 := fun q hq =>
      hL q (by have := List.all_eq_true.1 hsub q hq; simpa using this)
    have := Query.check_sound h (ival ρ (tables e.1) (fun _ => 0)) (refuteQuery_hyps ρ hL')
    simp [refuteQuery, Constr.holds, Constr.eval] at this
  · simp only [Bool.and_eq_true] at h; exact refutes_sound' L h.2 ρ hL

/-- Refutation by a table whose entries are checked separately (`TableOk`, one theorem per
    entry, so the kernel's work on each is not kept for the others). -/
def refutesV (tbl : RefTable) (L : List (Tm × Bool)) : Bool :=
  tbl.any fun e => e.1.all (L.contains ·)

def TableOk : RefTable → Prop
  | [] => True
  | e :: t => (refuteQuery e.1).check e.2 = true ∧ TableOk t

theorem TableOk.mem : ∀ {tbl : RefTable}, TableOk tbl → ∀ e ∈ tbl, (refuteQuery e.1).check e.2 = true
  | [], _, _, he => by cases he
  | _ :: _, ⟨h1, h2⟩, _, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact TableOk.mem h2 _ he

theorem refutesV_sound {tbl : RefTable} (ht : TableOk tbl) : RefSound (refutesV tbl) := by
  intro L h ρ hL
  obtain ⟨e, he, hsub⟩ := List.any_eq_true.1 h
  have hL' : ∀ q ∈ e.1, q.1.B ρ = q.2 := fun q hq =>
    hL q (by have := List.all_eq_true.1 hsub q hq; simpa using this)
  have := Query.check_sound (ht.mem e he) (ival ρ (tables e.1) (fun _ => 0)) (refuteQuery_hyps ρ hL')
  simp [refuteQuery, Constr.holds, Constr.eval] at this

theorem refutes_sound {L : List (Tm × Bool)} (h : refutes L = true) (ρ : Env)
    (hL : ∀ q ∈ L, q.1.B ρ = q.2) : False := refutes_sound' L h ρ hL

theorem relevant_sub (P : Path) (g : Tm × Bool) : ∀ q ∈ relevant P g, q ∈ P := by
  intro q hq; exact (List.mem_filter.1 hq).1

theorem combine_eval (ρ : Env) {es : List LinW} (h : ∀ e ∈ es, e.eval ρ = 0) (cs : List Word) :
    (combine es cs).eval ρ = 0 := by
  unfold combine
  have : ∀ (l : List (LinW × Word)) (acc : LinW), (∀ p ∈ l, p.1.eval ρ = 0) →
      (l.foldl (fun acc ec => acc.add (ec.1.smul ec.2)) acc).eval ρ = acc.eval ρ := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons p r ih =>
      intro acc hp
      simp only [List.foldl_cons]
      rw [ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
      simp [hp p (List.mem_cons_self ..)]
  rw [this _ _ (fun p hp => h p.1 (List.of_mem_zip hp).1)]
  simp

theorem spans_sound (ρ : Env) {es : List LinW} {p : LinW} (h : spans es p = true)
    (he : ∀ e ∈ es, e.eval ρ = 0) : p.eval ρ = 0 := by
  unfold spans at h
  split at h
  · rename_i cs _
    unfold spanCheck at h
    simp only [beq_iff_eq] at h
    have := LinW.const?_eval ρ h
    rw [LinW.eval_sub, combine_eval ρ he] at this
    have : -(p.eval ρ) = 0 := by rw [← this]; simp
    simpa using this
  · cases h

theorem eqsOf_holds {ρ : Env} {P : Path} (hP : P.Holds ρ) : ∀ e ∈ eqsOf P, e.eval ρ = 0 := by
  intro e he
  simp only [eqsOf, List.mem_filterMap] at he
  obtain ⟨q, hq, hqe⟩ := he
  have := hP q hq
  split at hqe
  · rename_i x y; cases hqe
    simp only [Tm.B_br, evalBr, beq_iff_eq] at this
    simp [lin_eval, this]
  · cases hqe

theorem neqsOf_holds {ρ : Env} {P : Path} (hP : P.Holds ρ) : ∀ e ∈ neqsOf P, e.eval ρ ≠ 0 := by
  intro e he
  simp only [neqsOf, List.mem_filterMap] at he
  obtain ⟨q, hq, hqe⟩ := he
  have := hP q hq
  split at hqe
  · rename_i x y; cases hqe
    simp only [Tm.B_br, evalBr, beq_eq_false_iff_ne, ne_eq] at this
    simp only [LinW.eval_sub, lin_eval]
    intro h; exact this (by bv_omega)
  · cases hqe

theorem decLin_sound : DecSound decLin := by
  intro ρ P c b h hP
  have hl := litOf_B ρ c
  unfold decLin at h
  simp only at h
  split at h
  · rename_i x y hxy
    rw [hxy] at hl
    simp only [Tm.B_br, evalBr] at hl
    split at h
    · rename_i hs
      cases h
      have := spans_sound ρ hs (eqsOf_holds hP)
      simp only [LinW.eval_sub, lin_eval] at this
      have e : x.W ρ = y.W ρ := by bv_omega
      rw [hl, e]; simp
    · split at h
      · rename_i _ hn
        cases h
        obtain ⟨r, hr, hsp⟩ := List.any_eq_true.1 hn
        have hne := neqsOf_holds hP r hr
        have hxy' : x.W ρ ≠ y.W ρ := by
          intro e
          apply hne
          apply spans_sound ρ hsp
          intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · simp [lin_eval, e]
          · exact eqsOf_holds hP e' he'
        have hf : (x.W ρ == y.W ρ) = false := by simpa using hxy'
        rw [hl, hf]; cases (litOf c).2 <;> rfl
      · cases h
  · cases h

theorem decArithWith_sound {ref : List (Tm × Bool) → Bool} (href : RefSound ref) :
    DecSound (decArithWith ref) := by
  intro ρ P c b h hP
  unfold decArithWith at h
  cases hlk : Path.lookup P c with
  | some bb => rw [hlk] at h; exact lookup_sound ρ P c b (hlk.trans h) hP
  | none =>
  rw [hlk] at h; simp only at h
  cases hdl : decLin P c with
  | some bb => rw [hdl] at h; exact decLin_sound ρ P c b (hdl.trans h) hP
  | none =>
    rw [hdl] at h; simp only at h
    split at h
    · cases h
    · have hl := litOf_B ρ c
      have hR : ∀ R' ∈ [relevant P (litOf c)], ∀ q ∈ R', q.1.B ρ = q.2 := by
        intro R' hR' q hq
        simp only [List.mem_singleton] at hR'; subst hR'
        exact hP q (relevant_sub _ _ q hq)
      split at h
      · rename_i hr; cases h
        obtain ⟨R', hR', hr⟩ := List.any_eq_true.1 hr
        apply Classical.byContradiction; intro hc
        apply href _ hr ρ
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp only; revert hl hc; cases c.B ρ <;> cases (litOf c).1.B ρ <;> cases (litOf c).2 <;> simp
        · exact hR R' hR' q hq
      · split at h
        · rename_i hr; cases h
          obtain ⟨R', hR', hr⟩ := List.any_eq_true.1 hr
          apply Classical.byContradiction; intro hc
          apply href _ hr ρ
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only; revert hl hc; cases c.B ρ <;> cases (litOf c).1.B ρ <;> cases (litOf c).2 <;> simp
          · exact hR R' hR' q hq
        · cases h

theorem decArith_sound : DecSound decArith := decArithWith_sound refutes_sound'

end NoCompiler.Rel
