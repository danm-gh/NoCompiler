import NoCompiler.Rel.Check
import NoCompiler.Rel.SoundExplore

/-!
# Lemmas of the relational checker's terms

Memory comparison, cut valuations, path decisions (`resolveP`, `simpP`, `eqUnder`) and the RV64
observation (`ObsFrom`) and unary cut facts (`Cert.UniFrom`). The segment induction itself is the
generic one (`Rel/Gen/Sound.lean`), instantiated for RV64 in `Rel/Main.lean`.
-/
namespace NoCompiler.Rel

/-! ## Memory -/

theorem M_of_not_stores (ρ : Env) (x : Word) : ∀ T : Tm,
    (∀ p ∈ stores T, p.2 ≤ (x - p.1.W ρ).toNat) → T.M ρ x = (base T).M ρ x
  | .st w m a v, h => by
    simp only [stores, List.mem_cons, forall_eq_or_imp] at h
    simp only [Tm.M_st, base]
    rw [writeLE_other _ _ _ _ _ h.1]
    exact M_of_not_stores ρ x m h.2
  | .var _, _ | .hv .., _ | .lit _, _ | .rop .., _ | .rwop .., _ | .uop .., _ | .sh .., _
  | .shw .., _ | .ld .., _ | .b2w _, _ | .blit _, _ | .br .., _ | .bnot _, _ | .mvar _, _
  | .ite .., _ | .uf .., _ => by
    simp [base]

theorem byteAt_W (ρ : Env) (M a : Tm) (i : Nat) :
    (byteAt M a i).W ρ = read8 (M.M ρ) (a.W ρ + BitVec.ofNat 64 i) := by
  rw [byteAt, nf_W]; simp [nf_W, evalR, loadVal]

theorem eq_of_read8 {m m' : Mem} {y : Word} (h : read8 m y = read8 m' y) : m y = m' y := by
  unfold read8 readLE at h
  have h1 := congrArg BitVec.toNat h
  simp only [readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat] at h1
  have := (m y).isLt; have := (m' y).isLt
  apply BitVec.eq_of_toNat_eq; omega

def zoneRegion (sp : Word) (z : Nat) : Region := ⟨sp - BitVec.ofNat 64 z, z⟩

theorem inZone_sound (ρ : Env) {z : Nat} {a : Tm} {w : Nat} (h : inZone z a w = true) {x : Word}
    (hx : (x - a.W ρ).toNat < w) : (zoneRegion (ρ.w 2) z).mem x := by
  unfold inZone at h
  split at h
  · rename_i k hk
    have hk' := LinW.const?_eval ρ hk
    simp only [LinW.eval_sub, lin_eval, Tm.W_var] at hk'
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    unfold zoneRegion Shared.Region.mem
    simp only
    have hd : (-k).toNat < 2 ^ 64 := (-k).isLt
    have ea : a.W ρ = ρ.w 2 - BitVec.ofNat 64 (-k).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [ea] at hx
    generalize (-k).toNat = d at *
    have hz : (BitVec.ofNat 64 z).toNat = z := by simp; omega
    have hdd : (BitVec.ofNat 64 d).toNat = d := by simp; omega
    bv_omega
  · cases h

theorem memEq_sound (ρ : Env) {eq : Tm → Tm → Bool} (heq : ∀ a b, eq a b = true → a.W ρ = b.W ρ)
    {z : Option Nat} {ML MR : Tm} (h : memEq eq z ML MR = true) (x : Word)
    (hx : ∀ Z, z = some Z → ¬ (zoneRegion (ρ.w 2) Z).mem x) : ML.M ρ x = MR.M ρ x := by
  unfold memEq at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with e | ⟨hb, hall⟩
  · rw [e]
  · by_cases hin : ∃ p ∈ stores ML ++ stores MR, (x - p.1.W ρ).toNat < p.2
    · obtain ⟨p, hp, hlt⟩ := hin
      have := hall p hp
      simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
      rcases this with hz | hbytes
      · cases hzz : z with
        | none => simp [hzz] at hz
        | some Z => simp only [hzz] at hz; exact absurd (inZone_sound ρ hz hlt) (hx Z hzz)
      · have e := hbytes _ hlt
        have e2 := heq _ _ e
        rw [byteAt_W, byteAt_W, add_ofNat_sub] at e2
        exact eq_of_read8 e2
    · have hn : ∀ p ∈ stores ML ++ stores MR, p.2 ≤ (x - p.1.W ρ).toNat := fun p hp =>
        Nat.le_of_not_lt fun hl => hin ⟨p, hp, hl⟩
      rw [M_of_not_stores ρ x ML (fun p hp => hn p (List.mem_append_left _ hp)),
        M_of_not_stores ρ x MR (fun p hp => hn p (List.mem_append_right _ hp)), hb]

/-! ## Substitution and segment starts -/

/-- Interpret the cut's pinned words and selected memories in the
previous segment's valuation. -/
def Env.cutUsing (ρ : Env) (θ μ : Nat → Option Tm) : Env :=
  { ρ with
    w := fun i => match θ i with | some t => t.W ρ | none => ρ.w i
    m := fun j => match μ j with | some t => t.M ρ | none => ρ.m j }

def Env.cut (ρ : Env) (θ : Nat → Option Tm) (mv : Nat) (Mt : Tm) : Env :=
  ρ.cutUsing θ (fun j => if j = mv then some Mt else none)

@[simp] theorem Env.cut_u (ρ : Env) (θ : Nat → Option Tm) (mv : Nat) (Mt : Tm) :
    (ρ.cut θ mv Mt).u = ρ.u := rfl

theorem substUsing_eval (ρ : Env) {θ μ : Nat → Option Tm}
    (hθ : ∀ i t, θ i = some t → t.isW = true)
    (hμ : ∀ i t, μ i = some t → t.isM = true) :
    ∀ e, (substUsing θ μ e).eval ρ = e.eval (ρ.cutUsing θ μ) := by
  intro e
  induction e with
  | var i =>
    simp only [substUsing, Tm.eval, Env.cutUsing]
    cases hi : θ i with
    | none => rfl
    | some t => simp only [Option.getD_some]; exact Tm.eval_of_isW (hθ i t hi) ρ
  | mvar i =>
    cases hi : μ i with
    | none => simp [substUsing, Tm.eval, Env.cutUsing, hi]
    | some t =>
      simp only [substUsing, hi, Option.getD_some]
      exact Tm.eval_of_isM (hμ i t hi) ρ |>.trans (by simp [Tm.eval, Env.cutUsing, hi])
  | hv => rfl
  | lit => rfl
  | blit => rfl
  | _ => simp_all [substUsing, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M] <;> rfl

theorem subst_eval (ρ : Env) {θ : Nat → Option Tm} {mv : Nat} {Mt : Tm}
    (hθ : ∀ i t, θ i = some t → t.isW = true) (hM : Mt.isM = true) :
    ∀ e, (subst θ mv Mt e).eval ρ = e.eval (ρ.cut θ mv Mt) := by
  apply substUsing_eval ρ hθ
  intro j t h
  split at h
  · cases h
    exact hM
  · cases h

theorem cutMemories_isM {C : Cut} {σL σR : Side}
    (base : (C.base σL σR).isM = true) (right : (C.memRight.isNone || (C.memRight != some C.mem && σR.mem.isM)) = true) :
    ∀ j t, C.memories σL σR j = some t → t.isM = true := by
  intro j t h
  unfold Cut.memories at h
  split at h
  · rename_i found
    split at h
    · cases h
    · cases h
      have eq := beq_iff_eq.mp found
      simp [eq] at right
      exact right.2
  · split at h
    · split at h
      · cases h
      · cases h
        exact base
    · cases h

theorem noHv_eval {ρ : Env} (h' : Bool → Nat → Word) :
    ∀ e, noHv e = true → e.eval { ρ with h := h' } = e.eval ρ := by
  intro e he
  induction e with
  | hv => simp [noHv] at he
  | var | lit | blit | mvar => rfl
  | _ => simp_all [noHv, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

def regN (s : State) (r : Nat) : Word := if h : r < 32 then s.reg ⟨r, h⟩ else 0

/-- The valuation of a unary fact of side `side` at state `u` of the run entered in `s`: `var r`
    is the entry register, `hv side r` the register at `u`. -/
def uniEnv (side : Bool) (s u : State) : Env :=
  ⟨regN s, fun b r => if b = side then regN u r else 0, fun _ => s.mem, fun _ _ _ _ => 0⟩

theorem uni_eval {side : Bool} {ρ ρ' : Env} (hw : ∀ i, i < 32 → ρ.w i = ρ'.w i)
    (hh : ∀ r, ρ.h side r = ρ'.h side r) : ∀ f, uniOk side f = true → f.eval ρ = f.eval ρ' := by
  intro f hf
  induction f with
  | var i => simp only [uniOk, decide_eq_true_eq] at hf; simp [Tm.eval, hw i hf]
  | hv b r => simp only [uniOk, beq_iff_eq] at hf; subst hf; simp [Tm.eval, hh r]
  | mvar => simp [uniOk] at hf
  | lit | blit => rfl
  | _ => simp_all [uniOk, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

theorem substHv_eval {σL σR : Side} {ρ : Env} {tr : List Event} {uL uR : State}
    (hL : σL.Rep ρ tr uL) (hR : σR.Rep ρ tr uR) (hhL : ∀ r, ρ.h false r = regN uL r)
    (hhR : ∀ r, ρ.h true r = regN uR r) : ∀ f, (substHv σL σR f).eval ρ = f.eval ρ := by
  intro f
  induction f with
  | hv b r =>
    by_cases hr : r < 32
    · cases b
      · by_cases hw : (σL.get ⟨r, hr⟩).isW = true
        · simp only [substHv, hr, dif_pos, Bool.false_eq_true, if_false, hw, if_true]
          rw [Tm.eval_of_isW hw]; simp only [Tm.eval, hhL, regN, hr, dif_pos]
          rw [hL.2.2.2.1 ⟨r, hr⟩]
        · simp [substHv, hr, hw]
      · by_cases hw : (σR.get ⟨r, hr⟩).isW = true
        · simp only [substHv, hr, dif_pos, if_true, hw]
          rw [Tm.eval_of_isW hw]; simp only [Tm.eval, hhR, regN, hr, dif_pos]
          rw [hR.2.2.2.1 ⟨r, hr⟩]
        · simp [substHv, hr, hw]
    · simp [substHv, hr]
  | var | lit | blit | mvar => rfl
  | _ => simp_all [substHv, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- Storing the bytes read from `t` puts `t`'s bytes back. -/
theorem writeLE_readLE (m t : Word → Byte) :
    ∀ (n : Nat) (a x : Word), n < 2 ^ 64 → (x - a).toNat < n → writeLE m a (readLE t a n) n x = t x
  | 0, _, _, _, h => by simp at h
  | n + 1, a, x, hn, h => by
    simp only [writeLE]
    by_cases e : x = a
    · subst e
      simp only [if_true, readLE]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      have := (t x).isLt
      have : ((t x).toNat + 256 * readLE t (x + 1) n) % 2 ^ 8 = (t x).toNat := by omega
      exact this
    · simp only [e, if_false]
      have hd : readLE t a (n + 1) / 256 = readLE t (a + 1) n := by
        show ((t a).toNat + 256 * readLE t (a + 1) n) / 256 = _; have := (t a).isLt
        have : (t a).toNat < 256 := this
        omega
      rw [hd]
      exact writeLE_readLE m t n (a + 1) x (by omega) (by
        have : (x - a).toNat ≠ 0 := fun h0 => e (by bv_omega)
        rw [sub_succ_toNat x a e]; omega)

theorem zoneMemN_M {z : Nat} {base : Tm} {ρ : Env} {tm : Word → Byte} (hz : z < 2 ^ 64)
    (hw : ∀ i, ρ.w (zoneVar + i) =
      BitVec.ofNat 64 (readLE tm (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * i)) 8)) :
    ∀ n, 8 * n ≤ z → ∀ x, (zoneMemN z base n).M ρ x =
      if (x - (ρ.w 2 - BitVec.ofNat 64 z)).toNat < 8 * n then tm x else base.M ρ x
  | 0, _, x => by simp [zoneMemN]
  | n + 1, hn, x => by
    have ih := zoneMemN_M (base := base) hz hw n (by omega) x
    have ha : (zoneAddr z n).W ρ = ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * n) := by
      unfold zoneAddr; rw [Tm.W, nf_eval]; simp only [Tm.eval_W, Tm.W_rop, evalR, Tm.W_var, Tm.W_lit]
      bv_omega
    have hv : ((Tm.var (zoneVar + n)).W ρ).toNat =
        readLE tm (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * n)) 8 := by
      rw [Tm.W_var, hw, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Shared.readLE_lt _ _ 8)
    simp only [zoneMemN, Tm.M_st, ha, hv]
    generalize hlo : ρ.w 2 - BitVec.ofNat 64 z = lo at *
    by_cases hx : (x - (lo + BitVec.ofNat 64 (8 * n))).toNat < 8
    · rw [writeLE_readLE _ _ 8 _ _ (by omega) hx]
      have : (x - lo).toNat < 8 * (n + 1) := by bv_omega
      rw [if_pos this]
    · rw [writeLE_other _ _ _ _ _ (by omega), ih]
      have e : (x - lo).toNat < 8 * (n + 1) ↔ (x - lo).toNat < 8 * n := by bv_omega
      simp only [e]

/-- Reconstruct the right memory from its zone words and the common bytes outside the zone. -/
theorem zoneMem_eq {z : Nat} {base : Tm} {ρ : Env} {rightMem : Mem}
    (hz : z < 2 ^ 64) (h8 : z % 8 = 0)
    (hw : ∀ i, ρ.w (zoneVar + i) =
      BitVec.ofNat 64 (readLE rightMem (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * i)) 8))
    (outside : ∀ x, ¬ (x - (ρ.w 2 - BitVec.ofNat 64 z)).toNat < z → rightMem x = base.M ρ x) :
    (zoneMem z base).M ρ = rightMem := by
  funext x
  unfold zoneMem
  rw [zoneMemN_M hz hw (z / 8) (by omega) x]
  split
  · rfl
  · rename_i hx
    exact (outside x (by omega)).symm

theorem factsPath_holds {ρ : Env} {fs : List Tm} (h : ∀ f ∈ fs, f.B ρ = true) :
    (factsPath fs).Holds ρ := by
  intro q hq
  simp only [factsPath, List.mem_map] at hq
  obtain ⟨f, hf, rfl⟩ := hq
  have := h f hf
  rw [← norm_B, litOf_B] at this
  simpa using this

theorem disjA (a b : Word) (w ow i : Nat) (hi : i < ow)
    (h1 : ¬ (b + BitVec.ofNat 64 w).ult b) (h2 : ¬ a.ult (b + BitVec.ofNat 64 w))
    (h3 : ¬ (a + BitVec.ofNat 64 (ow - 1)).ult a) (hw : w < 2 ^ 64) (how : ow < 2 ^ 64) :
    w ≤ (a + BitVec.ofNat 64 i - b).toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at h1 h2 h3
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub] at *
  have := a.isLt; have := b.isLt
  omega

theorem disjB (a b : Word) (w ow i : Nat) (hi : i < ow)
    (h1 : ¬ (a + BitVec.ofNat 64 ow).ult a) (h2 : ¬ b.ult (a + BitVec.ofNat 64 ow))
    (h3 : ¬ (b + BitVec.ofNat 64 (w - 1)).ult b) (hw : w < 2 ^ 64) (how : ow < 2 ^ 64) :
    w ≤ (a + BitVec.ofNat 64 i - b).toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at h1 h2 h3
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub] at *
  have := a.isLt; have := b.isLt
  omega

theorem orT_B (ρ : Env) (x y : Tm) : (orT x y).B ρ = (x.B ρ || y.B ρ) := by
  unfold orT Tm.B; simp only [Tm.eval]; split
  · rename_i h; rw [h]; rfl
  · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl

theorem andT_B (ρ : Env) : ∀ xs : List Tm, (andT xs).B ρ = true → ∀ x ∈ xs, x.B ρ = true
  | [], _ => by simp
  | [x], h => by simpa [andT] using h
  | x :: y :: ys, h => by
    simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true] at h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact andT_B ρ (y :: ys) h.2 z hz

theorem pushLit_holds {ρ : Env} {P : Path} (hP : P.Holds ρ) {t : Tm} {b : Bool}
    (ht : t.B ρ = b) : (pushLit t b P).Holds ρ := by
  intro q hq
  simp only [pushLit, List.mem_cons] at hq
  rcases hq with rfl | hq
  · have hl := litOf_B ρ (norm t)
    rw [norm_B, ht] at hl
    simp only
    revert hl; cases b <;> cases (litOf (norm t)).1.B ρ <;> cases (litOf (norm t)).2 <;> simp
  · exact hP q hq

theorem provesCases_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {ρ : Env} :
    ∀ n P cs, provesCases dec n P cs = true → P.Holds ρ → ∃ conj ∈ cs, ∀ l ∈ conj, l.B ρ = true := by
  have direct0 : ∀ (P : Path) (cs : List (List Tm)), P.Holds ρ →
      (cs.any fun conj => conj.all fun l => dec P (norm l) == some true) = true →
      ∃ conj ∈ cs, ∀ l ∈ conj, l.B ρ = true := by
    intro P cs hP h
    obtain ⟨conj, hc, hall⟩ := List.any_eq_true.1 h
    refine ⟨conj, hc, fun l hl => ?_⟩
    have := hdec ρ P _ true (by simpa using List.all_eq_true.1 hall l hl) hP
    rwa [norm_B] at this
  have direct : ∀ (P : Path) (cs : List (List Tm)), P.Holds ρ → provesConj dec P cs = true →
      ∃ conj ∈ cs, ∀ l ∈ conj, l.B ρ = true := by
    intro P cs hP h
    unfold provesConj at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact direct0 _ cs (fun q hq => hP q (List.mem_filter.1 hq).1) h
    · exact direct0 P cs hP h
  intro n
  induction n with
  | zero => intro P cs h hP; exact direct P cs hP h
  | succ n ih =>
    intro P cs h hP
    simp only [provesCases, Bool.or_eq_true] at h
    rcases h with h | h
    · exact direct P cs hP h
    · split at h
      · rename_i c x y b hf
        simp only [Bool.and_eq_true] at h
        have hq := List.mem_of_find?_eq_some hf
        have hv := hP _ hq
        have hP' : Path.Holds ρ (P.erase (.ite c x y, b)) :=
          fun q hq' => hP q (List.mem_of_mem_erase hq')
        have hite : (Tm.ite c x y).B ρ = if c.B ρ then x.B ρ else y.B ρ := by
          unfold Tm.B; simp only [Tm.eval]; cases (Tm.eval ρ c).B <;> rfl
        simp only at hv
        rw [hite] at hv
        cases hc : c.B ρ
        · rw [hc] at hv; simp only [Bool.false_eq_true, if_false] at hv
          exact ih _ _ h.2 (pushLit_holds (pushLit_holds hP' hv) hc)
        · rw [hc] at hv; simp only [if_true] at hv
          exact ih _ _ h.1 (pushLit_holds (pushLit_holds hP' hv) hc)
      · cases h

theorem disjP_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) {a b : Tm} {ow w : Nat} (h : disjP dec P a ow b w = true) :
    ∀ i < ow, w ≤ (a.W ρ + BitVec.ofNat 64 i - b.W ρ).toNat := by
  unfold disjP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, how⟩, hd⟩ := h
  have hconj : ∃ conj ∈ disjLits a b ow w, ∀ l ∈ conj, l.B ρ = true := by
    rcases Bool.or_eq_true_iff.1 hd with hd | hd
    · exact provesCases_sound hdec _ _ _ hd hP
    · have hb := hdec ρ P _ true (by simpa using hd) hP
      rw [norm_B] at hb
      simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit, Bool.or_false,
        Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · exact ⟨_, by simp [disjLits], andT_B ρ _ hb⟩
      · exact ⟨_, by simp [disjLits], andT_B ρ _ hb⟩
  obtain ⟨conj, hc, hs⟩ := hconj
  intro i hi
  simp only [disjLits, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · have h1 := hs _ (List.mem_cons_self ..)
    have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true'] at h1 h2 h3
    exact disjA _ _ _ _ _ hi (by rw [h1]; simp) (by rw [h2]; simp) (by rw [h3]; simp) hw how
  · have h1 := hs _ (List.mem_cons_self ..)
    have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true'] at h1 h2 h3
    exact disjB _ _ _ _ _ hi (by rw [h1]; simp) (by rw [h2]; simp) (by rw [h3]; simp) hw how

theorem resolveP_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (op : LdOp) : ∀ m a, (resolveP dec P op m a).eval ρ = (Tm.ld op m a).eval ρ
  | .st w m b v, a => by
    unfold resolveP
    split
    · rename_i k hk
      split
      · rename_i h
        have hab : a.W ρ = b.W ρ + BitVec.ofNat 64 k.toNat := by
          have := LinW.const?_eval ρ hk; simp [lin_eval] at this; rw [BitVec.ofNat_toNat]; simp; bv_omega
        rw [resolveP_eval hdec hP op m a]
        simp only [Tm.eval, Tm.eval_M, Tm.eval_W, Tm.M_st]
        congr 1; apply loadVal_congr; refine (readLE_writeLE_out _ _ _ _ ?_).symm
        intro i hi; rw [hab]
        have : b.W ρ + BitVec.ofNat 64 k.toNat + BitVec.ofNat 64 i - b.W ρ =
          BitVec.ofNat 64 (k.toNat + i) := by apply BitVec.eq_of_toNat_eq; simp; omega
        rw [this]; simp; omega
      · exact nf_eval ..
    · split
      · rename_i _ hd
        rw [resolveP_eval hdec hP op m a]
        simp only [Tm.eval, Tm.eval_M, Tm.eval_W, Tm.M_st]
        congr 1; apply loadVal_congr; refine (readLE_writeLE_out _ _ _ _ ?_).symm
        exact disjP_sound hdec hP hd
      · exact nf_eval ..
  | .var _, _ | .hv .., _ | .lit _, _ | .rop .., _ | .rwop .., _ | .uop .., _ | .sh .., _
  | .shw .., _ | .ld .., _ | .b2w _, _ | .blit _, _ | .br .., _ | .bnot _, _ | .mvar _, _
  | .ite .., _ | .uf .., _ => by unfold resolveP; exact nf_eval ..

theorem and_keep (x c : Word) (h : x &&& ~~~c = 0) : x &&& c = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at this ⊢
  cases hx : x.getLsbD i <;> cases hc : c.getLsbD i <;> simp_all

theorem andP_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (a b : Tm) : (andP dec P a b).eval ρ = .w (a.W ρ &&& b.W ρ) := by
  unfold andP
  split
  · rename_i c
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hb := hdec ρ P _ true h.2 hP
      rw [norm_B] at hb
      simp only [Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, beq_iff_eq] at hb
      rw [Tm.eval_of_isW h.1, Tm.W_lit, and_keep _ _ hb]
    · simp [Tm.eval, evalR]
  · split
    · rename_i c _
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hb := hdec ρ P _ true h.2 hP
        rw [norm_B] at hb
        simp only [Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, beq_iff_eq] at hb
        rw [Tm.eval_of_isW h.1, Tm.W_lit, BitVec.and_comm, and_keep _ _ hb]
      · simp [Tm.eval, evalR]
    · simp [Tm.eval, evalR]

theorem simpP_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (t : Tm) : (simpP dec P t).eval ρ = t.eval ρ := by
  induction t with
  | b2w c ic =>
    simp only [simpP]
    split
    · rename_i b h
      have := hdec ρ P _ b h hP
      rw [norm_B, Tm.B, ic, ← Tm.B] at this
      simp [Tm.eval, this]
    · simp only [Tm.eval, Tm.eval_B]; rw [Tm.B, ic]; rfl
  | ld op m a im ia =>
    simp only [simpP]; rw [resolveP_eval hdec hP]
    simp only [Tm.eval, Tm.eval_M, Tm.eval_W]; rw [Tm.M, im, Tm.W, ia]; rfl
  | rop op a b ia ib =>
    cases op with
    | and =>
      simp only [simpP]; rw [andP_eval hdec hP]
      simp only [Tm.eval, evalR, Tm.eval_W]; rw [Tm.W, ia, Tm.W, ib]; rfl
    | _ => simp only [simpP, Tm.eval, Tm.eval_W]; rw [Tm.W, ia, Tm.W, ib]; rfl
  | ite c a b ic ia ib =>
    simp only [simpP]
    split
    · rename_i h
      have := hdec ρ P _ true h hP
      rw [norm_B, Tm.B, ic, ← Tm.B] at this
      rw [ia]; simp [Tm.eval, this]
    · rename_i h
      have := hdec ρ P _ false h hP
      rw [norm_B, Tm.B, ic, ← Tm.B] at this
      rw [ib]; simp [Tm.eval, this]
    · simp only [Tm.eval, ic, ia, ib]
  | _ => simp_all [simpP, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

theorem simpP_W {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (t : Tm) : (simpP dec P t).W ρ = t.W ρ := by
  rw [Tm.W, simpP_eval hdec hP]; rfl

theorem eqUnder_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {ρ : Env} :
    ∀ n P a b, eqUnder dec n P a b = true → P.Holds ρ → a.W ρ = b.W ρ := by
  intro n
  induction n with
  | zero => intro _ _ _ h; simp [eqUnder] at h
  | succ n ih =>
    intro P a b h hP
    simp only [eqUnder, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | (h | h) | h
    · have := congrArg (Tm.W ρ) h
      rwa [norm_W, norm_W] at this
    · have := congrArg (Tm.W ρ) h
      rwa [norm_W, norm_W, simpP_W hdec hP, simpP_W hdec hP] at this
    · have := hdec ρ P _ true h hP
      rw [norm_B, Tm.B_br, evalBr, beq_iff_eq, norm_W, norm_W, simpP_W hdec hP,
        simpP_W hdec hP] at this
      exact this
    · split at h
      · rename_i c _
        simp only [Bool.and_eq_true] at h
        have hl := litOf_B ρ (norm c)
        cases hb : (litOf (norm c)).1.B ρ == (litOf (norm c)).2
        · apply ih _ a b h.2
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only; revert hb; cases (litOf (norm c)).1.B ρ <;> cases (litOf (norm c)).2 <;> simp
          · exact hP q hq
        · apply ih _ a b h.1
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only; revert hb; cases (litOf (norm c)).1.B ρ <;> cases (litOf (norm c)).2 <;> simp
          · exact hP q hq
      · cases h

/-- The path checker's observations with separate initial memories. -/
def ObsFrom (o : Obs) (s0 l r : State) (rightMem : Mem) : Prop :=
  l.pc = r.pc ∧ l.exit = r.exit ∧ l.trace = r.trace ∧
    (∀ reg ∈ o.outs, l.reg reg = r.reg reg) ∧
    (∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x → s0.mem x = rightMem x → l.mem x = r.mem x)

section
variable {dec : Path → Tm → Option Bool} {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}

/-- The cuts' unary facts hold of every state at the cut that the run entered in `s` reaches
    (the type checker's theorem, `Rel/Point.lean`). -/
def Cert.UniFrom (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (s t : State) :
    Prop :=
  ∀ C ∈ X.cuts,
    (C.retL = false → ∀ u, Steps cL DL s u → u.pc = C.pcL → u.exit = none →
      ∀ f ∈ C.uniL, uniOk false f = true → f.B (uniEnv false s u) = true) ∧
    (∀ u, Steps cR DR t u → u.pc = C.pcR → u.exit = none →
      ∀ f ∈ C.uniR, uniOk true f = true → f.B (uniEnv true s u) = true)

theorem resolveP_ld {dec : Path → Tm → Option Bool} (hdec : DecSound dec) : LdSound (resolveP dec) :=
  fun _ _ op m a hP => resolveP_eval hdec hP op m a

def Cert.Uni (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (eR : Word) (s : State) : Prop :=
  X.UniFrom cL DL cR DR s (s.setPc eR)

end

end NoCompiler.Rel
