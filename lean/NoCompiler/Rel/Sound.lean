import NoCompiler.Rel.Check
import NoCompiler.Rel.SoundExplore

/-!
# Soundness of the relational checker

`checkWith_sound`: if the checker accepts a certificate (with a sound decision procedure for
conditions), the two functions are partially equivalent (`PartialEquiv`, Rel/Spec.lean) for
entry states satisfying the certificate's entry facts.

The proof is an induction on the length of the left run. A segment starts at the entry or at a
cut whose invariant holds; `explore_sound` finds the explored left path end the run passes, then
the right one; `checkPair` either compares the final states or re-establishes the invariant of a
cut, from which the next segment starts with a shorter left run.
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

/-- The invariant of a cut, on machine states. -/
def CutHolds (C : Cut) (ρ : Env) (ra : Word) (tr : List Event) (uL uR : State) : Prop :=
  (match C.pcLo with | some p => uL.pc = p | none => uL.pc = ra) ∧ uR.pc = C.pcR ∧ uL.exit = none ∧ uR.exit = none ∧ uL.trace = tr ∧
    uR.trace = tr ∧ (∀ q ∈ C.regsL, uL.reg q.1 = q.2.W ρ) ∧ (∀ q ∈ C.regsR, uR.reg q.1 = q.2.W ρ) ∧
    uL.mem = C.memL.M ρ ∧ uR.mem = C.memR.M ρ ∧ (∀ f ∈ C.facts, f.B ρ = true)


/-- The valuation a segment from a cut starts with: the registers the invariant does not
    mention are the states' own. -/
def Env.start (ρ : Env) (uL uR : State) : Env :=
  { ρ with h := fun side r => if side then regN uR r else regN uL r }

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

theorem cutSide_rep' (side : Bool) {p : Option Word} {regs : List (Reg × Tm)} {slots : List (Tm × Nat × Tm)}
    {mv : Nat} {ρ : Env}
    {tr : List Event} {u : State} (hp : match p with | some p => u.pc = p | none => u.pc = ρ.w 1)
    (hx : u.exit = none) (ht : u.trace = tr)
    (hregs : ∀ q ∈ regs, u.reg q.1 = q.2.W ρ) (hn : ∀ q ∈ regs, noHv q.2 = true)
    (hnm : noHv (cutMem slots mv) = true)
    (hm : u.mem = (cutMem slots mv).M ρ) (h' : Bool → Nat → Word) (hh : ∀ r : Reg, h' side r.val = u.reg r) :
    (cutSide side p regs slots mv).Rep { ρ with h := h' } tr u := by
  have hm' : u.mem = (cutMem slots mv).M { ρ with h := h' } := by
    rw [Tm.M, noHv_eval _ _ hnm, ← Tm.M]; exact hm
  refine ⟨hp, hx, ht, ?_, hm'⟩
  intro r
  simp only [Side.get, cutSide]
  split
  · rename_i h0; have : r = 0 := Fin.ext h0; subst this; simp
  · split
    · rename_i q hq
      have hmq := List.mem_of_find?_eq_some hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      have hqr : q.1 = r := Fin.ext he
      rw [Tm.W, noHv_eval _ _ (hn q hmq), ← Tm.W, ← hqr]; exact hregs q hmq
    · simp [hh r]

theorem cutSide_rep {C : Cut} {ρ : Env} {ra : Word} {tr : List Event} {uL uR : State}
    (hwf : C.wf = true) (hc : CutHolds C ρ ra tr uL uR) (hra : ρ.w 1 = ra) :
    (cutSide false C.pcLo C.regsL C.slotsL C.mem).Rep (ρ.start uL uR) tr uL ∧
    (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory).Rep (ρ.start uL uR) tr uR := by
  obtain ⟨hpL, hpR, hxL, hxR, htL, htR, hrL, hrR, hmL, hmR, _⟩ := hc
  simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hnL⟩, hnR⟩, _⟩, hmL'⟩, hmR'⟩, _⟩, _⟩ := hwf
  refine ⟨cutSide_rep' false ?_ hxL htL hrL hnL hmL' hmL _ (fun r => by simp [regN, r.isLt]),
    cutSide_rep' true hpR hxR htR hrR hnR hmR' hmR _ (fun r => by simp [regN, r.isLt])⟩
  revert hpL; cases C.pcLo <;> simp [Env.start, hra]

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

/-! ## Checking a cut -/

theorem pin_isW {C : Cut} {cr : List (Nat × Tm)} {σL σR : Side} (h : C.vars.all (fun v => match C.pin cr σL σR v with
    | some t => t.isW | none => false) = true) : ∀ i t, C.pin cr σL σR i = some t → t.isW = true := by
  intro i t hi
  have hv : i ∈ C.vars := by
    unfold Cut.pin at hi; split at hi
    · assumption
    · cases hi
  have := List.all_eq_true.1 h i hv
  rw [hi] at this; exact this

theorem pin_none {C : Cut} {cr : List (Nat × Tm)} {σL σR : Side} {i : Nat} (hi : i ∉ C.vars) : C.pin cr σL σR i = none := by
  unfold Cut.pin; simp [hi]

theorem checkCut_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {C : Cut}
    {cr : List (Nat × Tm)} {σL σR : Side} {P : Path} (h : checkCut dec C cr σL σR P = true) {ρ : Env} {tr : List Event}
    {uL uR : State} (hL : σL.Rep ρ tr uL) (hR : σR.Rep ρ tr uR) (hpL : σL.pc = C.pcLo)
    (hpR : σR.pc = some C.pcR) (hP : P.Holds ρ) :
    CutHolds C (ρ.cutUsing (C.pin cr σL σR) (C.memories σL σR)) (ρ.w 1) tr uL uR := by
  unfold checkCut at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hvars, hM⟩, hMR⟩, hregL⟩, hregR⟩, hmemL⟩, hmemR⟩, hfacts⟩ := h
  have hθ := pin_isW (List.all_eq_true.2 hvars)
  have hsub := fun e => substUsing_eval ρ hθ (cutMemories_isM hM hMR) e
  have hmL := memEq_sound ρ (fun a b h => eqUnder_sound hdec _ _ a b h hP) hmemL
  have hmR := memEq_sound ρ (fun a b h => eqUnder_sound hdec _ _ a b h hP) hmemR
  refine ⟨?_, ?_, hL.2.1, hR.2.1, hL.2.2.1, hR.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · have := hL.1; rw [hpL] at this; exact this
  · have := hR.1; rw [hpR] at this; exact this
  · intro q hq
    have e := eqUnder_sound hdec _ _ _ _ (hregL q hq) hP
    rw [Tm.W, hsub, ← Tm.W] at e
    rw [e, hL.get]
  · intro q hq
    have e := eqUnder_sound hdec _ _ _ _ (hregR q hq) hP
    rw [Tm.W, hsub, ← Tm.W] at e
    rw [e, hR.get]
  · rw [hL.2.2.2.2]
    show Tm.M ρ σL.mem = _
    rw [show Tm.M (ρ.cutUsing (C.pin cr σL σR) (C.memories σL σR)) C.memL =
        Tm.M ρ (substUsing (C.pin cr σL σR) (C.memories σL σR) C.memL) by unfold Tm.M; rw [hsub]]
    funext x; exact (hmL x (fun _ h => by cases h)).symm
  · rw [hR.2.2.2.2]
    show Tm.M ρ σR.mem = _
    rw [show Tm.M (ρ.cutUsing (C.pin cr σL σR) (C.memories σL σR)) C.memR =
        Tm.M ρ (substUsing (C.pin cr σL σR) (C.memories σL σR) C.memR) by unfold Tm.M; rw [hsub]]
    funext x; exact (hmR x (fun _ h => by cases h)).symm
  · intro f hf
    have := hdec ρ P _ true (hfacts f hf) hP
    rw [norm_B, Tm.B, hsub, ← Tm.B] at this
    exact this

/-! ## The segments -/

/-- What the whole proof keeps about the valuation: the entry `ra` and `sp`. -/
structure Ctx (ρ : Env) (s0 : State) (DL DR : Dom) (entryMemR : Nat) (rightMem : Mem) : Prop where
  ra : ρ.w 1 = s0.reg Reg.ra
  sp : ρ.w 2 = s0.reg Reg.sp
  retL : ¬ DL.mem (ρ.w 1)
  retR : ¬ DR.mem (ρ.w 1)
  aligned : aligned (ρ.w 1) 4
  /-- `var r` is the entry register `r` throughout (cut variables are at or above 32). -/
  regs : ∀ i, i < 32 → ρ.w i = regN s0 i

  entryMemory : entryMemR ≠ 0 → ρ.m 0 = s0.mem ∧ ρ.m entryMemR = rightMem

theorem Ctx.cut {ρ : Env} {s0 : State} {DL DR : Dom} {X : Cert} {rightMem : Mem} (h : Ctx ρ s0 DL DR X.entryMemR rightMem) {C : Cut} (hwf : C.wf = true) (keep : C.keepsEntryMemories X = true)
    (cr : List (Nat × Tm)) (σL σR : Side) (uL uR : State) :
    Ctx ((ρ.cutUsing (C.pin cr σL σR) (C.memories σL σR)).start uL uR) s0 DL DR X.entryMemR rightMem := by
  simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have h1 : (1 : Nat) ∉ C.vars := fun hm => by have := hwf.1.1.1.1.1.1.1 1 hm; omega
  have h2 : (2 : Nat) ∉ C.vars := fun hm => by have := hwf.1.1.1.1.1.1.1 2 hm; omega
  have e1 : ((ρ.cutUsing (C.pin cr σL σR) (C.memories σL σR)).start uL uR).w 1 = ρ.w 1 := by
    simp [Env.start, Env.cutUsing, pin_none h1]
  have e2 : ((ρ.cutUsing (C.pin cr σL σR) (C.memories σL σR)).start uL uR).w 2 = ρ.w 2 := by
    simp [Env.start, Env.cutUsing, pin_none h2]
  refine ⟨e1 ▸ h.ra, e2 ▸ h.sp, e1 ▸ h.retL, e1 ▸ h.retR, e1 ▸ h.aligned, ?_, ?_⟩
  · intro i hi
    have hn : i ∉ C.vars := fun hm => by have := hwf.1.1.1.1.1.1.1 i hm; omega
    simp only [Env.start, Env.cutUsing, pin_none hn]; exact h.regs i hi
  · intro splitEntry
    obtain ⟨left, right⟩ := C.memory_untouched keep splitEntry σL σR
    simpa only [Env.start, Env.cutUsing, left, right] using h.entryMemory splitEntry

/-- The path checker's observations with separate initial memories. -/
def ObsFrom (o : Obs) (s0 l r : State) (rightMem : Mem) : Prop :=
  l.pc = r.pc ∧ l.exit = r.exit ∧ l.trace = r.trace ∧
    (∀ reg ∈ o.outs, l.reg reg = r.reg reg) ∧
    (∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x → s0.mem x = rightMem x → l.mem x = r.mem x)

theorem final_obs {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {X : Cert}
    {σL σR : Side} {ρ : Env} {tr : List Event} {s0 uL uR : State} {rightMem : Mem} (hP : P.Holds ρ)
    (hpair : X.outs.all (fun r => eqUnder dec 4 P (σL.get r) (σR.get r)) = true)
    (hmem : checkFinalMemory dec X σL.mem σR.mem P = true) (hctx : Ctx ρ s0 DL DR X.entryMemR rightMem)
    (hL : σL.Rep ρ tr uL) (hR : σR.Rep ρ tr uR) (hpL : σL.pc = none) (hpR : σR.pc = none) :
    ObsFrom ⟨X.outs, X.zone⟩ s0 uL uR rightMem := by
  have pL : uL.pc = ρ.w 1 := by have := hL.1; rw [hpL] at this; exact this
  have pR : uR.pc = ρ.w 1 := by have := hR.1; rw [hpR] at this; exact this
  refine ⟨by rw [pL, pR], by rw [hL.2.1, hR.2.1], by rw [hL.2.2.1, hR.2.2.1], ?_, ?_⟩
  · intro r hr
    have e := eqUnder_sound hdec _ _ _ _ (List.all_eq_true.1 hpair r hr) hP
    rw [← hL.get, ← hR.get, e]
  · intro x hx initial
    rw [hL.2.2.2.2, hR.2.2.2.2]
    have outside : ∀ Z, some X.zone = some Z → ¬ (zoneRegion (ρ.w 2) Z).mem x := by
      intro Z hZ; cases hZ
      unfold zoneRegion; rw [hctx.sp]; exact hx
    have eq (a b : Tm) (h : eqUnder dec 4 P a b = true) := eqUnder_sound hdec 4 P a b h hP
    unfold checkFinalMemory at hmem
    split at hmem
    · exact memEq_sound ρ eq hmem x outside
    · rename_i splitEntry
      obtain ⟨ml, mr⟩ := Bool.and_eq_true_iff.mp hmem
      have left := memEq_sound ρ eq ml x outside
      have right := memEq_sound ρ eq mr x outside
      obtain ⟨eL, eR⟩ := hctx.entryMemory splitEntry
      change _ = ρ.m 0 x at left
      change _ = ρ.m X.entryMemR x at right
      rw [eL] at left
      rw [eR] at right
      exact left.trans (initial.trans right.symm)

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

theorem sideRun_sound (K : Cfg) (hdec : DecSound K.dec) (hld : LdSound K.ldf) {ρ : Env} {tr : List Event}
    (hra : aligned (ρ.w 1) 4) {fuel : Nat} {step : Bool} {σ : Side} {P : Path}
    {outs : List (Side × Path)} (h : sideRun K fuel step σ P = some outs) {s sf : State} {n : Nat}
    (hr : σ.Rep ρ tr s) (hP : P.Holds ρ) (hs : step = true → σ.pc.isSome) (hrun : RunN K.c K.D n s sf) :
    ∃ o ∈ outs, o.2.Holds ρ ∧ ∃ u m, o.1.Rep ρ tr u ∧ RunN K.c K.D m u sf ∧
      (if step then m < n else m = n) ∧ Steps K.c K.D s u := by
  unfold sideRun at h
  split at h
  · rename_i hst
    obtain ⟨o, ho, hPo, u, m, hru, hrun', hm, hsu⟩ :=
      explore_sound K hdec hld hra _ _ _ _ _ h _ _ hr hP (hs hst) hrun
    exact ⟨o, ho, hPo, u, m, hru, hrun', by simp [hst, hm], hsu⟩
  · rename_i hst
    cases h
    exact ⟨(σ, P), List.mem_singleton_self _, hP, s, n, hr, hrun, by simp [hst], .refl _⟩

/-- A segment that ends at a cut: the next segment's hypotheses. -/
theorem seg_cut {Inv : Env → Prop} {checks : SegmentChecks} {Observation : State → State → Prop} {extend : Side → Side → Path → Path} (hdec : DecSound dec) {left right : Side}
    (hck : checkWithChecks dec checks extend cL DL cR DR X left right = true)
    (preserve : ∀ (C : Cut) (cr : List (Nat × Tm)) (a b : Side) (path : Path) (ρ : Env) (uL uR : State),
      C ∈ X.cuts → Inv ρ → path.Holds ρ →
      checkCut dec C cr a b path = true → checks.cut C cr a b path = true →
      Inv ((ρ.cutUsing (C.pin cr a b) (C.memories a b)).start uL uR))
    {s0 t0 sL sR : State} (hU : X.UniFrom cL DL cR DR s0 t0) {cr : List (Nat × Tm)} {C : Cut} (hCm : C ∈ X.cuts) {oL oR : Side}
    {P : Path} {ρ : Env} {u'L u'R : State} (hctx : Ctx ρ s0 DL DR X.entryMemR t0.mem) (hrepL : oL.Rep ρ s0.trace u'L)
    (hrepR : oR.Rep ρ s0.trace u'R) (hP : P.Holds ρ) (invariant : Inv ρ) (hpl : oL.pc = C.pcLo) (hpr : oR.pc = some C.pcR)
    (hpair : checkCut dec C cr oL oR P = true) (gate : checks.cut C cr oL oR P = true) {mL mR : Nat} (hrunL : RunN cL DL mL u'L sL)
    (hrunR : RunN cR DR mR u'R sR) (hsL : Steps cL DL s0 u'L) (hsR : Steps cR DR t0 u'R)
    (ih : ∀ m < mL + mR + 1, ∀ (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path)
      (ρ : Env) (uL uR : State) (nL nR : Nat), nL + nR = m → (stL || stR) = true →
      checkSegWith dec checks extend X cL DL cR DR stL stR cr σL σR P = true → (stL = true → σL.pc.isSome) →
      (stR = true → σR.pc.isSome) →
      Ctx ρ s0 DL DR X.entryMemR t0.mem → σL.Rep ρ s0.trace uL → σR.Rep ρ s0.trace uR → P.Holds ρ → Inv ρ →
      RunN cL DL nL uL sL → RunN cR DR nR uR sR → Steps cL DL s0 uL →
      Steps cR DR t0 uR → Observation sL sR) :
    Observation sL sR := by
  have hcut := checkCut_sound hdec hpair hrepL hrepR hpl hpr hP
  unfold checkWithChecks at hck
  simp only [Bool.and_eq_true, List.all_eq_true] at hck
  have ⟨hwf, keepMem⟩ := hck.1.1 C hCm
  have hsegC := hck.2 C hCm
  have hwf' := hwf
  simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hwf'
  have hstC : (C.stepL || C.stepR) = true := by simp [hwf'.1.2]
  have hctx' := hctx.cut hwf keepMem cr oL oR u'L u'R
  obtain ⟨rL, rR⟩ := cutSide_rep hwf hcut (by
    have := hctx'.ra; rw [hctx.ra]; exact this)
  exact ih (mL + mR) (by omega) _ _ _ _ _ _ _ _ _ mL mR rfl hstC hsegC
    (by intro h; unfold cutSide Cut.pcLo; rcases hwf'.2 with h' | h' <;> simp_all)
    (by simp [cutSide]) hctx' rL rR (factsPath_holds (fun f hf => by
      rcases List.mem_append.1 hf with hf | hf
      · have := hcut.2.2.2.2.2.2.2.2.2.2 f hf
        unfold Env.start
        rw [Tm.B, noHv_eval _ f (by
          simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
          exact hwf.1.1.1.1.2 f hf), ← Tm.B]
        exact this
      · unfold Cut.uniFacts at hf
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
        rw [Tm.B, substHv_eval rL rR (fun r => by simp [Env.start]) (fun r => by simp [Env.start])]
        rcases List.mem_append.1 hf0 with hf0 | hf0
        · cases hret : C.retL
          · rw [hret] at hf0
            simp only [Bool.false_eq_true, if_false, List.mem_filter] at hf0
            rw [uni_eval (side := false) (ρ' := uniEnv false s0 u'L) (fun i hi => hctx'.regs i hi)
              (fun r => by simp [Env.start, uniEnv]) f0 hf0.2, ← Tm.B]
            refine (hU C hCm).1 hret u'L hsL ?_ hrepL.2.1 f0 hf0.1 hf0.2
            have := hrepL.1; rw [hpl] at this; unfold Cut.pcLo at this; rw [hret] at this
            exact this
          · rw [hret] at hf0; simp at hf0
        · simp only [List.mem_filter] at hf0
          rw [uni_eval (side := true) (ρ' := uniEnv true s0 u'R) (fun i hi => hctx'.regs i hi)
            (fun r => by simp [Env.start, uniEnv]) f0 hf0.2, ← Tm.B]
          refine (hU C hCm).2 u'R hsR ?_ hrepR.2.1 f0 hf0.1 hf0.2
          have := hrepR.1; rw [hpr] at this; exact this)) (preserve C cr oL oR P ρ u'L u'R hCm invariant hP hpair gate) hrunL hrunR hsL hsR

theorem seg_sound_with {Inv : Env → Prop} {checks : SegmentChecks} {Observation : State → State → Prop} {extend : Side → Side → Path → Path} (hdec : DecSound dec) {left right : Side}
    (extendSound : ∀ (ρ : Env) (a b : Side) (path : Path), Inv ρ → path.Holds ρ →
      (extend a b path).Holds ρ)
    (hck : checkWithChecks dec checks extend cL DL cR DR X left right = true)
    (preserve : ∀ (C : Cut) (cr : List (Nat × Tm)) (a b : Side) (path : Path) (ρ : Env) (uL uR : State),
      C ∈ X.cuts → Inv ρ → path.Holds ρ →
      checkCut dec C cr a b path = true → checks.cut C cr a b path = true →
      Inv ((ρ.cutUsing (C.pin cr a b) (C.memories a b)).start uL uR))
    (s0 t0 sL sR : State) (hU : X.UniFrom cL DL cR DR s0 t0)
    (observe : ∀ (ρ : Env) (a b : Side) (path : Path) (l r : State),
      Inv ρ → path.Holds ρ → checks.final a b path = true →
      Ctx ρ s0 DL DR X.entryMemR t0.mem →
      a.Rep ρ s0.trace l → b.Rep ρ s0.trace r → a.pc = none → b.pc = none → Observation l r) :
    ∀ n (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) (ρ : Env)
      (uL uR : State) (nL nR : Nat), nL + nR = n → (stL || stR) = true →
      checkSegWith dec checks extend X cL DL cR DR stL stR cr σL σR P = true → (stL = true → σL.pc.isSome) →
      (stR = true → σR.pc.isSome) →
      Ctx ρ s0 DL DR X.entryMemR t0.mem → σL.Rep ρ s0.trace uL → σR.Rep ρ s0.trace uR → P.Holds ρ → Inv ρ →
      RunN cL DL nL uL sL → RunN cR DR nR uR sR → Steps cL DL s0 uL →
      Steps cR DR t0 uR → Observation sL sR := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro stL stR cr σL σR P ρ uL uR nL nR hn hst hseg hsL hsR hctx hL hR hP invariant hrL hrR hgL hgR
  unfold checkSegWith at hseg
  split at hseg
  · cases hseg
  · rename_i outsL hexL
    have hdecL : DecSound (cfgL dec X cL DL).dec := hdec
    obtain ⟨oL, hoL, hPL, u'L, mL, hrepL, hrunL, hmL, hgL'⟩ :=
      sideRun_sound (cfgL dec X cL DL) hdecL (resolveP_ld hdec) hctx.aligned hexL hL hP hsL hrL
    have hseg' := List.all_eq_true.1 hseg oL hoL
    split at hseg'
    · cases hseg'
    · rename_i outsR hexR
      obtain ⟨oR, hoR, hPR, u'R, mR, hrepR, hrunR, hmR, hgR'⟩ :=
        sideRun_sound (cfgR dec X cR DR) hdec (resolveP_ld hdec) hctx.aligned hexR hR hPL hsR hrR
      have hlt : mL + mR < n := by
        subst hn
        cases stL <;> cases stR <;> simp at hst hmL hmR <;> omega
      have ih' := fun m (hm : m < mL + mR + 1) => ih m (by omega)
      have hpair := List.all_eq_true.1 hseg' oR hoR
      have derived := extendSound ρ oL.1 oR.1 oR.2 invariant hPR
      unfold checkPairUsing at hpair
      split at hpair
      · -- both returned
        rename_i hpl hpr
        have fL : Final DL u'L := by
          left; have := hrepL.1; rw [hpl] at this; rw [this]; exact hctx.retL
        have fR : Final DR u'R := by
          left; have := hrepR.1; rw [hpr] at this; rw [this]; exact hctx.retR
        have eL := hrunL.final fL
        have eR := hrunR.final fR
        subst eL; subst eR
        exact observe _ _ _ _ _ _ invariant derived hpair hctx hrepL hrepR hpl hpr
      · -- both at a cut
        rename_i pL pR hpl hpr
        split at hpair
        · rename_i C hC
          have hCe := List.find?_some hC
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCe
          exact seg_cut hdec hck preserve hU (List.mem_of_find?_eq_some hC) hctx hrepL hrepR derived invariant
            (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1.1, hCe.1.2]) (by rw [hpr, hCe.2]) (Bool.and_eq_true_iff.mp hpair).1 (Bool.and_eq_true_iff.mp hpair).2
            hrunL hrunR (hgL.trans hgL') (hgR.trans hgR') ih'
        · cases hpair
      · -- the left side has returned, the right one at a cut
        rename_i pR hpl hpr
        split at hpair
        · rename_i C hC
          have hCe := List.find?_some hC
          simp only [Bool.and_eq_true, beq_iff_eq] at hCe
          exact seg_cut hdec hck preserve hU (List.mem_of_find?_eq_some hC) hctx hrepL hrepR derived invariant
            (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1]) (by rw [hpr, hCe.2]) (Bool.and_eq_true_iff.mp hpair).1 (Bool.and_eq_true_iff.mp hpair).2
            hrunL hrunR (hgL.trans hgL') (hgR.trans hgR') ih'
        · cases hpair
      · cases hpair

end

end NoCompiler.Rel
