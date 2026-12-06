import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Entry
import NoCompiler.Typed.Checker.Soundness.FrameGeom
import NoCompiler.Typed.Checker.Soundness.Addr

/-
Lemma 3 for AArch64: `ret` through x30 at a point whose type passes `retOk` leaves the code
with the signature's exit conditions (`Spec.Done`): back at the entry x30, AAPCS64's callee-saved
state as on entry, the `out` registers and exit constraint, the capabilities returned.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem separated_congr {ι ι' : Val} {F : TokFp} {cs : List Cap}
    (h : ∀ c ∈ cs, ∀ x, c.fp ι F x ↔ c.fp ι' F x) (hs : Separated ι F cs) : Separated ι' F cs := by
  intro i j hi hj hne hex x hx hy
  exact hs i j hi hj hne hex x ((h _ (List.getElem_mem hi) x).2 hx) ((h _ (List.getElem_mem hj) x).2 hy)

theorem borrowCaps_exit {f : Fn} (hs : f.sigOk = true) :
    f.sig.borrow.map Borrow.exitCap = f.sig.borrow.map (·.cap) := by
  obtain ⟨-, -, hb, -⟩ := sigOk_spec hs
  apply List.map_congr_left
  intro b hbm
  exact (hb b hbm).1

theorem exitCaps_eq {f : Fn} (hs : f.sigOk = true) :
    f.sig.exitCaps = f.sig.borrow.map (·.cap) ++ f.sig.give := by
  unfold Typed.Sig.exitCaps
  rw [borrowCaps_exit hs]

/-- What must come from the pool: the given ranges and the borrowed tokens. -/
theorem fresh_mem {f : Fn} {c : Cap} (hc : c ∈ f.sig.fresh) :
    c ∈ f.sig.give ∨ ∃ b ∈ f.sig.borrow, b.cap = c ∧ ∃ t, c.kind = .token t := by
  unfold Typed.Sig.fresh at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨hc, hk⟩ := List.mem_filter.1 hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    refine .inr ⟨b, hb, rfl, ?_⟩
    cases hk' : b.cap.kind with
    | token t => exact ⟨t, rfl⟩
    | bytes x => simp [hk'] at hk
  · exact .inl hc

/-- An entry capability, as the held capability of its place: static ones in `Fn.caps`, the
    others in `Fn.ownInit`. -/
theorem entry_held {f : Fn} {i : Nat} (hi : i < f.sig.entryCaps.length) :
    (Fn.isStatic f.sig.entryCaps[i] = true →
      ({ id := i, cap := f.sig.entryCaps[i], origin := some i } : HCap) ∈ f.caps) ∧
    (Fn.isStatic f.sig.entryCaps[i] = false →
      ({ id := i, cap := f.sig.entryCaps[i], origin := some i } : HCap) ∈ f.ownInit) := by
  have hz : (f.sig.entryCaps[i], i) ∈ f.sig.entryCaps.zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (by simp)
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · unfold Fn.caps
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hz, hs⟩, rfl⟩
  · unfold Fn.ownInit
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hz, by simp [hs]⟩, rfl⟩

theorem borrow_entry {f : Fn} {i : Nat} (hi : i < f.sig.borrow.length) :
    ∃ hi' : i < f.sig.entryCaps.length, f.sig.entryCaps[i] = f.sig.borrow[i].cap := by
  have hl : i < (f.sig.borrow.map (·.cap)).length := by simpa using hi
  refine ⟨by unfold Typed.Sig.entryCaps; simp; omega, ?_⟩
  unfold Typed.Sig.entryCaps
  rw [List.getElem_append_left hl]
  simp

/-- Held capabilities (static, or own at the point) with different identities are apart where
    either is written. -/
theorem held_sep {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0) {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f (f.env T ιp F s0) S s ι) {Fc : TokFp}
    (ho : OwnOk f (f.env T ιp F s0) S.own s.mem ι Fc) {c d : HCap}
    (hc : c ∈ f.caps ∨ c ∈ S.own) (hd : d ∈ f.caps ∨ d ∈ S.own) (hne : c.id ≠ d.id)
    (hex : c.cap.exclusive = true) (x : Word) (hx : c.cap.fp ι Fc x) (hy : d.cap.fp ι Fc x) :
    False := by
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  have hι : ∀ y ∈ f.sig.params, ι y = ιp y := fun y hy => by
    rw [h.prot y (param_protected hy)]; exact entryVal_param hn ιp s0 hy
  -- a static capability's footprint at the entry valuation and footprints
  have h0 : ∀ e ∈ f.caps, e.cap.fp ι Fc x → e.cap.fp (f.env T ιp F s0).ι0 (f.env T ιp F s0).F x :=
    fun e he hx => by
      have hx := (static_fp (caps_static he) ι Fc F x).1 hx
      refine ((cap_congr (T := T) (fun y hy => ?_)).1 x).1 hx
      have hy' := capVars_params hs e he y hy
      simp only [Fn.env]; rw [hι y hy', entryVal_param hn ιp s0 hy']
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact caps_sep hst hpre hι c hc d hd hne hex x ((static_fp (caps_static hc) ι Fc F x).1 hx)
      ((static_fp (caps_static hd) ι Fc F x).1 hy)
  · exact ho.apart d hd c hc (.inr hex) x hy (h0 c hc hx)
  · exact ho.apart c hc d hd (.inl hex) x hx (h0 d hd hy)
  · exact ho.sep c hc d hd hne hex x hx hy

/-! ### Separation of a list in two parts -/

theorem separated_append {ι : Val} {F : TokFp} {A B : List Cap} (hA : Separated ι F A)
    (hB : Separated ι F B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (a.exclusive = true ∨ b.exclusive = true) →
      ∀ x, a.fp ι F x → ¬ b.fp ι F x) : Separated ι F (A ++ B) := by
  intro i j hi hj hne hex x hx hy
  by_cases ha : i < A.length <;> by_cases hb : j < A.length
  · rw [List.getElem_append_left ha] at hex hx
    rw [List.getElem_append_left hb] at hy
    exact hA i j ha hb hne hex x hx hy
  · rw [List.getElem_append_left ha] at hex hx
    rw [List.getElem_append_right (by omega)] at hy
    exact hAB _ (List.getElem_mem _) _ (List.getElem_mem _) (.inl hex) x hx hy
  · rw [List.getElem_append_right (by omega)] at hex hx
    rw [List.getElem_append_left hb] at hy
    exact hAB _ (List.getElem_mem _) _ (List.getElem_mem _) (.inr hex) x hy hx
  · rw [List.getElem_append_right (by omega)] at hex hx
    rw [List.getElem_append_right (by omega)] at hy
    simp only [List.length_append] at hi hj
    exact hB (i - A.length) (j - A.length) (by omega) (by omega) (by omega) hex x hx hy

theorem separated_left {ι : Val} {F : TokFp} {A B : List Cap} (h : Separated ι F (A ++ B)) :
    Separated ι F A := by
  intro i j hi hj hne hex x hx hy
  have := h i j (by simp; omega) (by simp; omega) hne
  rw [List.getElem_append_left hi, List.getElem_append_left hj] at this
  exact this hex x hx hy

/-- Two capabilities at different places of a separated list. -/
theorem separated_cross {ι : Val} {F : TokFp} {A B : List Cap} (h : Separated ι F (A ++ B))
    {a b : Cap} (ha : a ∈ A) (hb : b ∈ B) (hex : a.exclusive = true ∨ b.exclusive = true) :
    ∀ x, a.fp ι F x → ¬ b.fp ι F x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  intro x hx hy
  rcases hex with hex | hex
  · have := h i (A.length + j) (by simp; omega) (by simp; omega) (by omega)
    rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    exact this hex x hx hy
  · have := h (A.length + j) i (by simp; omega) (by simp; omega) (by omega)
    rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    exact this hex x hy hx

theorem separated_right {ι : Val} {F : TokFp} {A B : List Cap} (h : Separated ι F (A ++ B)) :
    Separated ι F B := by
  intro i j hi hj hne hex x hx hy
  have := h (A.length + i) (A.length + j) (by simp; omega) (by simp; omega) (by omega)
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at this
  simp only [Nat.add_sub_cancel_left] at this
  exact this hex x hx hy

/-! ### Given ranges -/

theorem giveFrom_spec {f : Fn} {S : Ty} {θ : Subst} {c : Cap} {ti : Nat}
    (h : f.giveFrom S θ c = some ti) :
    ∃ x, c.kind = .bytes x ∧ ∃ hti : ti < f.sig.take.length, f.ent S f.sig.take[ti].guard = true ∧
      ∃ y, f.sig.take[ti].kind = .bytes y ∧ y.heap = false ∧ (x.mode = .ro ∨ y.mode = .rw) ∧
      f.ent S (.and (.le y.base (x.base.subst θ)) (.and (.le ((x.base.subst θ).add (x.len.subst θ))
        (y.base.add y.len)) (.le (.lit 0) (x.len.subst θ)))) = true := by
  unfold Fn.giveFrom at h
  split at h
  · rename_i x hx
    obtain ⟨⟨t, ti'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.1 h
    have hm := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    obtain ⟨hti, he⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
    simp only at hti he
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hg, hk⟩ := hp
    refine ⟨x, hx, hti, by rw [he]; exact hg, ?_⟩
    rw [he]
    split at hk
    · rename_i y hy
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      exact ⟨y, hy, hk.1.1, hk.1.2, hk.2⟩
    · cases hk
  · cases h

/-- The given ranges under the exit valuation: valid, inside the taken ranges, separated from
    each other and from the borrowed ones. -/
theorem gives_sound {f : Fn} (hs : f.sigOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0) {E : Env} (hE : E.CapsOk f)
    {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f E S s ι) {θ : Subst} {ι' : Val}
    (hpar : ∀ y ∈ f.sig.params, ι y = ιp y) (hparp : ∀ y ∈ f.sig.params, ι' y = ιp y)
    (hscope : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) →
      e.eval (IExpr.upd ι θ) = e.eval ι')
    (hg : f.givesOk S θ = true) :
    (∀ c ∈ f.sig.give, ∀ m, c.valid T ι' F m) ∧
    (∀ c ∈ f.sig.give, ∀ x, c.fp ι' F x → ∃ t ∈ f.sig.take, Fn.isStatic t = true ∧ t.fp ιp F x ∧
      (c.exclusive = true → t.exclusive = true)) ∧
    Separated ι' F f.sig.give := by
  obtain ⟨-, hgv, -⟩ := sigOk_spec hs
  obtain ⟨-, -, hval, hsep, -, -⟩ := hpre
  have hh := h.hyps hs hE
  unfold Fn.givesOk at hg
  cases hids : f.sig.give.mapM (f.giveFrom S θ) with
  | none => rw [hids] at hg; cases hg
  | some ids =>
  rw [hids] at hg
  simp only at hg
  obtain ⟨hlen, hget⟩ := mapM_some hids
  -- each given range: its region under ι', inside its taken range
  have hone : ∀ i (hi : i < f.sig.give.length), ∃ hl : i < ids.length, ∃ x,
      f.sig.give[i].kind = .bytes x ∧ f.sig.give[i].guard = .tt ∧ x.fields = [] ∧ x.heap = false ∧
      ∃ hti : ids[i] < f.sig.take.length, ∃ y, f.sig.take[ids[i]].kind = .bytes y ∧ y.heap = false ∧
      (x.mode = .ro ∨ y.mode = .rw) ∧
      0 ≤ x.base.eval ι' ∧ 0 ≤ x.len.eval ι' ∧ x.base.eval ι' + x.len.eval ι' ≤ 2 ^ 64 ∧
      (∀ z, (x.region ι').mem z → f.sig.take[ids[i]].fp ιp F z) := by
    intro i hi
    have hl : i < ids.length := by omega
    have hfrom := hget i hi hl
    obtain ⟨x, hx, hti, hgd, y, hy, hyh, hmode, hin⟩ := giveFrom_spec hfrom
    obtain ⟨hgt, x', hx', hf, hhp, hv⟩ := hgv _ (List.getElem_mem hi)
    rw [hx] at hx'; cases hx'
    have hsc : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ x.base.vars ++ x.len.vars) →
        e.eval (IExpr.upd ι θ) = e.eval ι' := fun e he => hscope e (fun y hy => hv y (he y hy))
    have hb := hsc x.base (fun y hy => List.mem_append_left _ hy)
    have hl' := hsc x.len (fun y hy => List.mem_append_right _ hy)
    have hin' := STy.ent_sound hin hh
    simp only [Constr.holds, Constr.eval, Bool.and_eq_true, decide_eq_true_eq, IExpr.eval_add,
      IExpr.eval_lit, IExpr.eval_subst] at hin'
    rw [hb, hl'] at hin'
    -- the taken range at entry: valid, under the entry valuation
    have htm : f.sig.take[ids[i]] ∈ f.sig.entryCaps :=
      List.mem_append_right _ (List.getElem_mem hti)
    have hcv := entryCaps_params hs _ htm
    have hty : ∀ e : IExpr, (∀ z ∈ e.vars, z ∈ capVars f.sig.take[ids[i]]) →
        e.eval ι = e.eval ιp := fun e he => IExpr.eval_congr e (fun z hz => hpar z (hcv z (he z hz)))
    have hgd' := STy.ent_sound hgd hh
    have hgd0 : f.sig.take[ids[i]].guard.holds ιp := by
      unfold Constr.holds at hgd' ⊢
      rw [← Constr.eval_congr _ (fun z hz => hpar z (hcv z (by unfold capVars; exact List.mem_append_left _ hz)))]
      exact hgd'
    have hvt := hval _ htm hgd0
    rw [hy] at hvt
    obtain ⟨v0, v1, v2, -⟩ := hvt
    have hyb := hty y.base (fun z hz => by unfold capVars; rw [hy]; simp [hz])
    have hyl := hty y.len (fun z hz => by unfold capVars; rw [hy]; simp [hz])
    rw [hyb, hyl] at hin'
    obtain ⟨i1, i2, i3⟩ := hin'
    refine ⟨hl, x, hx, hgt, hf, hhp, hti, y, hy, hyh, hmode, by omega, by omega, by omega, fun z hz => ?_⟩
    rw [region_mem_iff (by omega) (by omega) (by omega)] at hz
    refine ⟨y.region ιp, ?_, (region_mem_iff v0 v1 v2 z).2 (by omega)⟩
    unfold Cap.regions
    rw [show f.sig.take[ids[i]].guard.eval ιp = true from hgd0, hy]
    simp
  have hfp : ∀ i (hi : i < f.sig.give.length) z, f.sig.give[i].fp ι' F z → ∃ hl : i < ids.length,
      ∃ hti : ids[i] < f.sig.take.length, Fn.isStatic f.sig.take[ids[i]] = true ∧ f.sig.take[ids[i]].fp ιp F z ∧
      (f.sig.give[i].exclusive = true → f.sig.take[ids[i]].exclusive = true) ∧
      ∃ x, f.sig.give[i].kind = .bytes x ∧ 0 ≤ x.base.eval ι' ∧ 0 ≤ x.len.eval ι' ∧
        x.base.eval ι' + x.len.eval ι' ≤ 2 ^ 64 ∧ x.base.eval ι' ≤ z.toNat ∧
        (z.toNat : Int) < x.base.eval ι' + x.len.eval ι' := by
    intro i hi z hz
    obtain ⟨hl, x, hx, hgt, -, -, hti, y, hy, hyh, hmode, b0, b1, b2, hin⟩ := hone i hi
    have hz' : (x.region ι').mem z := by
      unfold Cap.fp Cap.regions at hz
      rw [hgt, hx] at hz
      simpa [Constr.eval] using hz
    refine ⟨hl, hti, by simp [Fn.isStatic, hy, hyh], hin z hz', fun hex => ?_, x, hx, b0, b1, b2,
      (region_mem_iff b0 b1 b2 z).1 hz'⟩
    simp only [Cap.exclusive, hx, beq_iff_eq] at hex
    rw [hex] at hmode
    rcases hmode with e | e
    · cases e
    · simp [Cap.exclusive, hy, e]
  refine ⟨fun c hc m => ?_, fun c hc z hz => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_hl, x, hx, hgt, hf, hhp, _hti, -, -, -, -, b0, b1, b2, -⟩ := hone i hi
    intro _
    rw [hx]
    exact ⟨b0, b1, b2, by simp [hf], by simp [hhp]⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_hl, hti, hts, ht, hex, -⟩ := hfp i hi z hz
    exact ⟨_, List.getElem_mem hti, hts, ht, hex⟩
  · intro i j hi hj hne hex z hz hz'
    obtain ⟨hli, htii, -, hti, hexi, xi, hxi, a0, a1, a2, a3, a4⟩ := hfp i hi z hz
    obtain ⟨hlj, htij, -, htj, -, xj, hxj, c0, c1, c2, c3, c4⟩ := hfp j hj z hz'
    by_cases hid : ids[i] = ids[j]
    · -- from the same taken range: the check says the two are apart
      have hpair := List.all_eq_true.1 hg ((f.sig.give[i], ids[i]), i)
        (by rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_zip_eq_some, hi, hli])
      have hpair2 := List.all_eq_true.1 hpair ((f.sig.give[j], ids[j]), j)
        (by rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_zip_eq_some, hj, hlj])
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true,
        Bool.not_eq_true'] at hpair2
      rcases hpair2 with ((e | e) | e) | e
      · exact hne e
      · exact e hid
      · rw [hex] at e; cases e.1
      · rw [hxi, hxj] at e
        have hd := STy.ent_sound e hh
        simp only [Constr.holds, Constr.eval, Bool.or_eq_true, decide_eq_true_eq, IExpr.eval_add,
          IExpr.eval_subst] at hd
        have hbi := hscope xi.base (fun y hy => by
          obtain ⟨-, x', hx', -, -, hv⟩ := hgv _ (List.getElem_mem hi); rw [hxi] at hx'; cases hx'
          exact hv y (List.mem_append_left _ hy))
        have hli' := hscope xi.len (fun y hy => by
          obtain ⟨-, x', hx', -, -, hv⟩ := hgv _ (List.getElem_mem hi); rw [hxi] at hx'; cases hx'
          exact hv y (List.mem_append_right _ hy))
        have hbj := hscope xj.base (fun y hy => by
          obtain ⟨-, x', hx', -, -, hv⟩ := hgv _ (List.getElem_mem hj); rw [hxj] at hx'; cases hx'
          exact hv y (List.mem_append_left _ hy))
        have hlj' := hscope xj.len (fun y hy => by
          obtain ⟨-, x', hx', -, -, hv⟩ := hgv _ (List.getElem_mem hj); rw [hxj] at hx'; cases hx'
          exact hv y (List.mem_append_right _ hy))
        rw [hbi, hli', hbj, hlj'] at hd
        omega
    · -- from different taken ranges: separated on entry
      exact separated_right hsep (ids[i]) (ids[j]) htii htij hid (hexi hex) z hti htj

/-- The kept registers hold their entry values where `retOk` says so. -/
theorem kept_eq {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f (f.env T ιp F s0) S s ι) (hE : (f.env T ιp F s0).CapsOk f)
    (hk : f.retKept S = true) :
    ∀ r ∈ keptRegs, reg s r = reg s0 r := by
  obtain ⟨hs, hrv, hn, -⟩ := structOk_spec hst
  unfold Fn.retKept at hk
  simp only [Bool.and_eq_true] at hk
  replace hk := hk.1
  intro r hr
  rw [← hrv] at hr
  obtain ⟨⟨r0, x0⟩, hp, rfl⟩ := List.mem_map.1 hr
  have := List.all_eq_true.1 hk _ hp
  simp only at this
  split at this
  · rename_i e he
    have hv := (h.regs _ (lookup_mem he)).congr (h.entEqMod hs hE this)
    have hx : ι x0 = (reg s0 r0).toNat := by
      rw [h.prot x0 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩)))]
      exact entryVal_reg hn ιp s0 hp
    exact hv.word_eq (by simp [Shared.HasIntW, hx])
  · cases this

theorem readReg64_x30 (s : Arm64.State) : s.readReg64 (.gpr 30#5) = reg s Reg.x30 :=
  readReg64_gpr? (show gpr? (.gpr 30#5) = some Reg.x30 from rfl)

/-- The exit conditions (`Sig.Post`) at a state `s'` with the registers and memory of a state
    whose type passes `retOut`. -/
theorem retOut_post {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0)
    {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f (f.env T ιp F s0) S s ι)
    (hr : f.retOut S = true) {s' : Arm64.State} (hrg : ∀ r, reg s' r = reg s r)
    (hm : s'.mem = s.mem) :
    (Sig.spec f.sig T).post (ιp, F) s0 s' := by
  obtain ⟨hs, -, hn, -, hout, -⟩ := structOk_spec hst
  obtain ⟨-, -, hb, -, -, hor, hpv, hov⟩ := sigOk_spec hs
  have hE := env_caps hst hpre
  unfold Fn.retOut at hr
  simp only [Bool.and_eq_true, List.all_eq_true, and_assoc] at hr
  obtain ⟨hθ, ho, hpost, hgives, htok⟩ := hr
  -- the exit conditions, under the entry valuation extended at the `out` variables
  generalize hθdef : (Fn.heur S).instantiate f.outHeur f.sig.outVars = θ at hθ ho hpost hgives
  have hθo : ∀ p ∈ θ, p.1 ∈ f.sig.outVars := fun p hp => by simpa using hθ p hp
  let ι' : Val := fun x => if x ∈ f.sig.outVars then IExpr.upd ι θ x else ιp x
  have hι : ∀ y ∈ f.sig.params, ι y = ιp y := fun y hy => by
    rw [h.prot y (param_protected hy)]; exact entryVal_param hn ιp s0 hy
  have hpar : ∀ y ∈ f.sig.params, IExpr.upd ι θ y = ι' y := by
    intro y hy
    have hny : y ∉ f.sig.outVars := fun hm => hov y hm hy
    simp only [ι', hny, ↓reduceIte]
    rw [upd_of_not_mem (fun p hp e => hny (by rw [← e]; exact hθo p hp))]
    exact hι y hy
  have hscope : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) →
      e.eval (IExpr.upd ι θ) = e.eval ι' := fun e hv => IExpr.eval_congr e (fun y hy => by
        rcases hv y hy with hy | hy
        · exact hpar y hy
        · simp [ι', hy])
  have hparp : ∀ y ∈ f.sig.params, ι' y = ιp y := fun y hy => by
    have hny : y ∉ f.sig.outVars := fun hm => hov y hm hy
    simp [ι', hny]
  obtain ⟨gv, gin, gsep⟩ := gives_sound hs hpre hE h hι hparp hscope hgives
  have hcv := entryCaps_params hs
  obtain ⟨Fc, hoc⟩ := h.own
  -- an entry capability under the exit valuation as under ι
  have hfpI : ∀ c ∈ f.sig.entryCaps, ∀ G x, c.fp ι' G x ↔ c.fp ι G x := fun c hc G x =>
    (cap_congr (T := T) (fun y hy => (hparp y (hcv c hc y hy)).trans (hι y (hcv c hc y hy)).symm)).1 x
  have hvalI : ∀ c ∈ f.sig.entryCaps, ∀ G m, c.valid T ι' G m ↔ c.valid T ι G m := fun c hc G m =>
    (cap_congr (T := T) (F := G) (fun y hy =>
      (hparp y (hcv c hc y hy)).trans (hι y (hcv c hc y hy)).symm)).2 m
  have hfpP : ∀ c ∈ f.sig.entryCaps, ∀ G x, c.fp ι G x ↔ c.fp ιp G x := fun c hc G x =>
    (cap_congr (T := T) (fun y hy => hι y (hcv c hc y hy))).1 x
  -- the pool at the entry valuation is the pool at the signature's
  have hpool : ∀ x, f.sig.pool (f.entryVal ιp s0) F x ↔ f.sig.pool ιp F x := by
    intro x
    have hc : ∀ c ∈ f.sig.entryCaps, ∀ x, c.fp (f.entryVal ιp s0) F x ↔ c.fp ιp F x :=
      fun c hc x => (cap_congr (T := T) (fun y hy => entryVal_param hn ιp s0 (hcv c hc y hy))).1 x
    unfold Typed.Sig.pool
    constructor
    · rintro (⟨c, hc', hx⟩ | ⟨b, hb', hk, hx⟩)
      · exact .inl ⟨c, hc', (hc c (List.mem_append_right _ hc') x).1 hx⟩
      · exact .inr ⟨b, hb', hk, (hc b.cap (List.mem_append_left _ (List.mem_map_of_mem hb')) x).1 hx⟩
    · rintro (⟨c, hc', hx⟩ | ⟨b, hb', hk, hx⟩)
      · exact .inl ⟨c, hc', (hc c (List.mem_append_right _ hc') x).2 hx⟩
      · exact .inr ⟨b, hb', hk, (hc b.cap (List.mem_append_left _ (List.mem_map_of_mem hb')) x).2 hx⟩
  -- the held capability of each borrow
  have hheld : ∀ i (hi : i < f.sig.borrow.length), ∃ c : HCap, (c ∈ f.caps ∨ c ∈ S.own) ∧
      c.id = i ∧ c.cap = f.sig.borrow[i].cap := by
    intro i hi
    obtain ⟨hi', he⟩ := borrow_entry hi
    cases hst' : Fn.isStatic f.sig.entryCaps[i]
    · have hm := (entry_held hi').2 hst'
      have := htok _ hm
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
      rcases this with h1 | h1
      · exact absurd h1 (by simp; omega)
      · exact ⟨_, .inr h1, rfl, he⟩
    · exact ⟨_, .inl ((entry_held hi').1 hst'), rfl, he⟩
  have hentry : ∀ c : HCap, (c ∈ f.caps ∨ c ∈ S.own) → c.cap ∈ f.sig.entryCaps ∨ c ∈ S.own := by
    intro c hc; rcases hc with hc | hc
    · exact .inl (caps_mem c hc)
    · exact .inr hc
  -- what the static ones are under any footprints
  have hgs : ∀ c ∈ f.sig.give, Fn.isStatic c = true := fun c hc => by
    obtain ⟨-, x, hx, -, hh, -⟩ := (sigOk_spec hs).2.1 c hc
    simp [Fn.isStatic, hx, hh]
  refine ⟨ι', Fc, fun x hx => by simp [ι', hx], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have := ho p hp
    split at this
    · rename_i v hv
      have hreg : HasInt ι (reg s p.1) v := h.regs _ (lookup_mem hv)
      have h1 := hreg.congr' (ι' := IExpr.upd ι θ)
        (by have := h.entEqMod hs hE this; simpa using this)
      rw [hrg]
      exact h1.of_eq (hscope _ (hor p hp))
    · cases this
  · have := h.ent hs hE hpost
    simp only [Constr.holds, Constr.eval_subst] at this
    unfold Constr.holds
    rw [← this]
    exact Constr.eval_congr _ (fun y hy => by
      rcases hpv y hy with hy | hy
      · exact (hpar y hy).symm
      · simp [ι', hy])
  · intro c hc
    have hmem : A64.mem s' = fun a => s.mem.read8 a := by funext a; simp [A64.mem, hm]
    rw [hmem, exitCaps_eq hs] at *
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < f.sig.borrow.length := by simpa using hi
      obtain ⟨c', hc', -, hcc⟩ := hheld i hi'
      simp only [List.getElem_map]
      rw [← hcc]
      rcases hc' with hc' | hc'
      · -- static: valid in memory under the entry valuation, under any footprints
        have hv := (static_valid (caps_static hc') T _ _ Fc _).1 (h.mem.caps c' hc')
        refine ((cap_congr (fun y hy => ?_)).2 _).1 hv
        have hy' := capVars_params hs c' hc' y hy
        simp only [Fn.env]; rw [hparp y hy']
        exact entryVal_param hn ιp s0 hy'
      · have hmc : c'.cap ∈ f.sig.entryCaps := by
          rw [hcc]; exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi'))
        rw [hvalI _ hmc]
        exact hoc.valid c' hc'
    · exact (static_valid (hgs c hc) T _ _ _ _).1 (gv c hc _)
  · rw [exitCaps_eq hs]
    have hbi : ∀ i (hi : i < (f.sig.borrow.map (·.cap)).length), (f.sig.borrow.map (·.cap))[i] =
        (f.sig.borrow[i]'(by simpa using hi)).cap := fun i hi => by simp
    refine separated_append (fun i j hi hj hne hex x hx hy => ?_) (fun i j hi hj hne hex x hx hy => ?_) ?_
    · have hi' : i < f.sig.borrow.length := by simpa using hi
      have hj' : j < f.sig.borrow.length := by simpa using hj
      obtain ⟨ci, hci, hcii, hcic⟩ := hheld i hi'
      obtain ⟨cj, hcj, hcjj, hcjc⟩ := hheld j hj'
      rw [hbi] at hex hx; rw [hbi] at hy
      have hmi : f.sig.borrow[i].cap ∈ f.sig.entryCaps :=
        List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi'))
      have hmj : f.sig.borrow[j].cap ∈ f.sig.entryCaps :=
        List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hj'))
      rw [← hcic] at hex hx hmi; rw [← hcjc] at hy hmj
      exact held_sep hst hpre h hoc hci hcj (by rw [hcii, hcjj]; exact hne) hex x
        ((hfpI _ hmi Fc x).1 hx) ((hfpI _ hmj Fc x).1 hy)
    · exact gsep i j hi hj hne hex x ((static_fp (hgs _ (List.getElem_mem hi)) ι' Fc F x).1 hx)
        ((static_fp (hgs _ (List.getElem_mem hj)) ι' Fc F x).1 hy)
    · intro a ha c hc hex x hx hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i < f.sig.borrow.length := by simpa using hi
      obtain ⟨ci, hci, hcii, hcic⟩ := hheld i hi'
      rw [hbi] at hex hx
      have hmi : f.sig.borrow[i].cap ∈ f.sig.entryCaps :=
        List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi'))
      rw [← hcic] at hex hx hmi
      obtain ⟨t, ht, hts, htfp, htex⟩ := gin c hc x ((static_fp (hgs c hc) ι' Fc F x).1 hy)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      have hkl : f.sig.borrow.length + k < f.sig.entryCaps.length := by
        unfold Typed.Sig.entryCaps; simp; omega
      have hke : f.sig.entryCaps[f.sig.borrow.length + k] = f.sig.take[k] := by
        have h1 : f.sig.entryCaps[f.sig.borrow.length + k]? = some f.sig.take[k] := by
          unfold Typed.Sig.entryCaps; rw [List.getElem?_append_right (by simp)]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans h1)
      have htc := (entry_held hkl).1 (by rw [hke]; exact hts)
      have htm : f.sig.take[k] ∈ f.sig.entryCaps := List.mem_append_right _ ht
      have htfp' : f.sig.take[k].fp ι Fc x :=
        (static_fp hts ι Fc F x).2 ((hfpP _ htm F x).2 htfp)
      have hne : ci.id ≠ f.sig.borrow.length + k := by rw [hcii]; omega
      rcases hex with hex | hex
      · exact held_sep hst hpre h hoc hci (.inl htc) hne hex x ((hfpI _ hmi Fc x).1 hx)
          (by simpa [hke] using htfp')
      · exact held_sep hst hpre h hoc (.inl htc) hci (Ne.symm hne) (by simpa [hke] using htex hex) x
          (by simpa [hke] using htfp') ((hfpI _ hmi Fc x).1 hx)
  · intro c hc x hx
    rcases fresh_mem hc with hc | ⟨b, hb, rfl, t, hk⟩
    · obtain ⟨t, ht, -, htfp, -⟩ := gin c hc x ((static_fp (hgs c hc) ι' Fc F x).1 hx)
      exact .inl ⟨t, ht, htfp⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨ci, hci, -, hcic⟩ := hheld i hi
      have hmi : f.sig.borrow[i].cap ∈ f.sig.entryCaps :=
        List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
      rw [← hcic] at hx hmi
      rcases hci with hci | hci
      · have := caps_static hci; rw [hcic] at this; simp [Fn.isStatic, hk] at this
      · exact (hpool x).1 (hoc.pool ci hci x ((hfpI _ hmi Fc x).1 hx))
  · intro r hr hmiss
    exact hoc.units r hr fun x hx => ⟨fun hp => (hmiss x hx).1 ((hpool x).1 hp), (hmiss x hx).2⟩


theorem retKept_vdirty {f : Fn} {S : Ty} (hk : f.retKept S = true) : S.vdirty = [] := by
  unfold Fn.retKept at hk
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hk
  exact hk.2

theorem ret_sound {f : Fn} (hst : f.structOk = true) {D : Dom} {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f (f.env T ιp F s0) S s ι)
    (hr : f.retOk S = true) :
    ¬ InD D (exec (.ret (.gpr 30#5)) s) ∧ (Sig.spec f.sig T).Done (ιp, F) s0 (exec (.ret (.gpr 30#5)) s) := by
  have hE := env_caps hst hpre
  unfold Fn.retOk at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨hk, hout⟩ := hr
  have hkept := kept_eq hst h hE hk
  have hpost := retOut_post hst hpre h hout (s' := exec (.ret (.gpr 30#5)) s)
    (fun r => by rw [exec_ret]; rfl) (by rw [exec_ret]; rfl)
  rw [exec_ret, readReg64_x30] at hpost ⊢
  have hpc : reg s Reg.x30 = reg s0 Reg.x30 := hkept _ (List.mem_cons_self ..)
  refine ⟨fun hin => he.ret (by simpa [InD, State.setPC, hpc] using hin.1), .inl ⟨h.run, by simp [State.setPC, hpc],
    ⟨fun r hr => ?_, fun i h1 h2 => by
      simpa [State.setPC, Fn.env] using h.vregs i h1 h2 (by simp [retKept_vdirty hk])⟩, hpost⟩⟩
  exact hkept r (List.mem_cons_of_mem _ hr)

/-- What the run did to the memory, at the return: `Frame` under the signature's permission. -/
theorem ret_frame {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 : Arm64.State} {S : Ty}
    {s : Arm64.State} {ι : Val} (h : Holds f (f.env T ιp F s0) S s ι) :
    Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem (exec (.ret (.gpr 30#5)) s).mem := by
  rw [exec_ret]
  exact ⟨h.mem.frame, h.mem.mono.1, h.mem.mono.2⟩

end NoCompiler.A64
