import NoCompiler.A64.Sound.Entry
import NoCompiler.Typed.Sound.FrameGeom
import NoCompiler.Typed.Sound.Addr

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

theorem exitCap_eq {b : Borrow} {x : BytesCap} (hk : b.cap.kind = .bytes x)
    (hf : b.outFields = x.fields) : b.exitCap = b.cap := by
  unfold Borrow.exitCap
  rw [hk]
  simp only [hf]
  cases hc : b.cap
  simp only [hc] at hk
  subst hk
  rfl

theorem borrowCaps_exit {f : Fn} (hs : f.sigOk = true) :
    f.sig.borrow.map Borrow.exitCap = f.sig.borrow.map (·.cap) := by
  obtain ⟨-, -, hb, -⟩ := sigOk_spec hs
  apply List.map_congr_left
  intro b hbm
  obtain ⟨x, hk, hf, -⟩ := hb b hbm
  exact exitCap_eq hk hf

theorem exitCaps_eq {f : Fn} (hs : f.sigOk = true) :
    f.sig.exitCaps = f.sig.borrow.map (·.cap) ++ f.sig.give := by
  unfold Typed.Sig.exitCaps
  rw [borrowCaps_exit hs]

theorem fresh_eq {f : Fn} (hs : f.sigOk = true) : f.sig.fresh = f.sig.give := by
  obtain ⟨-, -, hb, -⟩ := sigOk_spec hs
  unfold Typed.Sig.fresh
  rw [List.filter_eq_nil_iff.2, List.nil_append]
  intro c hc
  obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hc
  obtain ⟨x, hk, -⟩ := hb b hbm
  simp [hk]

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
      ∃ y, f.sig.take[ti].kind = .bytes y ∧ (x.mode = .ro ∨ y.mode = .rw) ∧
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
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
      exact ⟨y, hy, hk.1, hk.2⟩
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
    (∀ c ∈ f.sig.give, ∀ x, c.fp ι' F x → ∃ t ∈ f.sig.take, t.fp ιp F x ∧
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
      ∃ hti : ids[i] < f.sig.take.length, ∃ y, f.sig.take[ids[i]].kind = .bytes y ∧
      (x.mode = .ro ∨ y.mode = .rw) ∧
      0 ≤ x.base.eval ι' ∧ 0 ≤ x.len.eval ι' ∧ x.base.eval ι' + x.len.eval ι' ≤ 2 ^ 64 ∧
      (∀ z, (x.region ι').mem z → f.sig.take[ids[i]].fp ιp F z) := by
    intro i hi
    have hl : i < ids.length := by omega
    have hfrom := hget i hi hl
    obtain ⟨x, hx, hti, hgd, y, hy, hmode, hin⟩ := giveFrom_spec hfrom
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
    refine ⟨hl, x, hx, hgt, hf, hhp, hti, y, hy, hmode, by omega, by omega, by omega, fun z hz => ?_⟩
    rw [region_mem_iff (by omega) (by omega) (by omega)] at hz
    refine ⟨y.region ιp, ?_, (region_mem_iff v0 v1 v2 z).2 (by omega)⟩
    unfold Cap.regions
    rw [show f.sig.take[ids[i]].guard.eval ιp = true from hgd0, hy]
    simp
  have hfp : ∀ i (hi : i < f.sig.give.length) z, f.sig.give[i].fp ι' F z → ∃ hl : i < ids.length,
      ∃ hti : ids[i] < f.sig.take.length, f.sig.take[ids[i]].fp ιp F z ∧
      (f.sig.give[i].exclusive = true → f.sig.take[ids[i]].exclusive = true) ∧
      ∃ x, f.sig.give[i].kind = .bytes x ∧ 0 ≤ x.base.eval ι' ∧ 0 ≤ x.len.eval ι' ∧
        x.base.eval ι' + x.len.eval ι' ≤ 2 ^ 64 ∧ x.base.eval ι' ≤ z.toNat ∧
        (z.toNat : Int) < x.base.eval ι' + x.len.eval ι' := by
    intro i hi z hz
    obtain ⟨hl, x, hx, hgt, -, -, hti, y, hy, hmode, b0, b1, b2, hin⟩ := hone i hi
    have hz' : (x.region ι').mem z := by
      unfold Cap.fp Cap.regions at hz
      rw [hgt, hx] at hz
      simpa [Constr.eval] using hz
    refine ⟨hl, hti, hin z hz', fun hex => ?_, x, hx, b0, b1, b2,
      (region_mem_iff b0 b1 b2 z).1 hz'⟩
    simp only [Cap.exclusive, hx, beq_iff_eq] at hex
    rw [hex] at hmode
    rcases hmode with e | e
    · cases e
    · simp [Cap.exclusive, hy, e]
  refine ⟨fun c hc m => ?_, fun c hc z hz => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_hl, x, hx, hgt, hf, hhp, _hti, -, -, -, b0, b1, b2, -⟩ := hone i hi
    intro _
    rw [hx]
    exact ⟨b0, b1, b2, by simp [hf], by simp [hhp]⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_hl, hti, ht, hex, -⟩ := hfp i hi z hz
    exact ⟨_, List.getElem_mem hti, ht, hex⟩
  · intro i j hi hj hne hex z hz hz'
    obtain ⟨hli, htii, hti, hexi, xi, hxi, a0, a1, a2, a3, a4⟩ := hfp i hi z hz
    obtain ⟨hlj, htij, htj, -, xj, hxj, c0, c1, c2, c3, c4⟩ := hfp j hj z hz'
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
    exact hv.word_eq (by simp [HasInt, hx])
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
  obtain ⟨hθ, ho, hpost, hgives⟩ := hr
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
  have hpre' := hpre
  obtain ⟨-, -, hval, hsep, -, -⟩ := hpre'
  have hcv := entryCaps_params hs
  -- the borrowed capabilities, under the exit valuation as under the entry one
  have hbfp : ∀ c ∈ f.sig.borrow.map (·.cap), ∀ x, c.fp ι' F x ↔ c.fp ιp F x := fun c hc x =>
    (cap_congr (T := T) (fun y hy => hparp y (hcv c (List.mem_append_left _ hc) y hy))).1 x
  refine ⟨ι', F, fun x hx => by simp [ι', hx], ?_, ?_, ?_, ?_, ?_, fun r hr _ => hr⟩
  · intro p hp
    have := ho p hp
    split at this
    · rename_i v hv
      have h1 := (h.regs _ (lookup_mem hv)).congr' (ι' := IExpr.upd ι θ)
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
    rw [exitCaps_eq hs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · -- a borrowed one: valid in the memory (as every held capability)
      have hce : c ∈ f.sig.entryCaps := List.mem_append_left _ hc
      rw [← caps_cap f] at hce
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hce
      have hv := h.mem.caps c' hc'
      have hmem : A64.mem s' = fun a => s.mem.read8 a := by funext a; simp [A64.mem, hm]
      rw [hmem]
      refine ((cap_congr (fun y hy => ?_)).2 _).1 hv
      have hy' := capVars_params hs c' hc' y hy
      rw [hparp y hy']
      exact entryVal_param hn ιp s0 hy'
    · exact gv c hc _
  · rw [exitCaps_eq hs]
    refine separated_append ?_ gsep ?_
    · exact separated_congr (fun c hc x => (hbfp c hc x).symm) (separated_left hsep)
    · intro a ha c hc hex x hx hy
      obtain ⟨t, ht, htfp, htex⟩ := gin c hc x hy
      have hx' := (hbfp a ha x).1 hx
      rcases hex with hex | hex
      · exact separated_cross hsep ha ht (.inl hex) x hx' htfp
      · exact separated_cross hsep ha ht (.inr (htex hex)) x hx' htfp
  · intro c hc x hx
    rw [fresh_eq hs] at hc
    obtain ⟨t, ht, htfp, -⟩ := gin c hc x hx
    exact .inl ⟨t, ht, htfp⟩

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
  refine ⟨by simp only [InD, State.setPC, hpc]; exact he.ret, h.run, by simp [State.setPC, hpc],
    ⟨fun r hr => ?_, fun i h1 h2 => by
      simpa [State.setPC, Fn.env] using h.vregs i h1 h2 (by simp [retKept_vdirty hk])⟩, hpost⟩
  exact hkept r (List.mem_cons_of_mem _ hr)

/-- What the run did to the memory, at the return: `Frame` under the signature's permission. -/
theorem ret_frame {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 : Arm64.State} {S : Ty}
    {s : Arm64.State} {ι : Val} (h : Holds f (f.env T ιp F s0) S s ι) :
    Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem (exec (.ret (.gpr 30#5)) s).mem := by
  rw [exec_ret]
  exact ⟨h.mem.frame, h.mem.mono.1, h.mem.mono.2⟩

end NoCompiler.A64
