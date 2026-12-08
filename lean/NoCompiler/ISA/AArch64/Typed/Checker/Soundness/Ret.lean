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

theorem giveUnit_spec {f : Fn} {S : Ty} {θ : Subst} {c : Cap} {n : Nat}
    (h : f.giveUnit S θ c = some n) :
    ∃ x, c.kind = .bytes x ∧ ∃ e ∈ S.own, e.id = n ∧ e.cap.guard = .tt ∧ ∃ y, e.cap.kind = .bytes y ∧
      y.heap = true ∧ y.fields = [] ∧
      f.ent S (.and (.eq y.base (x.base.subst θ)) (.eq y.len (x.len.subst θ))) = true := by
  unfold Fn.giveUnit at h
  split at h
  · rename_i x hx
    obtain ⟨e, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hg, hk⟩ := hp
    refine ⟨x, hx, e, hm, rfl, hg, ?_⟩
    split at hk
    · rename_i y hy
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hk
      exact ⟨y, hy, hk.1.1, hk.1.2, hk.2⟩
    · cases hk
  · cases h

theorem giveSrc_spec {f : Fn} {S : Ty} {θ : Subst} {c : Cap} {a : Nat ⊕ Nat}
    (h : f.giveSrc S θ c = some a) :
    (∃ k, a = .inl k ∧ Fn.isStatic c = true ∧ f.giveFrom S θ c = some k) ∨
    (∃ n, a = .inr n ∧ Fn.isStatic c = false ∧ f.giveUnit S θ c = some n) := by
  unfold Fn.giveSrc at h
  split at h
  · rename_i hs
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨k, rfl, hs, hk⟩
  · rename_i hs
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨n, rfl, by simpa using hs, hn⟩

/-- The given capabilities under the exit valuation and the current footprints `Fc`: valid,
    inside the pool, separated, and each inside a held capability (a taken static range, or the
    own heap unit it is) that is not a borrow's. -/
theorem gives_sound {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0)
    {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f (f.env T ιp F s0) S s ι) {Fc : TokFp}
    (hoc : OwnOk f (f.env T ιp F s0) S.own s.mem ι Fc) {θ : Subst} {ι' : Val}
    (hpar : ∀ y ∈ f.sig.params, ι y = ιp y)
    (hscope : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) →
      e.eval (IExpr.upd ι θ) = e.eval ι')
    (hpool : ∀ x, f.sig.pool (f.entryVal ιp s0) F x ↔ f.sig.pool ιp F x)
    (hg : f.givesOk S θ = true) :
    (∀ c ∈ f.sig.give, c.valid T ι' Fc (fun a => s.mem.read8 a)) ∧
    (∀ c ∈ f.sig.give, ∀ x, c.fp ι' Fc x → f.sig.pool ιp F x) ∧
    Separated ι' Fc f.sig.give ∧
    (∀ c ∈ f.sig.give, ∀ x, c.fp ι' Fc x → ∃ d : HCap, (d ∈ f.caps ∨ d ∈ S.own) ∧ d.cap.fp ι Fc x ∧
      (c.exclusive = true → d.cap.exclusive = true) ∧ (d ∈ f.caps → f.sig.borrow.length ≤ d.id) ∧
      (d ∈ S.own → ∃ y, d.cap.kind = .bytes y ∧ y.heap = true)) := by
  obtain ⟨hs, -⟩ := structOk_spec hst
  have hE := env_caps hst hpre
  obtain ⟨-, hgv, hbv, -⟩ := sigOk_spec hs
  obtain ⟨-, -, hval, -, -, -⟩ := id hpre
  have hh := h.hyps hs hE
  unfold Fn.givesOk at hg
  cases hids : f.sig.give.mapM (f.giveSrc S θ) with
  | none => rw [hids] at hg; cases hg
  | some ids =>
  rw [hids] at hg
  simp only at hg
  obtain ⟨hlen, hget⟩ := mapM_some hids
  -- each given range: its region under ι' and the held capability it lies in
  have hone : ∀ i (hi : i < f.sig.give.length), ∃ hl : i < ids.length, ∃ x : BytesCap,
      f.sig.give[i].kind = .bytes x ∧ f.sig.give[i].guard = .tt ∧ x.fields = [] ∧
      0 ≤ x.base.eval ι' ∧ 0 ≤ x.len.eval ι' ∧ x.base.eval ι' + x.len.eval ι' ≤ 2 ^ 64 ∧
      ∃ d : HCap, (d ∈ f.caps ∨ d ∈ S.own) ∧
        (∀ z : Word, (x.region ι').mem z → d.cap.fp ι Fc z) ∧
        (f.sig.give[i].exclusive = true → d.cap.exclusive = true) ∧
        (∀ k, ids[i] = .inl k → d ∈ f.caps ∧ d.id = f.sig.borrow.length + k ∧ x.heap = false ∧
          ∀ z, (x.region ι').mem z → f.sig.pool ιp F z) ∧
        (∀ n, ids[i] = .inr n → d ∈ S.own ∧ d.id = n ∧ (∃ y, d.cap.kind = .bytes y ∧ y.heap = true) ∧
          ∀ m, f.sig.give[i].valid T ι' Fc m ↔ d.cap.valid T ι Fc m) := by
    intro i hi
    have hl : i < ids.length := by omega
    obtain ⟨hgt, x', hx', hf, hhm, hv⟩ := hgv _ (List.getElem_mem hi)
    have hsc : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ x'.base.vars ++ x'.len.vars) →
        e.eval (IExpr.upd ι θ) = e.eval ι' := fun e he => hscope e (fun y hy => hv y (he y hy))
    have hb := hsc x'.base (fun y hy => List.mem_append_left _ hy)
    have hl' := hsc x'.len (fun y hy => List.mem_append_right _ hy)
    rcases giveSrc_spec (hget i hi hl) with ⟨k, hk, hstc, hfrom⟩ | ⟨n, hn, hstc, hunit⟩
    · -- a range of a taken static capability
      obtain ⟨x, hx, hti, hgd, y, hy, hyh, hmode, hin⟩ := giveFrom_spec hfrom
      rw [hx] at hx'; injection hx' with hxx; subst hxx
      have hhp : x.heap = false := by simpa [Fn.isStatic, hx] using hstc
      have hin' := STy.ent_sound hin hh
      simp only [Constr.holds, Constr.eval, Bool.and_eq_true, decide_eq_true_eq, IExpr.eval_add,
        IExpr.eval_lit, IExpr.eval_subst] at hin'
      rw [hb, hl'] at hin'
      have htm : f.sig.take[k] ∈ f.sig.entryCaps := List.mem_append_right _ (List.getElem_mem hti)
      have hcv := entryCaps_params hs _ htm
      have hty : ∀ e : IExpr, (∀ z ∈ e.vars, z ∈ capVars f.sig.take[k]) →
          e.eval ι = e.eval ιp := fun e he => IExpr.eval_congr e (fun z hz => hpar z (hcv z (he z hz)))
      have hgd' := STy.ent_sound hgd hh
      have hgd0 : f.sig.take[k].guard.holds ιp := by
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
      -- the held static capability of the taken clause
      have hkl : f.sig.borrow.length + k < f.sig.entryCaps.length := by
        unfold Typed.Sig.entryCaps; simp; omega
      have hke : f.sig.entryCaps[f.sig.borrow.length + k] = f.sig.take[k] := by
        have h1 : f.sig.entryCaps[f.sig.borrow.length + k]? = some f.sig.take[k] := by
          unfold Typed.Sig.entryCaps; rw [List.getElem?_append_right (by simp)]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans h1)
      have hts : Fn.isStatic f.sig.take[k] = true := by simp [Fn.isStatic, hy, hyh]
      have htc := (entry_held hkl).1 (by rw [hke]; exact hts)
      have htfp : ∀ z, (x.region ι').mem z → f.sig.take[k].fp ιp F z := by
        intro z hz
        rw [region_mem_iff (by omega) (by omega) (by omega)] at hz
        refine ⟨y.region ιp, ?_, (region_mem_iff v0 v1 v2 z).2 (by omega)⟩
        unfold Cap.regions
        rw [show f.sig.take[k].guard.eval ιp = true from hgd0, hy]
        simp
      refine ⟨hl, x, hx, hgt, hf, by omega, by omega, by omega, _, .inl htc, fun z hz => ?_,
        fun hex => ?_, fun k' hk' => ?_, fun n hn => (by rw [hk] at hn; cases hn)⟩
      · show f.sig.entryCaps[f.sig.borrow.length + k].fp ι Fc z
        rw [hke]
        have hcg := (cap_congr (T := T) (F := Fc) (fun y hy => hpar y (hcv y hy))).1 z
        exact hcg.2 ((static_fp hts ιp F Fc z).1 (htfp z hz))
      · show f.sig.entryCaps[f.sig.borrow.length + k].exclusive = true
        rw [hke]
        simp only [Cap.exclusive, hx, beq_iff_eq] at hex
        rw [hex] at hmode
        rcases hmode with e | e
        · cases e
        · simp [Cap.exclusive, hy, e]
      · rw [hk] at hk'; cases hk'
        exact ⟨htc, rfl, hhp, fun z hz => .inl ⟨_, List.getElem_mem hti, htfp z hz⟩⟩
    · -- an own heap unit
      obtain ⟨x, hx, e, he, rfl, heg, y, hy, hyh, hyf, hent⟩ := giveUnit_spec hunit
      rw [hx] at hx'; injection hx' with hxx; subst hxx
      have hent' := STy.ent_sound hent hh
      simp only [Constr.holds, Constr.eval, Bool.and_eq_true, decide_eq_true_eq,
        IExpr.eval_subst] at hent'
      rw [hb, hl'] at hent'
      obtain ⟨e1, e2⟩ := hent'
      have hxh : x.heap = true := by simpa [Fn.isStatic, hx] using hstc
      have hcong := Cap.bytes_eval_congr (T := T) (F := Fc) hx hy hgt heg hf hyf (by rw [hxh, hyh])
        e1.symm e2.symm
      have hve := hoc.valid e he
      unfold Cap.valid at hve
      rw [heg, hy] at hve
      obtain ⟨w0, w1, w2, -⟩ := hve (by simp [Constr.holds, Constr.eval])
      refine ⟨hl, x, hx, hgt, hf, by rw [← e1]; exact w0, by rw [← e2]; exact w1,
        by rw [← e1, ← e2]; exact w2, e, .inr he, fun z hz => ?_, fun _ => hoc.excl e he,
        fun k hk => (by rw [hn] at hk; cases hk), fun n' hn' => ?_⟩
      · refine (hcong.1 z).1 ?_
        unfold Cap.fp Cap.regions; rw [hgt, hx]; simpa [Constr.eval] using hz
      · rw [hn] at hn'; cases hn'
        exact ⟨he, rfl, ⟨y, hy, hyh⟩, hcong.2⟩
  -- a given capability's footprint is its region
  have hfpR : ∀ i (hi : i < f.sig.give.length) x, f.sig.give[i].kind = .bytes x →
      f.sig.give[i].guard = .tt → ∀ z, f.sig.give[i].fp ι' Fc z → (x.region ι').mem z := by
    intro i hi x hx hgt z hz
    unfold Cap.fp Cap.regions at hz
    rw [hgt, hx] at hz
    simpa [Constr.eval] using hz
  -- distinct sources: distinct held capabilities
  have hdist : ∀ i j (hi : i < f.sig.give.length) (hj : j < f.sig.give.length)
      (hli : i < ids.length) (hlj : j < ids.length) (di dj : HCap),
      (∀ k, ids[i] = .inl k → di ∈ f.caps ∧ di.id = f.sig.borrow.length + k) →
      (∀ n, ids[i] = .inr n → di ∈ S.own ∧ di.id = n) →
      (∀ k, ids[j] = .inl k → dj ∈ f.caps ∧ dj.id = f.sig.borrow.length + k) →
      (∀ n, ids[j] = .inr n → dj ∈ S.own ∧ dj.id = n) →
      ids[i] ≠ ids[j] → di.id ≠ dj.id := by
    intro i j _ _ hli hlj di dj hi1 hi2 hj1 hj2 hne
    cases hai : ids[i] with
    | inl k =>
      obtain ⟨hdi, hidi⟩ := hi1 k hai
      cases haj : ids[j] with
      | inl k' =>
        obtain ⟨-, hidj⟩ := hj1 k' haj
        rw [hidi, hidj]; intro e; apply hne; rw [hai, haj]; congr 1; omega
      | inr n' =>
        obtain ⟨hdj, -⟩ := hj2 n' haj
        exact fun e => hoc.ids.2 dj hdj di hdi e.symm
    | inr n =>
      obtain ⟨hdi, hidi⟩ := hi2 n hai
      cases haj : ids[j] with
      | inl k' =>
        obtain ⟨hdj, -⟩ := hj1 k' haj
        exact hoc.ids.2 di hdi dj hdj
      | inr n' =>
        obtain ⟨-, hidj⟩ := hj2 n' haj
        rw [hidi, hidj]; intro e; apply hne; rw [hai, haj, e]
  refine ⟨fun c hc => ?_, fun c hc z hz => ?_, ?_, fun c hc z hz => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hl, x, hx, hgt, hf, b0, b1, b2, d, -, -, -, hin, hun⟩ := hone i hi
    cases hai : ids[i] with
    | inl k =>
      obtain ⟨-, -, hhp, -⟩ := hin k hai
      intro _
      rw [hx]
      exact ⟨b0, b1, b2, by simp [hf], by simp [hhp]⟩
    | inr n =>
      obtain ⟨hd, -, -, hv⟩ := hun n hai
      exact (hv _).2 (hoc.valid d hd)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hl, x, hx, hgt, -, b0, b1, b2, d, -, hdfp, -, hin, hun⟩ := hone i hi
    have hz' := hfpR i hi x hx hgt z hz
    cases hai : ids[i] with
    | inl k => exact (hin k hai).2.2.2 z hz'
    | inr n =>
      obtain ⟨hd, -⟩ := hun n hai
      exact (hpool z).1 (hoc.pool d hd z (hdfp z hz'))
  · intro i j hi hj hne hex z hz hz'
    obtain ⟨hli, xi, hxi, hgi, -, a0, a1, a2, di, hdi, hfi, hei, hini, huni⟩ := hone i hi
    obtain ⟨hlj, xj, hxj, hgj, -, c0, c1, c2, dj, hdj, hfj, -, hinj, hunj⟩ := hone j hj
    have zi := hfpR i hi xi hxi hgi z hz
    have zj := hfpR j hj xj hxj hgj z hz'
    by_cases hid : ids[i] = ids[j]
    · -- from the same source: the check says the two are apart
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
        have hvs : ∀ c ∈ f.sig.give, ∀ x, c.kind = .bytes x →
            x.base.eval (IExpr.upd ι θ) = x.base.eval ι' ∧ x.len.eval (IExpr.upd ι θ) = x.len.eval ι' := by
          intro c hc x hx
          obtain ⟨-, x', hx', -, -, hv⟩ := hgv c hc
          rw [hx] at hx'; cases hx'
          exact ⟨hscope _ (fun y hy => hv y (List.mem_append_left _ hy)),
            hscope _ (fun y hy => hv y (List.mem_append_right _ hy))⟩
        obtain ⟨hbi, hli'⟩ := hvs _ (List.getElem_mem hi) xi hxi
        obtain ⟨hbj, hlj'⟩ := hvs _ (List.getElem_mem hj) xj hxj
        rw [hbi, hli', hbj, hlj'] at hd
        rw [region_mem_iff a0 a1 a2] at zi
        rw [region_mem_iff c0 c1 c2] at zj
        omega
    · -- from different sources: different held capabilities
      have hne' := hdist i j hi hj hli hlj di dj
        (fun k hk => ⟨(hini k hk).1, (hini k hk).2.1⟩) (fun n hn => ⟨(huni n hn).1, (huni n hn).2.1⟩)
        (fun k hk => ⟨(hinj k hk).1, (hinj k hk).2.1⟩) (fun n hn => ⟨(hunj n hn).1, (hunj n hn).2.1⟩) hid
      exact held_sep hst hpre h hoc hdi hdj hne' (hei hex) z (hfi z zi) (hfj z zj)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hl, x, hx, hgt, -, -, -, -, d, hd, hdfp, hde, hin, hun⟩ := hone i hi
    refine ⟨d, hd, hdfp z (hfpR i hi x hx hgt z hz), hde, fun hdc => ?_, fun hdo => ?_⟩
    · cases hai : ids[i] with
      | inl k => rw [(hin k hai).2.1]; omega
      | inr n => exact absurd (hun n hai).1 (fun hdo => hoc.ids.2 d hdo d hdc rfl)
    · cases hai : ids[i] with
      | inl k => exact absurd (hin k hai).1 (fun hdc => hoc.ids.2 d hdo d hdc rfl)
      | inr n => exact (hun n hai).2.2.1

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
  -- the given capabilities under the current footprints
  obtain ⟨gv, gpool, gsep, gsrc⟩ := gives_sound hst hpre h hoc hι hscope hpool hgives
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
    · exact gv c hc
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
    · exact gsep i j hi hj hne hex x hx hy
    · intro a ha c hc hex x hx hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i < f.sig.borrow.length := by simpa using hi
      obtain ⟨ci, hci, hcii, hcic⟩ := hheld i hi'
      rw [hbi] at hex hx
      have hmi : f.sig.borrow[i].cap ∈ f.sig.entryCaps :=
        List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi'))
      rw [← hcic] at hex hx hmi
      obtain ⟨d, hd, hdfp, hdex, hdc, hdo⟩ := gsrc c hc x hy
      have hne : ci.id ≠ d.id := by
        intro e
        rcases hd with hd | hd
        · have := hdc hd; rw [← e, hcii] at this; omega
        · obtain ⟨y, hy', hyh⟩ := hdo hd
          rcases hci with hci | hci
          · exact hoc.ids.2 d hd ci hci e.symm
          · have hcd : ci = d := nodup_map_inj hoc.ids.1 hci hd e
            subst hcd
            rcases hb _ (List.getElem_mem hi') with ⟨-, -, ⟨x', hx', hxh⟩ | ⟨t, ht, -⟩⟩
            · rw [← hcic, hy'] at hx'; cases hx'; rw [hyh] at hxh; cases hxh
            · rw [← hcic, hy'] at ht; cases ht
      rcases hex with hex | hex
      · exact held_sep hst hpre h hoc hci hd hne hex x ((hfpI _ hmi Fc x).1 hx) hdfp
      · exact held_sep hst hpre h hoc hd hci (Ne.symm hne) (hdex hex) x hdfp ((hfpI _ hmi Fc x).1 hx)
  · intro c hc x hx
    rcases fresh_mem hc with hc | ⟨b, hb, rfl, t, hk⟩
    · exact gpool c hc x hx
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
