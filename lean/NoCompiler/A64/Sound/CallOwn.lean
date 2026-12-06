import NoCompiler.A64.Sound.Call

/-
Calls on own capabilities (`Fn.tokCallAt`): a callee that
borrows a token and takes or gives whole heap units (malloc, free). Its clauses are lent from
own capabilities (`Ty.own`), under the current token footprints; where it returns, the taken
units are gone, the given ranges are own ones with new identities, and a borrowed token has
the footprint the callee's exit gives it.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### The callee profile -/

theorem tokCalleeOk_spec {g : Sig} (h : Fn.tokCalleeOk g = true) :
    g.borrow.length ≤ 1 ∧
    (∀ b ∈ g.borrow, b.cap.guard = .tt ∧ ∃ t, b.cap.kind = .token t) ∧
    (∀ c ∈ g.take, c.guard = .tt ∧
      ∃ x, c.kind = .bytes x ∧ x.fields = [] ∧ x.mode = .rw ∧ x.heap = true) ∧
    (∀ c ∈ g.give, (∀ y ∈ capVars c, y ∈ g.params ∨ y ∈ g.outVars) ∧
      ∃ x, c.kind = .bytes x ∧ x.fields = [] ∧ x.mode = .rw ∧
        (x.heap = true → ∃ b ∈ g.borrow, b.cap.kind = .token heapTok)) ∧
    (∀ p ∈ g.inRegs, p.1 ≠ Reg.x30) ∧
    (∀ p ∈ g.outRegs, p.1 ∉ keptRegs ∧ ∀ y ∈ p.2.vars, y ∈ g.params ∨ y ∈ g.outVars) ∧
    (∀ y ∈ g.post.vars, y ∈ g.params ∨ y ∈ g.outVars) ∧
    g.outVars.Nodup ∧ (∀ y ∈ g.outVars, y ∉ g.params) := by
  unfold Fn.tokCalleeOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨hl, hb, ht, hgv, hi, ho, hp, hn, hov⟩ := h
  refine ⟨hl, fun b hb' => ?_, fun c hc => ?_, fun c hc => ?_, hi, fun p hp' => ?_, hp, hn,
    fun y hy => by simpa using hov y hy⟩
  · obtain ⟨hg, hk⟩ := hb b hb'
    refine ⟨by simpa using hg, ?_⟩
    cases e : b.cap.kind with
    | token t => exact ⟨t, rfl⟩
    | bytes _ => rw [e] at hk; cases hk
  · obtain ⟨hg, hk⟩ := ht c hc
    refine ⟨by simpa using hg, ?_⟩
    cases e : c.kind with
    | token _ => rw [e] at hk; cases hk
    | bytes x =>
      rw [e] at hk
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hk
      exact ⟨x, rfl, hk.1.1, hk.1.2, hk.2⟩
  · obtain ⟨hv, hk⟩ := hgv c hc
    refine ⟨fun y hy => by simpa using hv y hy, ?_⟩
    cases e : c.kind with
    | token _ => rw [e] at hk; cases hk
    | bytes x =>
      rw [e] at hk
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, Bool.or_eq_true,
        Bool.not_eq_true', List.any_eq_true] at hk
      obtain ⟨⟨h1, h2⟩, h3⟩ := hk
      refine ⟨x, rfl, h1, h2, fun hh => ?_⟩
      rcases h3 with h3 | h3
      · rw [hh] at h3; cases h3
      · exact h3
  · have := ho p hp'
    refine ⟨fun hm => ?_, this.2⟩
    have h1 := this.1
    rw [List.contains_iff_mem.2 hm] at h1
    cases h1

/-- A clause of a callee on own capabilities: unguarded, a token or a heap unit without
    fields, written. -/
theorem tok_entry {g : Sig} (hg : Fn.tokCalleeOk g = true) {c : Cap} (hc : c ∈ g.entryCaps) :
    c.guard = .tt ∧ ((∃ t, c.kind = .token t) ∨
      ∃ x, c.kind = .bytes x ∧ x.fields = [] ∧ x.mode = .rw ∧ x.heap = true) := by
  obtain ⟨-, hb, ht, -⟩ := tokCalleeOk_spec hg
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2⟩ := hb b hb'
    exact ⟨h1, .inl h2⟩
  · obtain ⟨h1, h2⟩ := ht c hc
    exact ⟨h1, .inr h2⟩

theorem tok_entry_excl {g : Sig} (hg : Fn.tokCalleeOk g = true) {c : Cap} (hc : c ∈ g.entryCaps) :
    c.exclusive = true := by
  rcases (tok_entry hg hc).2 with ⟨t, hk⟩ | ⟨x, hk, -, hm, -⟩
  · simp [Cap.exclusive, hk]
  · simp [Cap.exclusive, hk, hm]

/-! ### The clauses, lent from own capabilities -/

theorem tokLend_tok {f : Fn} {S : Ty} {θ : Subst} {c : Cap} {d : HCap} {t : String}
    (hk : c.kind = .token t) (h : f.tokLend S θ c = some d) :
    d ∈ S.own ∧ d.cap.guard = .tt ∧ d.cap.kind = .token t := by
  unfold Fn.tokLend at h
  rw [hk] at h
  simp only at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨hg, hk'⟩ := hp
  refine ⟨hm, hg, ?_⟩
  cases e : d.cap.kind with
  | token u => rw [e] at hk'; simp only [beq_iff_eq] at hk'; rw [hk']
  | bytes _ => rw [e] at hk'; cases hk'

theorem tokLend_bytes {f : Fn} {S : Ty} {θ : Subst} {c : Cap} {d : HCap} {x : BytesCap}
    (hk : c.kind = .bytes x) (h : f.tokLend S θ c = some d) :
    d ∈ S.own ∧ ∃ y, d.cap.kind = .bytes y ∧ y.heap = true ∧ f.ent S d.cap.guard = true ∧
      f.ent S (.eq y.base (x.base.subst θ)) = true ∧ f.ent S (.eq y.len (x.len.subst θ)) = true := by
  unfold Fn.tokLend at h
  rw [hk] at h
  simp only at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  refine ⟨hm, ?_⟩
  cases e : d.cap.kind with
  | token _ => rw [e] at hp; cases hp
  | bytes y =>
    rw [e] at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨y, rfl, hp.1.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

/-- A clause and the own capability it is lent from: the same footprint under any token
    footprints, the capability's validity the clause's. -/
theorem tokLend_sem {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {θ : Subst} {c : Cap} {d : HCap}
    (hc : c.guard = .tt ∧ ((∃ t, c.kind = .token t) ∨
      ∃ x, c.kind = .bytes x ∧ x.fields = [] ∧ x.mode = .rw ∧ x.heap = true))
    (hl : f.tokLend S θ c = some d) :
    d ∈ S.own ∧ (∀ F x, c.fp (IExpr.upd ι θ) F x ↔ d.cap.fp ι F x) ∧
      ∀ T F m, d.cap.valid T ι F m → c.valid T (IExpr.upd ι θ) F m := by
  obtain ⟨hgd, ⟨t, hk⟩ | ⟨x, hk, hfl, -, -⟩⟩ := hc
  · obtain ⟨hm, hg, hk'⟩ := tokLend_tok hk hl
    refine ⟨hm, fun F z => ?_, fun T F m hv => ?_⟩
    · simp [Cap.fp, Cap.regions, hgd, hg, hk, hk', Constr.eval]
    · simp only [Cap.valid, hgd, hk, Constr.holds] at hv ⊢
      simp only [hg, hk'] at hv
      exact hv
  · obtain ⟨hm, y, hky, hyh, hg, hb, hlen⟩ := tokLend_bytes hk hl
    have hg' := h.ent hs hE hg
    have hb' := h.ent hs hE hb
    have hl' := h.ent hs hE hlen
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_subst] at hb' hl'
    have hreg : x.region (IExpr.upd ι θ) = y.region ι := by
      simp [BytesCap.region, hb', hl']
    have hge : d.cap.guard.eval ι = true := hg'
    refine ⟨hm, fun F z => ?_, fun T F m hv => ?_⟩
    · simp [Cap.fp, Cap.regions, hgd, hk, hky, hge, Constr.eval, hreg]
    · intro _
      have hv' := hv hg'
      rw [hky] at hv'
      rw [hk]
      obtain ⟨a1, a2, a3, -, a5⟩ := hv'
      refine ⟨by rw [← hb']; exact a1, by rw [← hl']; exact a2, by rw [← hb', ← hl']; exact a3,
        by simp [hfl], fun hh => ?_⟩
      rw [hreg]
      exact a5 hyh

theorem nodup_ids_ne {l : List HCap} (h : (l.map (·.id)).Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (hne : i ≠ j) : l[i].id ≠ l[j].id := by
  intro e
  apply hne
  have hi' : i < (l.map (·.id)).length := by simpa using hi
  have hj' : j < (l.map (·.id)).length := by simpa using hj
  exact (List.Nodup.getElem_inj h (i := i) (j := j) (hi := hi') (hj := hj')).mp (by simpa using e)

theorem tok_srcs_len {f : Fn} {S : Ty} {g : Sig} {θ : Subst} {srcs : List HCap}
    (hsrc : g.entryCaps.mapM (f.tokLend S θ) = some srcs) : srcs.length = g.entryCaps.length :=
  (mapM_some hsrc).1

/-- Clause `i` of the callee and the own capability `srcs[i]` it is lent from. -/
theorem tok_lent {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {g : Sig}
    (hg : Fn.tokCalleeOk g = true) {θ : Subst} {srcs : List HCap}
    (hsrc : g.entryCaps.mapM (f.tokLend S θ) = some srcs) (i : Nat) (hi : i < g.entryCaps.length) :
    ∃ hl : i < srcs.length, srcs[i] ∈ S.own ∧
      (∀ F x, g.entryCaps[i].fp (IExpr.upd ι θ) F x ↔ srcs[i].cap.fp ι F x) ∧
      ∀ T F m, srcs[i].cap.valid T ι F m → g.entryCaps[i].valid T (IExpr.upd ι θ) F m := by
  obtain ⟨hlen, hget⟩ := mapM_some hsrc
  have hl : i < srcs.length := by omega
  exact ⟨hl, tokLend_sem hs hE h (tok_entry hg (List.getElem_mem hi)) (hget i hi hl)⟩

theorem tok_src_mem {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {g : Sig}
    (hg : Fn.tokCalleeOk g = true) {θ : Subst} {srcs : List HCap}
    (hsrc : g.entryCaps.mapM (f.tokLend S θ) = some srcs) (k : Nat) (hk : k < srcs.length) :
    srcs[k] ∈ S.own := by
  have hk' : k < g.entryCaps.length := by rw [← tok_srcs_len hsrc]; exact hk
  obtain ⟨_, hm, -⟩ := tok_lent hs hE h hg hsrc k hk'
  exact hm

/-- The callee's pool is inside the own capabilities it was lent. -/
theorem tok_pool_src {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {g : Sig}
    (hg : Fn.tokCalleeOk g = true) {θ : Subst} {srcs : List HCap}
    (hsrc : g.entryCaps.mapM (f.tokLend S θ) = some srcs) {F : TokFp} {x : Word}
    (hp : g.pool (IExpr.upd ι θ) F x) : ∃ k, ∃ hk : k < srcs.length, srcs[k].cap.fp ι F x := by
  have hm : ∃ c ∈ g.entryCaps, c.fp (IExpr.upd ι θ) F x := by
    rcases hp with ⟨c, hc, hx⟩ | ⟨b, hb, -, hx⟩
    · exact ⟨c, List.mem_append_right _ hc, hx⟩
    · exact ⟨b.cap, List.mem_append_left _ (List.mem_map.2 ⟨b, hb, rfl⟩), hx⟩
  obtain ⟨c, hc, hx⟩ := hm
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨hl, -, hfp, -⟩ := tok_lent hs hE h hg hsrc k hk
  exact ⟨k, hl, (hfp F x).1 hx⟩

/-- The callee's entry conditions at the state after `bl`, under the current token footprints,
    its permission inside ours, and what it may write: the own capabilities it was lent, or its
    stack below the call's sp. -/
theorem tok_pre {f : Fn} {E : Env} {P : Perm} {S : Ty} {s s1 : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {Fc : TokFp}
    (ho : OwnOk f E S.own s.mem ι Fc)
    {g : Sig} (hg : Fn.tokCalleeOk g = true) {θ : Subst} {cc : Int}
    (hin : g.inRegs.all (fun p => match S.reg p.1 with
        | some e => f.entEqMod S e (p.2.subst θ)
        | none => false) = true)
    (hpre : f.ent S (g.pre.subst θ) = true)
    {srcs : List HCap} (hsrc : g.entryCaps.mapM (f.tokLend S θ) = some srcs)
    (hnd : (srcs.map (·.id)).Nodup) (hcs : f.callStack S g = some cc)
    (hm1 : s1.mem = s.mem) (hregs : ∀ r, r ≠ Reg.x30 → reg s1 r = reg s r) :
    Sig.Pre g E.T (IExpr.upd ι θ) Fc s1 ∧
      ((Sig.spec g E.T).perm (IExpr.upd ι θ, Fc) s1).le P ∧
      (∀ x, ((Sig.spec g E.T).perm (IExpr.upd ι θ, Fc) s1).writable x →
        (∃ k, ∃ hk : k < srcs.length, srcs[k].cap.fp ι Fc x) ∨
        (((reg E.s0 Reg.sp).toNat : Int) + cc - g.stack ≤ x.toNat ∧
          (x.toNat : Int) < (reg E.s0 Reg.sp).toNat + cc)) := by
  have hs := C.sigOk
  have hE := C.caps
  obtain ⟨-, -, -, -, hi30, -⟩ := tokCalleeOk_spec hg
  obtain ⟨hc0, hcst, -, hsp⟩ := callStack_spec C h hcs
  have hsp1 : ((reg s1 Reg.sp).toNat : Int) = (reg E.s0 Reg.sp).toNat + cc := by
    rw [hregs _ (by decide)]; exact hsp
  have hb := C.spBound
  have hK : g.stack ≤ (reg s1 Reg.sp).toNat := by omega
  have hsg : ∀ x, (Spec.stackRegion s1 g.stack).mem x →
      (Spec.stackRegion E.s0 f.sig.stack).mem x := by
    intro x hx
    rw [stackRegion_mem_iff s1 _ hK] at hx
    rw [stackRegion_mem_iff E.s0 _ hb]
    omega
  have hsg' : ∀ x, (Spec.stackRegion s1 g.stack).mem x →
      ((reg E.s0 Reg.sp).toNat : Int) + cc - g.stack ≤ x.toNat ∧
        (x.toNat : Int) < (reg E.s0 Reg.sp).toNat + cc := by
    intro x hx
    rw [stackRegion_mem_iff s1 _ hK] at hx
    omega
  have hacc : ∀ c ∈ g.entryCaps, ∀ x, c.fp (IExpr.upd ι θ) Fc x →
      ∃ k, ∃ hk : k < srcs.length, srcs[k].cap.fp ι Fc x := by
    intro c hc x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hl, -, hfp, -⟩ := tok_lent hs hE h hg hsrc i hi
    exact ⟨i, hl, (hfp Fc x).1 hx⟩
  have hsm := tok_src_mem hs hE h hg hsrc
  have hrd : ∀ x, ((Sig.spec g E.T).perm (IExpr.upd ι θ, Fc) s1).readable x →
      (∃ k, ∃ hk : k < srcs.length, srcs[k].cap.fp ι Fc x) ∨
        (Spec.stackRegion s1 g.stack).mem x := by
    rintro x ⟨r, hr, hm⟩
    simp only [Sig.spec, Spec.perm, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr | hr
    · simp only [Typed.Sig.readRegions, List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨c, ⟨hc, -⟩, hrc⟩ := hr
      exact .inl (hacc c hc x ⟨r, hrc, hm⟩)
    · simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨c, ⟨hc, -⟩, hrc⟩ := hr
      exact .inl (hacc c hc x ⟨r, hrc, hm⟩)
    · subst hr; exact .inr hm
  have hwr : ∀ x, ((Sig.spec g E.T).perm (IExpr.upd ι θ, Fc) s1).writable x →
      (∃ k, ∃ hk : k < srcs.length, srcs[k].cap.fp ι Fc x) ∨
        (Spec.stackRegion s1 g.stack).mem x := by
    rintro x ⟨r, hr, hm⟩
    simp only [Sig.spec, Spec.perm, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr
    · simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨c, ⟨hc, -⟩, hrc⟩ := hr
      exact .inl (hacc c hc x ⟨r, hrc, hm⟩)
    · subst hr; exact .inr hm
  have hmem1 : A64.mem s1 = fun a => s.mem.read8 a := by unfold A64.mem; rw [hm1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hK⟩, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · -- registers
    intro p hp
    have := List.all_eq_true.1 hin p hp
    cases he : S.reg p.1 with
    | none => rw [he] at this; cases this
    | some e =>
      rw [he] at this
      have h1 : HasInt ι (reg s p.1) e := h.regs _ (lookup_mem he)
      have h2 := h.entEqMod hs hE this
      rw [hregs _ (hi30 p hp)]
      exact h1.congr' (by simpa using h2)
  · have := h.ent hs hE hpre
    simpa [Constr.holds] using this
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hl, hm, -, hv⟩ := tok_lent hs hE h hg hsrc i hi
    rw [hmem1]
    exact hv _ _ _ (ho.valid _ hm)
  · intro i j hi hj hne hex y hx hy
    obtain ⟨hli, mi, fpi, -⟩ := tok_lent hs hE h hg hsrc i hi
    obtain ⟨hlj, mj, fpj, -⟩ := tok_lent hs hE h hg hsrc j hj
    exact ho.sep _ mi _ mj (nodup_ids_ne hnd hli hlj hne) (ho.excl _ mi) y ((fpi Fc y).1 hx)
      ((fpj Fc y).1 hy)
  · intro c hc y hy hm
    obtain ⟨k, hk, hfp⟩ := hacc c hc y hy
    exact ho.stack _ (hsm k hk) y hfp (hsg y hm)
  · rcases hrd x hx with ⟨k, hk, hfp⟩ | hm
    · exact (C.hP x).1 (ho.perm _ (hsm k hk) x hfp).1
    · exact Shared.Perm.readable_of_writable (C.stackW x (hsg x hm))
  · rcases hwr x hx with ⟨k, hk, hfp⟩ | hm
    · exact (C.hP x).2 ((ho.perm _ (hsm k hk) x hfp).2 (ho.excl _ (hsm k hk)))
    · exact C.stackW x (hsg x hm)
  · rcases hwr x hx with h1 | hm
    · exact .inl h1
    · exact .inr (hsg' x hm)

/-! ### The own capabilities after the call -/

/-- The token footprints after a call on own capabilities: the callee's exit ones for a token
    it borrowed, the call's for any other. -/
def tokF (g : Sig) (Fc F' : TokFp) : TokFp := fun t =>
  if g.borrow.any (fun b => b.cap.kind == .token t) then F' t else Fc t

/-- The identity after the call of the callee's exit capability `j`: a borrowed token's own
    one, the `n + i`-th for the `i`-th given range. -/
def tokIdOf (g : Sig) (srcs : List HCap) (n j : Nat) : Nat :=
  if j < g.borrow.length then (srcs.map (·.id)).getD j 0 else n + (j - g.borrow.length)

theorem Cap.fp_tokF {c : Cap} {ι : Val} {F F' : TokFp}
    (h : ∀ t, c.kind = .token t → F t = F' t) (z : Word) : c.fp ι F z ↔ c.fp ι F' z := by
  unfold Cap.fp Cap.regions
  cases hk : c.kind with
  | bytes b => simp
  | token t => simp [h t hk]

theorem foldr_max_le {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem own_lt_nextId {f : Fn} {S : Ty} {d : HCap} (hd : d ∈ S.own) : d.id < f.nextId S := by
  have := foldr_max_le (List.mem_map.2 ⟨d, hd, rfl⟩ : d.id ∈ S.own.map (·.id))
  unfold Fn.nextId; omega

theorem caps_lt_nextId {f : Fn} {S : Ty} {d : HCap} (hd : d ∈ f.caps) : d.id < f.nextId S := by
  obtain ⟨i, hi, e, -⟩ := caps_idx hd
  unfold Fn.nextId; omega

/-- **The own capabilities after the call**: the untouched ones as they were (the callee wrote
    none of their bytes), a borrowed token and the given ranges as the callee's exit says, all
    of them inside the lent ones. -/
theorem tok_own {f : Fn} {E : Env} {P : Perm} {S : Ty} {s s1 : Arm64.State} {m2 : Arm64.Memory}
    {ι ι' ι2 : Val} (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {Fc F' : TokFp}
    (ho : OwnOk f E S.own s.mem ι Fc)
    {g : Sig} (hg : Fn.tokCalleeOk g = true) {θ ρ : Subst}
    {srcs : List HCap} (hsrc : g.entryCaps.mapM (f.tokLend S θ) = some srcs)
    (huniq : (srcs.take g.borrow.length).all (fun d =>
      S.own.all fun e => e.id == d.id || !(e.cap.kind == d.cap.kind)) = true)
    {own' : List HCap}
    (hmem' : ∀ d ∈ own', (d ∈ S.own ∧ d.id ∉ (srcs.drop g.borrow.length).map (·.id)) ∨
      ∃ i, ∃ hi : i < g.give.length, d = ⟨f.nextId S + i, g.give[i].subst ρ, none⟩)
    (hnd' : (own'.map (·.id)).Nodup)
    (hlow : ∀ c ∈ S.own, ∀ y ∈ capVars c.cap, ι2 y = ι y)
    (hρ : ∀ y, y ∈ g.params ∨ y ∈ g.outVars → IExpr.upd ι2 ρ y = ι' y)
    (hval : ∀ c ∈ g.exitCaps, c.valid E.T ι' F' (fun a => m2.read8 a))
    (hsep : Separated ι' F' g.exitCaps)
    (hfresh : ∀ c ∈ g.fresh, ∀ z, c.fp ι' F' z → g.pool (IExpr.upd ι θ) Fc z)
    (hunits : ∀ r, (E.T heapTok).unit (Fc heapTok) r → (∀ z, r.mem z →
      ¬ g.pool (IExpr.upd ι θ) Fc z ∧ ¬ (Spec.stackRegion s1 g.stack).mem z) →
      (E.T heapTok).unit (F' heapTok) r)
    (hstk : ∀ z, (Spec.stackRegion s1 g.stack).mem z → (Spec.stackRegion E.s0 f.sig.stack).mem z)
    (hframe : ∀ z, (∃ e ∈ S.own, e.id ∉ srcs.map (·.id) ∧ e.cap.fp ι Fc z) →
      m2.read8 z = s.mem.read8 z) :
    OwnOk f E own' m2 ι2 (tokF g Fc F') := by
  have hs := C.sigOk
  have hE := C.caps
  obtain ⟨hbl, hbor, -, hgv, -⟩ := tokCalleeOk_spec hg
  have hsm := tok_src_mem hs hE h hg hsrc
  have hlen := tok_srcs_len hsrc
  obtain ⟨-, hget⟩ := mapM_some hsrc
  have hcg : ∀ c ∈ S.own, ∀ F z, c.cap.fp ι2 F z ↔ c.cap.fp ι F z := fun c hc F z =>
    (cap_congr (T := E.T) (F := F) (hlow c hc)).1 z
  have hcv : ∀ c ∈ S.own, ∀ F m, c.cap.valid E.T ι2 F m ↔ c.cap.valid E.T ι F m := fun c hc F m =>
    (cap_congr (T := E.T) (F := F) (hlow c hc)).2 m
  -- an untouched own capability is apart from the lent ones
  have hapart : ∀ e ∈ S.own, e.id ∉ srcs.map (·.id) → ∀ k (hk : k < srcs.length) z,
      srcs[k].cap.fp ι Fc z → ¬ e.cap.fp ι Fc z := by
    intro e he hn k hk z hz hez
    have hne : e.id ≠ srcs[k].id := fun eq => hn (List.mem_map.2 ⟨srcs[k], List.getElem_mem hk, eq.symm⟩)
    exact ho.sep e he _ (hsm k hk) hne (ho.excl e he) z hez hz
  have hpool := fun {z : Word} (hz : g.pool (IExpr.upd ι θ) Fc z) =>
    tok_pool_src hs hE h hg hsrc (F := Fc) hz
  have hFb : ∀ b ∈ g.borrow, ∀ t, b.cap.kind = .token t → tokF g Fc F' t = F' t := by
    intro b hb t ht
    unfold tokF
    rw [if_pos (List.any_eq_true.2 ⟨b, hb, by simp [ht]⟩)]
  have hFn : ∀ t, (∀ b ∈ g.borrow, b.cap.kind ≠ .token t) → tokF g Fc F' t = Fc t := by
    intro t ht
    unfold tokF
    rw [if_neg]
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
    exact ht
  -- a borrowed token: clause `k`, lent from `srcs[k]`
  have hbk : ∀ k (hkb : k < g.borrow.length), ∃ hk : k < srcs.length, ∃ t,
      g.borrow[k].cap.kind = .token t ∧ srcs[k].cap.guard = .tt ∧ srcs[k].cap.kind = .token t := by
    intro k hkb
    have hk' : k < g.entryCaps.length := by simp [Sig.entryCaps]; omega
    have hk : k < srcs.length := by omega
    obtain ⟨-, t, hbt⟩ := hbor g.borrow[k] (List.getElem_mem hkb)
    have he : g.entryCaps[k] = g.borrow[k].cap := by
      simp [Sig.entryCaps, List.getElem_append_left, hkb]
    have hl := hget k hk' hk
    rw [he] at hl
    obtain ⟨-, hg', hk''⟩ := tokLend_tok hbt hl
    exact ⟨hk, t, hbt, hg', hk''⟩
  -- an untouched own capability's tokens are not the borrowed ones
  have hUtok : ∀ e ∈ S.own, e.id ∉ srcs.map (·.id) → ∀ t, e.cap.kind = .token t →
      tokF g Fc F' t = Fc t := by
    intro e he hn t ht
    apply hFn
    intro b hb hbt
    obtain ⟨k, hkb, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨hk, t', hbt', -, hsk⟩ := hbk k hkb
    rw [hbt] at hbt'
    cases hbt'
    have hmt : srcs[k] ∈ srcs.take g.borrow.length :=
      List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
    have := List.all_eq_true.1 (List.all_eq_true.1 huniq _ hmt) e he
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
    rcases this with e1 | e1
    · exact hn (List.mem_map.2 ⟨srcs[k], List.getElem_mem hk, e1.symm⟩)
    · exact e1 (by rw [ht, hsk])
  have hUfp : ∀ e ∈ S.own, e.id ∉ srcs.map (·.id) → ∀ z,
      e.cap.fp ι2 (tokF g Fc F') z ↔ e.cap.fp ι Fc z := by
    intro e he hn z
    rw [hcg e he]
    exact Cap.fp_tokF (fun t ht => hUtok e he hn t ht) z
  -- the classes of the own capabilities after the call
  have hcls : ∀ d ∈ own', (d ∈ S.own ∧ d.id ∉ srcs.map (·.id)) ∨
      ∃ j, ∃ hj : j < g.exitCaps.length, g.exitCaps[j] ∈ g.fresh ∧
        g.exitCaps[j].exclusive = true ∧
        (∀ z, d.cap.fp ι2 (tokF g Fc F') z ↔ g.exitCaps[j].fp ι' F' z) ∧
        (∀ m, d.cap.valid E.T ι2 (tokF g Fc F') m ↔ g.exitCaps[j].valid E.T ι' F' m) ∧
        (∀ b, d.cap.kind = .bytes b → b.fields = []) ∧ d.cap.exclusive = true ∧
        d.id = tokIdOf g srcs (f.nextId S) j := by
    intro d hd
    rcases hmem' d hd with ⟨hm, hn⟩ | ⟨i, hi, rfl⟩
    · by_cases hu : d.id ∈ srcs.map (·.id)
      · right
        obtain ⟨d0, hd0, he⟩ := List.mem_map.1 hu
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd0
        have hkb : k < g.borrow.length := by
          refine Nat.lt_of_not_le fun hc => hn (List.mem_map.2 ⟨srcs[k], ?_, he⟩)
          refine List.mem_iff_getElem.2 ⟨k - g.borrow.length, by simp; omega, ?_⟩
          simp only [List.getElem_drop]
          congr 1; omega
        have hdk : d = srcs[k] := nodup_map_inj ho.ids.1 hm (hsm k hk) he.symm
        subst hdk
        obtain ⟨hk2, t, hbt, hsg, hsk⟩ := hbk k hkb
        have hj : k < g.exitCaps.length := by simp [Sig.exitCaps]; omega
        have hx : g.exitCaps[k] = g.borrow[k].cap := by
          simp [Sig.exitCaps, List.getElem_append_left, hkb, Borrow.exitCap, hbt]
        have hbg := (hbor g.borrow[k] (List.getElem_mem hkb)).1
        refine ⟨k, hj, ?_, ?_, fun z => ?_, fun m => ?_, fun b hb => ?_, ?_, ?_⟩
        · rw [hx]
          exact List.mem_append_left _ (List.mem_filter.2
            ⟨List.mem_map.2 ⟨_, List.getElem_mem hkb, rfl⟩, by simp [hbt]⟩)
        · rw [hx]; simp [Cap.exclusive, hbt]
        · rw [hx]
          simp [Cap.fp, Cap.regions, hsg, hsk, hbg, hbt, Constr.eval,
            hFb _ (List.getElem_mem hkb) t hbt]
        · rw [hx]
          simp [Cap.valid, hsg, hsk, hbg, hbt, Constr.holds, Constr.eval,
            hFb _ (List.getElem_mem hkb) t hbt]
        · rw [hsk] at hb; cases hb
        · simp [Cap.exclusive, hsk]
        · simp [tokIdOf, hkb, hk]
      · exact .inl ⟨hm, hu⟩
    · right
      obtain ⟨hvars, xb, hk, hfl, hmode, hheap⟩ := hgv g.give[i] (List.getElem_mem hi)
      have hj : g.borrow.length + i < g.exitCaps.length := by simp [Sig.exitCaps]; omega
      have hx : g.exitCaps[g.borrow.length + i] = g.give[i] := by
        simp [Sig.exitCaps, List.getElem_append_right]
      have hcv' := cap_congr (T := E.T) (ι := IExpr.upd ι2 ρ) (ι' := ι') (F := F') (c := g.give[i])
        (fun y hy => hρ y (hvars y hy))
      refine ⟨g.borrow.length + i, hj, ?_, ?_, fun z => ?_, fun m => ?_, fun b hb => ?_, ?_, ?_⟩
      · rw [hx]; exact List.mem_append_right _ (List.getElem_mem hi)
      · rw [hx]; simp [Cap.exclusive, hk, hmode]
      · rw [hx]
        simp only
        rw [Cap.subst_fp hk ρ ι2 _ F' z]
        exact hcv'.1 z
      · rw [hx]
        simp only
        rw [Cap.subst_valid hk ρ ι2 _ F' (fun hh => by
          obtain ⟨b, hb, hbt⟩ := hheap hh
          exact hFb b hb _ hbt) m]
        exact hcv'.2 m
      · simp only [Cap.subst, hk, CapKind.bytes.injEq] at hb
        rw [← hb, hfl]; rfl
      · simp only
        rw [Cap.subst_exclusive]; simp [Cap.exclusive, hk, hmode]
      · simp only [tokIdOf]; rw [if_neg (by omega)]; omega
  -- every byte of one is a byte of an own capability before the call
  have hcover : ∀ d ∈ own', ∀ z, d.cap.fp ι2 (tokF g Fc F') z → ∃ e ∈ S.own, e.cap.fp ι Fc z := by
    intro d hd z hz
    rcases hcls d hd with ⟨hm, hn⟩ | ⟨j, hj, hfr, -, hfp, -⟩
    · exact ⟨d, hm, (hUfp d hm hn z).1 hz⟩
    · obtain ⟨k, hk, hzk⟩ := hpool (hfresh _ hfr z ((hfp z).1 hz))
      exact ⟨_, hsm k hk, hzk⟩
  have hidj : ∀ j j' (hj : j < g.exitCaps.length) (hj' : j' < g.exitCaps.length) (c d : HCap),
      c.id = tokIdOf g srcs (f.nextId S) j → d.id = tokIdOf g srcs (f.nextId S) j' →
      c.id ≠ d.id → j ≠ j' := by
    intro j j' _ _ c d hc hd hne e
    subst e
    exact hne (hc.trans hd.symm)
  refine ⟨fun c hc => ?_, fun c hc d hd hne _ z hz hz' => ?_,
    fun c hc d hd _ z hz => ?_, ⟨hnd', fun c hc d hd => ?_⟩,
    fun c hc z hz => ?_, fun c hc z hz => ?_, fun c hc z hz => ?_, fun r hr hrd => ?_,
    fun c hc b hb => ?_, fun c hc => ?_⟩
  · -- valid
    rcases hcls c hc with ⟨hm, hn⟩ | ⟨j, hj, -, -, -, hv, -⟩
    · rw [hcv c hm]
      have hv0 := ho.valid c hm
      intro hgd
      have hv1 := hv0 hgd
      cases hk : c.cap.kind with
      | token t =>
        rw [hk] at hv1
        simp only
        rw [hUtok c hm hn t hk]
        refine (E.T t).local_ _ _ _ (fun z hz => ?_) hv1
        refine (hframe z ⟨c, hm, hn, ?_⟩).symm
        obtain ⟨r, hr, hzr⟩ := hz
        exact ⟨r, by simp [Cap.regions, hk, show c.cap.guard.eval ι = true from hgd, hr], hzr⟩
      | bytes b =>
        rw [hk] at hv1
        obtain ⟨a1, a2, a3, -, a5⟩ := hv1
        refine ⟨a1, a2, a3, by simp [ho.nofields c hm b hk], fun hh => ?_⟩
        unfold tokF
        split
        · refine hunits _ (a5 hh) (fun z hz => ⟨fun hp => ?_, fun hst => ?_⟩)
          · obtain ⟨k, hk', hzk⟩ := hpool hp
            exact hapart c hm hn k hk' z hzk
              ⟨b.region ι, by simp [Cap.regions, hk, show c.cap.guard.eval ι = true from hgd], hz⟩
          · exact ho.stack c hm z
              ⟨b.region ι, by simp [Cap.regions, hk, show c.cap.guard.eval ι = true from hgd], hz⟩
              (hstk z hst)
        · exact a5 hh
    · exact (hv _).2 (hval _ (List.getElem_mem hj))
  · -- sep
    rcases hcls c hc with ⟨hm, hn⟩ | ⟨j, hj, hfr, hex, hfp, -, -, -, hid⟩ <;>
      rcases hcls d hd with ⟨hm', hn'⟩ | ⟨j', hj', hfr', -, hfp', -, -, -, hid'⟩
    · exact ho.sep c hm d hm' hne (ho.excl c hm) z ((hUfp c hm hn z).1 hz) ((hUfp d hm' hn' z).1 hz')
    · obtain ⟨k, hk, hzk⟩ := hpool (hfresh _ hfr' z ((hfp' z).1 hz'))
      exact hapart c hm hn k hk z hzk ((hUfp c hm hn z).1 hz)
    · obtain ⟨k, hk, hzk⟩ := hpool (hfresh _ hfr z ((hfp z).1 hz))
      exact hapart d hm' hn' k hk z hzk ((hUfp d hm' hn' z).1 hz')
    · exact hsep j j' hj hj' (hidj j j' hj hj' c d hid hid' hne) hex z ((hfp z).1 hz) ((hfp' z).1 hz')
  · -- apart
    obtain ⟨e, he, hze⟩ := hcover c hc z hz
    exact ho.apart e he d hd (.inl (ho.excl e he)) z hze
  · -- ids
    rcases hmem' c hc with ⟨hm, -⟩ | ⟨i, hi, rfl⟩
    · exact ho.ids.2 c hm d hd
    · have := caps_lt_nextId (S := S) hd
      simp only; omega
  · obtain ⟨e, he, hze⟩ := hcover c hc z hz
    have := ho.perm e he z hze
    exact ⟨this.1, fun _ => this.2 (ho.excl e he)⟩
  · obtain ⟨e, he, hze⟩ := hcover c hc z hz
    exact ho.stack e he z hze
  · obtain ⟨e, he, hze⟩ := hcover c hc z hz
    exact ho.pool e he z hze
  · -- units
    have hu := ho.units r hr hrd
    unfold tokF
    split
    · refine hunits r hu (fun z hz => ⟨fun hp => ?_, fun hst => (hrd z hz).2 (hstk z hst)⟩)
      obtain ⟨k, hk, hzk⟩ := hpool hp
      exact (hrd z hz).1 (ho.pool _ (hsm k hk) z hzk)
    · exact hu
  · rcases hcls c hc with ⟨hm, -⟩ | ⟨j, hj, -, -, -, -, hfl, -⟩
    · exact ho.nofields c hm b hb
    · exact hfl b hb
  · rcases hcls c hc with ⟨hm, -⟩ | ⟨j, hj, -, -, -, -, -, hex, -⟩
    · exact ho.excl c hm
    · exact hex

theorem zipIdx_ids_nodup {α : Type} (l : List α) (n : Nat) (F : α × Nat → HCap)
    (hF : ∀ p, (F p).id = n + p.2) : ((l.zipIdx.map F).map (·.id)).Nodup := by
  rw [List.map_map]
  have : ((·.id) ∘ F) = (n + ·) ∘ Prod.snd := funext fun p => hF p
  rw [this, ← List.map_map, List.zipIdx_map_snd]
  exact (List.nodup_range' ..).map (n + ·) (fun a b hab e => hab (by omega))

/-- The own capabilities of the type after the call: the untaken ones, then the given ranges
    with identities from `nextId`, all distinct. -/
theorem afterTokCall_own {f : Fn} {S : Ty} {g : Sig} {θ : Subst} {c : Int} {x : Var}
    {srcs : List HCap} (hown : (S.own.map (·.id)).Nodup) :
    (∀ d ∈ (f.afterTokCall S g θ c x srcs).own,
      (d ∈ S.own ∧ d.id ∉ (srcs.drop g.borrow.length).map (·.id)) ∨
      ∃ i, ∃ hi : i < g.give.length, d = ⟨f.nextId S + i, g.give[i].subst
        (θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))), none⟩) ∧
    ((f.afterTokCall S g θ c x srcs).own.map (·.id)).Nodup := by
  refine ⟨fun d hd => ?_, ?_⟩
  · unfold Fn.afterTokCall at hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨hm, hp⟩ := List.mem_filter.1 hd
      refine .inl ⟨hm, fun hc => ?_⟩
      simp only [Bool.not_eq_true'] at hp
      rw [List.contains_iff_mem.2 hc] at hp
      cases hp
    · obtain ⟨⟨cp, i⟩, hm, rfl⟩ := List.mem_map.1 hd
      have hz := List.mem_zipIdx_iff_getElem?.1 hm
      have hi : i < g.give.length := Nat.lt_of_not_le fun hc => by
        simp only at hz; simp [List.getElem?_eq_none hc] at hz
      refine .inr ⟨i, hi, ?_⟩
      have : g.give[i] = cp := by simpa [List.getElem?_eq_getElem hi] using hz
      rw [this]
  · unfold Fn.afterTokCall
    rw [List.map_append]
    refine List.nodup_append.2 ⟨((List.filter_sublist).map _).nodup hown, ?_, ?_⟩
    · exact zipIdx_ids_nodup _ _ _ (fun _ => rfl)
    · intro a ha b hb
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨cp, i⟩, -, rfl⟩ := List.mem_map.1 he
      have := own_lt_nextId (f := f) (List.mem_filter.1 hd).1
      simp only
      omega

/-! ### The call -/

/-- **A call on own capabilities** to the callee at `t`, from the state `s1` after the jump to
    it, unpacked as `callAtS_parts`: the callee starts under the current token footprints, and
    where it returns the type after the call holds. -/
theorem tokCallAt_parts {f : Fn} {c : Code} {D : Dom} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} {k : Nat} {resolved : Word → Sig → Dom → Prop}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hsp0 : aligned (reg E.s0 Reg.sp) 16) (hcall : f.CalleesWith c D E.T resolved)
    {t : Word} (hok : f.tokCallAt k S t = true)
    {s1 : Arm64.State} (hm1 : s1.mem = s.mem) (hv1 : s1.vregs = s.vregs)
    (hst1 : s1.status = s.status) (hpc1 : s1.pc = t)
    (hr1 : ∀ r, r ≠ Reg.x30 → reg s1 r = reg s r) (hx1 : reg s1 Reg.x30 = s.pc + 4#64) :
    ∃ g S' Dg a, f.callees.lookup t = some g ∧ resolved t g Dg ∧ (!g.isPartial || f.sig.isPartial) = true ∧ f.edge (some k) S' (k + 1) = true ∧
      CalleeRun c P D Dg t E.T g a s1 (fun s2 =>
        (s2.pc = f.pcOf (k + 1) ∧ ∃ ι2, Holds f E S' s2 ι2 ∧ ∀ v < f.fresh, ι2 v = ι v) ∨
          (Exited s2 ∧ MemOk f E s2.mem)) := by
  unfold Fn.tokCallAt at hok
  cases hgl : f.callees.lookup t with
  | none => rw [hgl] at hok; cases hok
  | some g =>
  rw [hgl] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hgok, hgp⟩, hf⟩, hk1⟩, hok⟩ := hok
  cases hθ : Fn.callInst S g with
  | none => rw [hθ] at hok; cases hok
  | some θ =>
  cases hcs : f.callStack S g with
  | none => rw [hθ, hcs] at hok; cases hok
  | some cc =>
  rw [hθ, hcs] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hin, hpre⟩, hok⟩ := hok
  cases hsrc : g.entryCaps.mapM (f.tokLend S θ) with
  | none => rw [hsrc] at hok; cases hok
  | some srcs =>
  rw [hsrc] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hnd, huniq⟩, hedge⟩ := hok
  have hs := C.sigOk
  have hE := C.caps
  obtain ⟨Dg, hmeets, hDg, hapart, linked⟩ := hcall _ (lookup_mem hgl)
  obtain ⟨-, -, -, -, -, -, -, he4, -⟩ := structOk_spec C.struct
  have hret : reg s1 Reg.x30 = f.pcOf (k + 1) := by rw [hx1, hpc, pcOf_succ]
  obtain ⟨Fc, ho⟩ := h.own
  obtain ⟨hPre, hle, hW⟩ := tok_pre C h ho hgok hin hpre hsrc hnd hcs hm1 hr1
  obtain ⟨hc0, hcst, hc16, hsp⟩ := callStack_spec C h hcs
  have hb := C.spBound
  have hK : g.stack ≤ (reg s1 Reg.sp).toNat := by rw [hr1 _ (by decide)]; omega
  have hstk : ∀ z, (Spec.stackRegion s1 g.stack).mem z →
      (Spec.stackRegion E.s0 f.sig.stack).mem z := by
    intro z hz
    rw [stackRegion_mem_iff s1 _ hK] at hz
    rw [stackRegion_mem_iff E.s0 _ hb]
    have : ((reg s1 Reg.sp).toNat : Int) = (reg E.s0 Reg.sp).toNat + cc := by
      rw [hr1 _ (by decide)]; exact hsp
    omega
  have hsm := tok_src_mem hs hE h hgok hsrc
  have hentry : Entry Dg t s1 := by
    refine ⟨hpc1, by rw [hst1]; exact h.run, by rw [hret]; exact hapart _ hk1,
      by rw [hret]; exact pcOf_aligned he4 _, ?_⟩
    unfold aligned
    rw [hr1 _ (by decide)]
    unfold aligned at hsp0
    omega
  have hmap : Mapped ((Sig.spec g E.T).perm (IExpr.upd ι θ, Fc) s1) s1.mem :=
    ⟨fun x hx => by rw [hm1]; exact C.mapped x (hle.read x hx),
     fun x hx => by rw [hm1]; exact C.mappedW x (hle.write x hx)⟩
  refine ⟨g, _, Dg, (IExpr.upd ι θ, Fc), rfl, linked, hgp, hedge, hmeets, hDg, hentry, hPre, hmap, hle,
    fun s2 hq => ?_⟩
  obtain ⟨-, hdone, hfr⟩ := hq
  -- the memory: only bytes the callee may write changed
  have hmem : MemOk f E s2.mem := by
    refine h.mem.store hf ⟨fun a => by rw [hfr.2.1, hm1], fun a ha => by rw [← hm1]; exact hfr.2.2 a ha⟩
      (fun x hx => ?_)
    rw [hfr.1 x (fun hw => hx (C.hP0 x (hle.write x hw))), hm1]
  rcases hdone with ⟨hrun2, hpc2, hpres, hpost⟩ | hex
  rotate_left
  · exact .inr ⟨hex, hmem⟩
  refine .inl ?_
  obtain ⟨ι', F', hag, hout, hph, hval, hsepx, hfresh, hunits⟩ := hpost
  -- a byte of our stack frame or of an untouched own capability: the callee did not write it
  have hkeep : ∀ z, (∀ k (hk : k < srcs.length), ¬ srcs[k].cap.fp ι Fc z) →
      ¬ (((reg E.s0 Reg.sp).toNat : Int) + cc - g.stack ≤ z.toNat ∧
        (z.toNat : Int) < (reg E.s0 Reg.sp).toNat + cc) → s2.mem.read8 z = s.mem.read8 z := by
    intro z h1 h2
    rw [← hm1]
    apply hfr.1
    intro hw
    rcases hW z hw with ⟨k, hk, hz⟩ | hz
    · exact h1 k hk hz
    · exact h2 hz
  have hsl : ∀ p ∈ S.slots, cc ≤ p.1 → s2.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) := by
    intro p hp hc
    obtain ⟨a1, a2, -⟩ := h.slots p hp
    obtain ⟨b1, b2, b3⟩ := slot_byte C a1 a2
    apply read64_congr
    intro i hi
    refine hkeep _ (fun k hk hz => ho.stack _ (hsm k hk) _ hz (b3 i hi)) (fun hz => ?_)
    have hlt := hz.2
    rw [toNat_add_ofNat (by omega)] at hlt
    omega
  have hsl4 : ∀ p ∈ S.slots4, cc ≤ p.1 → s2.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) =
      s.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1) := by
    intro p hp hc
    obtain ⟨a1, a2, -⟩ := h.slots4 p hp
    obtain ⟨b1, b2, b3⟩ := slot4_byte C a1 a2
    apply read32_congr
    intro i hi
    refine hkeep _ (fun k hk hz => ho.stack _ (hsm k hk) _ hz (b3 i hi)) (fun hz => ?_)
    have hlt := hz.2
    rw [toNat_add_ofNat (by omega)] at hlt
    omega
  have hframe : ∀ z, (∃ e ∈ S.own, e.id ∉ srcs.map (·.id) ∧ e.cap.fp ι Fc z) →
      s2.mem.read8 z = s.mem.read8 z := by
    rintro z ⟨e, he, hn, hz⟩
    refine hkeep z (fun k hk hzk => ?_) (fun hst => ?_)
    · have hne : e.id ≠ srcs[k].id :=
        fun eq => hn (List.mem_map.2 ⟨srcs[k], List.getElem_mem hk, eq.symm⟩)
      exact ho.sep e he _ (hsm k hk) hne (ho.excl e he) z hz hzk
    · exact ho.stack e he z hz ((stackRegion_mem_iff E.s0 f.sig.stack hb z).2
        ⟨by omega, by omega⟩)
  have hpr : ∀ r ∈ preservedRegs, reg s2 r = reg s r := fun r hr => by
    rw [hpres.1 r hr, hr1 r (by intro e; subst e; revert hr; decide)]
  have hvr : ∀ i : Nat, 8 ≤ i → i < 16 → (s2.vregs.read (BitVec.ofNat 5 i)).truncate 64 =
      (s.vregs.read (BitVec.ofNat 5 i)).truncate 64 := fun i h1 h2 => by
    rw [hpres.2 i h1 h2, hv1]
  obtain ⟨-, -, -, -, -, hor, hpv, hnd', hov⟩ := tokCalleeOk_spec hgok
  have hx : S.maxVar < f.freshAt S := by unfold Fn.freshAt; omega
  have hρ := outVal_upd (ι := ι) hθ hnd' hov hx hag
  obtain ⟨hmo, hndo⟩ := afterTokCall_own (f := f) (g := g) (θ := θ) (c := cc) (x := f.freshAt S)
    (srcs := srcs) ho.ids.1
  have hownN := tok_own (s1 := s1) C h ho hgok hsrc huniq hmo hndo
    (fun c hc y hy => outVal_low (Nat.lt_of_le_of_lt
      (Nat.le_trans (capVars_le hy) (Ty.le_maxVar_own hc)) hx)) hρ hval hsepx hfresh hunits hstk
    hframe
  obtain ⟨hH, hlow⟩ := h.afterCallG C hor hpv hnd' hov hθ hpr hvr hag hout hph hmem hsl hsl4 hrun2
    ⟨_, hownN⟩
  exact ⟨by rw [hpc2, hret], _, hH, hlow⟩

/-- **A call** to the callee at `t` (in the table), from the state `s1` after the jump to it
    (registers but x30 and memory as at `s`, x30 the return point `k + 1`), unpacked: its run,
    and where it returns the type after the call; the rule checked the edge from it. -/
theorem callAtS_parts {f : Fn} {c : Code} {D : Dom} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} {k : Nat} {resolved : Word → Sig → Dom → Prop}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι E.F x → ¬ d.cap.fp ι E.F x)
    (hsp0 : aligned (reg E.s0 Reg.sp) 16) (hcall : f.CalleesWith c D E.T resolved)
    {t : Word} (hok : f.callAtS k S t = true)
    {s1 : Arm64.State} (hm1 : s1.mem = s.mem) (hv1 : s1.vregs = s.vregs)
    (hst1 : s1.status = s.status) (hpc1 : s1.pc = t)
    (hr1 : ∀ r, r ≠ Reg.x30 → reg s1 r = reg s r) (hx1 : reg s1 Reg.x30 = s.pc + 4#64) :
    ∃ g S' Dg a, f.callees.lookup t = some g ∧ resolved t g Dg ∧ (!g.isPartial || f.sig.isPartial) = true ∧ f.edge (some k) S' (k + 1) = true ∧
      CalleeRun c P D Dg t E.T g a s1 (fun s2 =>
        (s2.pc = f.pcOf (k + 1) ∧ ∃ ι2, Holds f E S' s2 ι2 ∧ ∀ v < f.fresh, ι2 v = ι v) ∨
          (Exited s2 ∧ MemOk f E s2.mem)) := by
  unfold Fn.callAtS at hok
  cases hgl : f.callees.lookup t with
  | none => rw [hgl] at hok; cases hok
  | some g =>
  rw [hgl] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hgok, hgp⟩, hf⟩, hk1⟩, hok⟩ := hok
  cases hθ : Fn.callInst S g with
  | none => rw [hθ] at hok; cases hok
  | some θ =>
  cases hcs : f.callStack S g with
  | none => rw [hθ, hcs] at hok; cases hok
  | some cc =>
  rw [hθ, hcs] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hin, hpre⟩, hlsok⟩, hedge⟩ := hok
  cases hls : Typed.Fn.lends (f.styS S) g θ with
  | none => rw [hls] at hlsok; cases hlsok
  | some ls =>
  rw [hls] at hlsok
  simp only [Bool.and_eq_true] at hlsok
  replace hlsok := hlsok.1
  obtain ⟨Dg, hmeets, hDg, hapart, linked⟩ := hcall _ (lookup_mem hgl)
  obtain ⟨-, -, -, -, -, -, -, he4, -⟩ := structOk_spec C.struct
  have hret : reg s1 Reg.x30 = f.pcOf (k + 1) := by rw [hx1, hpc, pcOf_succ]
  obtain ⟨hentry, hPre, hmap, hle, hpost⟩ := callee_setup C h hsep hsp0 hgok hf hθ hcs hin hpre
    hls hlsok hm1 hv1 hst1 hpc1 hr1 (by rw [hret]; exact hapart _ hk1)
    (by rw [hret]; exact pcOf_aligned he4 _)
  refine ⟨g, _, Dg, _, rfl, linked, hgp, hedge, hmeets, hDg, hentry, hPre, hmap, hle, fun s2 hq => ?_⟩
  rcases hpost s2 hq with ⟨hpc2, -, -, -, -, hrest⟩ | hex
  · exact .inl ⟨by rw [hpc2, hret], hrest⟩
  · exact .inr hex

/-- **A call** to the callee at `t`: on static capabilities (`callAtS_parts`), or on own ones
    (`tokCallAt_parts`). -/
theorem callAt_parts {f : Fn} {c : Code} {D : Dom} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} {k : Nat} {resolved : Word → Sig → Dom → Prop}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι E.F x → ¬ d.cap.fp ι E.F x)
    (hsp0 : aligned (reg E.s0 Reg.sp) 16) (hcall : f.CalleesWith c D E.T resolved)
    {t : Word} (hok : f.callAt k S t = true)
    {s1 : Arm64.State} (hm1 : s1.mem = s.mem) (hv1 : s1.vregs = s.vregs)
    (hst1 : s1.status = s.status) (hpc1 : s1.pc = t)
    (hr1 : ∀ r, r ≠ Reg.x30 → reg s1 r = reg s r) (hx1 : reg s1 Reg.x30 = s.pc + 4#64) :
    ∃ g S' Dg a, f.callees.lookup t = some g ∧ resolved t g Dg ∧ (!g.isPartial || f.sig.isPartial) = true ∧ f.edge (some k) S' (k + 1) = true ∧
      CalleeRun c P D Dg t E.T g a s1 (fun s2 =>
        (s2.pc = f.pcOf (k + 1) ∧ ∃ ι2, Holds f E S' s2 ι2 ∧ ∀ v < f.fresh, ι2 v = ι v) ∨
          (Exited s2 ∧ MemOk f E s2.mem)) := by
  unfold Fn.callAt at hok
  rcases Bool.or_eq_true_iff.1 hok with hok | hok
  · exact callAtS_parts C h hpc hsep hsp0 hcall hok hm1 hv1 hst1 hpc1 hr1 hx1
  · exact tokCallAt_parts C h hpc hsp0 hcall hok hm1 hv1 hst1 hpc1 hr1 hx1

/-- **A call** by `bl`, unpacked: the step to the callee and its run. -/
theorem call_parts {f : Fn} {c : Code} {D : Dom} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} {k : Nat} {resolved : Word → Sig → Dom → Prop} {off : Word}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι E.F x → ¬ d.cap.fp ι E.F x)
    (hsp0 : aligned (reg E.s0 Reg.sp) 16) (hcall : f.CalleesWith c D E.T resolved)
    (hi : instrAt c s.pc = some (.bl off)) (hok : f.callOk k S off = true) :
    ∃ g S' Dg a, f.callees.lookup (f.pcOf k + off) = some g ∧ resolved (f.pcOf k + off) g Dg ∧
      (!g.isPartial || f.sig.isPartial) = true ∧ f.edge (some k) S' (k + 1) = true ∧
      Step c P s (exec (.bl off) s) ∧
      CalleeRun c P D Dg (f.pcOf k + off) E.T g a (exec (.bl off) s) (fun s2 =>
        (s2.pc = f.pcOf (k + 1) ∧ ∃ ι2, Holds f E S' s2 ι2 ∧ ∀ v < f.fresh, ι2 v = ι v) ∨
          (Exited s2 ∧ MemOk f E s2.mem)) := by
  obtain ⟨hm1, hv1, hst1, hpc1, hr1, hx1⟩ := bl_fields off s
  obtain ⟨g, S', Dg, a, lookup, linked, hgp, hedge, hrun⟩ := callAt_parts C h hpc hsep hsp0 hcall hok hm1 hv1 hst1
    (by rw [hpc1, hpc]) hr1 hx1
  obtain ⟨hallow, hrun'⟩ := Lower.checkScalar_sound h.run P (Lower.checkScalar_bl off)
  exact ⟨g, S', Dg, a, lookup, linked, hgp, hedge, .exec h.run hi hallow hrun', hrun⟩

/-- **A register call** by `blr`, unpacked: the register holds one of the callees the record
    lists for it; the step to that one and its run. -/
theorem blr_parts {f : Fn} {c : Code} {D : Dom} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} {k : Nat} {resolved : Word → Sig → Dom → Prop} {rn : Arm64.Reg}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι E.F x → ¬ d.cap.fp ι E.F x)
    (hsp0 : aligned (reg E.s0 Reg.sp) 16) (hcall : f.CalleesWith c D E.T resolved)
    (hi : instrAt c s.pc = some (.blr rn)) (hok : f.blrOk k S rn = true) :
    ∃ g S' Dg a t, f.callees.lookup t = some g ∧ resolved t g Dg ∧
      (!g.isPartial || f.sig.isPartial) = true ∧ f.edge (some k) S' (k + 1) = true ∧
      Step c P s (exec (.blr rn) s) ∧
      CalleeRun c P D Dg t E.T g a (exec (.blr rn) s) (fun s2 =>
        (s2.pc = f.pcOf (k + 1) ∧ ∃ ι2, Holds f E S' s2 ι2 ∧ ∀ v < f.fresh, ι2 v = ι v) ∨
          (Exited s2 ∧ MemOk f E s2.mem)) := by
  unfold Fn.blrOk at hok
  cases hr : src? rn with
  | none => rw [hr] at hok; cases hok
  | some r =>
  cases hts : f.blrs.lookup k with
  | none => rw [hr, hts] at hok; cases hok
  | some ts =>
  rw [hr, hts] at hok
  simp only at hok
  cases he : S.reg r with
  | none => rw [he] at hok; cases hok
  | some e =>
  rw [he] at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨-, hall⟩, hcases⟩ := hok
  have hv : HasInt ι (reg s r) e := h.regs _ (lookup_mem he)
  have hmem := regCallCases_mem hv (h.ent C.sigOk C.caps hcases)
  have hrd : s.readReg64 rn = reg s r := readReg64_src? hr
  obtain ⟨hm1, hv1, hst1, hpc1, hr1, hx1⟩ := blr_fields rn s
  obtain ⟨g, S', Dg, a, lookup, linked, hgp, hedge, hrun⟩ := callAt_parts C h hpc hsep hsp0 hcall (hall _ hmem)
    hm1 hv1 hst1 (by rw [hpc1, hrd]) hr1 hx1
  obtain ⟨hallow, hrun'⟩ := Lower.checkScalar_sound h.run P (Lower.checkScalar_blr rn)
  exact ⟨g, S', Dg, a, _, lookup, linked, hgp, hedge, .exec h.run hi hallow hrun', hrun⟩

/-- **A call**, total. -/
theorem call_sound {f : Fn} {c : Code} {D : Dom} {E : Env} {P : Perm} {S : Ty}
    {s : Arm64.State} {ι : Val} {k : Nat} {off : Word} (hp : f.sig.isPartial = false)
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hsep : ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι E.F x → ¬ d.cap.fp ι E.F x)
    (hsp0 : aligned (reg E.s0 Reg.sp) 16) (hcall : f.CalleesOk c D E.T) (hpr : Protected c P)
    (hi : instrAt c s.pc = some (.bl off)) (hd : InD D s) (hok : f.callOk k S off = true) :
    ∃ S', f.edge (some k) S' (k + 1) = true ∧
      Reach c P D (fun s2 => (s2.pc = f.pcOf (k + 1) ∧
        ∃ ι2, Holds f E S' s2 ι2 ∧ ∀ v < f.fresh, ι2 v = ι v) ∨ (Exited s2 ∧ MemOk f E s2.mem)) s := by
  obtain ⟨g, S', Dg, a, _, _, hgp, hedge, hstep, hrun⟩ := call_parts C h hpc hsep hsp0 hcall hi hok
  have hg : g.isPartial = false := by rw [hp] at hgp; simpa using hgp
  exact ⟨S', hedge, hrun.afterStep hpr hg hd hstep (fun _ hs' => step_det hi trivial hs')⟩

end NoCompiler.A64
