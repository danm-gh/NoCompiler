import NoCompiler.A64.Sound.Entry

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

theorem exitCaps_eq {f : Fn} (hs : f.sigOk = true) : f.sig.exitCaps = f.sig.entryCaps := by
  obtain ⟨ht, hg, -, hb, -⟩ := sigOk_spec hs
  unfold Typed.Sig.exitCaps Typed.Sig.entryCaps
  rw [ht, hg]
  congr 1
  apply List.map_congr_left
  intro b hbm
  obtain ⟨x, hk, hf, -⟩ := hb b hbm
  exact exitCap_eq hk hf

theorem fresh_nil {f : Fn} (hs : f.sigOk = true) : f.sig.fresh = [] := by
  obtain ⟨-, hg, -, hb, -⟩ := sigOk_spec hs
  unfold Typed.Sig.fresh
  rw [hg, List.append_nil, List.filter_eq_nil_iff]
  intro c hc
  obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hc
  obtain ⟨x, hk, -⟩ := hb b hbm
  simp [hk]

/-- The kept registers hold their entry values where `retOk` says so. -/
theorem kept_eq {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f (f.env T ιp F s0) S s ι) (hE : (f.env T ιp F s0).CapsOk f)
    (hk : f.retKept S = true) :
    ∀ r ∈ keptRegs, reg s r = reg s0 r := by
  obtain ⟨hs, hrv, hn, -⟩ := structOk_spec hst
  unfold Fn.retKept at hk
  intro r hr
  rw [← hrv] at hr
  obtain ⟨⟨r0, x0⟩, hp, rfl⟩ := List.mem_map.1 hr
  have := List.all_eq_true.1 hk _ hp
  simp only at this
  split at this
  · rename_i e he
    have hv := (h.regs _ (lookup_mem he)).congr (h.entEqMod hs hE this)
    have hx : ι x0 = (reg s0 r0).toNat := by
      rw [h.prot x0 (List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩))]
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
  obtain ⟨-, -, -, hb, -, -, hor, hpv, hov⟩ := sigOk_spec hs
  have hE := env_caps hst hpre
  unfold Fn.retOut at hr
  simp only [Bool.and_eq_true, List.all_eq_true, and_assoc] at hr
  obtain ⟨hθ, ho, hpost⟩ := hr
  -- the exit conditions, under the entry valuation extended at the `out` variables
  generalize hθdef : (Fn.heur S).instantiate f.outHeur f.sig.outVars = θ at hθ ho hpost
  have hθo : ∀ p ∈ θ, p.1 ∈ f.sig.outVars := fun p hp => by simpa using hθ p hp
  let ι' : Val := fun x => if x ∈ f.sig.outVars then IExpr.upd ι θ x else ιp x
  have hpar : ∀ y ∈ f.sig.params, IExpr.upd ι θ y = ι' y := by
    intro y hy
    have hny : y ∉ f.sig.outVars := fun hm => hov y hm hy
    simp only [ι', hny, ↓reduceIte]
    rw [upd_of_not_mem (fun p hp e => hny (by rw [← e]; exact hθo p hp))]
    rw [h.prot y (param_protected hy)]
    exact entryVal_param hn ιp s0 hy
  have hscope : ∀ e : IExpr, (∀ y ∈ e.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) →
      e.eval (IExpr.upd ι θ) = e.eval ι' := fun e hv => IExpr.eval_congr e (fun y hy => by
        rcases hv y hy with hy | hy
        · exact hpar y hy
        · simp [ι', hy])
  have hparp : ∀ y ∈ f.sig.params, ι' y = ιp y := fun y hy => by
    have hny : y ∉ f.sig.outVars := fun hm => hov y hm hy
    simp [ι', hny]
  have hpre' := hpre
  obtain ⟨-, -, hval, hsep, -, -⟩ := hpre'
  have hcv : ∀ c ∈ f.sig.entryCaps, ∀ y ∈ capVars c, y ∈ f.sig.params := by
    intro c hc
    obtain ⟨ht, -⟩ := sigOk_spec hs
    simp only [Typed.Sig.entryCaps, ht, List.append_nil, List.mem_map] at hc
    obtain ⟨b, hbm, rfl⟩ := hc
    exact (hb b hbm).choose_spec.2.2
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
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 ((caps_cap f).symm ▸ hc)
    have hv := h.mem.caps c' hc'
    have hmem : A64.mem s' = fun a => s.mem.read8 a := by funext a; simp [A64.mem, hm]
    rw [hmem]
    refine ((cap_congr (fun y hy => ?_)).2 _).1 hv
    have hy' := hcv _ hc y hy
    rw [hparp y hy']
    exact entryVal_param hn ιp s0 hy'
  · rw [exitCaps_eq hs]
    exact separated_congr (fun c hc x =>
      (cap_congr (T := T) (fun y hy => (hparp y (hcv c hc y hy)).symm)).1 x) hsep
  · intro c hc; rw [fresh_nil hs] at hc; cases hc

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
    ⟨fun r hr => ?_, fun i h1 h2 => by simpa [State.setPC, Fn.env] using h.vregs i h1 h2⟩, hpost⟩
  exact hkept r (List.mem_cons_of_mem _ hr)

/-- What the run did to the memory, at the return: `Frame` under the signature's permission. -/
theorem ret_frame {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 : Arm64.State} {S : Ty}
    {s : Arm64.State} {ι : Val} (h : Holds f (f.env T ιp F s0) S s ι) :
    Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem (exec (.ret (.gpr 30#5)) s).mem := by
  rw [exec_ret]
  exact ⟨h.mem.frame, h.mem.mono.1, h.mem.mono.2⟩

end NoCompiler.A64
