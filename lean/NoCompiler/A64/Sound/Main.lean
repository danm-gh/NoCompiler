import NoCompiler.A64.Sound.Ret

/-
**Soundness of the AArch64 checker**: a function the checker accepts meets its signature on the
code image it was checked against (`A64.Meets`, total: it terminates, never faults, touches only
what the signature allows, and returns as AAPCS64 and the signature say).

The run is by `Core.Reach.wf` on the rank of `Core.Rank` (loops as disjoint intervals with their
measures): every point steps to the return or to a point of smaller rank.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem spans_apart {f : Fn} (hst : f.structOk = true) : f.spans.Pairwise Core.Span.Apart := by
  obtain ⟨-, -, -, -, -, -, hpw, -⟩ := structOk_spec hst
  unfold Fn.spans
  exact List.pairwise_map.2 (hpw.imp fun h => by simpa [Core.Span.Apart] using h)

theorem spans_meas {f : Fn} (hst : f.structOk = true) {ι ι' : Val}
    (h : ∀ x < f.fresh, ι' x = ι x) : ∀ K ∈ f.spans, K.meas ι' = K.meas ι := by
  obtain ⟨-, -, -, -, -, hl, -⟩ := structOk_spec hst
  intro K hK
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
  exact IExpr.eval_congr _ (fun x hx => h x ((hl L hL).2.2 x hx))

theorem pcOf_mem {f : Fn} (hst : f.structOk = true) {k : Nat} (hk : k < f.size) :
    Dom.mem [(f.entry, 4 * f.size)] (f.pcOf k) := by
  obtain ⟨-, -, -, -, -, -, -, -, hsz⟩ := structOk_spec hst
  have e : (f.pcOf k - f.entry).toNat = 4 * k := by
    unfold Fn.pcOf
    rw [show f.entry + BitVec.ofNat 64 (4 * k) - f.entry = BitVec.ofNat 64 (4 * k) by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, e]
  omega

/-- A point of the function, its valuation, and the state there. -/
def At (f : Fn) (E : Env) (a : Nat × Val) (s : Arm64.State) : Prop :=
  a.1 < f.size ∧ s.pc = f.pcOf a.1 ∧ ∃ S, f.tyAt a.1 = some S ∧ Holds f E S s a.2

def Fn.rk (f : Fn) (a : Nat × Val) : Nat × Nat × Nat := Core.rank f.spans f.size a.1 a.2

theorem step_det {c : Code} {P : Perm} {s s' : Arm64.State} {i : Arm64.Instr}
    (hi : instrAt c s.pc = some i) (h : Step c P s s') : s' = exec i s := by
  cases h with
  | exec _ hi' _ _ => rw [hi] at hi'; cases hi'; rfl

/-- One point: its instruction steps to the return, or to a point of smaller rank. -/
theorem point_sound {f : Fn} {c : Code} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (he : Entry [(f.entry, 4 * f.size)] f.entry s0)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem) (a : Nat × Val) (s : Arm64.State)
    (hat : At f (f.env T ιp F s0) a s) :
    Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) [(f.entry, 4 * f.size)]
      (fun s' => (¬ InD [(f.entry, 4 * f.size)] s' ∧ ((Sig.spec f.sig T).Done (ιp, F) s0 s' ∧
          Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem s'.mem)) ∨
        ∃ a', At f (f.env T ιp F s0) a' s' ∧ Core.RankLt (f.rk a') (f.rk a)) s := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  have hE := env_caps hst hpre
  have hι : ∀ y ∈ f.sig.params, ι y = ιp y := fun y hy => by
    rw [h.prot y (param_protected hy)]; exact entryVal_param hn ιp s0 hy
  have C : RuleCtx f (f.env T ιp F s0) ((Sig.spec f.sig T).perm (ιp, F) s0) s ι := by
    refine ⟨hst, hE, perm_caps hst hι, fun x hx => h.mem.rd x (hmap.1 x hx), perm_caps_w hst hι,
      fun x hx => h.mem.wr x (hmap.2 x hx), fun x hx => ?_, hpre.2.2.2.2.2,
      fun x hx => ⟨_, by simp [Spec.perm, Sig.spec]; exact .inr rfl, hx⟩, caps_stack hst hpre hι,
      fun _ h => h⟩
    have hm : (Reg.sp, x) ∈ f.regVar := by unfold Fn.spVar at hx; exact lookup_mem hx
    rw [h.prot x (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
    exact entryVal_reg hn ιp s0 hm
  have hd : InD [(f.entry, 4 * f.size)] s := by unfold InD; rw [hpc]; exact pcOf_mem hst hk
  have hi0 := hck k hk
  unfold Fn.instr at hi0
  rw [hS] at hi0
  cases hi : instrAt c (f.pcOf k) with
  | none => rw [hi] at hi0; cases hi0
  | some i =>
    rw [hi] at hi0
    simp only at hi0
    have hi' : instrAt c s.pc = some i := by rw [hpc]; exact hi
    unfold Fn.ruleAt at hi0
    split at hi0
    · -- the return
      have hr := ret_sound hst he hpre h hi0
      refine Core.Reach.one hd ⟨_, .exec h.run hi' trivial (by rw [exec_ret]; exact h.run)⟩ ?_
      intro s' hst'
      rw [step_det hi' hst']
      exact .inl ⟨hr.1, hr.2, ret_frame h⟩
    · cases hsu : f.succs k S i with
      | none => rw [hsu] at hi0; cases hi0
      | some outs =>
        rw [hsu] at hi0
        simp only [List.all_eq_true] at hi0
        obtain ⟨hok, hrun, p, hp, hpc', ι', h', hlow⟩ := succs_sound C h hpc hsu
        refine Core.Reach.one hd ⟨_, .exec h.run hi' hok hrun⟩ ?_
        intro s' hst'
        rw [step_det hi' hst']
        obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h' (hi0 p hp)
        obtain ⟨hk', h'', hfwd, hback⟩ := edgeOk_sound hs hE h' hok'
        have hm := spans_meas hst hlow
        refine .inr ⟨(p.1, IExpr.upd ι' θ), ⟨hk', hpc', S'', hS'', h''⟩, ?_⟩
        apply Core.rank_lt (spans_apart hst) hk hk'
        · intro hlt K hK hin hin'
          rw [hfwd k rfl hlt K hK hin hin', hm K hK]
        · intro hle
          obtain ⟨K, hK, hh, hin, h0, hlt⟩ := hback k rfl hle
          exact ⟨K, hK, hh, hin, by rw [← hm K hK]; exact h0, by rw [← hm K hK]; exact hlt⟩

/-- **Soundness of the AArch64 checker**, with the memory frame: an accepted function meets its
    signature, for every meaning of tokens, on its own code, and leaves the bytes it may not
    write as they were (`MeetsF`, what a caller assumes of it). -/
theorem Fn.check_soundF (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true) :
    MeetsF c [(f.entry, 4 * f.size)] f.entry T f.sig := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, hinstr⟩ := h
  obtain ⟨hs, -⟩ := structOk_spec hst
  intro ⟨ιp, F⟩ s0 he hpre hmap
  have hE := env_caps hst hpre
  have h0 := init_holds hst he hpre
  obtain ⟨S0, θ, hS0, hok⟩ := edge_sound hs hE h0 hentry
  obtain ⟨hk0, h1, -, -⟩ := edgeOk_sound hs hE h0 hok
  have hat : At f (f.env T ιp F s0) (0, IExpr.upd (f.entryVal ιp s0) θ) s0 :=
    ⟨hk0, by simp [Fn.pcOf, he.pc], S0, hS0, h1⟩
  exact Core.Reach.wf (InvImage.wf f.rk Core.rankLt_wf)
    (fun a s => At f (f.env T ιp F s0) a s)
    (point_sound hst hinstr he hpre hmap) _ s0 hat

/-- **Soundness of the AArch64 checker**: an accepted function meets its signature, for every
    meaning of tokens, on its own code. -/
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true) :
    Meets c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  (f.check_soundF c T h).meets

end NoCompiler.A64
