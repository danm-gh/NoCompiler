import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Svc
import NoCompiler.Core.Driver

/-
**Soundness of the AArch64 checker**: a function the checker accepts meets its signature on the
code image it was checked against (`A64.Meets`, total: it terminates, never faults, touches only
what the signature allows, and returns as AAPCS64 and the signature say).

The run is by `Core.Reach.wf` on the rank of `Core.Rank` (loops as disjoint intervals with their
measures): every point steps to the return or to a point of smaller rank.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-- An instruction of the extension layer lands at its successor (`Fn.extSuccs`). -/
theorem ext_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) (e : Ext.Instr) :
    ∃ p ∈ Fn.extSuccs k S e, (Ext.exec e s).pc = f.pcOf p.1 ∧ Holds f E p.2 (Ext.exec e s) ι := by
  cases e with
  | dot d =>
    refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩
    · show (Ext.Dot.exec d s).pc = _
      simp only [Ext.Dot.exec, State.advancePC, State.writeVReg128]; rw [hpc, pcOf_succ]
    · exact (h.writeVRegM d.rd _).advancePC

theorem spans_before {f : Fn} (hst : f.structOk = true) : f.spans.Pairwise Core.Span.Before := by
  obtain ⟨-, -, -, -, -, -, hpw, -⟩ := structOk_spec hst
  unfold Fn.spans
  exact List.pairwise_map.2 (hpw.imp fun h => by simpa [Core.Span.Before] using h)

theorem spans_meas {f : Fn} (hst : f.structOk = true) {ι ι' : Val}
    (h : ∀ x < f.fresh, ι' x = ι x) : ∀ K ∈ f.spans, K.meas ι' = K.meas ι := by
  obtain ⟨-, -, -, -, -, hl, -⟩ := structOk_spec hst
  intro K hK
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
  exact IExpr.eval_congr _ (fun x hx => h x ((hl L hL).2.2 x hx))

theorem pcOf_mem {f : Fn} (hst : f.structOk = true) {k : Nat} (hk : k < f.size) :
    Shared.Dom.mem [(f.entry, 4 * f.size)] (f.pcOf k) := by
  obtain ⟨-, -, -, -, -, -, -, -, hsz⟩ := structOk_spec hst
  have e : (f.pcOf k - f.entry).toNat = 4 * k := by
    unfold Fn.pcOf
    rw [show f.entry + BitVec.ofNat 64 (4 * k) - f.entry = BitVec.ofNat 64 (4 * k) by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, e]
  omega

/-- A point of the function, its valuation, and the state there. -/
def At (f : Fn) (E : Env) (a : Nat × Val) (s : Arm64.State) : Prop :=
  a.1 < f.size ∧ s.pc = f.pcOf a.1 ∧ ∃ S, f.tyAt a.1 = some S ∧ Holds f E S s a.2

def Fn.rk (f : Fn) (a : Nat × Val) : List Nat := Core.rank f.spans f.size (f.pos a.1) a.2


/-- Each protected parameter retains its caller-provided value at a checked point. -/
theorem params_eq_of_holds {f : Fn} {T : TokEnv} {ιp ι : Val} {F : TokFp}
    {s0 s : Arm64.State} {S : Ty} (hst : f.structOk = true)
    (h : Holds f (f.env T ιp F s0) S s ι) :
    ∀ y ∈ f.sig.params, ι y = ιp y := by
  obtain ⟨-, -, hn, -⟩ := structOk_spec hst
  intro y hy
  rw [h.prot y (param_protected hy)]
  exact entryVal_param hn ιp s0 hy

/-- Build the rule context from the entry obligations and the current point. -/
theorem ruleCtx_of_entry {f : Fn} {T : TokEnv} {ιp ι : Val} {F : TokFp}
    {s0 s : Arm64.State} {S : Ty} (hst : f.structOk = true)
    (hpre : Sig.Pre f.sig T ιp F s0) (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (h : Holds f (f.env T ιp F s0) S s ι) :
    RuleCtx f (f.env T ιp F s0) ((Sig.spec f.sig T).perm (ιp, F) s0) s ι := by
  obtain ⟨-, -, hn, -⟩ := structOk_spec hst
  have hE := env_caps hst hpre
  have hι := params_eq_of_holds hst h
  refine ⟨hst, hE, perm_caps hst hι, fun x hx => h.mem.rd x (hmap.1 x hx), perm_caps_w hst hι,
    fun x hx => h.mem.wr x (hmap.2 x hx), fun x hx => ?_, fun p hp => ?_, hpre.2.2.2.2.2,
    fun x hx => ⟨_, by simp [Spec.perm, Sig.spec]; exact .inr rfl, hx⟩, caps_stack hst hpre hι,
    fun _ h => h, fun _ => ⟨id, id⟩⟩
  · have hm : (Reg.sp, x) ∈ f.regVar := by unfold Fn.spVar at hx; exact lookup_mem hx
    rw [h.prot x (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩)))]
    exact entryVal_reg hn ιp s0 hm
  · rw [h.prot p.2 (List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩))]
    exact entryVal_v hn ιp s0 hp

/-- Soundness of an ordinary instruction and its successor, with rank descent for total code. -/
theorem checked_point_succ {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State}
    {ι : Val} {k : Nat} {i : Arm64.Instr} (C : RuleCtx f E P s ι) (h : Holds f E S s ι)
    (hk : k < f.size) (hpc : s.pc = f.pcOf k) (hc : f.succsOk k S i = true) :
    ∃ a', InstrOk P i s ∧ (exec i s).status = .Running ∧ At f E a' (exec i s) ∧
      (f.sig.isPartial = false → Core.RankLt (f.rk a') (f.rk (k, ι))) := by
  unfold Fn.succsOk at hc
  obtain ⟨hscalar, hc⟩ := Bool.and_eq_true_iff.mp hc
  cases hs : f.succs k S i with
  | none => rw [hs] at hc; cases hc
  | some outs =>
    rw [hs] at hc
    obtain ⟨hok, hrun, p, hp, hpc', ι', h', hlow⟩ := checkedSuccs_sound C h hpc hs hscalar
    have sigOk := C.sigOk
    obtain ⟨S'', θ, hS'', hedge⟩ := edge_sound sigOk C.caps h' (List.all_eq_true.mp hc p hp)
    obtain ⟨hk', h'', hfwd, hback⟩ := edgeOk_sound sigOk C.caps h' hedge
    refine ⟨(p.1, IExpr.upd ι' θ), hok, hrun, ⟨hk', hpc', S'', hS'', h''⟩, ?_⟩
    intro hnp
    have hm := spans_meas C.struct hlow
    apply Core.rank_lt (spans_before C.struct) (pos_lt C.struct hk) (pos_lt C.struct hk')
    · intro K hK hin hin' hlt
      rw [hfwd k rfl K hK hin hin' hlt, hm K hK]
    · intro hle
      obtain ⟨K, hK, hh, hin, h0, hlt⟩ := hback hnp k rfl hle
      exact ⟨K, hK, hh, hin, by rw [← hm K hK]; exact h0, by rw [← hm K hK]; exact hlt⟩

/-- One point: its instruction steps to the return, or to a point of smaller rank. -/
theorem point_sound {f : Fn} {c : Code} {D : Dom} (hnp : f.sig.isPartial = false)
    (hst : f.structOk = true)
    (hD : Shared.Dom.sub [(f.entry, 4 * f.size)] D)
    (hck : ∀ k < f.size, f.instr c k = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (he : Entry D f.entry s0) (hcall : f.CalleesOk c D T)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (hprot : Protected c ((Sig.spec f.sig T).perm (ιp, F) s0)) (a : Nat × Val) (s : Arm64.State)
    (hat : At f (f.env T ιp F s0) a s) :
    Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) D
      (fun s' => (¬ InD D s' ∧ ((Sig.spec f.sig T).Done (ιp, F) s0 s' ∧
          Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem s'.mem)) ∨
        ∃ a', At f (f.env T ιp F s0) a' s' ∧ Core.RankLt (f.rk a') (f.rk a)) s := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  have hs := (structOk_spec hst).1
  have C := ruleCtx_of_entry hst hpre hmap h
  have hE := C.caps
  have hι := params_eq_of_holds hst h
  have hd : InD D s := ⟨by rw [hpc]; exact hD _ (pcOf_mem hst hk), h.run⟩
  have hi0 := hck k hk
  unfold Fn.instr at hi0
  rw [hS] at hi0
  cases hi : instrAt c (f.pcOf k) with
  | none =>
    -- an instruction of the extension layer
    rw [hi] at hi0
    simp only at hi0
    cases hx : extAt c (f.pcOf k) with
    | none => rw [hx] at hi0; cases hi0
    | some e =>
    rw [hx] at hi0
    unfold Fn.extRule at hi0
    obtain ⟨hcheck, hi0⟩ := Bool.and_eq_true_iff.mp hi0
    simp only [List.all_eq_true] at hi0
    have hx' : extAt c s.pc = some e := by rw [hpc]; exact hx
    obtain ⟨p, hp, hpc', h'⟩ := ext_sound h hpc e
    obtain ⟨hok, hrun'⟩ := Lower.checkExtTransfer_sound h.run ((Sig.spec f.sig T).perm (ιp, F) s0) hcheck
    refine Core.Reach.one hd ⟨_, .ext h.run hx' hok hrun'⟩ ?_
    intro s' hst'
    rw [(Step.extension hx' hst').1]
    obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h' (hi0 p hp)
    obtain ⟨hk', h'', hfwd, hback⟩ := edgeOk_sound hs hE h' hok'
    refine .inr ⟨(p.1, IExpr.upd ι θ), ⟨hk', hpc', S'', hS'', h''⟩, ?_⟩
    apply Core.rank_lt (spans_before hst) (pos_lt hst hk) (pos_lt hst hk')
    · intro K hK hin hin' hlt
      rw [hfwd k rfl K hK hin hin' hlt]
    · intro hle
      obtain ⟨K, hK, hh, hin, h0, hlt⟩ := hback hnp k rfl hle
      exact ⟨K, hK, hh, hin, h0, hlt⟩
  | some i =>
    rw [hi] at hi0
    simp only at hi0
    have hi' : instrAt c s.pc = some i := by rw [hpc]; exact hi
    -- an instruction with successors in the function
    have hdef : ∀ i, instrAt c s.pc = some i → f.succsOk k S i = true →
        Reach c ((Sig.spec f.sig T).perm (ιp, F) s0) D
          (fun s' => (¬ InD D s' ∧ ((Sig.spec f.sig T).Done (ιp, F) s0 s' ∧
              Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem s'.mem)) ∨
            ∃ a', At f (f.env T ιp F s0) a' s' ∧ Core.RankLt (f.rk a') (f.rk (k, ι))) s := by
      intro i hi' hi0
      obtain ⟨a', hok, hrun, hat', hrank⟩ := checked_point_succ C h hk hpc hi0
      refine Core.Reach.one hd ⟨_, .exec h.run hi' hok hrun⟩ ?_
      intro s' hst'
      rw [step_det hi' hok hst']
      exact .inr ⟨a', hat', hrank hnp⟩
    unfold Fn.ruleAt at hi0
    have hi0 := (Bool.and_eq_true_iff.mp hi0).2
    split at hi0
    · -- the return
      have hr := ret_sound hst he hpre h hi0
      obtain ⟨hret, hretExec⟩ := Lower.checkIndirect_sound h.run ((Sig.spec f.sig T).perm (ιp, F) s0)
        (Lower.checkIndirect_ret (.gpr 30#5) s.pc)
      refine Core.Reach.one hd ⟨_, .exec h.run hi' hret (by rw [hretExec]; exact h.run)⟩ ?_
      intro s' hst'
      rw [step_det hi' hret hst']
      exact .inl ⟨hr.1, hr.2, ret_frame h⟩
    · -- a call
      rename_i off
      obtain ⟨S', hedge, hrun⟩ := call_sound hnp C h hpc (caps_sep hst hpre hι) he.sp hcall hprot hi' hd hi0
      refine Core.Reach.mono (fun s2 hs2 => ?_) hrun
      rcases hs2 with ⟨hpc2, ι2, h2, hlow⟩ | ⟨hex, hm2⟩
      rotate_left
      · exact .inl ⟨hex.not_inD, .inr hex, hm2.frame, hm2.mono.1, hm2.mono.2⟩
      obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h2 hedge
      obtain ⟨hk', h'', hfwd, hback⟩ := edgeOk_sound hs hE h2 hok'
      have hm := spans_meas hst hlow
      refine .inr ⟨(k + 1, IExpr.upd ι2 θ), ⟨hk', hpc2, S'', hS'', h''⟩, ?_⟩
      apply Core.rank_lt (spans_before hst) (pos_lt hst hk) (pos_lt hst hk')
      · intro K hK hin hin' hlt
        rw [hfwd k rfl K hK hin hin' hlt, hm K hK]
      · intro hle
        obtain ⟨K, hK, hh, hin, h0, hlt⟩ := hback hnp k rfl hle
        exact ⟨K, hK, hh, hin, by rw [← hm K hK]; exact h0, by rw [← hm K hK]; exact hlt⟩
    · -- a register call
      rename_i rn
      obtain ⟨g, S', Dg, a, t, _, _, hgp, hedge, hstep, hrun⟩ :=
        blr_parts C h hpc (caps_sep hst hpre hι) he.sp hcall hi' hi0
      have hg : g.isPartial = false := by rw [hnp] at hgp; simpa using hgp
      refine Core.Reach.mono (fun s2 hs2 => ?_)
        (hrun.afterStep hprot hg hd hstep (fun _ hs' => step_det hi' trivial hs'))
      rcases hs2 with ⟨hpc2, ι2, h2, hlow⟩ | ⟨hex, hm2⟩
      rotate_left
      · exact .inl ⟨hex.not_inD, .inr hex, hm2.frame, hm2.mono.1, hm2.mono.2⟩
      obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h2 hedge
      obtain ⟨hk', h'', hfwd, hback⟩ := edgeOk_sound hs hE h2 hok'
      have hm := spans_meas hst hlow
      refine .inr ⟨(k + 1, IExpr.upd ι2 θ), ⟨hk', hpc2, S'', hS'', h''⟩, ?_⟩
      apply Core.rank_lt (spans_before hst) (pos_lt hst hk) (pos_lt hst hk')
      · intro K hK hin hin' hlt
        rw [hfwd k rfl K hK hin hin' hlt, hm K hK]
      · intro hle
        obtain ⟨K, hK, hh, hin, h0, hlt⟩ := hback hnp k rfl hle
        exact ⟨K, hK, hh, hin, by rw [← hm K hK]; exact h0, by rw [← hm K hK]; exact hlt⟩
    · split at hi0
      · -- a tail call
        exact Core.Reach.mono (fun _ h => .inl h)
          (tail_sound hnp hst he hpre C h hpc (caps_sep hst hpre hι) hcall hprot hi' hd hi0)
      · exact hdef _ hi' hi0
    · -- a system call
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi0
      obtain ⟨rfl, hsvc⟩ := hi0
      obtain ⟨hex, hall⟩ := svc_sound C h hpc hi' hsvc
      refine Core.Reach.one hd hex (fun s' hs' => ?_)
      rcases hall s' hs' with ⟨hx, hm2⟩ | ⟨S', ι2, hedge, hpc2, h2, hlow⟩
      · exact .inl ⟨hx.not_inD, .inr hx, hm2.frame, hm2.mono.1, hm2.mono.2⟩
      obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h2 hedge
      obtain ⟨hk', h'', hfwd, hback⟩ := edgeOk_sound hs hE h2 hok'
      have hm := spans_meas hst hlow
      refine .inr ⟨(k + 1, IExpr.upd ι2 θ), ⟨hk', hpc2, S'', hS'', h''⟩, ?_⟩
      apply Core.rank_lt (spans_before hst) (pos_lt hst hk) (pos_lt hst hk')
      · intro K hK hin hin' hlt
        rw [hfwd k rfl K hK hin hin' hlt, hm K hK]
      · intro hle
        obtain ⟨K, hK, hh, hin, h0, hlt⟩ := hback hnp k rfl hle
        exact ⟨K, hK, hh, hin, by rw [← hm K hK]; exact h0, by rw [← hm K hK]; exact hlt⟩
    · exact hdef _ hi' hi0

/-- One point of a `partial` function: its instruction steps, and from every successor every
    prefix of the run reaches the return or another point. -/
theorem pointP_sound {f : Fn} {c : Code} {D : Dom} (hst : f.structOk = true)
    (hD : Shared.Dom.sub [(f.entry, 4 * f.size)] D)
    (hck : ∀ k < f.size, f.instr c k = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (he : Entry D f.entry s0) (hcall : f.CalleesOk c D T)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (hprot : Protected c ((Sig.spec f.sig T).perm (ιp, F) s0)) (a : Nat × Val) (s : Arm64.State)
    (hat : At f (f.env T ιp F s0) a s) :
    InD D s ∧ (∃ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s') ∧
      ∀ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s' → ∀ m,
        ReachP c ((Sig.spec f.sig T).perm (ιp, F) s0) D
          (fun s' => (¬ InD D s' ∧ ((Sig.spec f.sig T).Done (ιp, F) s0 s' ∧
              Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem s'.mem)) ∨
            ∃ a', At f (f.env T ιp F s0) a' s') m s' := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  have hs := (structOk_spec hst).1
  have C := ruleCtx_of_entry hst hpre hmap h
  have hE := C.caps
  have hι := params_eq_of_holds hst h
  have hd : InD D s := ⟨by rw [hpc]; exact hD _ (pcOf_mem hst hk), h.run⟩
  have hi0 := hck k hk
  unfold Fn.instr at hi0
  rw [hS] at hi0
  cases hi : instrAt c (f.pcOf k) with
  | none =>
    -- an instruction of the extension layer
    rw [hi] at hi0
    simp only at hi0
    cases hx : extAt c (f.pcOf k) with
    | none => rw [hx] at hi0; cases hi0
    | some e =>
    rw [hx] at hi0
    unfold Fn.extRule at hi0
    obtain ⟨hcheck, hi0⟩ := Bool.and_eq_true_iff.mp hi0
    simp only [List.all_eq_true] at hi0
    have hx' : extAt c s.pc = some e := by rw [hpc]; exact hx
    obtain ⟨p, hp, hpc', h'⟩ := ext_sound h hpc e
    obtain ⟨hok, hrun'⟩ := Lower.checkExtTransfer_sound h.run ((Sig.spec f.sig T).perm (ιp, F) s0) hcheck
    refine ⟨hd, ⟨_, .ext h.run hx' hok hrun'⟩, fun s' hst' => ?_⟩
    rw [(Step.extension hx' hst').1]
    obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h' (hi0 p hp)
    obtain ⟨hk', h'', -, -⟩ := edgeOk_sound hs hE h' hok'
    exact Core.ReachP.of_done (.inr ⟨(p.1, IExpr.upd ι θ), ⟨hk', hpc', S'', hS'', h''⟩⟩)
  | some i =>
    rw [hi] at hi0
    simp only at hi0
    have hi' : instrAt c s.pc = some i := by rw [hpc]; exact hi
    -- an instruction with successors in the function
    have hdef : ∀ i, instrAt c s.pc = some i → f.succsOk k S i = true →
        InD D s ∧ (∃ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s') ∧
          ∀ s', Step c ((Sig.spec f.sig T).perm (ιp, F) s0) s s' → ∀ m,
            ReachP c ((Sig.spec f.sig T).perm (ιp, F) s0) D
              (fun s' => (¬ InD D s' ∧ ((Sig.spec f.sig T).Done (ιp, F) s0 s' ∧
                  Frame ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem s'.mem)) ∨
                ∃ a', At f (f.env T ιp F s0) a' s') m s' := by
      intro i hi' hi0
      obtain ⟨a', hok, hrun, hat', _⟩ := checked_point_succ C h hk hpc hi0
      refine ⟨hd, ⟨_, .exec h.run hi' hok hrun⟩, fun s' hst' => ?_⟩
      rw [step_det hi' hok hst']
      exact Core.ReachP.of_done (.inr ⟨a', hat'⟩)
    unfold Fn.ruleAt at hi0
    have hi0 := (Bool.and_eq_true_iff.mp hi0).2
    split at hi0
    · -- the return
      have hr := ret_sound hst he hpre h hi0
      obtain ⟨hret, hretExec⟩ := Lower.checkIndirect_sound h.run ((Sig.spec f.sig T).perm (ιp, F) s0)
        (Lower.checkIndirect_ret (.gpr 30#5) s.pc)
      refine ⟨hd, ⟨_, .exec h.run hi' hret (by rw [hretExec]; exact h.run)⟩, fun s' hst' => ?_⟩
      rw [step_det hi' hret hst']
      exact Core.ReachP.of_done (.inl ⟨hr.1, hr.2, ret_frame h⟩)
    · -- a call
      rename_i off
      obtain ⟨g, S', Dg, a, -, -, -, hedge, hstep, hrun⟩ :=
        call_parts C h hpc (caps_sep hst hpre hι) he.sp hcall hi' hi0
      refine ⟨hd, ⟨_, hstep⟩, fun s' hs' m => ?_⟩
      rw [step_det hi' trivial hs']
      refine Core.ReachP.mono (fun s2 hs2 => ?_) (hrun.reachP hprot m)
      rcases hs2 with ⟨hpc2, ι2, h2, _⟩ | ⟨hex, hm2⟩
      rotate_left
      · exact .inl ⟨hex.not_inD, .inr hex, hm2.frame, hm2.mono.1, hm2.mono.2⟩
      obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h2 hedge
      obtain ⟨hk', h'', -, -⟩ := edgeOk_sound hs hE h2 hok'
      exact .inr ⟨(k + 1, IExpr.upd ι2 θ), ⟨hk', hpc2, S'', hS'', h''⟩⟩
    · -- a register call
      rename_i rn
      obtain ⟨g, S', Dg, a, t, -, -, -, hedge, hstep, hrun⟩ :=
        blr_parts C h hpc (caps_sep hst hpre hι) he.sp hcall hi' hi0
      refine ⟨hd, ⟨_, hstep⟩, fun s' hs' m => ?_⟩
      rw [step_det hi' trivial hs']
      refine Core.ReachP.mono (fun s2 hs2 => ?_) (hrun.reachP hprot m)
      rcases hs2 with ⟨hpc2, ι2, h2, _⟩ | ⟨hex, hm2⟩
      rotate_left
      · exact .inl ⟨hex.not_inD, .inr hex, hm2.frame, hm2.mono.1, hm2.mono.2⟩
      obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h2 hedge
      obtain ⟨hk', h'', -, -⟩ := edgeOk_sound hs hE h2 hok'
      exact .inr ⟨(k + 1, IExpr.upd ι2 θ), ⟨hk', hpc2, S'', hS'', h''⟩⟩
    · split at hi0
      · -- a tail call
        obtain ⟨g, Dg, a, -, -, -, hstep, hrun⟩ :=
          tail_parts hst he hpre C h hpc (caps_sep hst hpre hι) hcall hi' hi0
        refine ⟨hd, ⟨_, hstep⟩, fun s' hs' m => ?_⟩
        rw [step_det hi' trivial hs']
        exact Core.ReachP.mono (fun _ h => .inl h) (hrun.reachP hprot m)
      · exact hdef _ hi' hi0
    · -- a system call
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi0
      obtain ⟨rfl, hsvc⟩ := hi0
      obtain ⟨hex, hall⟩ := svc_sound C h hpc hi' hsvc
      refine ⟨hd, hex, fun s' hs' => ?_⟩
      rcases hall s' hs' with ⟨hx, hm2⟩ | ⟨S', ι2, hedge, hpc2, h2, -⟩
      · exact Core.ReachP.of_done (.inl ⟨hx.not_inD, .inr hx, hm2.frame, hm2.mono.1, hm2.mono.2⟩)
      obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h2 hedge
      obtain ⟨hk', h'', -, -⟩ := edgeOk_sound hs hE h2 hok'
      exact Core.ReachP.of_done (.inr ⟨(k + 1, IExpr.upd ι2 θ), ⟨hk', hpc2, S'', hS'', h''⟩⟩)
    · exact hdef _ hi' hi0

/-- The checked entry edge establishes the initial point witness. -/
theorem at_entry_of_edge {f : Fn} {D : Dom} {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hst : f.structOk = true) (hentry : f.edge none f.initTy 0 = true)
    (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0) :
    ∃ a, At f (f.env T ιp F s0) a s0 := by
  obtain ⟨hs, -⟩ := structOk_spec hst
  have hE := env_caps hst hpre
  have h0 := init_holds hst he hpre
  obtain ⟨S0, θ, hS0, hok⟩ := edge_sound hs hE h0 hentry
  obtain ⟨hk0, h1, -, -⟩ := edgeOk_sound hs hE h0 hok
  exact ⟨(0, IExpr.upd (f.entryVal ιp s0) θ), hk0, by simp [Fn.pcOf, he.pc], S0, hS0, h1⟩

/-- **Soundness of the AArch64 checker**, with calls: an accepted function meets its signature
    with the memory frame (`MeetsF`, what its callers assume of it), for every meaning of
    tokens, on any domain `D` that holds its code, given its callees meet theirs on domains
    inside `D` that miss its code. -/
theorem Fn.check_soundIn (f : Fn) (c : Code) (T : TokEnv) {D : Dom}
    (hp : f.sig.isPartial = false)
    (hD : Shared.Dom.sub [(f.entry, 4 * f.size)] D) (hcall : f.CalleesOk c D T)
    (h : f.check c = true) : MeetsF c D f.entry T f.sig := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, hinstr⟩ := h
  intro ⟨ιp, F⟩ s0 he hpre hmap hprot
  obtain ⟨a, hat⟩ := at_entry_of_edge hst hentry he hpre
  exact Core.Reach.points f.rk (fun a s => At f (f.env T ιp F s0) a s)
    (point_sound hp hst hD hinstr he hcall hpre hmap hprot) a s0 hat

/-- **Soundness of the AArch64 checker** for a function checked as `partial` (its loops need no
    measure): it meets its signature with the frame, without termination (`MeetsFP`). -/
theorem Fn.check_soundP (f : Fn) (c : Code) (T : TokEnv) {D : Dom}
    (hD : Shared.Dom.sub [(f.entry, 4 * f.size)] D) (hcall : f.CalleesOk c D T)
    (h : f.check c = true) : MeetsFP c D f.entry T f.sig := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, hinstr⟩ := h
  intro ⟨ιp, F⟩ s0 he hpre hmap hprot
  obtain ⟨a, hat⟩ := at_entry_of_edge hst hentry he hpre
  intro n
  exact Core.ReachP.points (fun a s => At f (f.env T ιp F s0) a s)
    (pointP_sound hst hD hinstr he hcall hpre hmap hprot) n a s0 hat

/-- **Soundness of the AArch64 checker**: an accepted function meets what its signature
    promises (`MeetsFA`: `MeetsFP` for a `partial` one, `MeetsF` otherwise). -/
theorem Fn.check_soundA (f : Fn) (c : Code) (T : TokEnv) {D : Dom}
    (hD : Shared.Dom.sub [(f.entry, 4 * f.size)] D) (hcall : f.CalleesOk c D T)
    (h : f.check c = true) : MeetsFA c D f.entry T f.sig := by
  unfold MeetsFA
  split
  · exact f.check_soundP c T hD hcall h
  · rename_i hp
    exact f.check_soundIn c T (by simpa using hp) hD hcall h

/-- **Soundness of the AArch64 checker**, with the memory frame, for a function without calls:
    it meets its signature on its own code. -/
theorem Fn.check_soundF (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hn : f.callees = [] := by rfl) (hp : f.sig.isPartial = false := by rfl) :
    MeetsF c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  f.check_soundIn c T hp (fun _ h => h) (fun p hp => by rw [hn] at hp; cases hp) h

/-- `check_soundP` for a function without calls, on its own code. -/
theorem Fn.check_soundP0 (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hn : f.callees = [] := by rfl) : MeetsFP c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  f.check_soundP c T (fun _ h => h) (fun p hp => by rw [hn] at hp; cases hp) h

/-- **Soundness of the AArch64 checker**: an accepted function without calls meets its
    signature, for every meaning of tokens, on its own code. -/
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hn : f.callees = [] := by rfl) (hp : f.sig.isPartial = false := by rfl) :
    Meets c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  (f.check_soundF c T h hn hp).meets

end NoCompiler.A64
