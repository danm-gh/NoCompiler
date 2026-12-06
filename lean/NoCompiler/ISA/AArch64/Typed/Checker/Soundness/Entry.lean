import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Succs

/-
The entry: the valuation that gives the kept registers' variables their entry values, the
entry type's invariant, and the context every rule runs in (capabilities allowed and mapped).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-- The low half of vector register `i` (by number) in `s`. -/
def vlow (s : Arm64.State) (i : Nat) : Word := (s.vregs.read (BitVec.ofNat 5 i)).truncate 64

/-- The entry valuation: each kept register's variable is the register's entry value, each saved
    vector register's variable its entry low half, every other variable as the signature's
    valuation `ιp` has it. -/
def Fn.entryVal (f : Fn) (ιp : Val) (s0 : Arm64.State) : Val := fun x =>
  match f.regVar.find? (·.2 == x) with
  | some p => (reg s0 p.1).toNat
  | none => match f.vVar.find? (·.2 == x) with
    | some p => (vlow s0 p.1).toNat
    | none => ιp x

theorem find_snd {α : Type} {l : List (α × Var)} (hn : (l.map (·.2)).Nodup) {p : α × Var}
    (hp : p ∈ l) : l.find? (·.2 == p.2) = some p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have hne : (q.2 == p.2) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hn.1 ⟨p, hp, e.symm⟩
      simp [List.find?_cons, hne, ih hn.2 hp]

theorem find_snd_none {α : Type} {l : List (α × Var)} {x : Var} (hx : x ∉ l.map (·.2)) :
    l.find? (·.2 == x) = none := by
  rw [List.find?_eq_none]
  intro p hp e
  exact hx (List.mem_map.2 ⟨p, hp, by simpa using e⟩)

theorem regVar_nodup {f : Fn} (h : f.protectedVars.Nodup) : (f.regVar.map (·.2)).Nodup :=
  (List.nodup_append.1 (List.nodup_append.1 h).1).2.1

theorem vVar_nodup {f : Fn} (h : f.protectedVars.Nodup) : (f.vVar.map (·.2)).Nodup :=
  (List.nodup_append.1 h).2.1

theorem entryVal_reg {f : Fn} (hn : f.protectedVars.Nodup) (ιp : Val) (s0 : Arm64.State)
    {p : Reg × Var} (hp : p ∈ f.regVar) : f.entryVal ιp s0 p.2 = (reg s0 p.1).toNat := by
  simp [Fn.entryVal, find_snd (regVar_nodup hn) hp]

theorem entryVal_v {f : Fn} (hn : f.protectedVars.Nodup) (ιp : Val) (s0 : Arm64.State)
    {p : Nat × Var} (hp : p ∈ f.vVar) : f.entryVal ιp s0 p.2 = (vlow s0 p.1).toNat := by
  have : p.2 ∉ f.regVar.map (·.2) := fun hm =>
    (List.nodup_append.1 hn).2.2 _ (List.mem_append_right _ hm) _ (List.mem_map.2 ⟨p, hp, rfl⟩) rfl
  simp [Fn.entryVal, find_snd_none this, find_snd (vVar_nodup hn) hp]

theorem entryVal_param {f : Fn} (hn : f.protectedVars.Nodup) (ιp : Val) (s0 : Arm64.State)
    {x : Var} (hx : x ∈ f.sig.params) : f.entryVal ιp s0 x = ιp x := by
  have hn1 := (List.nodup_append.1 hn).1
  have : x ∉ f.regVar.map (·.2) := fun hm =>
    (List.nodup_append.1 hn1).2.2 x hx x hm rfl
  have hv : x ∉ f.vVar.map (·.2) := fun hm =>
    (List.nodup_append.1 hn).2.2 x (List.mem_append_left _ hx) x hm rfl
  simp [Fn.entryVal, find_snd_none this, find_snd_none hv]

/-- The entry state, as an `Env`. -/
def Fn.env (f : Fn) (T : TokEnv) (ιp : Val) (F : TokFp) (s0 : Arm64.State) : Env :=
  ⟨T, F, s0, f.entryVal ιp s0, (Sig.spec f.sig T).perm (ιp, F) s0⟩

theorem eval_params {f : Fn} {ι ι' : Val} {e : IExpr} (hv : ∀ y ∈ e.vars, y ∈ f.sig.params)
    (h : ∀ y ∈ f.sig.params, ι y = ι' y) : e.eval ι = e.eval ι' :=
  IExpr.eval_congr e (fun y hy => h y (hv y hy))

theorem env_caps {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0) : (f.env T ιp F s0).CapsOk f := by
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  have := sigOk_spec hs
  intro c hc
  have hv := hpre.2.2.1 c.cap (caps_mem c hc)
  exact ((cap_congr (fun y hy => (entryVal_param hn ιp s0 (capVars_params hs c hc y hy)).symm)).2 _).1 hv

/-- The entry's own capabilities (tokens borrowed, heap units taken) as `OwnOk` says, under the
    entry footprints. -/
theorem init_own {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0) :
    OwnOk f (f.env T ιp F s0) f.ownInit s0.mem (f.entryVal ιp s0) F := by
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  obtain ⟨ht, -, hb, -⟩ := sigOk_spec hs
  have hcv : ∀ c ∈ f.sig.entryCaps, ∀ y ∈ capVars c, f.entryVal ιp s0 y = ιp y :=
    fun c hc y hy => entryVal_param hn ιp s0 (entryCaps_params hs c hc y hy)
  have hfp : ∀ c ∈ f.sig.entryCaps, ∀ x, c.fp (f.entryVal ιp s0) F x ↔ c.fp ιp F x :=
    fun c hc x => (cap_congr (T := T) (hcv c hc)).1 x
  have hsep := hpre.2.2.2.1
  -- an own capability and a static one are different entries
  have hne : ∀ c ∈ f.ownInit, ∀ d ∈ f.caps, c.id ≠ d.id := by
    intro c hc d hd e
    obtain ⟨i, hi, hci, hce, hcs⟩ := ownInit_idx hc
    obtain ⟨j, hj, hdj, hde, hds⟩ := caps_idx hd
    have : i = j := by rw [← hci, ← hdj, e]
    subst this
    rw [hcs] at hds; cases hds
  refine ⟨fun c hc => ?_, fun c hc d hd hcd hex x hx hy => ?_, fun c hc d hd hex x hx hy => ?_,
    ⟨ownInit_ids f, hne⟩, fun c hc x hx => ?_, fun c hc x hx => ?_, fun c hc x hx => ?_,
    fun r hr _ => hr, fun c hc b hk => ?_, fun c hc => ?_⟩
  · obtain ⟨i, hi, -, hce, -⟩ := ownInit_idx hc
    rw [hce]
    exact ((cap_congr (T := T) (F := F) (hcv _ (List.getElem_mem hi))).2 _).2
      (hpre.2.2.1 _ (List.getElem_mem hi))
  · obtain ⟨i, hi, hci, hce, -⟩ := ownInit_idx hc
    obtain ⟨j, hj, hdj, hde, -⟩ := ownInit_idx hd
    rw [hce] at hex hx; rw [hde] at hy
    exact hsep i j hi hj (by rw [← hci, ← hdj]; exact hcd) hex x
      ((hfp _ (List.getElem_mem hi) x).1 hx) ((hfp _ (List.getElem_mem hj) x).1 hy)
  · obtain ⟨i, hi, hci, hce, -⟩ := ownInit_idx hc
    obtain ⟨j, hj, hdj, hde, -⟩ := caps_idx hd
    have hij : i ≠ j := by rw [← hci, ← hdj]; exact hne c hc d hd
    simp only [Fn.env] at hy
    rw [hce] at hex hx; rw [hde] at hex hy
    have hx' := (hfp _ (List.getElem_mem hi) x).1 hx
    have hy' := (hfp _ (List.getElem_mem hj) x).1 hy
    rcases hex with hex | hex
    · exact hsep i j hi hj hij hex x hx' hy'
    · exact hsep j i hj hi (Ne.symm hij) hex x hy' hx'
  · obtain ⟨i, hi, -, hce, -⟩ := ownInit_idx hc
    have hm := List.getElem_mem hi
    rw [hce] at hx ⊢
    obtain ⟨r, hr, hrm⟩ := (hfp _ hm x).1 hx
    simp only [Fn.env, Spec.perm, Sig.spec]
    constructor
    · refine ⟨r, ?_, hrm⟩
      simp only [List.mem_append]
      cases hex : f.sig.entryCaps[i].exclusive
      · refine .inl ?_
        simp only [Typed.Sig.readRegions, List.mem_flatMap, List.mem_filter]
        exact ⟨_, ⟨hm, by simp [hex]⟩, hr⟩
      · refine .inr (.inl ?_)
        simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter]
        exact ⟨_, ⟨hm, hex⟩, hr⟩
    · intro hex
      refine ⟨r, ?_, hrm⟩
      simp only [List.mem_append]
      refine .inl ?_
      simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter]
      exact ⟨_, ⟨hm, hex⟩, hr⟩
  · obtain ⟨i, hi, -, hce, -⟩ := ownInit_idx hc
    rw [hce] at hx
    exact hpre.2.2.2.2.1 _ (List.getElem_mem hi) x ((hfp _ (List.getElem_mem hi) x).1 hx)
  · obtain ⟨i, hi, -, hce, hcs⟩ := ownInit_idx hc
    have hm := List.getElem_mem hi
    rw [hce] at hx
    simp only [Fn.env, Typed.Sig.pool]
    rcases List.mem_append.1 hm with hm' | hm'
    · obtain ⟨b, hbm, hbc⟩ := List.mem_map.1 hm'
      refine .inr ⟨b, hbm, ?_, by rw [hbc]; exact hx⟩
      rcases (hb b hbm).2.2 with ⟨y, hk, hh⟩ | ⟨t, hk, -⟩
      · rw [← hbc] at hcs; simp [Fn.isStatic, hk, hh] at hcs
      · simp [hk]
    · exact .inl ⟨_, hm', hx⟩
  · obtain ⟨i, hi, -, hce, hcs⟩ := ownInit_idx hc
    have hm := List.getElem_mem hi
    rw [hce] at hk
    rcases List.mem_append.1 hm with hm' | hm'
    · obtain ⟨b', hbm, hbc⟩ := List.mem_map.1 hm'
      rcases (hb b' hbm).2.2 with ⟨y, hk', hh⟩ | ⟨t, hk', -⟩
      · rw [← hbc] at hcs; simp [Fn.isStatic, hk', hh] at hcs
      · rw [← hbc] at hk; rw [hk'] at hk; cases hk
    · obtain ⟨⟨y, hy, hf⟩, -⟩ := ht _ hm'
      rw [hk] at hy; cases hy
      exact (hf (by simpa [Fn.isStatic, hk] using hcs)).1
  · obtain ⟨i, hi, -, hce, hcs⟩ := ownInit_idx hc
    have hm := List.getElem_mem hi
    rw [hce]
    cases hk : f.sig.entryCaps[i].kind with
    | token t => simp [Cap.exclusive, hk]
    | bytes b =>
      have hh : b.heap = true := by simpa [Fn.isStatic, hk] using hcs
      rcases List.mem_append.1 hm with hm' | hm'
      · obtain ⟨b', hbm, hbc⟩ := List.mem_map.1 hm'
        rcases (hb b' hbm).2.2 with ⟨y, hk', hh'⟩ | ⟨t, hk', -⟩
        · rw [hbc, hk] at hk'; cases hk'; rw [hh] at hh'; cases hh'
        · rw [hbc, hk] at hk'; cases hk'
      · obtain ⟨⟨y, hy, hf⟩, -⟩ := ht _ hm'
        rw [hk] at hy; cases hy
        simp [Cap.exclusive, hk, (hf hh).2]
/-- The capabilities are separated (`Sig.Pre`), by identity. -/
theorem caps_sep {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0) {ι : Val}
    (hι : ∀ y ∈ f.sig.params, ι y = ιp y) :
    ∀ c ∈ f.caps, ∀ d ∈ f.caps, c.id ≠ d.id → c.cap.exclusive = true →
      ∀ x, c.cap.fp ι F x → ¬ d.cap.fp ι F x := by
  obtain ⟨hs, -⟩ := structOk_spec hst
  have hfp : ∀ c ∈ f.caps, ∀ x, c.cap.fp ι F x ↔ c.cap.fp ιp F x := fun c hc x =>
    (cap_congr (T := T) (fun y hy => hι y (capVars_params hs c hc y hy))).1 x
  intro c hc d hd hne hex x hx hy
  obtain ⟨i, hi, hci, hce, -⟩ := caps_idx hc
  obtain ⟨j, hj, hdj, hde, -⟩ := caps_idx hd
  have hij : i ≠ j := by rw [← hci, ← hdj]; exact hne
  have := hpre.2.2.2.1 i j hi hj hij (by rw [← hce]; exact hex) x
    (by rw [← hce]; exact (hfp c hc x).1 hx)
  exact this (by rw [← hde]; exact (hfp d hd x).1 hy)
/-- The entry type describes the entry state. -/
theorem init_holds {f : Fn} (hst : f.structOk = true) {D : Dom} {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0) :
    Holds f (f.env T ιp F s0) f.initTy s0 (f.entryVal ιp s0) := by
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  obtain ⟨-, -, -, hi, hpv, -⟩ := sigOk_spec hs
  have hEc := env_caps hst hpre
  have hown := init_own hst hpre
  obtain ⟨hregs, hpr, -, -, -, hstack⟩ := hpre
  have hpar : ∀ y ∈ f.sig.params, ιp y = f.entryVal ιp s0 y := fun y hy =>
    (entryVal_param hn ιp s0 hy).symm
  refine ⟨fun p hp => ?_, fun p hp => ?_, trivial, fun _ _ => rfl,
    ⟨fun _ h => h, fun _ h => h, hEc, MemMono.refl _, fun _ _ => rfl⟩, fun _ _ _ _ => rfl, fun p hp => by simp [Fn.initTy] at hp, fun p hp => by simp [Fn.initTy] at hp, he.live, ⟨F, hown⟩⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact (hregs p hp).of_eq (eval_params (hi p hp) hpar)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simpa [Generic.Typed.RegsHold, Shared.HasIntW, entryVal_reg hn ιp s0 hq]
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact (Constr.eval_congr _ (fun y hy => hpar y (hpv y hy))).symm.trans hpr
    · split at hp
      · rename_i x hx
        have hm := lookup_mem hx
        have hv := entryVal_reg hn ιp s0 hm
        simp only at hv
        have hsp := he.sp
        unfold aligned at hsp
        have := (reg s0 Reg.sp).isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          simp [Constr.holds, Constr.eval, Constr.lt, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add, hv] <;>
          omega
      · simp at hp

/-- The permission the signature gives allows the bytes of every capability. -/
theorem perm_caps {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} {ι : Val} (hι : ∀ y ∈ f.sig.params, ι y = ιp y) :
    ∀ c ∈ f.caps, ∀ x, c.cap.fp ι F x → ((Sig.spec f.sig T).perm (ιp, F) s0).readable x := by
  obtain ⟨hs, -⟩ := structOk_spec hst
  have := sigOk_spec hs
  intro c hc x hx
  have hx' := ((cap_congr (T := T) (fun y hy => hι y (capVars_params hs c hc y hy))).1 x).1 hx
  obtain ⟨r, hr, hm⟩ := hx'
  have hce : c.cap ∈ f.sig.entryCaps := caps_mem c hc
  refine ⟨r, ?_, hm⟩
  simp only [Spec.perm, Sig.spec, List.mem_append]
  cases hex : c.cap.exclusive
  · refine .inl ?_
    simp only [Typed.Sig.readRegions, List.mem_flatMap, List.mem_filter]
    exact ⟨c.cap, ⟨hce, by simp [hex]⟩, hr⟩
  · refine .inr (.inl ?_)
    simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter]
    exact ⟨c.cap, ⟨hce, hex⟩, hr⟩

/-- The permission the signature gives allows writing the bytes of every exclusive capability. -/
theorem perm_caps_w {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} {ι : Val} (hι : ∀ y ∈ f.sig.params, ι y = ιp y) :
    ∀ c ∈ f.caps, c.cap.exclusive = true → ∀ x, c.cap.fp ι F x →
      ((Sig.spec f.sig T).perm (ιp, F) s0).writable x := by
  obtain ⟨hs, -⟩ := structOk_spec hst
  have := sigOk_spec hs
  intro c hc hex x hx
  have hx' := ((cap_congr (T := T) (fun y hy => hι y (capVars_params hs c hc y hy))).1 x).1 hx
  obtain ⟨r, hr, hm⟩ := hx'
  have hce : c.cap ∈ f.sig.entryCaps := caps_mem c hc
  refine ⟨r, ?_, hm⟩
  simp only [Spec.perm, Sig.spec, List.mem_append]
  refine .inl ?_
  simp only [Typed.Sig.writeRegions, List.mem_flatMap, List.mem_filter]
  exact ⟨c.cap, ⟨hce, hex⟩, hr⟩

/-- No capability reaches into the stack below the entry sp (`Sig.Pre`), at any valuation that
    agrees with the entry one on the parameters. -/
theorem caps_stack {f : Fn} (hst : f.structOk = true) {T : TokEnv} {ιp : Val} {F : TokFp}
    {s0 : Arm64.State} (hpre : Sig.Pre f.sig T ιp F s0) {ι : Val}
    (hι : ∀ y ∈ f.sig.params, ι y = ιp y) :
    ∀ c ∈ f.caps, ∀ x, c.cap.fp ι F x → ¬ (Spec.stackRegion s0 f.sig.stack).mem x := by
  obtain ⟨hs, -⟩ := structOk_spec hst
  have := sigOk_spec hs
  intro c hc x hx
  have hx' := ((cap_congr (T := T) (fun y hy => hι y (capVars_params hs c hc y hy))).1 x).1 hx
  have hce : c.cap ∈ f.sig.entryCaps := caps_mem c hc
  exact hpre.2.2.2.2.1 c.cap hce x hx'



end NoCompiler.A64
