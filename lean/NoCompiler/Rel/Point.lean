import NoCompiler.Rel.SigPre
import NoCompiler.Typed.Sound.Main
import NoCompiler.Typed.Sound.TrackStep
import NoCompiler.Generic.Point

/-
The type checker's types at every point, for the relational checker.

* `reach_inv`: for a function the type checker accepts (no calls, total), every state that a run
  from an entry its signature admits reaches at point `k` satisfies the point's type `tyAt k`
  (the invariant `Inv` of the soundness proof). It reuses the per-instruction part of that proof
  (`Fn.runStep`) with a `Runner` whose judgment is "every later state at a point satisfies its
  type"; no checker definition changes.
* `styEntails side f S t`: the type `S` entails the fact `t` over the entry registers (`var r`)
  and the registers at the point (`hv side r`), by the Presburger procedure: the type's facts,
  its registers (`r` is `int(e)`), the entry registers of the function's register variables, the
  bounds of its byte capabilities and their separation (the writable ones meet no other).
* `uniOkWith fL fR X`: every unary fact of every cut is entailed by the type at the cut's point;
  `equiv_of_typed`: then the certificate's theorem holds with only the signatures as
  precondition.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

/-! ## Every reachable point satisfies its type -/

section
variable (f : Fn) (T : TokEnv) (a : Val × TokFp) (s0 : State) (c : Code) (D : Dom)

/-- At a point of the function, the point's type holds. -/
def PtInv (u : State) : Prop :=
  u.exit = none → ∀ k < f.size, u.pc = f.pcOf k → ∀ S, f.tyAt k = some S →
    ∃ ι F, Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S u ι F

/-- Every state after at least one step from `u` satisfies `PtInv`. -/
def PtAfter (u : State) : Prop :=
  ∀ u₁ u', D.mem u.pc → Step c Perm.top u u₁ → Steps c D u₁ u' → PtInv f T a s0 u'
end

section
variable {f : Fn} {T : TokEnv} {a : Val × TokFp} {s0 : State} {c : Code} {D : Dom}

theorem ptAfter_final {s : State} (h : Final D s) : PtAfter f T a s0 c D s := by
  intro u₁ u' hd hst _
  rcases h with h | h
  · exact absurd hd h
  · cases hst <;> contradiction

theorem ptInv_final (hDf : ∀ k < f.size, D.mem (f.pcOf k)) {s : State} (h : Final D s) :
    PtInv f T a s0 s := by
  intro hx k hk hpc
  rcases h with h | h
  · exact absurd (hpc ▸ hDf k hk) h
  · exact absurd hx h

theorem ptAfter_exec {s s₁ : State} {i : Instr} (hi : c.instr s.pc = some i)
    (hx : NoCompiler.exec i s = some s₁) (hn : PtInv f T a s0 s₁ ∧ PtAfter f T a s0 c D s₁) :
    PtAfter f T a s0 c D s := by
  intro u₁ u' _ hst hs
  have e : u₁ = s₁ := by
    cases hst with
    | exec _ hi' _ hx' =>
      rw [hi] at hi'; cases hi'; rw [hx] at hx'; cases hx'; rfl
    | sys _ hi' _ _ =>
      rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx; cases hx
  subst e
  cases hs with
  | refl => exact hn.1
  | step hd' hst' hs' => exact hn.2 _ _ hd' hst' hs'

theorem ptAfter_sys {s : State} (hi : c.instr s.pc = some .ecall)
    (hn : ∀ s', Sys s s' → PtInv f T a s0 s' ∧ PtAfter f T a s0 c D s') :
    PtAfter f T a s0 c D s := by
  intro u₁ u' _ hst hs
  cases hst with
  | exec _ hi' _ hx' =>
    rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx'; cases hx'
  | sys _ _ _ hsy =>
    have h := hn _ hsy
    cases hs with
    | refl => exact h.1
    | step hd' hst' hs' => exact h.2 _ _ hd' hst' hs'

/-- The runner whose judgment is `PtAfter` (no calls: the callee judgment is `False`). -/
def Runner.points (hDf : ∀ k < f.size, D.mem (f.pcOf k)) :
    Runner c ((f.sig.spec T).perm a s0) D (fun s => Final D s ∧ (f.sig.spec T).Done a s0 s) where
  R := PtAfter f T a s0 c D
  next := fun s => PtInv f T a s0 s ∧ PtAfter f T a s0 c D s
  later := fun s => PtInv f T a s0 s ∧ PtAfter f T a s0 c D s
  callee := fun _ _ _ => False
  later_next := fun _ h => h
  done := fun _ hq => ptAfter_final hq.1
  done_later := fun _ hq => ⟨ptInv_final hDf hq.1, ptAfter_final hq.1⟩
  exec := fun _ _ hi _ hx hn => ptAfter_exec hi hx hn
  sys := fun _ _ hi _ _ hn => ptAfter_sys hi hn
  call := fun _ _ _ _ _ _ hg _ _ _ _ _ _ => hg.elim

theorem runPts (hst : f.StructSpec) (hinstr : ∀ k < f.size, f.instr c k = true)
    (hp : f.sig.isPartial = false) (hDf : ∀ k < f.size, D.mem (f.pcOf k)) (hnc : f.callees = [])
    (he : Entry D f.entry s0)
    (hι0r : ∀ r x, (r, x) ∈ f.regVar → f.entryVal a.1 s0 x = (s0.reg r).toNat)
    (hι0p : ∀ x ∈ f.sig.params, f.entryVal a.1 s0 x = a.1 x) :
    ∀ p : Nat × Val, ∀ (F : TokFp) S s, f.tyAt p.1 = some S → p.1 < f.size → s.pc = f.pcOf p.1 →
      Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s p.2 F →
      f.UnitFrame T a s0 F → PtAfter f T a s0 c D s := by
  intro p
  refine WellFounded.induction (C := fun p : Nat × Val => ∀ (F : TokFp) S s, f.tyAt p.1 = some S →
      p.1 < f.size → s.pc = f.pcOf p.1 →
      Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s p.2 F →
      f.UnitFrame T a s0 F → PtAfter f T a s0 c D s)
    (InvImage.wf (fun p : Nat × Val => f.rank p.1 p.2) Core.rankLt_wf) p ?_
  intro p ih
  obtain ⟨k, ι⟩ := p
  intro F S s hS hk hpc hI hUF
  simp only at hS hk hpc hI
  exact f.runStep hst hinstr hDf he (Runner.points hDf) (by simp [hnc]) hι0r hι0p hS hk hpc hI hUF
    (fun F1 S1 s' ι1 k' hpc' hI1 hUF1 hag he' => by
      rcases Fn.edge_cases _ he' with he' | he'
      · simp only [Bool.and_eq_true] at he'
        exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
      unfold Fn.edgeCore at he'
      split at he'
      · simp only [Bool.and_eq_true] at he'
        exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
      · rename_i S2 hS2
        obtain ⟨hk', hI2, hrk⟩ := f.edgeOk_sound hst he' hI1 hag
        refine ⟨?_, ih (k', _) (hrk hp k rfl) F1 S2 s' hS2 hk' hpc' hI2 hUF1⟩
        intro _ k'' hk'' hpc'' S' hS'
        have e := Track.Fn.pcOf_inj (f := f) hst.size hk' hk'' (hpc'.symm.trans hpc'')
        subst e; rw [hS2] at hS'; cases hS'; exact ⟨_, _, hI2⟩)

/-- **Every reachable point satisfies its type.** -/
theorem reach_inv (h : f.check c = true) (hp : f.sig.isPartial = false) (hnc : f.callees = [])
    (hDf : ∀ k < f.size, D.mem (f.pcOf k)) (he : Entry D f.entry s0)
    (hpre : (f.sig.spec T).pre a s0) : ∀ u, Steps c D s0 u → PtInv f T a s0 u := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hso, hentry⟩, hinstr⟩ := h
  have hst := Fn.structOk_spec hso
  have hI0 := f.entry_inv (T := T) hst he hpre
  rcases Fn.edge_cases _ hentry with hentry | hentry
  · simp only [Bool.and_eq_true] at hentry
    exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
  unfold Fn.edgeCore at hentry
  split at hentry
  · simp only [Bool.and_eq_true] at hentry
    exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
  · rename_i S0 hS0
    obtain ⟨hk0, hI1, -⟩ := f.edgeOk_sound hst hentry hI0 (ιpre := f.entryVal a.1 s0) (fun _ _ => rfl)
    have hpc0 : s0.pc = f.pcOf 0 := by simp [Fn.pcOf, he.pc]
    have hA := runPts hst hinstr hp hDf hnc he (fun r x h => f.entryVal_reg hst a.1 s0 h)
      (fun x h => f.entryVal_param hst a.1 s0 h) (0, _) a.2 S0 s0 hS0 hk0 hpc0 hI1
      (Fn.unitFrame_entry a s0)
    have hP0 : PtInv f T a s0 s0 := by
      intro _ k hk hpc S hS
      have e := Track.Fn.pcOf_inj (f := f) hst.size hk0 hk (hpc0.symm.trans hpc)
      subst e; rw [hS0] at hS; cases hS; exact ⟨_, _, hI1⟩
    -- the shared induction over `Core.Steps`; the point judgment carries `PtAfter`
    intro u hu
    have h := Generic.reach_inv (inD := fun s => D.mem s.pc)
      (atPoint := fun v => PtInv f T a s0 v ∧ PtAfter f T a s0 c D v)
      (fun _ => ⟨hP0, hA⟩)
      (fun hd hs ⟨_, hAu⟩ _ =>
        ⟨hAu _ _ hd hs (.refl _), fun _ _ hd' hs' hss => hAu _ _ hd hs (.step hd' hs' hss)⟩) hu
    by_cases hd : D.mem u.pc
    · exact (h hd).1
    · intro _ k hk hpc
      exact absurd (hpc ▸ hDf k hk) hd

end

/-! ## The facts a type entails -/

/-- What a point's type says, as constraints over the atoms of the encoding (`K`) and the type's
    variables (shifted above them). -/
def styHyps (side : Bool) (f : Fn) (S : STy) (K : Tables) : List Constr :=
  let n := K.size
  let regs := S.regs.filterMap fun (r, e) =>
    (K.A.idxOf? (Tm.hv side r.val)).map fun j => cDvd ((IExpr.var j).sub (IExpr.shift n e))
  let ent := f.regVar.filterMap fun (r, x) =>
    (K.A.idxOf? (Tm.var r.val)).map fun j => cLe (IExpr.var j) (IExpr.var (x + n))
  let ent' := f.regVar.filterMap fun (r, x) =>
    (K.A.idxOf? (Tm.var r.val)).map fun j => cLe (IExpr.var (x + n)) (IExpr.var j)
  let bounds := S.caps.flatMap fun c => match bytesOf c.cap with
    | some b => [cLe (.lit 0) (IExpr.shift n b.base), cLe (.lit 0) (IExpr.shift n b.len),
        cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (.lit two64)]
    | none => []
  let seps := S.caps.flatMap fun c => S.caps.filterMap fun d =>
    if c.id != d.id && c.cap.exclusive then
      match bytesOf c.cap, bytesOf d.cap with
      | some b, some b' => some (disjC n b b')
      | _, _ => none
    else none
  S.facts.map (Constr.shift n) ++ regs ++ ent ++ ent' ++ bounds ++ seps

/-- The type `S` at a point entails `t` (over `var r`, the entry registers, and `hv side r`, the
    registers at the point). -/
def styEntails (side : Bool) (f : Fn) (S : STy) (t : Tm) : Bool :=
  let l := litOf (norm t)
  let L := [(l.1, !l.2)]
  let K := tables L
  Query.decide ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2) ++ styHyps side f S K, .ff⟩

theorem styHyps_holds {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {S : STy} {u : State}
    {ι : Val} {F : TokFp} (side : Bool) (hst : f.StructSpec) (hι0 : ∀ r x, (r, x) ∈ f.regVar → ι0 x = (s0.reg r).toNat)
    (hI : Inv f T P s0 ι0 S u ι F) (K : Tables) :
    ∀ p ∈ styHyps side f S K, p.holds (ival (uniEnv side s0 u) K ι) := by
  have hsh : ∀ c : Constr, (Constr.shift (K.size) c).holds
      (ival (uniEnv side s0 u) K ι) ↔ c.holds ι := by
    intro c; unfold Constr.holds; rw [Constr.eval_shift, ival_shift]
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (uniEnv side s0 u) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  have hvx : ∀ x, ival (uniEnv side s0 u) K ι (x + K.size) = ι x := fun x => by
    have := congrFun (ival_shift (uniEnv side s0 u) K ι) x; simpa using this
  intro p hp
  simp only [styHyps, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_flatMap] at hp
  rcases hp with ((((⟨c, hc, rfl⟩ | ⟨⟨r, e⟩, hre, hpe⟩) | ⟨⟨r, x⟩, hrx, hpe⟩) | ⟨⟨r, x⟩, hrx, hpe⟩) |
    ⟨c, hc, hpc⟩) | ⟨c, hc, d, hd, hpd⟩
  · exact (hsh c).2 (hI.facts c hc)
  · cases hj : K.A.idxOf? (Tm.hv side r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (uniEnv side s0 u) K ι j = ((u.reg r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W, Tm.eval, uniEnv, regN, r.isLt,
          dif_pos]; simp [V.W]
      have : HasInt ι (u.reg r) e := hI.regs (r, e) hre
      unfold HasInt at this
      rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, hv, hsE]
      unfold two64; dsimp only at this ⊢; omega
  · cases hj : K.A.idxOf? (Tm.var r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (uniEnv side s0 u) K ι j = ((s0.reg r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, uniEnv, regN, r.isLt, dif_pos]
      have hx : ι x = ((s0.reg r).toNat : Int) := by
        rw [hI.prot x (by simp [Fn.protectedVars]; exact Or.inr ⟨r, hrx⟩), hι0 r x hrx]
      rw [le_ev, IExpr.eval_var, IExpr.eval_var, hv, hvx, hx]; exact Int.le_refl _
  · cases hj : K.A.idxOf? (Tm.var r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (uniEnv side s0 u) K ι j = ((s0.reg r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, uniEnv, regN, r.isLt, dif_pos]
      have hx : ι x = ((s0.reg r).toNat : Int) := by
        rw [hI.prot x (by simp [Fn.protectedVars]; exact Or.inr ⟨r, hrx⟩), hι0 r x hrx]
      rw [le_ev, IExpr.eval_var, IExpr.eval_var, hv, hvx, hx]; exact Int.le_refl _
  · revert hpc
    cases hb : bytesOf c.cap with
    | none => simp
    | some b =>
      intro hpc
      obtain ⟨hg, hk⟩ := bytesOf_some hb
      have hv := hI.valid c hc
      unfold Cap.valid at hv
      have := hv (by rw [Constr.holds, hg]; rfl)
      rw [hk] at this
      obtain ⟨h1, h2, h3, _⟩ := this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with rfl | rfl | rfl
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h1
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h2
      · rw [le_ev, IExpr.eval_add, IExpr.eval_lit, hsE, hsE]; unfold two64; exact h3
  · revert hpd
    split
    · rename_i hcd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcd
      cases hb : bytesOf c.cap with
      | none => simp
      | some b =>
        cases hb' : bytesOf d.cap with
        | none => simp
        | some b' =>
          simp only [Option.some.injEq]
          intro hpd; subst hpd
          obtain ⟨hg, hk⟩ := bytesOf_some hb
          obtain ⟨hg', hk'⟩ := bytesOf_some hb'
          have vc := hI.valid c hc
          have vd := hI.valid d hd
          unfold Cap.valid at vc vd
          have vc' := vc (by rw [Constr.holds, hg]; rfl)
          have vd' := vd (by rw [Constr.holds, hg']; rfl)
          rw [hk] at vc'; rw [hk'] at vd'
          obtain ⟨c1, c2, c3, _⟩ := vc'
          obtain ⟨d1, d2, d3, _⟩ := vd'
          have hdis := bytes_disjoint _ _ _ _ c1 c3 d1 d3 (by
            intro x hx hx'
            apply hI.sep c hc d hd hcd.1 hcd.2 x
            · exact ⟨b.region ι, by simp [Cap.regions, hg, hk, Constr.eval], hx⟩
            · exact ⟨b'.region ι, by simp [Cap.regions, hg', hk', Constr.eval], hx'⟩)
          unfold disjC Constr.holds
          simp only [Constr.eval, Bool.or_eq_true]
          rw [← Constr.holds, ← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev,
            le_ev]
          simp only [IExpr.eval_add, IExpr.eval_lit, hsE]
          omega
    · simp

theorem styEntails_sound {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {S : STy}
    {u : State} {ι : Val} {F : TokFp} {side : Bool} {t : Tm} (h : styEntails side f S t = true)
    (hst : f.StructSpec) (hι0 : ∀ r x, (r, x) ∈ f.regVar → ι0 x = (s0.reg r).toNat)
    (hI : Inv f T P s0 ι0 S u ι F) : t.B (uniEnv side s0 u) = true := by
  unfold styEntails at h
  apply Classical.byContradiction; intro hf
  have hl := litOf_B (uniEnv side s0 u) (norm t)
  rw [norm_B] at hl
  have := Query.decide_sound h (ival (uniEnv side s0 u) (tables [((litOf (norm t)).1, !(litOf (norm t)).2)]) ι)
    (by
      intro p hp'
      rcases List.mem_append.1 hp' with hp' | hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · rcases List.mem_append.1 hp' with hp' | hp'
          · exact ranges_holds _ _ p hp'
          · exact exts_holds _ _ p hp'
        · obtain ⟨q, hq, hp'⟩ := List.mem_flatMap.1 hp'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          refine encF_holds _ _ _ _ ?_ p hp'
          simp only; revert hl hf; cases t.B (uniEnv side s0 u) <;> cases (litOf (norm t)).1.B (uniEnv side s0 u) <;>
            cases (litOf (norm t)).2 <;> simp
      · exact styHyps_holds side hst hι0 hI _ p hp')
  simp [Constr.holds, Constr.eval] at this

/-! ## The cuts' unary facts -/

/-- The point of a function at address `pc`. -/
def ptOf (f : Fn) (pc : Word) : Nat := (pc - f.entry).toNat / 4

/-- The type at `pc` entails each fact. -/
def uniCheck (side : Bool) (f : Fn) (pc : Word) (fs : List Tm) : Bool :=
  fs.isEmpty || (decide (ptOf f pc < f.size) && f.pcOf (ptOf f pc) == pc &&
    match f.tyAt (ptOf f pc) with
    | some S => fs.all (styEntails side f S)
    | none => false)

/-- Every cut's unary facts follow from the types at its points. -/
def Cert.uniOkWith (fL fR : Fn) (X : Cert) : Bool :=
  X.cuts.all fun C => (C.retL || uniCheck false fL C.pcL C.uniL) && uniCheck true fR C.pcR C.uniR

theorem uniCheck_sound {side : Bool} {f : Fn} {pc : Word} {fs : List Tm}
    (h : uniCheck side f pc fs = true) (hst : f.StructSpec) {T : TokEnv} {a : Val × TokFp}
    {s0 u : State} (hpt : PtInv f T a s0 u) (hpc : u.pc = pc) (hx : u.exit = none) :
    ∀ t ∈ fs, t.B (uniEnv side s0 u) = true := by
  intro t ht
  unfold uniCheck at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [List.isEmpty_iff] at h; rw [h] at ht; cases ht
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hk, hpcf⟩, hS⟩ := h
    split at hS
    · rename_i S hS'
      obtain ⟨ι, F, hI⟩ := hpt hx _ hk (by rw [hpc, hpcf]) S hS'
      exact styEntails_sound (List.all_eq_true.1 hS t ht) hst
        (fun r x h => f.entryVal_reg hst a.1 s0 h) hI
    · cases hS

theorem check_struct {f : Fn} {c : Code} (h : f.check c = true) : f.StructSpec := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true] at h
  exact Fn.structOk_spec h.1.1

/-- The cuts' unary facts hold on the runs from an entry both signatures admit. -/
theorem uni_sound {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hu : X.uniOkWith fL fR = true) {s : State} {a b : Val × TokFp}
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : fL.sig.Pre T a.1 a.2 s)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPc fR.entry))
    (hpR : fR.sig.Pre T b.1 b.2 (s.setPc fR.entry)) :
    X.Uni cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] fR.entry s := by
  have hsL := check_struct hcL
  have hsR := check_struct hcR
  intro C hC
  have h := List.all_eq_true.1 hu C hC
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hret u hs hpc hx t ht _ => ?_, fun u hs hpc hx t ht _ => ?_⟩
  · rw [hret] at h1
    exact uniCheck_sound (by simpa using h1) hsL
      (reach_inv hcL hpL' hnL (fun k hk => fL.pcOf_mem hsL hk) heL hpL u hs) hpc hx t ht
  · exact uniCheck_sound h2 hsR
      (reach_inv hcR hpR' hnR (fun k hk => fR.pcOf_mem hsR hk) heR hpR u hs) hpc hx t ht

/-- **Total equivalence of two typed functions, with the types at the cuts.** Both functions are
    accepted by the type checker (no calls), the relational checker accepts the certificate, the
    signatures entail its entry facts and the types at its cuts entail its unary facts.
    (`hpe` is `check_soundU` or `checkV_soundU` of the relational check.) -/
theorem equiv_of_typed {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hpe : PartialEquiv cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry
      (fun s => X.Pre s ∧ X.Uni cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] fR.entry s) X.obs)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (hu : X.uniOkWith fL fR = true)
    (s : State) (a b : Val × TokFp) (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s)
    (hpL : fL.sig.Pre T a.1 a.2 s) (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPc fR.entry))
    (hpR : fR.sig.Pre T b.1 b.2 (s.setPc fR.entry)) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧ Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (fL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      (fR.sig.spec T).Done b (s.setPc fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL → Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      X.obs.Eq s sL sR) :=
  equiv_of_meets (Fn.check_sound_leaf fL cL T hcL hnL hpL') (Fn.check_sound_leaf fR cR T hcR hnR hpR')
    hpe s a b heL hpL heR hpR
    ⟨sigPre2_sound hpre hpL hpR, uni_sound hcL hcR hnL hnR hpL' hpR' hu heL hpL heR hpR⟩

/-- The same on every input of the left function, when the right signature asks no more. -/
theorem equiv_of_typed_left {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hpe : PartialEquiv cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry
      (fun s => X.Pre s ∧ X.Uni cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] fR.entry s) X.obs)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (hu : X.uniOkWith fL fR = true)
    (hw : sigWeaker fL.sig fR.sig = true)
    (s : State) (a : Val × TokFp) (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s)
    (hpL : fL.sig.Pre T a.1 a.2 s) (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPc fR.entry)) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧ Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (fL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      (fR.sig.spec T).Done a (s.setPc fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL → Run cR [(fR.entry, 4 * fR.size)] (s.setPc fR.entry) sR →
      X.obs.Eq s sL sR) :=
  equiv_of_typed hcL hcR hnL hnR hpL' hpR' hpe hpre hu s a a heL hpL heR
    (sigWeaker_sound hw hpL fR.entry)

end NoCompiler.Rel

namespace NoCompiler.Rel

/-- The five checks of a native proof, split (no evaluation: the module states them once). -/
theorem and5 {a b c d e : Bool} (h : ((((a && b) && c) && d) && e) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end NoCompiler.Rel

/-! ## A right entry that differs in the certificate's zone (`Cert.entryZone`) -/

namespace NoCompiler.Rel
open NoCompiler.Typed

/-- No entry capability of the signature says anything about memory contents (byte ranges
    without fields): its entry conditions do not read memory. -/
def _root_.NoCompiler.Typed.Sig.memFree (σ : Sig) : Bool :=
  σ.entryCaps.all fun c => match c.kind with
    | .bytes b => b.fields.isEmpty
    | .token _ => false

theorem _root_.NoCompiler.Typed.Sig.pre_of_regs {σ : Sig} (h : σ.memFree = true) {T : TokEnv} {ι : Val} {F : TokFp}
    {s t : State} (hp : σ.Pre T ι F s) (hr : ∀ r, t.reg r = s.reg r) : σ.Pre T ι F t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  have sp : Spec.stackRegion t σ.stack = Spec.stackRegion s σ.stack := by
    simp [Spec.stackRegion, hr]
  refine ⟨fun p hp => by rw [hr]; exact p1 p hp, p2, fun c hc => ?_, p4, ?_, by rw [hr]; exact p6⟩
  · have hf := List.all_eq_true.1 h c hc
    have v := p3 c hc
    intro g
    revert hf
    unfold Cap.valid at v
    cases hk : c.kind with
    | token _ => simp
    | bytes b =>
      intro hf
      simp only [List.isEmpty_iff] at hf
      rw [hk] at v
      obtain ⟨a1, a2, a3, -, a5⟩ := v g
      exact ⟨a1, a2, a3, by simp [hf], a5⟩
  · rw [sp]; exact p5

/-- `uni_sound` with the right run entered in `t` (the left entry's registers, any memory). -/
theorem uni_soundZ {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hu : X.uniOkWith fL fR = true) {s t : State} {a b : Val × TokFp}
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : fL.sig.Pre T a.1 a.2 s)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry t) (hpR : fR.sig.Pre T b.1 b.2 t)
    (hr : ∀ r, t.reg r = s.reg r) :
    X.UniFrom cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] s t := by
  have hsL := check_struct hcL
  have hsR := check_struct hcR
  intro C hC
  have h := List.all_eq_true.1 hu C hC
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hret u hs hpc hx f hf _ => ?_, fun u hs hpc hx f hf hok => ?_⟩
  · rw [hret] at h1
    exact uniCheck_sound (by simpa using h1) hsL
      (reach_inv hcL hpL' hnL (fun k hk => fL.pcOf_mem hsL hk) heL hpL u hs) hpc hx f hf
  · have := uniCheck_sound h2 hsR
      (reach_inv hcR hpR' hnR (fun k hk => fR.pcOf_mem hsR hk) heR hpR u hs) hpc hx f hf
    rw [Tm.B, uni_eval (ρ := uniEnv true s u) (ρ' := uniEnv true t u) (fun i hi => by
      simp [uniEnv, regN, hi, hr]) (fun _ => rfl) f hok]
    exact this

/-- **Total equivalence from entries that differ in a zone.** `equiv_of_typed_left` for a
    certificate with an entry zone: the right function entered in `t`, which is the left entry
    `s` (at the right entry) except in the `X.entryZone` bytes below `sp`. Its signature reads no
    memory contents (`memFree`), so it admits `t`. -/
theorem equiv_of_typed_leftZ {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hck : checkV cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry X = true)
    (ht : TableOk X.table)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (hu : X.uniOkWith fL fR = true)
    (hw : sigWeaker fL.sig fR.sig = true) (hmf : fR.sig.memFree = true)
    (s t : State) (a : Val × TokFp) (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s)
    (hpL : fL.sig.Pre T a.1 a.2 s) (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry t)
    (zt : ZoneEntry X.entryZone fR.entry s t) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧ Run cR [(fR.entry, 4 * fR.size)] t sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (fL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] t sR → (fR.sig.spec T).Done a t sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL → Run cR [(fR.entry, 4 * fR.size)] t sR →
      ObsFrom X.obs s sL sR t.mem) := by
  have hpR0 := sigWeaker_sound hw hpL fR.entry
  have hpR : fR.sig.Pre T a.1 a.2 t := Typed.Sig.pre_of_regs hmf hpR0 (fun r => zt.regs r)
  have eL := Fn.check_sound_leaf fL cL T hcL hnL hpL' a s heL hpL
  have eR := Fn.check_sound_leaf fR cR T hcR hnR hpR' a t heR hpR
  obtain ⟨sL, hsL, _⟩ := Exec.run_exists eL
  obtain ⟨sR, hsR, _⟩ := Exec.run_exists eR
  have hent : RelEntry [(fL.entry, 4 * fL.size)] [(fR.entry, 4 * fR.size)] s :=
    ⟨heL.live, heL.ret, by rw [← zt.regs]; exact heR.ret, heL.retAligned⟩
  refine ⟨⟨sL, sR, hsL, hsR⟩, Exec.run_all eL, Exec.run_all eR, fun l r rl rr => ?_⟩
  exact checkV_soundZ hck ht heL.pc hent (sigPre2_sound hpre hpL hpR0)
    (uni_soundZ hcL hcR hnL hnR hpL' hpR' hu heL hpL heR hpR zt.regs) zt rl rr

end NoCompiler.Rel
