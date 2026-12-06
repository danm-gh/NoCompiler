import NoCompiler.A64.Rel.Main
import NoCompiler.Rel.SigPre
import NoCompiler.Rel.InferTyped

/-
The certificate's entry facts from two AArch64 signatures (Rel/SigPre.lean's procedure; sp is
register 31 here, and the signature's meaning is `A64.Sig.Pre`).

`sigEntails σ f`: the signature's constraints (entry constraint, in-registers, the bounds of the
byte capabilities, that they miss the stack below sp, that a writable one misses every other one)
entail the fact `f` over the entry registers, decided by the Presburger procedure.
`sigPre2_sound`: every entry state both signatures admit satisfies the certificate's facts, so
`equiv_of_sig` (total equivalence) has only the two signatures' entry conditions as hypotheses.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel NoCompiler.Typed

abbrev spVar : Tm := .var 31

/-- Rel/SigPre.lean's `sigHyps0`, sp = register 31. -/
def sigHyps0 (σ : Typed.Sig) (K : Tables) : List Constr :=
  let n := K.size
  let regs := σ.inRegs.filterMap fun (r, e) =>
    (K.A.idxOf? (Tm.var r.val)).map fun j => cDvd ((IExpr.var j).sub (IExpr.shift n e))
  let caps := σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      [cLe (.lit 0) (IExpr.shift n b.base), cLe (.lit 0) (IExpr.shift n b.len),
        cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (.lit two64)] ++
      (if 0 < σ.stack then ((K.A.idxOf? spVar).map fun j => sepHyp n j σ.stack b).toList else [])
    | _, _ => []
  let spOk := ((K.A.idxOf? spVar).map fun j => cLe (.lit σ.stack) (.var j)).toList
  Constr.shift n σ.pre :: (regs ++ caps ++ spOk)

def sigHyps (σ : Typed.Sig) (K : Tables) : List Constr := sigHyps0 σ K ++ sigSepH σ K

def spLit : Tm × Bool := (.br .beq spVar spVar, true)

def sigEntails (σ : Typed.Sig) (f : Tm) : Bool :=
  let l := litOf (norm f)
  let L := [(l.1, !l.2), spLit]
  let K := tables L
  Query.decide ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2) ++ sigHyps σ K, .ff⟩

def sigPreOk2 (σL σR : Typed.Sig) (fs : List Tm) : Bool :=
  fs.all fun f => sigEntails σL f || sigEntails σR f

abbrev entryEnv (s : Arm64.State) : Env := Rel.Gen.entryEnv (M := mach) s

theorem entry_var (s : Arm64.State) (r : NoCompiler.Reg) :
    (Tm.var r.val).W (entryEnv s) = A64.reg s r := by
  simp [entryEnv, Rel.Gen.entryEnv, Rel.Gen.regN, mach, regN_reg, r.isLt]

theorem sigHyps0_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : Typed.Sig}
    (K : Tables) (hp : Sig.Pre σ T ι F s) : ∀ p ∈ sigHyps0 σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨hregs, hpre, hcaps, _, hst, hK⟩ := hp
  have hsh : ∀ c : Constr, (Constr.shift (K.size) c).holds
      (ival (entryEnv s) K ι) ↔ c.holds ι := by
    intro c; unfold Constr.holds; rw [Constr.eval_shift, ival_shift]
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  have hspv : ∀ j, K.A.idxOf? spVar = some j →
      ival (entryEnv s) K ι j = ((A64.reg s Reg.sp).toNat : Int) := by
    intro j hj
    simp only [ival, idx_lt hj, if_true, idx_get hj]
    rw [show spVar = Tm.var (Reg.sp : NoCompiler.Reg).val from rfl, entry_var]
  intro p hp
  simp only [sigHyps0, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hp
  rcases hp with rfl | (⟨⟨r, e⟩, hre, hpe⟩ | ⟨c, hc, hpc⟩) | hsp
  rotate_left 3
  · cases hj : K.A.idxOf? spVar with
    | none => simp [hj] at hsp
    | some j =>
      simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hsp
      subst hsp
      rw [le_ev, IExpr.eval_lit, IExpr.eval_var, hspv j hj]; exact_mod_cast hK
  · exact (hsh _).2 hpre
  · cases hj : K.A.idxOf? (Tm.var r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (entryEnv s) K ι j = ((A64.reg s r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj]; rw [entry_var]
      have := hregs (r, e) hre
      unfold HasInt at this
      rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, hv, hsE]
      unfold two64; dsimp only at this ⊢; omega
  · have hv := hcaps c hc
    revert hpc
    split
    · rename_i b hg hk
      intro hpc
      have := hv (by rw [Constr.holds, hg]; rfl)
      rw [hk] at this
      obtain ⟨h1, h2, h3, _⟩ := this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with (rfl | rfl | rfl) | hpc
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h1
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h2
      · rw [le_ev, IExpr.eval_add, IExpr.eval_lit, hsE, hsE]; unfold two64; exact h3
      · split at hpc
        · rename_i hpos
          cases hj : K.A.idxOf? spVar with
          | none => simp [hj] at hpc
          | some j =>
            simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hpc
            subst hpc
            have hsep := sep_of_disjoint _ _ σ.stack (A64.reg s Reg.sp) hpos hK h1 h3 (by
              intro x hx hxs
              apply hst c hc x _ hxs
              refine ⟨b.region ι, ?_, hx⟩
              simp [Cap.regions, hg, hk, Constr.eval])
            unfold sepHyp Constr.holds
            simp only [Constr.eval, Bool.or_eq_true]
            rw [← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev]
            simp only [IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit, IExpr.eval_var, hsE, hspv j hj]
            omega
        · simp at hpc
    · intro hpc; simp at hpc

theorem sigSepH_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : Typed.Sig}
    (K : Tables) (hp : Sig.Pre σ T ι F s) : ∀ p ∈ sigSepH σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨_, _, hcaps, hsep, _, _⟩ := hp
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  intro p hp
  simp only [sigSepH, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hp
  obtain ⟨i, hi, j, hj, hpd⟩ := hp
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hpd
  simp only at hpd
  split at hpd
  · rename_i hcd
    cases hb : bytesOf σ.entryCaps[i] with
    | none => rw [hb] at hpd; cases hpd
    | some b =>
      cases hb' : bytesOf σ.entryCaps[j] with
      | none => rw [hb, hb'] at hpd; cases hpd
      | some b' =>
        rw [hb, hb'] at hpd; cases hpd
        obtain ⟨hg, hk⟩ := bytesOf_some hb
        obtain ⟨hg', hk'⟩ := bytesOf_some hb'
        have vc := hcaps _ (List.getElem_mem hi)
        have vd := hcaps _ (List.getElem_mem hj)
        unfold Cap.valid at vc vd
        have vc' := vc (by rw [Constr.holds, hg]; rfl)
        have vd' := vd (by rw [Constr.holds, hg']; rfl)
        rw [hk] at vc'; rw [hk'] at vd'
        obtain ⟨c1, c2, c3, _⟩ := vc'
        obtain ⟨d1, d2, d3, _⟩ := vd'
        have hdis := bytes_disjoint _ _ _ _ c1 c3 d1 d3 (by
          intro x hx hx'
          apply hsep i j hi hj hcd.1 hcd.2 x
          · exact ⟨b.region ι, by simp [Cap.regions, hg, hk, Constr.eval], hx⟩
          · exact ⟨b'.region ι, by simp [Cap.regions, hg', hk', Constr.eval], hx'⟩)
        unfold disjC Constr.holds
        simp only [Constr.eval, Bool.or_eq_true]
        rw [← Constr.holds, ← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev,
          le_ev]
        simp only [IExpr.eval_add, IExpr.eval_lit, hsE]
        omega
  · cases hpd

theorem sigEntails_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : Typed.Sig}
    {f : Tm} (h : sigEntails σ f = true) (hp : Sig.Pre σ T ι F s) : f.B (entryEnv s) = true := by
  unfold sigEntails at h
  apply Classical.byContradiction; intro hf
  have hl := litOf_B (entryEnv s) (norm f)
  rw [norm_B] at hl
  have := Query.decide_sound h (ival (entryEnv s) (tables [((litOf (norm f)).1, !(litOf (norm f)).2), spLit]) ι)
    (by
      intro p hp'
      rcases List.mem_append.1 hp' with hp' | hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · rcases List.mem_append.1 hp' with hp' | hp'
          · exact ranges_holds _ _ p hp'
          · exact exts_holds _ _ p hp'
        · obtain ⟨q, hq, hp'⟩ := List.mem_flatMap.1 hp'
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine encF_holds _ _ _ _ ?_ p hp'
            simp only; revert hl hf; cases f.B (entryEnv s) <;> cases (litOf (norm f)).1.B (entryEnv s) <;>
              cases (litOf (norm f)).2 <;> simp
          · exact encF_holds _ _ _ _ (by simp [spLit, evalBr]) p hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · exact sigHyps0_holds _ hp p hp'
        · exact sigSepH_holds _ hp p hp')
  simp [Constr.holds, Constr.eval] at this

theorem sigPre2_sound {T : TokEnv} {ι ι' : Val} {F F' : TokFp} {s : Arm64.State}
    {σL σR : Typed.Sig} {X : Rel.Cert} {eR : Word} (h : sigPreOk2 σL σR X.pre = true)
    (hpL : Sig.Pre σL T ι F s) (hpR : Sig.Pre σR T ι' F' (s.setPC eR)) : Pre X s := by
  intro f hf
  have := List.all_eq_true.1 h f hf
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · exact sigEntails_sound h1 hpL
  · exact sigEntails_sound h1 hpR

/-- The certificate's observation covers what the signatures promise: every output register
    of either signature is compared, and the unchecked zone below sp is no larger than the larger
    stack (the bytes either function may write there). Without it, a certificate with fewer
    result registers (`--outs ''`) would let two functions whose outputs contradict be
    "equivalent" on what is left. -/
def outsOk (σL σR : Typed.Sig) (X : Rel.Cert) : Bool :=
  σL.outRegs.all (fun p => X.outs.contains p.1) && σR.outRegs.all (fun p => X.outs.contains p.1) &&
    decide (X.zone ≤ max σL.stack σR.stack)

/-- **Total equivalence of two typed AArch64 functions.** Both meet their signatures (the type
    checker's theorem, `A64.Fn.check_sound`), the relational checker accepts the certificate,
    the signatures entail its entry facts, and its observation covers the signatures' outputs
    (`outsOk`). Then from every state both signatures admit, both runs finish, both meet their
    signatures, and what the caller observes is equal: every output register of either
    signature, the callee-saved registers, the memory outside the stack. -/
theorem equiv_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Typed.Sig}
    {X : Rel.Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hpe : PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X))
    (hpre : sigPreOk2 σL σR X.pre = true) (_hout : outsOk σL σR X = true)
    (s : Arm64.State) (a b : Val × TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem)
    (heR : Entry DR eR (s.setPC eR)) (hpR : (Sig.spec σR T).pre b (s.setPC eR))
    (hmR : Mapped ((Sig.spec σR T).perm b (s.setPC eR)) (s.setPC eR).mem)
    (hkL : Protected cL ((Sig.spec σL T).perm a s))
    (hkR : Protected cR ((Sig.spec σR T).perm b (s.setPC eR))) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_meets hL hR hpe s a b heL hpL hmL heR hpR hmR hkL hkR (sigPre2_sound hpre hpL hpR)

/-! ## The right signature asks no more than the left one -/

/-- Rel/SigPre.lean's `sigWeaker`: the right function's in-registers are among the left one's,
    the same capabilities, no larger stack, its constraint entailed by the left one's. -/
def sigWeaker (σL σR : Typed.Sig) : Bool :=
  σL.entryWeaker σR

theorem stackRegion_mono {s : Arm64.State} {n m : Nat} (h : n ≤ m)
    (hm : m ≤ (A64.reg s Reg.sp).toNat) {x : Word} (hx : (Spec.stackRegion s n).mem x) :
    (Spec.stackRegion s m).mem x := by
  simp only [Spec.stackRegion, Shared.Region.mem] at *
  have hm' : m < 2 ^ 64 := by have := (A64.reg s Reg.sp).isLt; omega
  have e : x - (A64.reg s Reg.sp - BitVec.ofNat 64 m) =
      (x - (A64.reg s Reg.sp - BitVec.ofNat 64 n)) + BitVec.ofNat 64 (m - n) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) h |>.symm] <;> try omega
    · bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := m - n) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem reg_setPC (s : Arm64.State) (pc : Word) (r : NoCompiler.Reg) :
    A64.reg (s.setPC pc) r = A64.reg s r := rfl

theorem sigWeaker_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σL σR : Typed.Sig}
    (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T ι F s) (pc : Word) :
    Sig.Pre σR T ι F (s.setPC pc) := by
  simp only [sigWeaker, Typed.Sig.entryWeaker, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hc⟩, hs⟩, hq⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq'
    have hm : q ∈ σL.inRegs := by simpa using hr q hq'
    exact p1 q hm
  · exact Query.decide_sound hq ι (by simpa using p2)
  · rw [hc]; exact p3
  · rw [hc]; exact p4
  · rw [hc]; intro c hcm x hx hst
    exact p5 c hcm x hx (stackRegion_mono hs p6 hst)
  · exact Nat.le_trans hs p6

/-- The right function's permission is within the left one's when its signature is weaker
    (same capabilities, no larger stack): what the caller mapped for the left one covers it. -/
theorem writable_weaker {T : TokEnv} {σL σR : Typed.Sig} {a : Val × TokFp} {s : Arm64.State}
    (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T a.1 a.2 s) (pc : Word) (x : Word)
    (hx : ((Sig.spec σR T).perm a (s.setPC pc)).writable x) :
    ((Sig.spec σL T).perm a s).writable x := by
  simp only [sigWeaker, Typed.Sig.entryWeaker, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hc⟩, hs⟩, _⟩ := h
  have p6 := hp.2.2.2.2.2
  have hst : ∀ x, (Spec.stackRegion (s.setPC pc) σR.stack).mem x →
      (Spec.stackRegion s σL.stack).mem x := fun x hx => stackRegion_mono hs p6 hx
  have hwr : (Sig.spec σR T).writes a (s.setPC pc) = (Sig.spec σL T).writes a s := by
    simp only [Sig.spec, Typed.Sig.writeRegions, hc]
  have hstk : (Sig.spec σR T).stack = σR.stack := rfl
  have hstk' : (Sig.spec σL T).stack = σL.stack := rfl
  obtain ⟨r, hr, hx⟩ := hx
  simp only [Spec.perm, hwr, hstk, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact ⟨r, by simp [Spec.perm, hr], hx⟩
  · exact ⟨_, by simp [Spec.perm, hstk'], hst x hx⟩

/-- The left function's protection carries to the rewrite's permission (it writes no more). -/
theorem protected_weaker {T : TokEnv} {σL σR : Typed.Sig} {a : Val × TokFp} {s : Arm64.State}
    {c : Code} (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T a.1 a.2 s) (pc : Word)
    (hk : Protected c ((Sig.spec σL T).perm a s)) :
    Protected c ((Sig.spec σR T).perm a (s.setPC pc)) :=
  fun x hx => hk x (writable_weaker h hp pc x hx)

theorem mapped_weaker {T : TokEnv} {σL σR : Typed.Sig} {a : Val × TokFp} {s : Arm64.State}
    (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T a.1 a.2 s) (pc : Word)
    (hm : Mapped ((Sig.spec σL T).perm a s) s.mem) :
    Mapped ((Sig.spec σR T).perm a (s.setPC pc)) (s.setPC pc).mem := by
  simp only [sigWeaker, Typed.Sig.entryWeaker, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hc⟩, hs⟩, _⟩ := h
  have p6 := hp.2.2.2.2.2
  have hst : ∀ x, (Spec.stackRegion (s.setPC pc) σR.stack).mem x →
      (Spec.stackRegion s σL.stack).mem x := fun x hx => stackRegion_mono hs p6 hx
  have hrd : (Sig.spec σR T).reads a (s.setPC pc) = (Sig.spec σL T).reads a s := by
    simp only [Sig.spec, Typed.Sig.readRegions, hc]
  have hwr : (Sig.spec σR T).writes a (s.setPC pc) = (Sig.spec σL T).writes a s := by
    simp only [Sig.spec, Typed.Sig.writeRegions, hc]
  have hstk : (Sig.spec σR T).stack = σR.stack := rfl
  have hstk' : (Sig.spec σL T).stack = σL.stack := rfl
  obtain ⟨m1, m2⟩ := hm
  have wr : ∀ x, ((Sig.spec σR T).perm a (s.setPC pc)).writable x →
      ((Sig.spec σL T).perm a s).writable x := by
    intro x ⟨r, hr, hx⟩
    simp only [Spec.perm, hwr, hstk, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ⟨r, by simp [Spec.perm, hr], hx⟩
    · exact ⟨_, by simp [Spec.perm, hstk'], hst x hx⟩
  refine ⟨fun x ⟨r, hr, hx⟩ => ?_, fun x hx => m2 x (wr x hx)⟩
  simp only [Spec.perm, List.mem_append] at hr
  rcases hr with hr | hr
  · rw [hrd] at hr; exact m1 x ⟨r, by simp [Spec.perm, hr], hx⟩
  · exact m1 x (Shared.Perm.readable_of_writable (wr x ⟨r, by simpa [Spec.perm] using hr, hx⟩))

/-- **Total equivalence on the left function's inputs.** When the right signature asks no more
    than the left one (`sigWeaker`), every entry state the left signature admits is covered: the
    equivalence does not silently assume a stronger (or disjoint) precondition of the rewrite. -/
theorem equiv_of_sig_left {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv}
    {σL σR : Typed.Sig} {X : Rel.Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hpe : PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X))
    (hpre : sigPreOk2 σL σR X.pre = true) (hout : outsOk σL σR X = true)
    (hw : sigWeaker σL σR = true)
    (s : Arm64.State) (a : Val × TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem) (heR : Entry DR eR (s.setPC eR))
    (hkL : Protected cL ((Sig.spec σL T).perm a s)) (hkR : Protected cR ((Sig.spec σL T).perm a s)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done a (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_sig hL hR hpe hpre hout s a a heL hpL hmL heR (sigWeaker_sound hw hpL eR)
    (mapped_weaker hw hpL eR hmL) hkL (protected_weaker hw hpL eR hkR)

/-! ## Entry facts a signature implies (untrusted: proposals, each re-checked by `sigEntails`) -/

/-- Signed bounds of an entry register tighter than 32 bits (a shift amount, a small index):
    `lo ≤ r` and `r ≤ hi` for the tightest candidates the signature entails. -/
def sigSBounds (σ : Typed.Sig) (r : Nat) : List Tm :=
  let ge := fun (k : Int) => Tm.bnot (.br .blt (.var r) (.lit (BitVec.ofInt 64 k)))
  let le := fun (k : Int) => Tm.bnot (.br .blt (.lit (BitVec.ofInt 64 k)) (.var r))
  let his : List Int := (List.range 65).map (fun (i : Nat) => (i : Int)) ++
    (List.range 24).map (fun (j : Nat) => (2 : Int) ^ (j + 7) - 1)
  let los : List Int := (List.range 65).map (fun (i : Nat) => -(i : Int)) ++
    (List.range 24).map (fun (j : Nat) => -(2 : Int) ^ (j + 7))
  -- only when some bound tighter than 32 bits holds (one query each when none does)
  let hi := if sigEntails σ (le (2 ^ 30 - 1)) then (his.find? fun k => sigEntails σ (le k)).map le
    else none
  let lo := if sigEntails σ (ge (-2 ^ 30)) then (los.find? fun k => sigEntails σ (ge k)).map ge
    else none
  lo.toList ++ hi.toList

def sigBounds0 (σ : Typed.Sig) : List Tm :=
  σ.inRegs.flatMap fun (r, _) =>
    let le := fun (j : Nat) => Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 (2 ^ j))) (.var r.val))
    let lt := fun (j : Nat) => Tm.br .bltu (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j)))
    (((List.range 64).find? fun j => sigEntails σ (le j)).map le).toList ++
      (((List.range 64).find? fun j => sigEntails σ (lt j)).map lt).toList ++
      sigSBounds σ r.val

def sigSeps (σ : Typed.Sig) : List Tm :=
  σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      match iexprTm σ b.base, iexprTm σ b.len with
      | some base, some len =>
        let e := Tm.rop .add base len
        let sp := spVar
        let lo := Tm.rop .add sp (.lit (-(BitVec.ofNat 64 σ.stack)))
        let sep : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.ite (.br .bltu (.rop .add e (.lit (-1))) lo) (.blit true) (.bnot (.br .bltu base sp)))
        let nowrap : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.bnot (.br .bltu (.rop .add e (.lit (-1))) base))
        let spOk : Tm := .bnot (.br .bltu sp (.lit (BitVec.ofNat 64 σ.stack)))
        ([nowrap] ++ if 0 < σ.stack then [sep, spOk] else []).filter (sigEntails σ ·)
      | _, _ => []
    | _, _ => []

def sigAligns (σ : Typed.Sig) : List Tm :=
  σ.inRegs.filterMap fun (r, _) =>
    [3, 2, 1].findSome? fun j =>
      let t := Tm.br .beq (.rop .and (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j - 1)))) (.lit 0)
      if sigEntails σ t then some t else none

def sigCapSeps (σ : Typed.Sig) : List Tm :=
  let tm := fun (e : IExpr) => iexprTm σ e
  let bs := capTms tm σ.entryCaps
  (bs.zipIdx.flatMap fun ((ex, b, l), i) => bs.zipIdx.filterMap fun ((_, b', l'), j) =>
    if i != j && ex then some (disjRangeT b l b' l') else none).filter (sigEntails σ)

def sigBounds (σ : Typed.Sig) : List Tm :=
  sigBounds0 σ ++ sigSeps σ ++ sigAligns σ ++ sigCapSeps σ

end NoCompiler.A64.Rel
