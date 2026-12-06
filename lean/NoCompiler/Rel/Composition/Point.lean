import NoCompiler.Rel.Checker.SigPre
import NoCompiler.Rel.Checker.TypedPointView
import NoCompiler.Rel.Checker.TypeGuided
import NoCompiler.ISA.RV64.Rel.LoweredSound
import NoCompiler.Typed.Checker.Soundness.LinkedPoint
import NoCompiler.Typed.Checker.Soundness
import NoCompiler.Typed.Checker.Soundness.TrackStep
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

/-! ## The facts a type entails

The RV64 adapter to the shared view (`Rel/TypeView.lean`): `styView` reads a point type as a
`TyView` and `styView_holds` proves its content from the point invariant `Inv`; the entailment
check and its soundness are the shared ones. -/

/-- The view of a point type: its registers, facts and byte capabilities, and the entry registers
    of the function's register variables. -/
def styView (f : Fn) (S : STy) : TyView :=
  { TyView.ofTyped 64 (·.val) S.toTy f.regVar [] with
  caps := S.caps.filterMap fun c => (bytesOf c.cap).map fun b => (c.id, c.cap.exclusive, b) }

theorem styView_holds {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {S : STy}
    {u : State} {ι : Val} {F : TokFp}
    (hι0 : ∀ r x, (r, x) ∈ f.regVar → ι0 x = (s0.reg r).toNat)
    (hI : Inv f T P s0 ι0 S u ι F) : (styView f S).Holds (regN s0) (regN u) ι := by
  have scalar : (TyView.ofTyped 64 (·.val) S.toTy f.regVar []).Holds (regN s0) (regN u) ι := by
    apply TyView.ofTyped_holds (read := u.reg) hI.regs
    · intro p _
      simp [regN, p.1.isLt]
    · exact hI.facts
    · intro _ h
      cases h
    · rintro ⟨r, x⟩ hrx
      have actual : regN s0 r.val = s0.reg r := by simp [regN, r.isLt]
      change ι x = ((regN s0 r.val).toNat : Int)
      rw [actual, hI.prot x (by simp [Fn.protectedVars]; exact Or.inr ⟨r, hrx⟩), hι0 r x hrx]
  refine ⟨scalar.facts, scalar.regs, scalar.ent, ?_, ?_⟩
  · intro c hc
    obtain ⟨c', hc', hb⟩ := List.mem_filterMap.1 hc
    cases hb' : bytesOf c'.cap with
    | none => rw [hb'] at hb; cases hb
    | some b =>
      rw [hb'] at hb; cases hb
      obtain ⟨hg, hk⟩ := bytesOf_some hb'
      have hv := hI.valid c' hc'
      unfold Cap.valid at hv
      have := hv (by rw [Constr.holds, hg]; rfl)
      rw [hk] at this
      obtain ⟨h1, h2, h3, _⟩ := this
      exact ⟨h1, h2, h3⟩
  · intro c hc d hd hne hex
    obtain ⟨c', hc', hb⟩ := List.mem_filterMap.1 hc
    obtain ⟨d', hd', hb2⟩ := List.mem_filterMap.1 hd
    cases hbc : bytesOf c'.cap with
    | none => rw [hbc] at hb; cases hb
    | some b =>
    cases hbd : bytesOf d'.cap with
    | none => rw [hbd] at hb2; cases hb2
    | some b' =>
      rw [hbc] at hb; rw [hbd] at hb2; cases hb; cases hb2
      obtain ⟨hg, hk⟩ := bytesOf_some hbc
      obtain ⟨hg', hk'⟩ := bytesOf_some hbd
      have vc := hI.valid c' hc'
      have vd := hI.valid d' hd'
      unfold Cap.valid at vc vd
      have vc' := vc (by rw [Constr.holds, hg]; rfl)
      have vd' := vd (by rw [Constr.holds, hg']; rfl)
      rw [hk] at vc'; rw [hk'] at vd'
      obtain ⟨c1, c2, c3, _⟩ := vc'
      obtain ⟨d1, d2, d3, _⟩ := vd'
      have hdis := bytes_disjoint _ _ _ _ c1 c3 d1 d3 (by
        intro x hx hx'
        apply hI.sep c' hc' d' hd' hne hex x
        · exact ⟨b.region ι, by simp [Cap.regions, hg, hk, Constr.eval], hx⟩
        · exact ⟨b'.region ι, by simp [Cap.regions, hg', hk', Constr.eval], hx'⟩)
      exact hdis

/-- The type `S` at a point entails `t` (over `var r`, the entry registers, and `hv side r`, the
    registers at the point): the shared check on its view. -/
def styEntails (side : Bool) (f : Fn) (S : STy) (t : Tm) : Bool :=
  (styView f S).entails side t

theorem styEntails_sound {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {S : STy}
    {u : State} {ι : Val} {F : TokFp} {side : Bool} {t : Tm} (h : styEntails side f S t = true)
    (hι0 : ∀ r x, (r, x) ∈ f.regVar → ι0 x = (s0.reg r).toNat)
    (hI : Inv f T P s0 ι0 S u ι F) : t.B (uniEnv side s0 u) = true :=
  TyView.entails_sound h (styView_holds hι0 hI) s0.mem

/-! ## The cuts' unary facts -/

/-- The point of a function at address `pc`. -/
def ptOf (f : Fn) (pc : Word) : Nat := (pc - f.entry).toNat / 4

/-- RV64 point lookup uses the shared indexed view. -/
def typedViewAt (f : Fn) : Word → Option TyView :=
  TyView.atPc f.size (ptOf f) f.pcOf f.tyAt (styView f)

/-- A closed linked RV64 program provides Gen point facts through nested calls.
    Callee entry bindings stay local to the active frame. -/
theorem points_of_closed_program {c : Code} {T : TokEnv} {fs : List Fn}
    {root : Typed.PointFrame} {owner : Word → Option Fn} {w : Nat → Word}
    (checked : Typed.Prog.check c [] fs = true)
    (ready : root.Ready T (Typed.Prog.frameTable [] fs))
    (owns : ∀ {pc g}, owner pc = some g → root.domain.mem pc)
    (unique : ∀ {pc f g d}, (f, d) ∈ Typed.Prog.frameTable [] fs →
      Shared.Dom.mem [(f.entry, 4 * f.size)] pc → owner pc = some g → f = g) :
    Gen.PointsHold (M := Lowered.mach)
      (TyView.linkedView owner typedViewAt)
      c root.domain root.entry w := by
  intro u steps live V found
  change TyView.linkedView owner typedViewAt u.pc = some V at found
  have lift {s t : State} (h : Core.Steps (Lowered.mach.step c) (Lowered.mach.inD root.domain) s t) :
      Core.Steps (Step c Perm.top) (fun v => root.domain.mem v.pc) s t := by
    induction h with
    | refl => exact .refl _
    | step hd hs _ ih => exact .step hd.1 hs ih
  obtain ⟨g, V', hOwner, hview, rfl⟩ := TyView.linkedView_some found
  have inv := Typed.reach_closed_points checked ready (lift steps) (owns hOwner) live
  obtain ⟨active, _, ⟨point, _⟩, activeReady, _⟩ := inv
  obtain ⟨j, ι, F, S, hS, hj, hpc, holds, _⟩ := point
  have body := (Typed.Prog.closed_frameTable_sound (T := T) checked).bodies _ _ activeReady.member
  have structureOk := Fn.structOk_spec (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp body).1).1
  have covers : Shared.Dom.mem [(active.fn.entry, 4 * active.fn.size)] u.pc := by
    rw [hpc]
    exact active.fn.pcOf_mem structureOk hj
  have ownerEq := unique activeReady.member covers hOwner
  subst g
  obtain ⟨k, S', hk, hpc', ht, eq⟩ := TyView.atPc_some hview
  have same := Track.Fn.pcOf_inj (f := active.fn) structureOk.size hj hk (hpc.symm.trans hpc'.symm)
  subst k
  rw [hS] at ht
  cases ht
  subst V'
  have view := styView_holds (fun _ _ h => active.fn.entryVal_reg structureOk active.args.1 active.entry h)
    holds
  have current : Gen.regN (M := Lowered.mach) u = regN u := by
    funext r
    by_cases hr : r < 32 <;> simp [Gen.regN, Lowered.mach, regN, hr]
  rw [current]
  exact ⟨ι, view.withoutEntry⟩


/-- Instruction extents are the RV64 owner test for the shared linked lookup. -/
def linkedOwner (fs : List Fn) : Word → Option Fn :=
  TyView.ownerAt (fun f p => Shared.Dom.mem [(f.entry, 4 * f.size)] p) fs

theorem points_of_closed_table {c : Code} {T : TokEnv} {fs : List Fn}
    {root : Typed.PointFrame} {w : Nat → Word}
    (checked : Typed.Prog.check c [] fs = true)
    (ready : root.Ready T (Typed.Prog.frameTable [] fs))
    (covers : ∀ f ∈ (Typed.Prog.frameTable [] fs).map Prod.fst,
      Shared.Dom.sub [(f.entry, 4 * f.size)] root.domain)
    (disjoint : ∀ a ∈ (Typed.Prog.frameTable [] fs).map Prod.fst,
      ∀ b ∈ (Typed.Prog.frameTable [] fs).map Prod.fst, a ≠ b → ∀ pc,
        Shared.Dom.mem [(a.entry, 4 * a.size)] pc → ¬ Shared.Dom.mem [(b.entry, 4 * b.size)] pc) :
    Gen.PointsHold (M := Lowered.mach)
      (TyView.linkedView (linkedOwner ((Typed.Prog.frameTable [] fs).map Prod.fst)) typedViewAt)
      c root.domain root.entry w := by
  apply points_of_closed_program checked ready
  · intro pc g lookup
    have ⟨member, inside⟩ := TyView.ownerAt_some lookup
    exact covers g member pc inside
  · intro pc f g d member inside lookup
    exact TyView.ownerAt_agrees lookup (List.mem_map.2 ⟨_, member, rfl⟩) inside disjoint

/-- The type at `pc` entails each fact. -/
def uniCheck (side : Bool) (f : Fn) (pc : Word) (fs : List Tm) : Bool :=
  Gen.viewCheck (typedViewAt f) side pc fs

/-- Every cut's unary facts follow from the types at its points. -/
def Cert.uniOkWith (fL fR : Fn) (X : Cert) : Bool :=
  X.cuts.all fun C => (C.retL || uniCheck false fL C.pcL C.uniL) && uniCheck true fR C.pcR C.uniR

theorem uniCheck_sound {side : Bool} {f : Fn} {pc : Word} {fs : List Tm}
    (h : uniCheck side f pc fs = true) (hst : f.StructSpec) {T : TokEnv} {a : Val × TokFp}
    {s0 u : State} (hpt : PtInv f T a s0 u) (hpc : u.pc = pc) (hx : u.exit = none) :
    ∀ t ∈ fs, t.B (uniEnv side s0 u) = true := by
  intro t ht
  unfold uniCheck Gen.viewCheck at h
  rcases Bool.or_eq_true_iff.1 h with empty | entails
  · simp only [List.isEmpty_iff] at empty
    rw [empty] at ht
    cases ht
  · cases found : typedViewAt f pc with
    | none => rw [found] at entails; cases entails
    | some V =>
      rw [found] at entails
      obtain ⟨k, S, hk, hpcf, hS, rfl⟩ := TyView.atPc_some found
      obtain ⟨ι, F, hI⟩ := hpt hx k hk (hpc.trans hpcf.symm) S hS
      exact styEntails_sound (List.all_eq_true.1 entails t ht)
        (fun r x hr => f.entryVal_reg hst a.1 s0 hr) hI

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

/-- The point invariants of a run (semantic evidence): every state a run from `s0` reaches
    satisfies its point's type. The type checker gives it by `reach_inv`
    (`pointsHold_of_check`); a hand proof may give it directly. -/
def PointsHold (f : Fn) (T : TokEnv) (a : Val × TokFp) (s0 : State) (c : Code) (D : Dom) :
    Prop :=
  ∀ u, Steps c D s0 u → PtInv f T a s0 u

/-- **Adapter.** A function the type checker accepts (no calls, total) has its point invariants
    on every run from an entry its signature admits. -/
theorem pointsHold_of_check {f : Fn} {T : TokEnv} {a : Val × TokFp} {s0 : State} {c : Code}
    {D : Dom} (h : f.check c = true) (hp : f.sig.isPartial = false) (hnc : f.callees = [])
    (hDf : ∀ k < f.size, D.mem (f.pcOf k)) (he : Entry D f.entry s0)
    (hpre : (f.sig.spec T).pre a s0) : PointsHold f T a s0 c D :=
  reach_inv h hp hnc hDf he hpre

/-- `uni_soundZ` from the point invariants of both runs (no type check). -/
theorem uni_soundZ_of_points {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hsL : fL.StructSpec) (hsR : fR.StructSpec) (hu : X.uniOkWith fL fR = true)
    {s t : State} {a b : Val × TokFp}
    (hPL : PointsHold fL T a s cL [(fL.entry, 4 * fL.size)])
    (hPR : PointsHold fR T b t cR [(fR.entry, 4 * fR.size)])
    (hr : ∀ r, t.reg r = s.reg r) :
    X.UniFrom cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] s t := by
  intro C hC
  have h := List.all_eq_true.1 hu C hC
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hret u hs hpc hx f hf _ => ?_, fun u hs hpc hx f hf hok => ?_⟩
  · rw [hret] at h1
    exact uniCheck_sound (by simpa using h1) hsL (hPL u hs) hpc hx f hf
  · have := uniCheck_sound h2 hsR (hPR u hs) hpc hx f hf
    rw [Tm.B, uni_eval (ρ := uniEnv true s u) (ρ' := uniEnv true t u) (fun i hi => by
      simp [uniEnv, regN, hi, hr]) (fun _ => rfl) f hok]
    exact this

/-- `uni_sound` with the right run entered in `t` (the left entry's registers, any memory):
    the checker adapter over `uni_soundZ_of_points`. -/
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
  exact uni_soundZ_of_points hsL hsR hu
    (pointsHold_of_check hcL hpL' hnL (fun k hk => fL.pcOf_mem hsL hk) heL hpL)
    (pointsHold_of_check hcR hpR' hnR (fun k hk => fR.pcOf_mem hsR hk) heR hpR) hr

/-- What an accepted relational certificate with an entry zone says (semantic): from a left
    entry `s` and a right entry `t` equal to it outside the zone, with the certificate's entry
    and unary facts, every pair of finished runs meets `ObsFrom`. -/
def ZoneEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) :
    Prop :=
  ∀ s t l r, s.pc = eL → RelEntry DL DR s → X.Pre s → X.UniFrom cL DL cR DR s t →
    ZoneEntry X.entryZone eR s t → Run cL DL s l → Run cR DR t r → ObsFrom X.obs s l r t.mem

/-- **Adapter.** The relational checker's result as `ZoneEquiv` (`checkV_soundZ`). -/
theorem zoneEquiv_of_checkV {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : checkV cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    ZoneEquiv cL DL eL cR DR eR X :=
  fun _ _ _ _ hpc hent hpre uni zt rl rr => checkV_soundZ h ht hpc hent hpre uni zt rl rr

/-- **Total equivalence from entries that differ in a zone, from semantic evidence.** Both
    functions meet their signatures (`Meets`, by a checker or by hand), the pair meets
    `ZoneEquiv`, and the entry facts of the certificate hold. -/
theorem equiv_of_meets_leftZ {cL cR : Code} {DL DR : Dom} {eL eR : Word} {σL σR : Sig}
    {X : Cert} {T : TokEnv}
    (mL : Meets cL DL eL T σL) (mR : Meets cR DR eR T σR) (hrel : ZoneEquiv cL DL eL cR DR eR X)
    (s t : State) (a b : Val × TokFp) (heL : Entry DL eL s) (hpL : σL.Pre T a.1 a.2 s)
    (heR : Entry DR eR t) (hpR : σR.Pre T b.1 b.2 t) (hXpre : X.Pre s)
    (huni : X.UniFrom cL DL cR DR s t) (zt : ZoneEntry X.entryZone eR s t) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR t sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR t sR → (σR.spec T).Done b t sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR t sR → ObsFrom X.obs s sL sR t.mem) := by
  have eL := mL a s heL hpL
  have eR := mR b t heR hpR
  obtain ⟨sL, hsL, _⟩ := Exec.run_exists eL
  obtain ⟨sR, hsR, _⟩ := Exec.run_exists eR
  have hent : RelEntry DL DR s :=
    ⟨heL.live, heL.ret, by rw [← zt.regs]; exact heR.ret, heL.retAligned⟩
  exact ⟨⟨sL, sR, hsL, hsR⟩, Exec.run_all eL, Exec.run_all eR,
    fun l r rl rr => hrel s t l r heL.pc hent hXpre huni zt rl rr⟩

/-- **Total equivalence from entries that differ in a zone** (checker adapter over
    `equiv_of_meets_leftZ`). `equiv_of_typed_left` for a certificate with an entry zone: the
    right function entered in `t`, which is the left entry `s` (at the right entry) except in
    the `X.entryZone` bytes below `sp`. Its signature reads no memory contents (`memFree`), so
    it admits `t`. -/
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
  exact equiv_of_meets_leftZ (Fn.check_sound_leaf fL cL T hcL hnL hpL')
    (Fn.check_sound_leaf fR cR T hcR hnR hpR') (zoneEquiv_of_checkV hck ht) s t a a heL hpL heR hpR
    (sigPre2_sound hpre hpL hpR0) (uni_soundZ hcL hcR hnL hnR hpL' hpR' hu heL hpL heR hpR zt.regs) zt

end NoCompiler.Rel
