import NoCompiler.Generic.Point
import NoCompiler.A64.Sound.Main
import NoCompiler.A64.Rel.TypedView

/-!
# The AArch64 point types hold at every reachable point (leaf functions)

docs/rel/type-guided.md §2. `point_sound` (A64/Sound/Main.lean) states that a point reaches the
return or another point (`Reach`), which allows intermediate states (a call's callee run). For a
leaf function (no call, register call, tail call or system call: `Fn.leaf`) every instruction is
one step, so the point types hold at every state the run reaches inside the function:

* `point_step`: from a point, one step (of `A64.Step c Perm.top`, the relational checker's
  machine) leads out of the domain or to a point (the per-case lemmas of `point_sound`);
* `reach_at`: every state reachable from a typed entry, live and at point `k`, satisfies `Holds`
  for the type at `k`;
* `uniFrom_of_typed`: with `uniOkWith`, the unary facts of the cuts hold on the runs
  (`Gen.UniFromG`), which `checkU_sound` needs;
* `equiv_of_sigU`: total equivalence from `checkU` whose hypotheses are only the two signatures'
  entry conditions (as `equiv_of_sig`).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-- The instruction at point `k` is not a call, register call, tail call or system call. -/
def Fn.leafAt (f : Fn) (c : Code) (k : Nat) : Bool :=
  match instrAt c (f.pcOf k) with
  | some (.bl _) | some (.blr _) | some (.system false _) => false
  | some (.b off) => (f.callees.lookup (f.pcOf k + off)).isNone
  | _ => true

/-- Every point is `leafAt`. -/
def Fn.leaf (f : Fn) (c : Code) : Bool := (List.range f.size).all (f.leafAt c)

/-- One step from a point of a leaf function: out of the domain, or to a point. -/
theorem point_step {f : Fn} {c : Code} {D : Dom} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) (hleaf : f.leaf c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry D f.entry s0)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (a : Nat × Val) (s s' : Arm64.State)
    (hat : At f (f.env T ιp F s0) a s) (hstep : A64.Step c Perm.top s s') :
    ¬ InD D s' ∨ ∃ a', At f (f.env T ιp F s0) a' s' := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  obtain ⟨hs, -, hn, -⟩ := structOk_spec hst
  have hE := env_caps hst hpre
  have hι : ∀ y ∈ f.sig.params, ι y = ιp y := fun y hy => by
    rw [h.prot y (param_protected hy)]; exact entryVal_param hn ιp s0 hy
  have C : RuleCtx f (f.env T ιp F s0) ((Sig.spec f.sig T).perm (ιp, F) s0) s ι := by
    refine ⟨hst, hE, perm_caps hst hι, fun x hx => h.mem.rd x (hmap.1 x hx), perm_caps_w hst hι,
      fun x hx => h.mem.wr x (hmap.2 x hx), fun x hx => ?_, fun p hp => ?_, hpre.2.2.2.2.2,
      fun x hx => ⟨_, by simp [Spec.perm, Sig.spec]; exact .inr rfl, hx⟩, caps_stack hst hpre hι,
      fun _ h => h, fun _ => ⟨id, id⟩⟩
    · have hm : (Reg.sp, x) ∈ f.regVar := by unfold Fn.spVar at hx; exact lookup_mem hx
      rw [h.prot x (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩)))]
      exact entryVal_reg hn ιp s0 hm
    · rw [h.prot p.2 (List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩))]
      exact entryVal_v hn ιp s0 hp
  have hi0 := hck k hk
  have hlk := List.all_eq_true.1 hleaf k (List.mem_range.2 hk)
  unfold Fn.instr at hi0
  rw [hS] at hi0
  cases hi : instrAt c (f.pcOf k) with
  | none =>
    rw [hi] at hi0
    simp only at hi0
    cases hx : extAt c (f.pcOf k) with
    | none => rw [hx] at hi0; cases hi0
    | some e =>
    rw [hx] at hi0
    unfold Fn.extRule at hi0
    obtain ⟨-, hi0⟩ := Bool.and_eq_true_iff.mp hi0
    simp only [List.all_eq_true] at hi0
    have hx' : extAt c s.pc = some e := by rw [hpc]; exact hx
    obtain ⟨p, hp, hpc', h'⟩ := ext_sound h hpc e
    rw [(Step.extension hx' hstep).1]
    obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h' (hi0 p hp)
    obtain ⟨hk', h'', -, -⟩ := edgeOk_sound hs hE h' hok'
    exact .inr ⟨(p.1, IExpr.upd ι θ), ⟨hk', hpc', S'', hS'', h''⟩⟩
  | some i =>
    rw [hi] at hi0
    simp only at hi0
    have hi' : instrAt c s.pc = some i := by rw [hpc]; exact hi
    have hdef : f.succsOk k S i = true → ¬ InD D s' ∨ ∃ a', At f (f.env T ιp F s0) a' s' := by
      intro hi0
      unfold Fn.succsOk at hi0
      obtain ⟨hscalar, hi0⟩ := Bool.and_eq_true_iff.mp hi0
      cases hsu : f.succs k S i with
      | none => rw [hsu] at hi0; cases hi0
      | some outs =>
        rw [hsu] at hi0
        simp only [List.all_eq_true] at hi0
        obtain ⟨hok, -, p, hp, hpc', ι', h', -⟩ := checkedSuccs_sound C h hpc hsu hscalar
        rw [step_det hi' (Rel.instrOk_mono (Shared.Perm.le_top _) hok) hstep]
        obtain ⟨S'', θ, hS'', hok'⟩ := edge_sound hs hE h' (hi0 p hp)
        obtain ⟨hk', h'', -, -⟩ := edgeOk_sound hs hE h' hok'
        exact .inr ⟨(p.1, IExpr.upd ι' θ), ⟨hk', hpc', S'', hS'', h''⟩⟩
    unfold Fn.ruleAt at hi0
    have hi0 := (Bool.and_eq_true_iff.mp hi0).2
    unfold Fn.leafAt at hlk
    rw [hi] at hlk
    split at hi0
    · -- the return
      have hr := ret_sound hst he hpre h hi0
      obtain ⟨hret, -⟩ := Lower.checkIndirect_sound h.run ((Sig.spec f.sig T).perm (ιp, F) s0)
        (Lower.checkIndirect_ret (.gpr 30#5) s.pc)
      rw [step_det hi' (Rel.instrOk_mono (Shared.Perm.le_top _) hret) hstep]
      exact .inl hr.1
    · simp at hlk
    · simp at hlk
    · split at hi0
      · rename_i hcallee
        simp only at hlk
        rw [Option.isNone_iff_eq_none] at hlk
        rw [hlk] at hcallee
        cases hcallee
      · exact hdef hi0
    · simp at hlk
    · exact hdef hi0

/-- The entry point's type holds at a typed entry state. -/
theorem at_entry {f : Fn} {c : Code} {D : Dom} (h : f.check c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0) :
    ∃ a, At f (f.env T ιp F s0) a s0 := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, -⟩ := h
  obtain ⟨hs, -⟩ := structOk_spec hst
  have hE := env_caps hst hpre
  have h0 := init_holds hst he hpre
  obtain ⟨S0, θ, hS0, hok⟩ := edge_sound hs hE h0 hentry
  obtain ⟨hk0, h1, -, -⟩ := edgeOk_sound hs hE h0 hok
  exact ⟨(0, IExpr.upd (f.entryVal ιp s0) θ), hk0, by simp [Fn.pcOf, he.pc], S0, hS0, h1⟩

/-- Along any run inside the domain from a point (or from outside the domain), every state is
    outside the domain or at a point. -/
theorem steps_at {f : Fn} {c : Code} {D : Dom} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) (hleaf : f.leaf c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem) {s u : Arm64.State}
    (hs : Core.Steps (A64.Step c Perm.top) (InD D) s u)
    (h0 : ¬ InD D s ∨ ∃ a, At f (f.env T ιp F s0) a s) :
    ¬ InD D u ∨ ∃ a, At f (f.env T ιp F s0) a u := by
  classical
  have h := Generic.reach_inv (inD := InD D)
    (atPoint := fun v => ∃ a, At f (f.env T ιp F s0) a v)
    (s := s) (t := u) (step := A64.Step c Perm.top)
    (fun hd => h0.resolve_left (fun hn => hn hd))
    (fun hd hstep ⟨a, ha⟩ hnext =>
      (point_step hst hck hleaf he hpre hmap a _ _ ha hstep).resolve_left (fun hn => hn hnext))
    hs
  by_cases hd : InD D u
  · exact .inr (h hd)
  · exact .inl hd

theorem pcOf_sub {f : Fn} (hst : f.structOk = true) {k : Nat} (hk : k < f.size) :
    (f.pcOf k - f.entry).toNat = 4 * k := by
  obtain ⟨-, -, -, -, -, -, -, -, hsz⟩ := structOk_spec hst
  unfold Fn.pcOf
  rw [show f.entry + BitVec.ofNat 64 (4 * k) - f.entry = BitVec.ofNat 64 (4 * k) by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The point types hold on the runs (leaf functions).** Every state a run from a typed entry
    reaches inside the function, live, at the point `k`, satisfies the type at `k`. -/
theorem reach_at {f : Fn} {c : Code} (h : f.check c = true) (hleaf : f.leaf c = true) {T : TokEnv} {ιp : Val} {F : TokFp} {s0 : Arm64.State}
    (he : Entry [(f.entry, 4 * f.size)] f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem) {u : Arm64.State}
    (hs : Core.Steps (A64.Step c Perm.top) (InD [(f.entry, 4 * f.size)]) s0 u)
    (hlive : u.status = .Running) {k : Nat} (hk : k < f.size) (hpc : u.pc = f.pcOf k) :
    ∃ S ι, f.tyAt k = some S ∧ Holds f (f.env T ιp F s0) S u ι := by
  have h' := h
  unfold Fn.check at h'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h'
  obtain ⟨⟨hst, -⟩, hck⟩ := h'
  rcases steps_at hst hck hleaf he hpre hmap hs (.inr (at_entry h he hpre)) with
    hout | ⟨⟨k', ι⟩, hk', hpc', S, hS, hH⟩
  · exact absurd ⟨by rw [hpc]; exact pcOf_mem hst hk, hlive⟩ hout
  · have : k' = k := by
      have e := congrArg (fun p => (p - f.entry).toNat) (hpc'.symm.trans hpc)
      simp only [pcOf_sub hst hk, pcOf_sub hst hk'] at e
      omega
    subst this
    exact ⟨S, ι, hS, hH⟩

end NoCompiler.A64

namespace NoCompiler.A64.Rel
open NoCompiler.Rel NoCompiler.Typed Arm64

/-- What a typed side gives the relational checker: the function checks, is a leaf, total. -/
def typedLeafOk (f : Fn) (c : Code) : Bool :=
  f.check c && f.leaf c && !f.sig.isPartial

theorem viewAt_some {f : Fn} {pc : Word} {V : TyView} (h : viewAt f pc = some V) :
    ∃ k S, k < f.size ∧ f.pcOf k = pc ∧ f.tyAt k = some S ∧ V = tyView f S := by
  unfold viewAt at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    cases hS : f.tyAt ((pc - f.entry).toNat / 4) with
    | none => rw [hS] at h; cases h
    | some S => rw [hS] at h; cases h; exact ⟨_, S, hc.1, hc.2, hS, rfl⟩
  · cases h

/-- The unary facts of one side's cuts hold at every reachable state at the cut's pc. -/
theorem uni_of_typed {f : Fn} {c : Code} (hok : typedLeafOk f c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry [(f.entry, 4 * f.size)] f.entry s0)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem) {w : Nat → Word}
    (hw : ∀ r : NoCompiler.Reg, w r.val = A64.reg s0 r) (side : Bool) (pc : Word) (fs : List Tm)
    (hu : uniCheck side f pc fs = true) (u : Arm64.State)
    (hs : Core.Steps (A64.Step c Perm.top) (InD [(f.entry, 4 * f.size)]) s0 u) (hpc : u.pc = pc)
    (hlive : u.status = .Running) (m : Mem) :
    ∀ t ∈ fs, t.B (viewEnv side w (Rel.Gen.regN (M := mach) u) m) = true := by
  simp only [typedLeafOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hc, hleaf⟩, -⟩ := hok
  intro t ht
  unfold uniCheck at hu
  rcases Bool.or_eq_true_iff.1 hu with hu | hu
  · simp [List.isEmpty_iff] at hu; subst hu; cases ht
  · cases hv : viewAt f pc with
    | none => rw [hv] at hu; cases hu
    | some V =>
      rw [hv] at hu
      obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hv
      have hst : f.structOk = true := by
        unfold Fn.check at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
      obtain ⟨S', ι, hS', hH⟩ := A64.reach_at hc hleaf he hpre hmap hs hlive hk (hpc.trans hpk.symm)
      rw [hS] at hS'; cases hS'
      obtain ⟨-, -, hn, -⟩ := structOk_spec hst
      have hV := tyView_holds (h' := Rel.Gen.regN (M := mach) u) hw
        (fun r => by simp [Rel.Gen.regN, mach, regN_val, r.isLt]) hn hpre.2.1 hH
      exact TyView.entailsAll_sound hu hV m t ht

/-- **The cuts' unary facts from the two typed functions** (`UniFromG`, what `checkU_sound`
    assumes), when both are typed leaf functions and `uniOkWith` checked the facts. -/
theorem uniFrom_of_typed {fL fR : Fn} {cL cR : Code} {X : Rel.Cert}
    (hL : typedLeafOk fL cL = true) (hR : typedLeafOk fR cR = true)
    (hu : uniOkWith fL fR X = true) {T : TokEnv} {s : Arm64.State} {a b : Val × TokFp}
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : (Sig.spec fL.sig T).pre a s)
    (hmL : Mapped ((Sig.spec fL.sig T).perm a s) s.mem)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPC fR.entry))
    (hpR : (Sig.spec fR.sig T).pre b (s.setPC fR.entry))
    (hmR : Mapped ((Sig.spec fR.sig T).perm b (s.setPC fR.entry)) (s.setPC fR.entry).mem) :
    Rel.Gen.UniFromG (M := mach) X cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] s
      (s.setPC fR.entry) := by
  intro C hC
  have hc := List.all_eq_true.1 hu C hC
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hcL, hcR⟩ := hc
  refine ⟨fun hret u hs hpc hlive g hg _ => ?_, fun v hs hpc hlive g hg _ => ?_⟩
  · rcases hcL with h | h
    · rw [hret] at h; cases h
    · exact uni_of_typed hL heL hpL hmL (fun r => regN_val s r) false _ _ h u hs hpc hlive _ g hg
  · exact uni_of_typed hR heR hpR hmR (fun r => regN_val s r) true _ _ hcR v hs hpc hlive _ g hg

/-- **Total equivalence with the cuts' unary facts from the types** (`equiv_of_sig` for
    `checkU`): the facts the relational certificate assumed at its cuts are discharged by the two
    typed checkers (`uniFrom_of_typed`), so the hypotheses are again only the two signatures'
    entry conditions. -/
theorem equiv_of_sigU {cL cR : Code} {fL fR : Fn} {T : TokEnv} {X : Rel.Cert}
    (hL : typedLeafOk fL cL = true) (hR : typedLeafOk fR cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hpe : PartialEquiv cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry
      (PreU cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] fR.entry X) (obsOf X))
    (huni : uniOkWith fL fR X = true)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (_hout : outsOk fL.sig fR.sig X = true)
    (s : Arm64.State) (a b : Val × TokFp)
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : (Sig.spec fL.sig T).pre a s)
    (hmL : Mapped ((Sig.spec fL.sig T).perm a s) s.mem)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPC fR.entry))
    (hpR : (Sig.spec fR.sig T).pre b (s.setPC fR.entry))
    (hmR : Mapped ((Sig.spec fR.sig T).perm b (s.setPC fR.entry)) (s.setPC fR.entry).mem)
    (hkL : Protected cL ((Sig.spec fL.sig T).perm a s))
    (hkR : Protected cR ((Sig.spec fR.sig T).perm b (s.setPC fR.entry))) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (Sig.spec fL.sig T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR →
      (Sig.spec fR.sig T).Done b (s.setPC fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL →
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR → (obsOf X).Eq s sL sR) := by
  have okL := hL
  have okR := hR
  simp only [typedLeafOk, Bool.and_eq_true, Bool.not_eq_true'] at okL okR
  exact equiv_of_meets (Fn.check_sound fL cL T okL.1.1 hnL okL.2)
    (Fn.check_sound fR cR T okR.1.1 hnR okR.2) hpe s a b heL hpL hmL heR hpR hmR hkL hkR
    ⟨sigPre2_sound hpre hpL hpR, uniFrom_of_typed hL hR huni heL hpL hmL heR hpR hmR⟩

/-- `equiv_of_sigU` on every input of the left function, when the right signature asks no more
    (`sigWeaker`, as `equiv_of_sig_left`). -/
theorem equiv_of_sigU_left {cL cR : Code} {fL fR : Fn} {T : TokEnv} {X : Rel.Cert}
    (hL : typedLeafOk fL cL = true) (hR : typedLeafOk fR cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hpe : PartialEquiv cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry
      (PreU cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] fR.entry X) (obsOf X))
    (huni : uniOkWith fL fR X = true)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (hout : outsOk fL.sig fR.sig X = true)
    (hw : sigWeaker fL.sig fR.sig = true)
    (s : Arm64.State) (a : Val × TokFp)
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : (Sig.spec fL.sig T).pre a s)
    (hmL : Mapped ((Sig.spec fL.sig T).perm a s) s.mem)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPC fR.entry))
    (hkL : Protected cL ((Sig.spec fL.sig T).perm a s))
    (hkR : Protected cR ((Sig.spec fL.sig T).perm a s)) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (Sig.spec fL.sig T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR →
      (Sig.spec fR.sig T).Done a (s.setPC fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL →
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_sigU hL hR hnL hnR hpe huni hpre hout s a a heL hpL hmL heR
    (sigWeaker_sound hw hpL fR.entry) (mapped_weaker hw hpL fR.entry hmL) hkL
    (protected_weaker hw hpL fR.entry hkR)

end NoCompiler.A64.Rel
