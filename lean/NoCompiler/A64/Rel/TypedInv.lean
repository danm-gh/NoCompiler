import NoCompiler.Generic.Point
import NoCompiler.A64.Sound.Prog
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

/-- A local instruction preserves its activation, or returns out of the domain. -/
theorem local_point_step {f : Fn} {c : Code} {D : Dom} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry D f.entry s0)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (a : Nat × Val) (hlk : f.leafAt c a.1 = true) (s s' : Arm64.State)
    (hat : At f (f.env T ιp F s0) a s) (hstep : A64.Step c Perm.top s s') :
    ¬ InD D s' ∨ ∃ a', At f (f.env T ιp F s0) a' s' := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  have hs := (structOk_spec hst).1
  have C := ruleCtx_of_entry hst hpre hmap h
  have hE := C.caps
  have hi0 := hck k hk
  dsimp only at hlk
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
      obtain ⟨a', hok, _, hat', _⟩ := checked_point_succ C h hk hpc hi0
      rw [step_det hi' (Rel.instrOk_mono (Shared.Perm.le_top _) hok) hstep]
      exact .inr ⟨a', hat'⟩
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

/-- One step from a point of a leaf function. -/
theorem point_step {f : Fn} {c : Code} {D : Dom} (hst : f.structOk = true)
    (hck : ∀ k < f.size, f.instr c k = true) (hleaf : f.leaf c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry D f.entry s0)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (a : Nat × Val) (s s' : Arm64.State)
    (hat : At f (f.env T ιp F s0) a s) (hstep : A64.Step c Perm.top s s') :
    ¬ InD D s' ∨ ∃ a', At f (f.env T ιp F s0) a' s' :=
  local_point_step hst hck he hpre hmap a
    (List.all_eq_true.1 hleaf a.1 (List.mem_range.2 hat.1)) s s' hat hstep

/-- The entry point's type holds at a typed entry state. -/
theorem at_entry {f : Fn} {c : Code} {D : Dom} (h : f.check c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry D f.entry s0) (hpre : Sig.Pre f.sig T ιp F s0) :
    ∃ a, At f (f.env T ιp F s0) a s0 := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, -⟩ := h
  exact at_entry_of_edge hst hentry he hpre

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
    (fun _ hstep ⟨a, ha⟩ hnext =>
      (point_step hst hck hleaf he hpre hmap a _ _ ha hstep).resolve_left (fun hn => hn hnext))
    hs
  by_cases hd : InD D u
  · exact .inr (h hd)
  · exact .inl hd

/-- A dynamic activation with its own entry state, valuation, and loans. -/
structure PointFrame where
  fn : Fn
  entryState : Arm64.State
  parameters : Val
  loans : TokFp
  domain : Dom

def PointFrame.atPoint (T : TokEnv) (frame : PointFrame) (s : Arm64.State) : Prop :=
  ∃ a, At frame.fn (frame.fn.env T frame.parameters frame.loans frame.entryState) a s

/-- Reopen the entry and continuation of a checked call for a linked body.
    The continuation is saved in the proof until the callee actually returns. -/
theorem CalleeRun.pointFrame {f : Fn} {c : Code} {P : Perm} {D Dg : Dom}
    {T : TokEnv} {a : Val × TokFp} {s : Arm64.State} {R : Arm64.State → Prop}
    (run : CalleeRun c P D Dg f.entry T f.sig a s R) (checked : f.check c = true) :
    let frame : PointFrame := ⟨f, s, a.1, a.2, Dg⟩
    frame.atPoint T s ∧ ((Sig.spec f.sig T).callContract a Dg f.entry s).Holds P s ∧
    ∀ t, ¬ InD Dg t → (Sig.spec f.sig T).Done a s t →
      Frame ((Sig.spec f.sig T).perm a s) s.mem t.mem → R t := by
  obtain ⟨_, _, entry, pre, _, loans, finish⟩ := run
  exact ⟨at_entry checked entry pre, (Sig.spec f.sig T).callContract_holds a entry loans,
    fun t outside done frame => finish t ⟨outside, done, frame⟩⟩

/-- Reconstruct the suspended caller's checked point from its call-resumption edge. -/
theorem PointFrame.resumeAt {caller : PointFrame} {T : TokEnv} {k : Nat} {S : Ty}
    {t : Arm64.State}
    (checked : caller.fn.structOk = true)
    (pre : Sig.Pre caller.fn.sig T caller.parameters caller.loans caller.entryState)
    (edge : caller.fn.edge (some k) S (k + 1) = true)
    (pc : t.pc = caller.fn.pcOf (k + 1))
    (post : ∃ ι, Holds caller.fn
      (caller.fn.env T caller.parameters caller.loans caller.entryState) S t ι) :
    caller.atPoint T t := by
  obtain ⟨ι, holds⟩ := post
  have caps := env_caps checked pre
  have structureOk := (structOk_spec checked).1
  obtain ⟨S', θ, hS', hok⟩ := edge_sound structureOk caps holds edge
  obtain ⟨hk, ht, _, _⟩ := edgeOk_sound structureOk caps holds hok
  exact ⟨(k + 1, IExpr.upd ι θ), hk, pc, S', hS', ht⟩

/-- Entry and return evidence retained for a resolved ordinary call. -/
def PointFrame.CallContinuation (caller : PointFrame) (T : TokEnv) (c : Code) (table : List (Fn × Dom))
    (t : Arm64.State) : Prop :=
  ∃ callee : PointFrame, (callee.fn, callee.domain) ∈ table ∧
      callee.entryState = t ∧ callee.atPoint T t ∧
      callee.fn.check c = true ∧ Entry callee.domain callee.fn.entry t ∧
      Sig.Pre callee.fn.sig T callee.parameters callee.loans t ∧
      Mapped ((Sig.spec callee.fn.sig T).perm (callee.parameters, callee.loans) t) t.mem ∧
      (∀ u, ¬ InD callee.domain u →
        (Sig.spec callee.fn.sig T).Done (callee.parameters, callee.loans) t u →
        Frame ((Sig.spec callee.fn.sig T).perm (callee.parameters, callee.loans) t)
          t.mem u.mem → u.status = .Running → caller.atPoint T u)

theorem PointFrame.callContinuation {caller : PointFrame} {T : TokEnv}
    {c : Code} {table : List (Fn × Dom)} {D Dg : Dom} {P : Perm} {t : Arm64.State} {target : Word}
    {f : Fn} {g : Sig} {a : Val × TokFp} {k : Nat} {S : Ty} {old : Val}
    (structureOk : caller.fn.structOk = true)
    (pre : Sig.Pre caller.fn.sig T caller.parameters caller.loans caller.entryState)
    (edge : caller.fn.edge (some k) S (k + 1) = true)
    (member : (f, Dg) ∈ table) (targetEq : f.entry = target) (sig : f.sig = g) (hf : f.check c = true)
    (run : CalleeRun c P D Dg target T g a t (fun u =>
      (u.pc = caller.fn.pcOf (k + 1) ∧ ∃ ι, Holds caller.fn
        (caller.fn.env T caller.parameters caller.loans caller.entryState) S u ι ∧
        ∀ v < caller.fn.fresh, ι v = old v) ∨
      (Exited u ∧ MemOk caller.fn
        (caller.fn.env T caller.parameters caller.loans caller.entryState) u.mem))) :
    caller.CallContinuation T c table t := by
  rw [← targetEq, ← sig] at run
  obtain ⟨atCallee, _, finish⟩ := run.pointFrame hf
  obtain ⟨_, _, calleeEntry, calleePre, calleeMapped, _, _⟩ := run
  refine ⟨⟨f, _, a.1, a.2, Dg⟩, member, rfl, atCallee, hf, calleeEntry, calleePre, calleeMapped, ?_⟩
  intro u hu done frame running
  rcases finish u hu done frame with ⟨hpc, ι', hhold, _⟩ | ⟨exited, _⟩
  · exact caller.resumeAt structureOk pre edge hpc ⟨ι', hhold⟩
  · cases exited <;> simp_all

/-- The concrete direct-call step enters its resolved point table and saves a
    continuation which reconstructs the caller point on an ordinary return. -/
theorem PointFrame.directCall {caller : PointFrame} {T : TokEnv} {c : Code} {table : List (Fn × Dom)} {D : Dom}
    {s t : Arm64.State} {k : Nat} {ι : Val} {S : Ty} {off : Word}
    (structureOk : caller.fn.structOk = true) (entry : Entry D caller.fn.entry caller.entryState)
    (pre : Sig.Pre caller.fn.sig T caller.parameters caller.loans caller.entryState)
    (mapped : Mapped ((Sig.spec caller.fn.sig T).perm
      (caller.parameters, caller.loans) caller.entryState) caller.entryState.mem)
    (holds : Holds caller.fn
      (caller.fn.env T caller.parameters caller.loans caller.entryState) S s ι)
    (pc : s.pc = caller.fn.pcOf k)
    (calls : caller.fn.CalleesWith c D T (linkedTarget table)) (decode : instrAt c s.pc = some (.bl off))
    (checked : caller.fn.callOk k S off = true) (step : A64.Step c Perm.top s t)
    (bodyChecked : ∀ f d, (f, d) ∈ table → f.check c = true) :
    caller.CallContinuation T c table t := by
  have ctx := ruleCtx_of_entry structureOk pre mapped holds
  obtain ⟨g, _, Dg, a, _, linked, _, edge, _, run⟩ := call_parts ctx holds pc
    (caps_sep structureOk pre (params_eq_of_holds structureOk holds)) entry.sp calls decode checked
  have ht := step_det decode trivial step
  subst t
  obtain ⟨f, member, target, sig⟩ := linked
  have hf := bodyChecked f Dg member
  exact caller.callContinuation structureOk pre edge member target sig hf run

/-- The concrete register-call step enters its resolved point table and saves a
    continuation which reconstructs the caller point on an ordinary return. -/
theorem PointFrame.registerCall {caller : PointFrame} {T : TokEnv} {c : Code} {table : List (Fn × Dom)} {D : Dom}
    {s t : Arm64.State} {k : Nat} {ι : Val} {S : Ty} {rn : Arm64.Reg}
    (structureOk : caller.fn.structOk = true) (entry : Entry D caller.fn.entry caller.entryState)
    (pre : Sig.Pre caller.fn.sig T caller.parameters caller.loans caller.entryState)
    (mapped : Mapped ((Sig.spec caller.fn.sig T).perm
      (caller.parameters, caller.loans) caller.entryState) caller.entryState.mem)
    (holds : Holds caller.fn
      (caller.fn.env T caller.parameters caller.loans caller.entryState) S s ι)
    (pc : s.pc = caller.fn.pcOf k)
    (calls : caller.fn.CalleesWith c D T (linkedTarget table)) (decode : instrAt c s.pc = some (.blr rn))
    (checked : caller.fn.blrOk k S rn = true) (step : A64.Step c Perm.top s t)
    (bodyChecked : ∀ f d, (f, d) ∈ table → f.check c = true) :
    caller.CallContinuation T c table t := by
  have ctx := ruleCtx_of_entry structureOk pre mapped holds
  obtain ⟨g, _, Dg, a, dst, _, linked, _, edge, _, run⟩ := blr_parts ctx holds pc
    (caps_sep structureOk pre (params_eq_of_holds structureOk holds)) entry.sp calls decode checked
  have ht := step_det decode trivial step
  subst t
  obtain ⟨f, member, target, sig⟩ := linked
  have hf := bodyChecked f Dg member
  exact caller.callContinuation structureOk pre edge member target sig hf run

/-- The result of a concrete return from an activation. -/
def PointFrame.Returned (a : PointFrame) (T : TokEnv) (D : Dom) (t : Arm64.State) : Prop :=
  ¬ InD D t ∧
    (Sig.spec a.fn.sig T).Done (a.parameters, a.loans) a.entryState t ∧
    Frame ((Sig.spec a.fn.sig T).perm (a.parameters, a.loans) a.entryState) a.entryState.mem t.mem

/-- Evidence used to replace the current activation without pushing a return. -/
def PointFrame.TailContinuation (caller : PointFrame) (T : TokEnv) (c : Code) (table : List (Fn × Dom)) (D : Dom)
    (t : Arm64.State) : Prop :=
  ∃ callee : PointFrame, (callee.fn, callee.domain) ∈ table ∧
      callee.entryState = t ∧ callee.atPoint T t ∧
      callee.fn.check c = true ∧ Entry callee.domain callee.fn.entry t ∧
      Sig.Pre callee.fn.sig T callee.parameters callee.loans t ∧
      Mapped ((Sig.spec callee.fn.sig T).perm (callee.parameters, callee.loans) t) t.mem ∧
      (∀ u, ¬ InD callee.domain u →
        (Sig.spec callee.fn.sig T).Done (callee.parameters, callee.loans) t u →
        Frame ((Sig.spec callee.fn.sig T).perm (callee.parameters, callee.loans) t)
          t.mem u.mem → ¬ InD D u ∧
        (Sig.spec caller.fn.sig T).Done (caller.parameters, caller.loans) caller.entryState u ∧
        Frame ((Sig.spec caller.fn.sig T).perm (caller.parameters, caller.loans)
          caller.entryState) caller.entryState.mem u.mem)

/-- A tail call replaces its activation and converts the delegated exit evidence. -/
theorem PointFrame.tailCall {caller : PointFrame} {T : TokEnv} {c : Code} {table : List (Fn × Dom)} {D : Dom}
    {s t : Arm64.State} {k : Nat} {ι : Val} {S : Ty} {off : Word}
    (structureOk : caller.fn.structOk = true) (entry : Entry D caller.fn.entry caller.entryState)
    (pre : Sig.Pre caller.fn.sig T caller.parameters caller.loans caller.entryState)
    (mapped : Mapped ((Sig.spec caller.fn.sig T).perm
      (caller.parameters, caller.loans) caller.entryState) caller.entryState.mem)
    (holds : Holds caller.fn
      (caller.fn.env T caller.parameters caller.loans caller.entryState) S s ι)
    (pc : s.pc = caller.fn.pcOf k)
    (calls : caller.fn.CalleesWith c D T (linkedTarget table)) (decode : instrAt c s.pc = some (.b off))
    (checked : caller.fn.tailOk k S off = true) (step : A64.Step c Perm.top s t)
    (bodyChecked : ∀ f d, (f, d) ∈ table → f.check c = true) :
    caller.TailContinuation T c table D t := by
  have ctx := ruleCtx_of_entry structureOk pre mapped holds
  obtain ⟨g, Dg, a, _, linked, _, _, run⟩ := tail_parts structureOk entry pre ctx holds pc
    (caps_sep structureOk pre (params_eq_of_holds structureOk holds)) calls decode checked
  have ht := step_det decode trivial step
  subst t
  obtain ⟨f, member, target, sig⟩ := linked
  have hf := bodyChecked f Dg member
  rw [← target, ← sig] at run
  obtain ⟨atCallee, _, finish⟩ := run.pointFrame hf
  obtain ⟨_, _, calleeEntry, calleePre, calleeMapped, _, _⟩ := run
  exact ⟨⟨f, _, a.1, a.2, Dg⟩, member, rfl, atCallee, hf, calleeEntry, calleePre, calleeMapped, finish⟩

/-- An SVC may return or exit. Restriction validates the actual successor under
    the activation's permissions, including when the environment is nondeterministic. -/
theorem PointFrame.svcStep {caller : PointFrame} {T : TokEnv} {c : Code}
    {s t : Arm64.State} {k : Nat} {ι : Val} {S : Ty}
    (structureOk : caller.fn.structOk = true)
    (pre : Sig.Pre caller.fn.sig T caller.parameters caller.loans caller.entryState)
    (mapped : Mapped ((Sig.spec caller.fn.sig T).perm
      (caller.parameters, caller.loans) caller.entryState) caller.entryState.mem)
    (holds : Holds caller.fn
      (caller.fn.env T caller.parameters caller.loans caller.entryState) S s ι)
    (pc : s.pc = caller.fn.pcOf k)
    (decode : instrAt c s.pc = some (.system false 0#16))
    (checked : caller.fn.svcOk sysEnv k S = true) (step : A64.Step c Perm.top s t)
    (live : t.status = .Running) : caller.atPoint T t := by
  have ctx := ruleCtx_of_entry structureOk pre mapped holds
  obtain ⟨⟨_, allowed⟩, finish⟩ := svc_sound ctx holds pc decode checked
  rcases finish t (Rel.step_restrict allowed step) with ⟨exited, _⟩ | ⟨_, ι', edge, hpc, ht, _⟩
  · cases exited <;> simp_all
  · exact caller.resumeAt structureOk pre edge hpc ⟨ι', ht⟩

/-- The concrete return establishes the exit and memory evidence that a
    suspended call continuation consumes. -/
theorem PointFrame.returnStep {callee : PointFrame} {T : TokEnv} {c : Code} {D : Dom}
    {s t : Arm64.State} {S : Ty} {ι : Val}
    (structureOk : callee.fn.structOk = true)
    (entry : Entry D callee.fn.entry callee.entryState)
    (pre : Sig.Pre callee.fn.sig T callee.parameters callee.loans callee.entryState)
    (holds : Holds callee.fn
      (callee.fn.env T callee.parameters callee.loans callee.entryState) S s ι)
    (decode : instrAt c s.pc = some (.ret (.gpr 30#5)))
    (checked : callee.fn.retOk S = true) (step : A64.Step c Perm.top s t) :
    ¬ InD D t ∧
    (Sig.spec callee.fn.sig T).Done (callee.parameters, callee.loans) callee.entryState t ∧
    Frame ((Sig.spec callee.fn.sig T).perm (callee.parameters, callee.loans) callee.entryState)
      callee.entryState.mem t.mem := by
  obtain ⟨allowed, _⟩ := Lower.checkIndirect_sound holds.run Perm.top
    (Lower.checkIndirect_ret (.gpr 30#5) s.pc)
  rw [step_det decode allowed step]
  obtain ⟨outside, done⟩ := ret_sound structureOk entry pre holds checked
  exact ⟨outside, done, ret_frame holds⟩

/-- Classify the actual machine successor using the checked instruction rule. -/
theorem PointFrame.checkedStep {a : PointFrame} {T : TokEnv} {c : Code} {table : List (Fn × Dom)} {D : Dom}
    {s t : Arm64.State} (checked : a.fn.check c = true)
    (entry : Entry D a.fn.entry a.entryState)
    (pre : Sig.Pre a.fn.sig T a.parameters a.loans a.entryState)
    (mapped : Mapped ((Sig.spec a.fn.sig T).perm
      (a.parameters, a.loans) a.entryState) a.entryState.mem)
    (calls : a.fn.CalleesWith c D T (linkedTarget table))
    (bodyChecked : ∀ f d, (f, d) ∈ table → f.check c = true)
    (point : a.atPoint T s) (step : A64.Step c Perm.top s t) (live : t.status = .Running) :
    a.atPoint T t ∨ a.Returned T D t ∨ a.CallContinuation T c table t ∨ a.TailContinuation T c table D t := by
  unfold Fn.check at checked
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at checked
  obtain ⟨⟨hst, _⟩, hck⟩ := checked
  obtain ⟨⟨k, ι⟩, hk, hpc, S, hS, holds⟩ := point
  dsimp only at hk hpc hS holds
  have hcheck := hck k hk
  unfold Fn.instr at hcheck
  rw [hS] at hcheck
  have ctx := ruleCtx_of_entry hst pre mapped holds
  have hs := (structOk_spec hst).1
  cases hi : instrAt c (a.fn.pcOf k) with
  | none =>
    rw [hi] at hcheck
    simp only at hcheck
    cases hx : extAt c (a.fn.pcOf k) with
    | none => rw [hx] at hcheck; cases hcheck
    | some e =>
      rw [hx] at hcheck
      unfold Fn.extRule at hcheck
      obtain ⟨_, edges⟩ := Bool.and_eq_true_iff.mp hcheck
      have hex : extAt c s.pc = some e := hpc ▸ hx
      obtain ⟨p, hp, hnext, hholds⟩ := ext_sound holds hpc e
      rw [(Step.extension hex step).1]
      obtain ⟨S', θ, hS', hok⟩ := edge_sound hs ctx.caps hholds (List.all_eq_true.1 edges p hp)
      obtain ⟨hj, hout, _, _⟩ := edgeOk_sound hs ctx.caps hholds hok
      exact .inl ⟨(p.1, IExpr.upd ι θ), hj, hnext, S', hS', hout⟩
  | some i =>
    rw [hi] at hcheck
    simp only at hcheck
    have decode : instrAt c s.pc = some i := hpc ▸ hi
    have localStep : a.fn.succsOk k S i = true → a.atPoint T t := by
      intro hok
      obtain ⟨p, allowed, _, next, _⟩ := checked_point_succ ctx holds hk hpc hok
      rw [step_det decode (Rel.instrOk_mono (Shared.Perm.le_top _) allowed) step]
      exact ⟨p, next⟩
    unfold Fn.ruleAt at hcheck
    have rule := (Bool.and_eq_true_iff.mp hcheck).2
    split at rule
    · exact .inr (.inl (a.returnStep hst entry pre holds decode rule step))
    · exact .inr (.inr (.inl (a.directCall hst entry pre mapped holds hpc calls decode rule step bodyChecked)))
    · exact .inr (.inr (.inl (a.registerCall hst entry pre mapped holds hpc calls decode rule step bodyChecked)))
    · split at rule
      · exact .inr (.inr (.inr (a.tailCall hst entry pre mapped holds hpc calls decode rule step bodyChecked)))
      · exact .inl (localStep rule)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at rule
      obtain ⟨rfl, hsvc⟩ := rule
      exact .inl (a.svcStep hst pre mapped holds hpc decode hsvc step live)
    · exact .inl (localStep rule)

/-- Facts retained with each activation, independent of the current state. -/
structure PointFrame.Ready (a : PointFrame) (T : TokEnv) (table : List (Fn × Dom)) : Prop where
  member : (a.fn, a.domain) ∈ table
  entry : Entry a.domain a.fn.entry a.entryState
  pre : Sig.Pre a.fn.sig T a.parameters a.loans a.entryState
  mapped : Mapped ((Sig.spec a.fn.sig T).perm (a.parameters, a.loans) a.entryState) a.entryState.mem

/-- The top continuation consumes the active activation's exit evidence.
    Lower continuations retain their own activation evidence. -/
inductive PointStack (T : TokEnv) (table : List (Fn × Dom)) (component : Dom) :
    PointFrame → List PointFrame → Prop where
  | root {a} (exit : ∀ t, a.Returned T a.domain t → ¬ InD component t) :
      PointStack T table component a []
  | pending {a caller rest} (ready : caller.Ready T table)
      (resume : ∀ t, a.Returned T a.domain t → t.status = .Running → caller.atPoint T t)
      (below : PointStack T table component caller rest) :
      PointStack T table component a (caller :: rest)

theorem PointStack.replace {T : TokEnv} {table : List (Fn × Dom)} {D : Dom}
    {a b : PointFrame} {stack : List PointFrame}
    (pending : PointStack T table D a stack)
    (exit : ∀ t, b.Returned T b.domain t → a.Returned T a.domain t) :
    PointStack T table D b stack := by
  cases pending with
  | root finish => exact .root fun t actual => finish t (exit t actual)
  | pending ready resume below =>
    exact .pending ready (fun t actual => resume t (exit t actual)) below

/-- Derive stack preservation from the linked checker evidence for an actual step. -/
theorem checkedStackStep {T : TokEnv} {table : List (Fn × Dom)} {D : Dom} {c : Code}
    {a : PointFrame} {stack : List PointFrame} {s t : Arm64.State}
    (bodies : ∀ f d, (f, d) ∈ table → f.check c = true)
    (links : ∀ f d, (f, d) ∈ table → f.CalleesWith c d T (linkedTarget table))
    (point : a.atPoint T s) (step : A64.Step c Perm.top s t) (inside : InD D t)
    (ready : a.Ready T table) (stackOk : PointStack T table D a stack) :
    ∃ b next, Generic.FrameMove (fun _ caller u => caller.atPoint T u) a t stack b next ∧
      b.atPoint T t ∧ b.Ready T table ∧ PointStack T table D b next := by
  rcases a.checkedStep (bodies _ _ ready.member) ready.entry ready.pre ready.mapped
      (links _ _ ready.member) bodies point step inside.2 with localPoint | returned | call | tail
  · exact ⟨a, stack, .stay _, localPoint, ready, stackOk⟩
  · cases stackOk with
    | root exit => exact False.elim (exit t returned inside)
    | pending callerReady resume below =>
      have resumed := resume t returned inside.2
      exact ⟨_, _, .pop _ _ resumed, resumed, callerReady, below⟩
  · obtain ⟨b, member, entryEq, atCallee, _, entry, pre, mapped, continuation⟩ := call
    have bReady : b.Ready T table := ⟨member, by simpa only [entryEq] using entry,
      by simpa only [entryEq] using pre, by simpa only [entryEq] using mapped⟩
    refine ⟨b, a :: stack, .push _ _, atCallee, bReady, .pending ready ?_ stackOk⟩
    intro u exited live
    rw [PointFrame.Returned, entryEq] at exited
    exact continuation u exited.1 exited.2.1 exited.2.2 live
  · obtain ⟨b, member, entryEq, atCallee, _, entry, pre, mapped, continuation⟩ := tail
    have bReady : b.Ready T table := ⟨member, by simpa only [entryEq] using entry,
      by simpa only [entryEq] using pre, by simpa only [entryEq] using mapped⟩
    refine ⟨b, stack, .tail _ _, atCallee, bReady, stackOk.replace ?_⟩
    intro u exited
    rw [PointFrame.Returned, entryEq] at exited
    exact continuation u exited.1 exited.2.1 exited.2.2

/-- Machine-prefix soundness for a linked component with certified frame transitions. -/
theorem reach_linked_points {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 u : Arm64.State}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → Arm64.State → Prop}
    (checked : f.check c = true) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → A64.Step c Perm.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, Generic.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (steps : Core.Steps (A64.Step c Perm.top) (InD D) s0 u) (inside : InD D u) :
    ∃ frame stack, frame.atPoint T u ∧ suspended frame stack := by
  have start : (PointFrame.mk f s0 ιp F D).atPoint T s0 := at_entry checked entry pre
  exact Generic.reach_frames start initial dispatch steps inside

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
    ∃ k S, k < f.size ∧ f.pcOf k = pc ∧ f.tyAt k = some S ∧ V = tyView f S :=
  TyView.atPc_some h

/-- Find the linked function whose code extent contains the current PC. -/
def linkedOwner (fs : List Fn) (pc : Word) : Option Fn :=
  fs.find? fun f => Shared.Dom.mem [(f.entry, 4 * f.size)] pc

theorem linkedOwner_spec {fs : List Fn} {pc : Word} {f : Fn}
    (lookup : linkedOwner fs pc = some f) :
    f ∈ fs ∧ Shared.Dom.mem [(f.entry, 4 * f.size)] pc :=
  ⟨List.mem_of_find?_eq_some lookup, List.find?_some (p := fun g : Fn => Shared.Dom.mem [(g.entry, 4 * g.size)] pc) lookup⟩

theorem linkedOwner_agrees {fs : List Fn} {pc : Word} {f g : Fn}
    (lookup : linkedOwner fs pc = some g) (member : f ∈ fs)
    (inside : Shared.Dom.mem [(f.entry, 4 * f.size)] pc)
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Shared.Dom.mem [(a.entry, 4 * a.size)] p →
      ¬ Shared.Dom.mem [(b.entry, 4 * b.size)] p) : f = g := by
  obtain ⟨found, covers⟩ := linkedOwner_spec lookup
  by_cases equal : f = g
  · exact equal
  · exact False.elim (disjoint f member g found equal pc inside covers)

/-- Linked views keep point facts but omit bindings to the root entry registers. -/
def linkedViewAt (owner : Word → Option Fn) (pc : Word) : Option TyView :=
  (owner pc).bind fun f => (viewAt f pc).map fun V => { V with ent := [] }

/-- Project the active checked point to Gen. The owner table must agree with
    the active frame wherever it provides a view. -/
theorem points_of_linked {c : Code} {D : Dom} {T : TokEnv} {s0 : Arm64.State}
    {owner : Word → Option Fn} {w : Nat → Word}
    (active : ∀ u, Core.Steps (A64.Step c Perm.top) (InD D) s0 u →
      u.status = .Running → ∀ f, owner u.pc = some f →
        ∃ frame : PointFrame, frame.fn = f ∧ frame.atPoint T u ∧
          f.structOk = true ∧ Sig.Pre f.sig T frame.parameters frame.loans frame.entryState) :
    Rel.Gen.PointsHold (M := mach) (linkedViewAt owner) c D s0 w := by
  intro u steps live V hv
  change linkedViewAt owner u.pc = some V at hv
  cases ho : owner u.pc with
  | none => simp [linkedViewAt, ho] at hv
  | some f =>
    simp only [linkedViewAt, ho, Option.bind] at hv
    cases hview : viewAt f u.pc with
    | none => simp [hview] at hv
    | some V' =>
      simp only [hview, Option.map_some, Option.some.injEq] at hv
      subst V
      obtain ⟨frame, hf, atPoint, checked, pre⟩ := active u steps live f ho
      subst f
      obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hview
      obtain ⟨⟨j, ι⟩, hj, hpj, S', hS', holds⟩ := atPoint
      have heq : j = k := by
        have eq := congrArg (fun pc => (pc - frame.fn.entry).toNat) (hpj.symm.trans hpk.symm)
        simp only [pcOf_sub checked hj, pcOf_sub checked hk] at eq
        omega
      subst j
      rw [hS] at hS'
      cases hS'
      obtain ⟨-, -, hn, -⟩ := structOk_spec checked
      have h := tyView_holds (h' := Rel.Gen.regN (M := mach) u)
        (fun r => regN_val frame.entryState r)
        (fun r => by simp only [Rel.Gen.regN, mach, r.isLt, ite_true]; exact regN_val u r)
        hn pre.2.1 holds
      exact ⟨ι, h.facts, h.regs, (fun _ hp => nomatch hp), h.caps, h.sep⟩

/-- The linked prefix and owner certificates discharge Gen's point premise. -/
theorem points_of_linked_dispatch {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State}
    {owner : Word → Option Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → Arm64.State → Prop}
    (checked : f.check c = true) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → A64.Step c Perm.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, Generic.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (inDomain : ∀ {pc g}, owner pc = some g → D.mem pc)
    (agrees : ∀ {a stack u g}, a.atPoint T u → suspended a stack → owner u.pc = some g →
      a.fn = g ∧ g.structOk = true ∧ Sig.Pre g.sig T a.parameters a.loans a.entryState) :
    Rel.Gen.PointsHold (M := mach) (linkedViewAt owner) c D s0 w := by
  apply points_of_linked (T := T)
  intro u steps live g lookup
  obtain ⟨frame, stack, point, pending⟩ :=
    reach_linked_points checked entry pre initial dispatch steps ⟨inDomain lookup, live⟩
  obtain ⟨hf, hc, hp⟩ := agrees point pending lookup
  exact ⟨frame, hf, point, hc, hp⟩

/-- A disjoint linked function table supplies Gen's owner agreement. -/
theorem points_of_linked_table {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State} {fs : List Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → Arm64.State → Prop}
    (checked : f.check c = true) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → A64.Step c Perm.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, Generic.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (covers : ∀ g ∈ fs, Shared.Dom.sub [(g.entry, 4 * g.size)] D)
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Shared.Dom.mem [(a.entry, 4 * a.size)] p →
      ¬ Shared.Dom.mem [(b.entry, 4 * b.size)] p)
    (valid : ∀ {a stack}, suspended a stack → a.fn ∈ fs ∧ a.fn.structOk = true ∧
      Sig.Pre a.fn.sig T a.parameters a.loans a.entryState) :
    Rel.Gen.PointsHold (M := mach) (linkedViewAt (linkedOwner fs)) c D s0 w := by
  apply points_of_linked_dispatch checked entry pre initial dispatch
  · intro pc g lookup
    obtain ⟨member, inside⟩ := linkedOwner_spec lookup
    exact covers g member pc inside
  · intro a stack u g point pending lookup
    obtain ⟨member, structureOk, pre⟩ := valid pending
    obtain ⟨_, hk, hpc, _⟩ := point
    have inside : Shared.Dom.mem [(a.fn.entry, 4 * a.fn.size)] u.pc := by
      rw [hpc]
      exact pcOf_mem structureOk hk
    have h := linkedOwner_agrees lookup member inside disjoint
    subst g
    exact ⟨rfl, structureOk, pre⟩

/-- A checked linked table discharges Gen's premise for a non-leaf root. -/
theorem points_of_checked_table {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State} {table : List (Fn × Dom)} {w : Nat → Word}
    (member : (f, D) ∈ table) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (mapped : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (bodies : ∀ g d, (g, d) ∈ table → g.check c = true)
    (links : ∀ g d, (g, d) ∈ table → g.CalleesWith c d T (linkedTarget table))
    (covers : ∀ g ∈ table.map Prod.fst, Shared.Dom.sub [(g.entry, 4 * g.size)] D)
    (disjoint : ∀ a ∈ table.map Prod.fst, ∀ b ∈ table.map Prod.fst, a ≠ b → ∀ pc,
      Shared.Dom.mem [(a.entry, 4 * a.size)] pc →
      ¬ Shared.Dom.mem [(b.entry, 4 * b.size)] pc) :
    Rel.Gen.PointsHold (M := mach) (linkedViewAt (linkedOwner (table.map Prod.fst))) c D s0 w := by
  apply points_of_linked_table (suspended := fun a stack => a.Ready T table ∧ PointStack T table D a stack)
    (resume := fun _ caller u => caller.atPoint T u) (bodies f D member) entry pre
  · exact ⟨⟨member, entry, pre, mapped⟩, .root fun _ h => h.1⟩
  · intro a stack u v _ step point pending inside
    exact checkedStackStep bodies links point step inside pending.1 pending.2
  · exact covers
  · exact disjoint
  · intro a stack pending
    have checked := bodies _ _ pending.1.member
    unfold Fn.check at checked
    simp only [Bool.and_eq_true] at checked
    exact ⟨List.mem_map.2 ⟨_, pending.1.member, rfl⟩, checked.1.1, pending.1.pre⟩

/-- The closed program checker supplies the bodies and linked call domains. -/
theorem points_of_closed_program {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State} {fs : List Fn} {w : Nat → Word}
    (checked : Prog.check c [] fs = true)
    (member : (f, D) ∈ Prog.frameTable [] fs) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (mapped : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (covers : ∀ g ∈ (Prog.frameTable [] fs).map Prod.fst, Shared.Dom.sub [(g.entry, 4 * g.size)] D)
    (disjoint : ∀ a ∈ (Prog.frameTable [] fs).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fs).map Prod.fst, a ≠ b → ∀ pc,
      Shared.Dom.mem [(a.entry, 4 * a.size)] pc →
      ¬ Shared.Dom.mem [(b.entry, 4 * b.size)] pc) :
    Rel.Gen.PointsHold (M := mach)
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fs).map Prod.fst))) c D s0 w := by
  obtain ⟨bodies, links⟩ := Prog.closed_frameTable_sound (T := T) checked
  exact points_of_checked_table member entry pre mapped bodies links covers disjoint

/-- The views of a typed leaf function hold on its runs (`Gen.PointsHold`, the AArch64 adapter's
    soundness). -/
theorem points_of_typed {f : Fn} {c : Code} (hok : typedLeafOk f c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry [(f.entry, 4 * f.size)] f.entry s0)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem) {w : Nat → Word}
    (hw : ∀ r : NoCompiler.Reg, w r.val = A64.reg s0 r) :
    Rel.Gen.PointsHold (M := mach) (viewAt f) c [(f.entry, 4 * f.size)] s0 w := by
  simp only [typedLeafOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hc, hleaf⟩, -⟩ := hok
  intro u hs hlive V hv
  obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hv
  have hst : f.structOk = true := by
    unfold Fn.check at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
  obtain ⟨S', ι, hS', hH⟩ := A64.reach_at hc hleaf he hpre hmap hs hlive hk hpk.symm
  rw [hS] at hS'; cases hS'
  obtain ⟨-, -, hn, -⟩ := structOk_spec hst
  exact ⟨ι, tyView_holds (h' := Rel.Gen.regN (M := mach) u) hw
    (fun r => by simp only [Rel.Gen.regN, mach, r.isLt, ite_true]; exact regN_val u r) hn hpre.2.1 hH⟩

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
      (s.setPC fR.entry) :=
  Rel.Gen.uniFromG_of_points (points_of_typed hL heL hpL hmL (fun r => regN_val s r))
    (points_of_typed hR heR hpR hmR (fun r => regN_val s r)) hu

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
