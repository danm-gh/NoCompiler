import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Prog
import NoCompiler.Rel.Replacement.Context.AArch64
import RelTests.ReplaceMainA64Fixture

/-!
Whole-program AArch64 replacement using the shared context simulation. The two checked
regions for `bump` include its tail call to `helper`. The shared instructions and Linux
exit surround the region. The two machine states may have different bytes in the patched word.
-/
namespace RelTests.ReplaceMainA64
open NoCompiler Shared Core Rel Replace ReplaceCtxA64
open NoCompiler.A64.Lower (Slot)

abbrev top : Shared.Perm 64 := Shared.Perm.top 64
def code (right : Bool) : Code := if right then Right.code else Left.code
def main (right : Bool) : A64.Fn := if right then Right.fn_main else Left.fn_main
def bump (right : Bool) : A64.Fn := if right then Right.fn_bump else Left.fn_bump
def program (right : Bool) : List A64.Fn :=
  [if right then Right.fn_helper else Left.fn_helper, bump right, main right]

def D : Dom := [(0x210120,16),(0x210130,8),(0x210138,8)]
def region : Dom := [(0x210130,8),(0x210138,8)]
def cert : Rel.Cert := { outs := [0], zone := 0, entryMemR := 1 }

def codeZone (p : Word) : Prop := 0x210130 ≤ p.toNat ∧ p.toNat < 0x210134

theorem prog (b : Bool) : A64.Prog.check (code b) [] (program b) = true := by cases b <;> decide +kernel
theorem checked (b : Bool) :
    A64.Rel.checkV (code b) region 0x210130 (code (!b)) region 0x210130 cert = true := by
  cases b <;> decide +kernel
theorem regionFrame (b : Bool) : frameCheck (code b) region = true := by cases b <;> decide +kernel

private theorem regionMem (b : Bool) :
    (0x210130, (bump b).sig, region) ∈ A64.Prog.lib [] (program b) := by
  cases b <;> decide +kernel

private theorem mainMem (b : Bool) :
    (0x210120, (main b).sig, D) ∈ A64.Prog.lib [] (program b) := by
  cases b <;> decide +kernel

theorem bumpMeets (b : Bool) (T : Typed.TokEnv) :
    A64.Meets (code b) region 0x210130 T (bump b).sig :=
  (A64.Prog.check_sound (code b) T [] (program b) (prog b) (A64.Lib.ok_nil (code b) T)
    _ (regionMem b)).total (by cases b <;> rfl) |>.meets

theorem mainMeets (b : Bool) (T : Typed.TokEnv) :
    A64.Meets (code b) D 0x210120 T (main b).sig :=
  (A64.Prog.check_sound (code b) T [] (program b) (prog b) (A64.Lib.ok_nil (code b) T)
    _ (mainMem b)).total (by cases b <;> rfl) |>.meets

def regs : List Slot :=
  (List.range 32).map (fun i => Slot.gpr (BitVec.ofNat 5 i)) ++
    [.sp, .scratch, .pairSecond, .addressTemp]

theorem regs_complete : ∀ r, r ∈ regs := by
  intro r
  cases r with
  | gpr i =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.isLt, by simp⟩)
  | _ => simp [regs]

def covered : List Word := [0x210120,0x210124,0x210128,0x21012c]
def hand (pc : Word) : Bool := pc == 0x21012c
def G (s : Arm64.State) : Prop := aligned s.sp 16

def agreement (pc : Word) (r : Slot) : Bool :=
  if pc = 0x210128 then r == .gpr 0
  else if pc = 0x21012c then r == .gpr 0 || r == .gpr 8
  else true

def C : Ctx.Cert L where
  cov p := covered.contains p
  agr p := (agreement p, fun _ => true)
  ar x := match x with | .running => 1 | _ => 0
  entry p := p == 0x210130
  domL p := decide (D.mem p)
  domR p := decide (D.mem p)
  kv p := if p = 0x210130 then [(.gpr 30, 0x210128)]
    else if p = 0x21012c then [(.gpr 8, 93)] else []

abbrev Inv := Ctx.Inv C live G codeZone

attribute [local instance] IsaLowering.decR

private instance : DecidableEq L.Instr := inferInstanceAs (DecidableEq Arm64.Instr)

theorem table (b : Bool) :
    Ctx.ctxOk C covered (rowInstruction (code b)) (rowInstruction (code (!b))) regs = true := by
  cases b <;> decide +kernel

theorem rows (b : Bool) :
    Ctx.RowsOk C (rowInstruction (code b)) (rowInstruction (code (!b))) regs :=
  Ctx.rowsOk_of_ctxOk C (table b) fun _ h => List.contains_iff_mem.mp h

theorem regionSub {p : Word} (h : region.mem p) : D.mem p := by
  exact List.any_eq_true.mpr (by
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    exact ⟨r, List.mem_cons_of_mem _ hr, h⟩)

theorem noRetInRegion : ¬ region.mem 0x210128 := by decide +kernel

private def regionArgs (s : Arm64.State) : Typed.Val × Typed.TokFp :=
  (fun _ => (A64.xr s 0).toNat, fun _ => [])

theorem regionPre (b : Bool) (T : Typed.TokEnv) (s : Arm64.State) :
    (A64.Sig.spec (bump b).sig T).pre (regionArgs s) s := by
  cases b <;>
    simp [bump, Left.fn_bump, Left.sig_bump, Right.fn_bump, Right.sig_bump, regionArgs,
      A64.Sig.spec, A64.Sig.Pre, A64.Sig.RegsHave, Typed.Sig.entryCaps, Typed.Separated,
      Typed.Constr.holds, Typed.Constr.eval, Typed.HasInt, Typed.IExpr.eval, A64.reg, A64.xr]

theorem regionEntry {s : Arm64.State} (pc : s.pc = 0x210130) (running : s.status = .Running)
    (stack : G s) (link : A64.xr s 30 = 0x210128) : A64.Entry region 0x210130 s := by
  refine ⟨pc, running, ?_, ?_, stack⟩
  · change ¬ region.mem (A64.xr s 30); rw [link]; exact noRetInRegion
  · change aligned (A64.xr s 30) 4; rw [link]; decide +kernel

theorem bumpExec (b : Bool) (T : Typed.TokEnv) (s : Arm64.State)
    (h : A64.Entry region 0x210130 s) :
    Core.Exec (A64.Step (code b) top) (A64.InD region)
      ((A64.Sig.spec (bump b).sig T).Done (regionArgs s) s) s := by
  have limits := noFootprint (σ := (bump b).sig) (by cases b <;> rfl) (by cases b <;> rfl)
    T (regionArgs s) s (code b)
  exact (safe_of_checked (bumpMeets b T _ _ h (regionPre b T s) limits.1 limits.2)).2.2

theorem regionRef (b : Bool) (T : Typed.TokEnv) :
    RegionRefines (A64.Step (code b) top) (A64.Step (code (!b)) top)
      (A64.InD region) (A64.InD region)
      (Rel.Gen.genContract (M := A64.Rel.mach) A64.preservedRegs A64.Rel.isa
        cert region region 0x210130 0x210130
        (Rel.Gen.A64Replace.TypedPre (code (!b)) region 0x210130 T (bump (!b)).sig)) :=
  Rel.Gen.A64Replace.regionRefines_of_checkV (checked b) trivial (bumpMeets (!b) T)


private theorem regionSegment (b : Bool) (T : Typed.TokEnv) {l r u : Arm64.State}
    (inv : Inv l r) (entry : l.pc = 0x210130) (running : l.status = .Running)
    (run : A64.Rel.Run (code b) region l u) :
    ∃ v, A64.Rel.Run (code (!b)) region r v ∧ Inv u v := by
  have ag := inv.2.1
  change MAgree (agreement l.pc) (fun _ => true) codeZone (L.view l) (L.view r) at ag
  rw [entry] at ag
  have full : MAgree (fun _ => true) (fun _ => true) codeZone (L.view l) (L.view r) := by
    change MAgree (agreement 0x210130) _ _ _ _ at ag
    have same : agreement (0x210130 : Word) = (fun _ => true) := by funext d; rfl
    rw [same] at ag
    exact ag
  have knows := (inv.2.2 (show live (L.view l).aux = true from decide_eq_true running)).2
      (by rw [pc_eq, entry]; decide +kernel)
  have link : A64.xr l 30 = 0x210128 := knows.1 (.gpr 30, 0x210128) (by rw [pc_eq, entry]; decide +kernel)
  have rlink : A64.xr r 30 = 0x210128 := (full.reg (.gpr 30) rfl).symm.trans link
  have rstack : G r := by
    change aligned r.sp 16
    have sp : l.sp = r.sp := full.reg .sp rfl
    exact sp ▸ (show aligned l.sp 16 from inv.1)
  have split := splitEntry full running (X := cert) (by decide)
  have entryL := regionEntry entry running inv.1 link
  have entryR := regionEntry (show r.pc = 0x210130 from full.pc.symm.trans entry) split.live rstack rlink
  have rightLimits := noFootprint (σ := (bump (!b)).sig)
    (by cases b <;> rfl) (by cases b <;> rfl) T (regionArgs r) r (code (!b))
  have retOut : ¬ region.mem (A64.xr l 30) := entryL.ret
  have rin : (Rel.Gen.genContract (M := A64.Rel.mach) A64.preservedRegs A64.Rel.isa
      cert region region 0x210130 0x210130
      (Rel.Gen.A64Replace.TypedPre (code (!b)) region 0x210130 T (bump (!b)).sig)).Rin l r :=
    ⟨entry, running, trivial, retOut, retOut, entryL.retAligned, entry ▸ split,
      by simp [Rel.Gen.PreSplit, cert],
      ⟨regionArgs r, entryR, regionPre (!b) T r, rightLimits.1, rightLimits.2⟩⟩
  have executes := bumpExec b T l entryL
  obtain ⟨v, rv, obs⟩ := (regionRef b T).matchRun rin (executes.mono (fun _ _ => trivial)) u run
  have uf := frameRun (regionFrame b) run
  have vf := frameRun (regionFrame (!b)) rv
  have outPC : u.pc = 0x210128 := by
    have done := Core.Exec.run_all (fun _ _ _ _ h => h) executes u run
    rcases done with ⟨_, pc, _, _⟩ | ⟨_, _, exit⟩
    · exact pc.trans link
    · have liveU : u.status = .Running := obs.2.1
      rw [exit] at liveU
      contradiction
  refine ⟨v, rv, ?_, ?_, ?_⟩
  · unfold G
    rw [uf.2.2.1]
    exact inv.1
  · change MAgree (agreement u.pc) (fun _ => true) codeZone (L.view u) (L.view v)
    rw [outPC]
    refine ⟨?_, ?_, ?_, obs.1, uf.2.1.trans (full.aux.trans vf.2.1.symm)⟩
    · intro d hd
      have dEq : d = .gpr 0 := by simpa [agreement, beq_iff_eq] using hd
      subst d
      exact obs.2.2.2.1 0 (by simp [cert])
    · intro f _
      rw [uf.2.2.2, vf.2.2.2]
      exact full.flag f rfl
    · intro x hx
      rw [uf.1, vf.1]
      exact full.mem x hx
  · intro _
    refine ⟨?_, fun _ => ?_⟩
    · rw [pc_eq, outPC]; decide +kernel
    · rw [pc_eq, outPC]
      constructor
      · intro item h
        simp [C] at h
      · simp [C, KIn]

private theorem rowsFrame (b : Bool) :
    covered.all (fun p => (rowInstruction (code b) p).any frameInstr) = true := by
  cases b <;> decide +kernel

private theorem ordinaryFrame (b : Bool) :
    frameCheck (code b) [(0x210120,12)] = true := by cases b <;> decide +kernel

private theorem coveredHand (b : Bool) :
    covered.all (fun p => ((A64.instrAt (code b) p == some (.system false 0#16)) == hand p)) = true := by
  cases b <;> decide +kernel

private theorem handIff (b : Bool) {p : Word} (h : C.cov p = true) :
    A64.instrAt (code b) p = some (.system false 0#16) ↔ hand p = true := by
  have h' := List.all_eq_true.mp (coveredHand b) p (List.contains_iff_mem.mp h)
  exact ⟨fun e => by simpa [e] using (beq_iff_eq.mp h').symm,
    fun e => beq_iff_eq.mp ((beq_iff_eq.mp h').trans e)⟩

private theorem ordinaryStep (b : Bool) {l u : Arm64.State} (cov : C.cov l.pc = true)
    (h : hand l.pc = false) :
    A64.Step (code b) top l u ↔ Ctx.step L (rowInstruction (code b)) top l u := by
  have eq := List.all_eq_true.mp (rowsFrame b) l.pc (List.contains_iff_mem.mp cov)
  apply rowStep_iff
  · cases e : rowInstruction (code b) l.pc with
    | none => simp [e] at eq
    | some i => exact ⟨i, rfl⟩
  · intro svc
    rw [(handIff b cov).mp svc] at h
    contradiction

private theorem preserveStack (b : Bool) {l u : Arm64.State} (cov : C.cov l.pc = true)
    (step : A64.Step (code b) top l u) : u.sp = l.sp := by
  by_cases h : hand l.pc = true
  · have svc := (handIff b cov).mpr h
    cases step with
    | exec _ hd ok _ => rw [svc] at hd; cases hd; exact False.elim ok
    | ext _ he _ _ => rw [A64.extAt_none_of_instrAt svc] at he; cases he
    | svc _ _ _ hsys => exact syscall_sp hsys
  · have ordinary : Shared.Dom.mem ([(0x210120,12)] : Dom) l.pc := by
      have hc : l.pc ∈ covered := List.contains_iff_mem.mp cov
      simp only [covered, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with e | e | e | e
      · rw [e]; decide +kernel
      · rw [e]; decide +kernel
      · rw [e]; decide +kernel
      · rw [e] at h; exact (h rfl).elim
    exact (frameStep (ordinaryFrame b) ordinary step).2.2.1

private theorem handStep (b : Bool) {l r u : Arm64.State}
    (inv : Inv l r) (cov : C.cov l.pc = true) (isHand : hand l.pc = true)
    (insideL : A64.InD D l) (step : A64.Step (code b) top l u) :
    ∃ v, A64.Step (code (!b)) top r v ∧ ¬ A64.Step (code (!b)) top r r ∧
      MAgree (C.agr (Ctx.pcOf L u)).1 (C.agr (Ctx.pcOf L u)).2 codeZone (L.view u) (L.view v) ∧
      Ctx.Pt C live u := by
  have lpc : l.pc = 0x21012c := beq_iff_eq.mp isHand
  have ag := inv.2.1
  have rpc : r.pc = 0x21012c := ag.pc.symm.trans lpc
  have covR : C.cov r.pc = true := by rw [rpc, ← lpc]; exact cov
  have hv := (inv.2.2 (show live (L.view l).aux = true from decide_eq_true insideL.2)).2
    (show C.domL (Ctx.pcOf L l) = true from decide_eq_true insideL.1)
  have numL : A64.xr l 8 = 93 := hv.1 (.gpr 8, 93) (by rw [pc_eq, lpc]; exact List.mem_cons_self)
  have numR : A64.xr r 8 = 93 := (ag.reg (.gpr 8) (by rw [pc_eq,lpc]; decide +kernel)).symm.trans numL
  have aux : (A64.Lower.view l).aux = (A64.Lower.view r).aux := ag.aux
  have statuses := congrArg (fun a : Arm64.State => a.status) aux
  have liveR : r.status = .Running := statuses.symm.trans insideL.2
  have leftExit := exitStep_iff (t := u) insideL.2 ((handIff b cov).mpr isHand) numL (P := top)
  have rightExit (v : Arm64.State) := exitStep_iff (t := v) liveR ((handIff (!b) covR).mpr (by rw [rpc]; rfl)) numR (P := top)
  obtain rfl := leftExit.mp step
  refine ⟨_, (rightExit _).mpr rfl, ?_, agree_exit ag (by change agreement l.pc (.gpr 0) = true; rw [lpc]; rfl), ?_⟩
  · intro self
    have status := congrArg Arm64.State.status ((rightExit r).mp self)
    simp [liveR, Arm64.State.setStatus] at status
  · intro running
    have bad : Arm64.ExecStatus.Exited (A64.xr l 0) = .Running := of_decide_eq_true running
    cases bad

theorem simulation (b : Bool) (T : Typed.TokEnv) :
    RelSim (A64.Step (code b) top) (A64.Step (code (!b)) top)
      (A64.InD D) (A64.InD D) Inv Inv := by
  have sim := Ctx.relSimOn C (L := L) (P := top) (stepL := A64.Step (code b) top)
    (stepR := A64.Step (code (!b)) top) (hand := hand) (rows b) regs_complete
    (fun s t hc _ hh => ordinaryStep b hc hh)
    (fun s t hc _ hh => ordinaryStep (!b) hc hh)
    (G := G) (Z := codeZone) (live := live)
    (by
      intro l i ops _ hc _ hi hl event member
      have row := List.all_eq_true.mp (rowsFrame b) l.pc (List.contains_iff_mem.mp hc)
      change rowInstruction (code b) l.pc = some i at hi
      rw [hi] at row
      change frameInstr i = true at row
      rw [frameInstr_events row hl l] at member
      cases member)
    (fun l u hg hc _ step => by unfold G; rw [preserveStack b hc step]; exact hg)
    (by intro _ _ _ _ _ h; cases h)
    (by intro _ _ _ _ _ h; cases h)
    (by
      intro l r inv _ entry hin
      have lpc : l.pc = 0x210130 := beq_iff_eq.mp entry
      have hd := (inside D l).mp hin
      refine ⟨A64.InD region, A64.InD region, ⟨?_, hd.2⟩,
        fun u hu => (inside D u).mpr ⟨regionSub hu.1, hu.2⟩,
        fun u hu => (inside D u).mpr ⟨regionSub hu.1, hu.2⟩, ?_⟩
      · rw [lpc]; decide +kernel
      · intro u run
        exact regionSegment b T inv lpc hd.2 run)
    (fun l r u inv cov h hin step => handStep b inv cov h ((inside D l).mp hin) step)
    (by intro x vs f a; cases x <;> first | exact Nat.zero_le _ | exact Nat.le_refl _)
  have dom : Ctx.inX (L := L) C.domL live = A64.InD D :=
    funext fun s => propext (inside D s)
  change Ctx.inX (L := L) C.domR live = A64.InD D at dom
  rw [← dom]
  exact sim

def Obs (s t : Arm64.State) : Prop :=
  s.pc = t.pc ∧ s.status = t.status ∧ A64.xr s 0 = A64.xr t 0 ∧
    ∀ x, ¬ codeZone x → s.mem.read8 x = t.mem.read8 x

theorem observe {l r : Arm64.State} (h : Inv l r) : Obs l r := by
  have agree := h.2.1
  have aux : (A64.Lower.view l).aux = (A64.Lower.view r).aux := agree.aux
  have status := congrArg (fun a : Arm64.State => a.status) aux
  refine ⟨agree.pc, status, agree.reg (.gpr 0) ?_, agree.mem⟩
  change agreement l.pc (.gpr 0) = true
  unfold agreement
  split <;> simp

theorem Obs.symm {l r : Arm64.State} (h : Obs l r) : Obs r l :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun x hx => (h.2.2.2 x hx).symm⟩

def MainAgreement (l r : Arm64.State) : Prop :=
  MAgree (fun _ => true) (fun _ => true) codeZone (L.view l) (L.view r)

theorem MainAgreement.symm {l r : Arm64.State} (h : MainAgreement l r) : MainAgreement r l :=
  ⟨fun k _ => (h.reg k rfl).symm, fun f _ => (h.flag f rfl).symm, fun x hx => (h.mem x hx).symm, h.pc.symm, h.aux.symm⟩

theorem initialInv {l r : Arm64.State} (entry : A64.Entry D 0x210120 l) (h : MainAgreement l r) :
    Inv l r := by
  refine ⟨entry.sp, ⟨fun k _ => h.reg k rfl, fun f _ => h.flag f rfl, h.mem, h.pc, h.aux⟩, ?_⟩
  intro _
  rw [pc_eq, entry.pc]
  refine ⟨by decide +kernel, fun _ => ?_⟩
  constructor
  · intro pair member
    simp [C] at member
  · simp [C, KIn]

def mainArgs : Typed.Val × Typed.TokFp := (fun _ => 0, fun _ => [])

theorem mainPre (b : Bool) (T : Typed.TokEnv) (s : Arm64.State) :
    (A64.Sig.spec (main b).sig T).pre mainArgs s := by
  cases b <;>
    simp [main, Left.fn_main, Left.sig_main, Right.fn_main, Right.sig_main, mainArgs,
      A64.Sig.spec, A64.Sig.Pre, A64.Sig.RegsHave, Typed.Sig.entryCaps, Typed.Separated,
      Typed.Constr.holds, Typed.Constr.eval]

theorem mainSafe (b : Bool) (T : Typed.TokEnv) (s : Arm64.State)
    (entry : A64.Entry D 0x210120 s) :
    Safe.SafeS (A64.Step (code b) top)
      (A64.Step (code b) ((A64.Sig.spec (main b).sig T).perm mainArgs s)) (A64.InD D) s ∧
    Safe.FaultFreeS (A64.Step (code b) top) (A64.InD D) s ∧
    Core.Exec (A64.Step (code b) top) (A64.InD D)
      ((A64.Sig.spec (main b).sig T).Done mainArgs s) s := by
  have limits := noFootprint (σ := (main b).sig) (by cases b <;> rfl) (by cases b <;> rfl)
    T mainArgs s (code b)
  exact safe_of_checked (mainMeets b T _ _ entry (mainPre b T s) limits.1 limits.2)

/-- Whole-program L3 safety and refinement from separately supplied machine states. -/
theorem replaceSafe (T : Typed.TokEnv) {l r : Arm64.State}
    (_leftEntry : A64.Entry D 0x210120 l) (rightEntry : A64.Entry D 0x210120 r)
    (agree : MainAgreement l r) :
    TotalRefine (A64.Step (code false) top) (A64.Step (code true) top)
      (A64.InD D) (A64.InD D) Obs l r ∧
    Safe.SafeS (A64.Step (code true) top)
      (A64.Step (code true) ((A64.Sig.spec (main true).sig T).perm mainArgs r)) (A64.InD D) r ∧
    Safe.FaultFreeS (A64.Step (code true) top) (A64.InD D) r ∧
    Core.Exec (A64.Step (code true) top) (A64.InD D)
      ((A64.Sig.spec (main true).sig T).Done mainArgs r) r := by
  have safe := mainSafe true T r rightEntry
  refine ⟨⟨?_, fun _ => safe.2.2.mono (fun _ _ => trivial)⟩, safe⟩
  intro v hr
  obtain ⟨u, hl, hi⟩ :=
    (simulation true T).match_finished_run (initialInv rightEntry agree.symm) hr
  exact ⟨u, hl, (observe hi).symm⟩

#print axioms replaceSafe

end RelTests.ReplaceMainA64
