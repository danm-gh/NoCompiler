import RelTests.DeploymentFixtures
import TypedTests.Frame
import NoCompiler.Rel.Checker.Soundness

/-! Exercise the ordinary checker on a real callee reached from the
deployment-constructed start state, using the linked JAL and ELF bytes. -/
namespace NoCompiler.Deployment.Fixtures
open Typed

private def linkedCode : Code :=
  ⟨0x1000e8, #[0x00c000ef, 0x05d00893, 0x00000073] ++ TypedTests.Frame.code.words⟩

private def frame : Fn := { TypedTests.Frame.fn with entry := 0x1000f4 }
private def frameDom : Dom := [(frame.entry, 4 * frame.size)]
private theorem checked : frame.check linkedCode = true := by decide +kernel
private theorem imageOK : codeCheck rvBss linkedCode = true := by decide +kernel

private def frameCert : Rel.Cert := { outs := [10], zone := 32, search := false }
private theorem relationalChecked :
    Rel.check linkedCode frameDom frame.entry linkedCode frameDom frame.entry frameCert = true :=
  by decide +kernel

set_option maxRecDepth 32000 in
theorem checkedFrameFromStart (T : TokEnv) (input : Linux.Input) (w : LinuxRV64.Choice)
    (legal : (LinuxRV64.target testPolicy rvBss).legal input w) :
    ∃ entry, HwRun [(0x1000e8, 4)] (LinuxRV64.initial rvBss input w) entry ∧
      (∀ t, HwRun frameDom entry t → Final frameDom t →
        (frame.sig.spec T).Done (fun _ => 0, fun _ => ∅) entry t) ∧
      (∀ l r, Rel.Run linkedCode frameDom entry l → Rel.Run linkedCode frameDom entry r →
        frameCert.obs.Eq entry l r) := by
  let s := LinuxRV64.initial rvBss input w
  let entry := (s.setReg Reg.ra 0x1000ec).setPc frame.entry
  let params : Val × TokFp := (fun _ => 0, fun _ => ∅)
  let spec := frame.sig.spec T
  have loaded : linkedCode.Loaded s.mem :=
    codeCheck_loaded imageOK (Linux.initialBacking input w.toLayout)
  have pc : s.pc = 0x1000e8 := rfl
  have call : Step linkedCode (spec.perm params entry) s entry := by
    refine Step.exec (s := s) (i := .jal Reg.ra 12) rfl ?_ trivial ?_
    · rw [pc]
      decide +kernel
    · simp [exec, pc, jumpTo]
      exact ⟨by decide, rfl⟩
  have entryAt : Entry frameDom frame.entry entry := by
    refine ⟨rfl,rfl,?_,?_,legal.2.spAligned⟩
    · change ¬ frameDom.mem 0x1000ec
      decide +kernel
    · change aligned (0x1000ec : Word) 4
      decide
  have headroom := legal.2.stackReserve
  have spBound : 32 ≤ (entry.reg Reg.sp).toNat := by
    change 32 ≤ w.sp.toNat
    change w.stackLo + 128 ≤ w.sp.toNat at headroom
    omega
  have pre : spec.pre params entry := by
    simp [spec, Sig.spec, frame, TypedTests.Frame.fn, TypedTests.Frame.sig, Sig.Pre,
      Sig.RegsHave, Sig.entryCaps, Separated, Constr.holds, Constr.eval, spBound]
  have fits : Linux.GrantFits rvBss w.toLayout (spec.perm params entry) := by
    change Linux.GrantFits rvBss w.toLayout ⟨[], [⟨w.sp - 32,32⟩]⟩
    exact Linux.reservedStackGrantFits legal.2 32 (by decide)
  have maps : ∀ x, linkedCode.mem x → (LinuxRV64.pages rvBss w).exec x := by
    intro x hx
    have good := codeCheck_exec imageOK hx
    simp only [Elf.execByte, Bool.and_eq_true] at good
    simp [LinuxRV64.pages, Linux.pageExec, good.1]
  have protectedCode := RV64.Pages.protect maps
    ⟨fun _ h => fits.pageReadable h, fun _ h => fits.pageWritable h⟩
  have meets : Meets linkedCode frameDom frame.entry T frame.sig :=
    Fn.check_sound_leaf frame linkedCode T checked rfl
  refine ⟨entry, .step (by change Shared.Dom.mem [(0x1000e8, 4)] s.pc; rw [pc]; decide)
    (call.toHw loaded (codeCheck_aligned imageOK)) .refl,
    (meets.hw params entry entryAt pre loaded protectedCode (codeCheck_aligned imageOK)).2.1, ?_⟩
  intro l r left right
  have relEntry : Rel.RelEntry frameDom frameDom entry :=
    ⟨entryAt.live, entryAt.ret, entryAt.ret, entryAt.retAligned⟩
  have certPre : frameCert.Pre entry := by simp [Rel.Cert.Pre, frameCert]
  exact Rel.check_sound relationalChecked (by decide) entry l r rfl relEntry certPre left right

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
example (T : TokEnv) :
    ∃ entry, HwRun [(0x1000e8, 4)]
      (LinuxRV64.initial rvBss sample ⟨lowerStack rvBss, fun _ => 0⟩) entry ∧
      (∀ t, HwRun frameDom entry t → Final frameDom t →
        (frame.sig.spec T).Done (fun _ => 0, fun _ => ∅) entry t) ∧
      (∀ l r, Rel.Run linkedCode frameDom entry l → Rel.Run linkedCode frameDom entry r →
        frameCert.obs.Eq entry l r) := by
  let w : LinuxRV64.Choice := ⟨lowerStack rvBss, fun _ => 0⟩
  refine checkedFrameFromStart T sample w ⟨rfl, ?_⟩
  constructor
  all_goals first
    | intro seg member
      have headers : rvBss.segments = [⟨0x100000,0,272,272,5⟩,
          ⟨0x101000,0x1000,1,16,6⟩, ⟨0x103128,0x1128,0,17,6⟩] := rfl
      rw [headers] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair member
      exact List.mem_append_right _ member

section
set_option maxRecDepth 32000

private def leafLeftBytes : ByteArray := deployment_elf "rv64-leaf-left.elf"
private def leafRightBytes : ByteArray := deployment_elf "rv64-leaf-right.elf"

private def leafLeftCode : Code := ⟨0x100078, #[0x00250513, 0x00008067]⟩
private def leafRightCode : Code := ⟨0x180078, #[0x00150513, 0x00150513, 0x00008067]⟩
private def leafLeftDom : Dom := [(leafLeftCode.base, 8)]
private def leafRightDom : Dom := [(leafRightCode.base, 12)]
private def leafCert : Rel.Cert := { outs := [Reg.a0], zone := 0 }

private theorem leafChecked :
    Rel.check leafLeftCode leafLeftDom leafLeftCode.base
      leafRightCode leafRightDom leafRightCode.base leafCert = true := by decide +kernel

private def leafLeftElf : Elf := (parseElf 243 leafLeftBytes).getD rvLeft
private def leafRightElf : Elf := (parseElf 243 leafRightBytes).getD rvRight

private theorem leafLeftBound : codeCheck leafLeftElf leafLeftCode = true := by decide +kernel
private theorem leafRightBound : codeCheck leafRightElf leafRightCode = true := by decide +kernel

example : Rel.check leafLeftCode leafLeftDom leafLeftCode.base
    { leafRightCode with words := leafRightCode.words.set! 0 0x00250513 }
    leafRightDom leafRightCode.base leafCert = false := by decide +kernel

private def projectLeaf (s : State) : State :=
  let regs := fun r => if r = Reg.a0 then s.reg Reg.a0 else
    if r = Reg.ra then s.reg Reg.ra else 0
  { s with regs := regs, mem := fun _ => 0 }

private inductive LeafInstr : Instr → Prop
  | add (n : BitVec 12) : LeafInstr (.iop .addi Reg.a0 Reg.a0 n)
  | ret : LeafInstr (.jalr 0 Reg.ra 0)

private theorem projectLeaf_exec {i s t} (kind : LeafInstr i) (effect : exec i s = some t) :
    exec i (projectLeaf s) = some (projectLeaf t) := by
  cases kind with
  | add n =>
    simp only [exec, Option.some.injEq] at effect
    subst t
    simp [exec, projectLeaf, State.reg, State.setReg, State.setPc, State.upd, Reg.a0, Reg.ra]
    funext r
    by_cases hr : r = 10 <;> simp [State.upd, hr]
  | ret =>
    simp only [exec, jumpTo] at effect ⊢
    have ra : (projectLeaf s).reg Reg.ra = s.reg Reg.ra := by
      simp [projectLeaf, State.reg, Reg.a0, Reg.ra]
    rw [ra]
    split at effect
    · rename_i h
      rw [ite_eq_left h]
      have et := Option.some.inj effect
      subst t
      rfl
    · contradiction

private theorem projectLeaf_run {c : Code} {D : Dom}
    (profile : ∀ p i, D.mem p → c.instr p = some i → LeafInstr i)
    {s t : State} (run : Rel.Run c D s t) :
    Rel.Run c D (projectLeaf s) (projectLeaf t) := by
  induction run with
  | done final => exact .done final
  | step inside step _ ih =>
    refine .step inside ?_ ih
    cases step with
    | exec live fetch _ effect =>
      have kind := profile _ _ inside fetch
      exact .exec live fetch (by cases kind <;> trivial) (projectLeaf_exec kind effect)
    | sys _ fetch _ _ => cases profile _ _ inside fetch

private theorem leafLeftProfile (p : Word) (i : Instr) (_ : leafLeftDom.mem p)
    (fetch : leafLeftCode.instr p = some i) : LeafInstr i := by
  unfold Code.instr Code.fetch at fetch
  by_cases hal : (p - leafLeftCode.base).toNat % 4 = 0
  · rw [ite_eq_left hal] at fetch
    have hb : (p - leafLeftCode.base).toNat / 4 = 0 ∨ (p - leafLeftCode.base).toNat / 4 = 1 := by
      have inside : (p - leafLeftCode.base).toNat < 8 := by simpa [Shared.Dom.mem, leafLeftDom] using ‹leafLeftDom.mem p›
      omega
    rcases hb with h|h <;> rw [h] at fetch
    · have eq : i = .iop .addi Reg.a0 Reg.a0 2 := Option.some.inj fetch.symm
      exact eq ▸ LeafInstr.add 2
    · have eq : i = .jalr 0 Reg.ra 0 := Option.some.inj fetch.symm
      exact eq ▸ LeafInstr.ret
  · simp only [ite_eq_right hal, Option.bind_none, reduceCtorEq] at fetch

private theorem leafRightProfile (p : Word) (i : Instr) (_ : leafRightDom.mem p)
    (fetch : leafRightCode.instr p = some i) : LeafInstr i := by
  unfold Code.instr Code.fetch at fetch
  by_cases hal : (p - leafRightCode.base).toNat % 4 = 0
  · rw [ite_eq_left hal] at fetch
    have hb : (p - leafRightCode.base).toNat / 4 = 0 ∨ (p - leafRightCode.base).toNat / 4 = 1 ∨
        (p - leafRightCode.base).toNat / 4 = 2 := by
      have inside : (p - leafRightCode.base).toNat < 12 := by simpa [Shared.Dom.mem, leafRightDom] using ‹leafRightDom.mem p›
      omega
    rcases hb with h|h|h <;> rw [h] at fetch
    · have eq : i = .iop .addi Reg.a0 Reg.a0 1 := Option.some.inj fetch.symm
      exact eq ▸ LeafInstr.add 1
    · have eq : i = .iop .addi Reg.a0 Reg.a0 1 := Option.some.inj fetch.symm
      exact eq ▸ LeafInstr.add 1
    · have eq : i = .jalr 0 Reg.ra 0 := Option.some.inj fetch.symm
      exact eq ▸ LeafInstr.ret
  · simp only [ite_eq_right hal, Option.bind_none, reduceCtorEq] at fetch

/-- The projection keeps precisely the registers read by these ELF-bound
sequences. In particular neither concrete stack pointer is changed. -/
theorem checkedIndependentLeaves
    (leftInput rightInput : Linux.Input) (left right : LinuxRV64.Choice)
    (_leftLegal : (LinuxRV64.target testPolicy leafLeftElf).legal leftInput left)
    (_rightLegal : (LinuxRV64.target testPolicy leafRightElf).legal rightInput right)
    {l r : State} :
    let l₀ := LinuxRV64.initial leafLeftElf leftInput left
    let r₀ := LinuxRV64.initial leafRightElf rightInput right
    leafLeftCode.Loaded l₀.mem ∧ leafRightCode.Loaded r₀.mem ∧
    (l₀.reg Reg.a0 = r₀.reg Reg.a0 → l₀.reg Reg.ra = r₀.reg Reg.ra →
    Rel.RelEntry leafLeftDom leafRightDom l₀ →
    Rel.Run leafLeftCode leafLeftDom l₀ l → Rel.Run leafRightCode leafRightDom r₀ r →
    l.pc = r.pc ∧ l.exit = r.exit ∧ l.trace = r.trace ∧ l.reg Reg.a0 = r.reg Reg.a0) := by
  intro l₀ r₀
  refine ⟨codeCheck_loaded leafLeftBound (Linux.initialBacking leftInput left.toLayout),
    codeCheck_loaded leafRightBound (Linux.initialBacking rightInput right.toLayout), ?_⟩
  intro arg ret entry runL runR
  have leftPC : l₀.pc = leafLeftCode.base := rfl
  have rightPC : r₀.pc = leafRightCode.base := rfl
  have projectArg (s : State) : (projectLeaf s).reg Reg.a0 = s.reg Reg.a0 := by
    simp [projectLeaf, State.reg, Reg.a0]
  have projectRet (s : State) : (projectLeaf s).reg Reg.ra = s.reg Reg.ra := by
    simp [projectLeaf, State.reg, Reg.ra, Reg.a0]
  have startR : projectLeaf r₀ = (projectLeaf l₀).setPc leafRightCode.base := by
    simp only [projectLeaf, State.setPc, arg, ret, rightPC]
    rfl
  have pre : leafCert.Pre (projectLeaf l₀) := by simp [leafCert, Rel.Cert.Pre]
  have hL := projectLeaf_run leafLeftProfile runL
  have hR := startR ▸ projectLeaf_run leafRightProfile runR
  have obs := Rel.check_sound leafChecked (by decide) (projectLeaf l₀) _ _ leftPC
    ⟨entry.live, by simpa [projectRet] using entry.retL,
      by simpa [projectRet] using entry.retR, by simpa [projectRet] using entry.retAligned⟩
    pre hL hR
  exact ⟨obs.1, obs.2.1, obs.2.2.1, by
    simpa [projectArg] using obs.2.2.2.1 Reg.a0 (by decide)⟩

private theorem leafLayouts :
    Linux.Legal testPolicy leafLeftElf sample (lowerStack leafLeftElf) ∧
    Linux.Legal testPolicy leafRightElf sample (upperStack leafRightElf) := by
  refine ⟨?_,?_⟩
  all_goals constructor
  all_goals first
    | intro seg member
      have headersL : leafLeftElf.segments = [⟨0x100000,0,128,128,5⟩] := rfl
      have headersR : leafRightElf.segments = [⟨0x180000,0,132,132,5⟩] := rfl
      simp only [headersL, headersR, List.mem_singleton] at member
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair member
      exact List.mem_append_right _ member

example :
    ∃ left right, (LinuxRV64.target testPolicy leafLeftElf).legal sample left ∧
      (LinuxRV64.target testPolicy leafRightElf).legal {sample with randomBytes := 99} right ∧
      left.sp ≠ right.sp := by
  refine ⟨⟨lowerStack leafLeftElf, fun _ => 0⟩, ⟨upperStack leafRightElf, fun _ => 0⟩,
    ⟨rfl,leafLayouts.1⟩, ⟨rfl,leafLayouts.2.withRandomBytes 99⟩, ?_⟩
  decide +kernel

private def leafCallRegs (arg : Word) (r : Reg) : Word :=
  if r = Reg.a0 then arg else 0

set_option maxRecDepth 32000 in
example (arg : Word) :
    let left := LinuxRV64.initial leafLeftElf sample
      ⟨lowerStack leafLeftElf, leafCallRegs arg⟩
    let right := LinuxRV64.initial leafRightElf {sample with randomBytes := 99}
      ⟨upperStack leafRightElf, leafCallRegs arg⟩
    ∃ l r, Rel.Run leafLeftCode leafLeftDom left l ∧
      Rel.Run leafRightCode leafRightDom right r ∧ l.reg Reg.a0 = r.reg Reg.a0 := by
  intro left right
  let leftAdd := (left.setReg Reg.a0 (arg + 2)).setPc (leafLeftCode.base + 4)
  let rightAdd := (right.setReg Reg.a0 (arg + 1)).setPc (leafRightCode.base + 4)
  let rightAdd₂ := (rightAdd.setReg Reg.a0 ((arg + 1) + 1)).setPc (leafRightCode.base + 8)
  have runL : Rel.Run leafLeftCode leafLeftDom left (leftAdd.setPc 0) := by
    refine .step (s₁ := leftAdd) (by change leafLeftDom.mem (leafLeftCode.base + 0); decide)
      (.exec (i := .iop .addi Reg.a0 Reg.a0 2) rfl (by change leafLeftCode.instr leafLeftCode.base = _; decide) trivial ?_) ?_
    · simp [exec, evalI, leftAdd, left, LinuxRV64.initial, State.reg, State.upd,
        leafCallRegs, Reg.a0, Reg.sp] <;> rfl
    · refine .step (by change leafLeftDom.mem (leafLeftCode.base + 4); decide) (.exec (i := .jalr 0 Reg.ra 0) rfl
        (by change leafLeftCode.instr (leafLeftCode.base + 4) = _; decide) trivial ?_)
        (.done (.inl (by change ¬ leafLeftDom.mem 0; decide)))
      simp [exec, jumpTo, leftAdd, left, LinuxRV64.initial, State.reg, State.upd,
        State.setReg, State.setPc, leafCallRegs, Reg.a0, Reg.ra, Reg.sp, aligned]
  have runR : Rel.Run leafRightCode leafRightDom right (rightAdd₂.setPc 0) := by
    refine .step (s₁ := rightAdd) (by change leafRightDom.mem (leafRightCode.base + 0); decide)
      (.exec (i := .iop .addi Reg.a0 Reg.a0 1) rfl (by change leafRightCode.instr leafRightCode.base = _; decide) trivial ?_) ?_
    · simp [exec, evalI, rightAdd, right, LinuxRV64.initial, State.reg, State.upd,
        leafCallRegs, Reg.a0, Reg.sp] <;> rfl
    · refine .step (s₁ := rightAdd₂) (by change leafRightDom.mem (leafRightCode.base + 4); decide)
        (.exec (i := .iop .addi Reg.a0 Reg.a0 1) rfl (by change leafRightCode.instr (leafRightCode.base + 4) = _; decide) trivial ?_) ?_
      · simp [exec, evalI, rightAdd₂, rightAdd, State.reg, State.setReg, State.setPc,
          State.upd, Reg.a0, BitVec.add_assoc]
      · refine .step (by change leafRightDom.mem (leafRightCode.base + 8); decide) (.exec (i := .jalr 0 Reg.ra 0) rfl
          (by change leafRightCode.instr (leafRightCode.base + 8) = _; decide) trivial ?_)
          (.done (.inl (by change ¬ leafRightDom.mem 0; decide)))
        simp [exec, jumpTo, rightAdd₂, rightAdd, right, LinuxRV64.initial,
          State.reg, State.upd, State.setReg, State.setPc, leafCallRegs, Reg.a0, Reg.ra, Reg.sp, aligned]
  have obs := (checkedIndependentLeaves sample {sample with randomBytes := 99}
    ⟨lowerStack leafLeftElf, leafCallRegs arg⟩ ⟨upperStack leafRightElf, leafCallRegs arg⟩
    ⟨rfl,leafLayouts.1⟩ ⟨rfl,leafLayouts.2.withRandomBytes 99⟩).2.2
    rfl rfl ⟨rfl, (by change ¬ leafLeftDom.mem 0; decide),
      (by change ¬ leafRightDom.mem 0; decide), (by change aligned (0 : Word) 4; decide)⟩ runL runR
  exact ⟨_,_,runL,runR,obs.2.2.2⟩

end

end NoCompiler.Deployment.Fixtures
