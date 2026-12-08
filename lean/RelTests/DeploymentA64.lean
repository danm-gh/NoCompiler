import RelTests.DeploymentFixtures
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.Deployment.LinuxA64
import NoCompiler.Deployment.AArch64
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Call
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Load

namespace NoCompiler.Deployment.Fixtures.Arm
open Arm64 NoCompiler.A64 NoCompiler.Deployment.AArch64

private def binary (extra : Bool) : Elf := if extra then armRight else armLeft
private def code (extra : Bool) : Code := if extra then armRightCode else armLeftCode
private def domain (extra : Bool) : Dom := [((code extra).base,4*(code extra).words.size)]
private def sysLoadPc (extra : Bool) : Word := (code extra).base + if extra then 8 else 4
private def grant (_ : Linux.Input) (s : Arm64.State) : NoCompiler.Perm := ⟨[⟨s.sp,8⟩],[]⟩
private def post (a : Linux.Input) (s t : Arm64.State) : Prop :=
  t.status = .Exited (BitVec.ofNat 64 a.argv.length) ∧ t.trace = [] ∧ t.mem = s.mem ∧ t.fs = s.fs

private theorem imageOK (extra : Bool) : codeCheck (binary extra) (code extra) = true := by
  cases extra
  · exact armLeftOk
  · exact armRightOk

set_option maxRecDepth 32000 in
private theorem ready (extra : Bool) :
    Ready (LinuxA64.target testPolicy (binary extra)) (code extra) grant :=
  (LinuxA64.ready (by cases extra <;> rfl) (imageOK extra)
    (fun _ _ legal => Linux.argcGrantFits legal)).2

private theorem advance {c : Code} {P : NoCompiler.Perm} {D : Dom} {s t : Arm64.State} {i : Arm64.Instr}
    (inD : D.mem s.pc) (live : s.status = .Running) (fetch : instrAt c s.pc = some i)
    (ok : A64.InstrOk P i s) (effect : A64.exec i s = t) (next : t.status = .Running) :
    A64.Reach c P D (· = t) s := by
  rw [← effect] at next ⊢
  exact Core.Reach.one ⟨inD,live⟩ ⟨_,.exec live fetch ok next⟩
    (fun _ h => step_det fetch ok h)

private theorem exitOnly {c : Code} {P : NoCompiler.Perm} {D : Dom} {s : Arm64.State}
    (inside : D.mem s.pc) (live : s.status = .Running)
    (fetch : instrAt c s.pc = some (.system false 0#16))
    (num : xr s 8 = 93) (tr : s.trace = []) :
    A64.Exec c P D (fun t => t.status = .Exited (xr s 0) ∧ t.trace = [] ∧
      t.mem = s.mem ∧ t.fs = s.fs) s := by
  let call : SysCall := {num := 93,exits := true}
  have member : call ∈ sysEnv.calls := by simp [sysEnv, linux, linuxCalls, call]
  have ok : sysEnv.Ok P s := ⟨call,member,num,by simp [SysCall.Ok,SysCall.inBuf,call]⟩
  let t := s.setStatus (.Exited (xr s 0))
  have exit : sysEnv.step s t := ⟨call,member,num,rfl⟩
  refine .step ⟨inside,live⟩ ⟨t,.svc live fetch ok exit⟩ ?_
  intro result st
  cases st with
  | exec _ h _ _ =>
    rw [fetch] at h
    cases h
    contradiction
  | ext _ h _ _ =>
    have none := extAt_none_of_instrAt fetch
    rw [none] at h
    cases h
  | svc _ _ _ allowed =>
    obtain ⟨which,whereAt,n,r⟩ := sysEnv.sound _ _ allowed
    simp only [sysEnv,linux,linuxCalls,List.mem_cons,List.not_mem_nil,or_false] at whereAt
    rcases whereAt with z|z|z|z <;> rw [z,num] at n <;> rw [z] at r
    · contradiction
    · contradiction
    · change result = s.setStatus (.Exited (xr s 0)) at r
      subst result
      exact .done ⟨(fun h => by cases h.2),rfl,tr,rfl,rfl⟩
    · contradiction

private theorem body (extra : Bool) :
    (LinuxA64.target testPolicy (binary extra)).Covers (fun a s => A64.Exec
      (code extra) (grant a s) (domain extra) (post a s) s) := by
  intro a w legal
  let s := LinuxA64.initial (binary extra) a w
  let n := BitVec.ofNat 64 a.argv.length
  let t := (s.writeReg64 (.gpr 0#5) n).advancePC
  let u := (if extra then t.writeReg64 (.gpr 0#5) n else t).setPC (sysLoadPc extra)
  let v := (u.writeReg64 (.gpr 8#5) 93).advancePC
  have entry : s.pc = (code extra).base := by
    change (binary extra).entry = (code extra).base
    cases extra <;> decide +kernel
  have live : s.status = .Running := rfl
  have read : s.mem.read64 s.sp = n := LinuxA64.argc legal.2
  have sAligned : Arm64.checkAddrSPAligned s (.Offset .sp 0#64) = true := by
    have h := legal.2.spAligned
    change (w.sp &&& 15#64 == 0#64) = true
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact h
  let loadOp : Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 0#64)
  have acc : (grant a s).canRead (s.sp+0#64) 8 := by
    rw [BitVec.add_zero]
    apply NoCompiler.Shared.Perm.canRead_of_covers (r := ⟨s.sp,8⟩)
    · simp [grant]
    · simp [Shared.Region.covers]
  have mapped : Mapped (grant a s) s.mem := (ready extra).mapped a w legal
  have valid : s.mem.canRead (s.sp+0#64) 8 = true :=
    canRead_of_bytes _ _ _ (fun i hi => mapped.1 _ (acc i hi))
  have effect : A64.exec loadOp s = t := by
    rw [exec_ldr_eq (s := s) (w := .W64) (sz := .X64) (signed := false)
      (rt := .gpr 0#5) (addr := .Offset .sp 0#64) sAligned valid]
    change (s.writeReg64 (.gpr 0#5) (s.mem.read64 (s.sp+0#64))).advancePC = t
    rw [BitVec.add_zero,read]
  have d0 : (domain extra).mem (code extra).base := by cases extra <;> decide
  have f0 : instrAt (code extra) (code extra).base = some loadOp := by cases extra <;> decide
  have r0 := advance (P := grant a s) (i := loadOp) (entry.symm ▸ d0) live (entry.symm ▸ f0) acc effect live
  have tpc : t.pc = (code extra).base+4 := congrArg (·+4) entry
  have r1 : A64.Reach (code extra) (grant a s) (domain extra) (· = u) t := by
    cases h : extra
    · have eq : t = u := by
        simp only [u,h]
        have pc : t.pc = sysLoadPc false := by simpa [h,sysLoadPc] using tpc
        exact (show t.setPC t.pc = t from rfl).symm.trans (congrArg t.setPC pc)
      exact .done eq
    · have d : (domain true).mem ((code extra).base+4) := by rw [h]; decide
      let addOp : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0#12 false
      have fetch : instrAt (code true) ((code extra).base+4) = some addOp := by rw [h]; decide
      have eff : A64.exec addOp t = u := by
        have pc : t.pc+4#64 = sysLoadPc true := by rw [tpc,h]; decide
        change (t.writeReg64 (.gpr 0#5) (AddWithCarry64 n 0 false).1).advancePC = _
        rw [awc_add]
        change (t.writeReg64 (.gpr 0#5) (n+0#64)).advancePC = _
        rw [BitVec.add_zero]
        simp only [Arm64.State.advancePC,Arm64.State.writeReg64,u,h, ↓reduceIte,Arm64.State.setPC]
        rw [pc]
      exact advance (i := addOp) (tpc.symm ▸ d) live (tpc.symm ▸ fetch) trivial eff (by simp [u,h,t,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64,live])
  have d2 : (domain extra).mem (sysLoadPc extra) := by cases extra <;> decide
  have f2 : instrAt (code extra) (sysLoadPc extra) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by cases extra <;> decide
  have ulive : u.status = .Running := by cases h : extra <;> simp [u,h,t,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64,live]
  have r2 : A64.Reach (code extra) (grant a s) (domain extra) (· = v) u :=
    advance (s := u) d2 ulive f2 trivial rfl ulive
  have d3 : (domain extra).mem (sysLoadPc extra+4) := by cases extra <;> decide
  have f3 : instrAt (code extra) (sysLoadPc extra+4) = some (.system false 0#16) := by cases extra <;> decide
  have xv : xr v 0 = n := by cases h : extra <;> simp [xr,v,u,t,h,
    Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.State.setPC,RegFile.read,RegFile.write]
  have trace : v.trace = [] := by cases h : extra <;> simp [v,u,t,h,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64,s,LinuxA64.initial]
  have r3 := exitOnly (P := grant a s) (s := v) d3 ulive f3 rfl trace
  have mem : v.mem = s.mem := by cases h : extra <;> simp [v,u,t,h,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64]
  have fs : v.fs = s.fs := by cases h : extra <;> simp [v,u,t,h,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64]
  rw [xv] at r3
  have finalRun : A64.Exec (code extra) (grant a s) (domain extra) (post a s) v :=
    Core.Exec.mono (fun _ ⟨ret,events,bytes,files⟩ => ⟨ret,events,bytes.trans mem,files.trans fs⟩) r3
  exact r0.trans fun _ e => e.symm ▸ r1.trans fun _ e => e.symm ▸ r2.trans fun _ e => e.symm ▸ finalRun

/-- Apply the existing machine theorem directly to the ELF-derived state. -/
theorem whole (extra : Bool) (a : Linux.Input) (w : LinuxA64.Choice)
    (legal : (LinuxA64.target testPolicy (binary extra)).legal a w) (h : A64.Adequacy.HandlerOk svc) :
    let s := LinuxA64.initial (binary extra) a w
    ∀ t, A64.HwRun svc (domain extra) s t → ¬ InD (domain extra) t → post a s t := by
  intro s t run final
  have bound := ready extra
  exact A64.Exec.hw_final h (body extra a w legal) (bound.loaded a w legal)
    (bound.protectedCode a w legal) run final

private theorem finishedRun {c : Code} {P : NoCompiler.Perm} {D : Dom}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) (h : A64.Exec c P D Q s)
    (loaded : c.LoadedA s.mem) (protectedCode : Protected c P) :
    ∃ t, A64.HwRun svc D s t ∧ ¬ InD D t := by
  induction h with
  | done hq => exact ⟨_, .refl, hq.1⟩
  | step inside next _ ih =>
    obtain ⟨u, step⟩ := next
    obtain ⟨v, hardware⟩ := Adequacy.step_toHw svc loaded step
    have allowed := Adequacy.hwStep_toStep handler loaded step hardware
    obtain ⟨t, run, final⟩ := ih v allowed (Adequacy.step_loaded allowed protectedCode loaded)
    exact ⟨t, .step inside hardware run, final⟩

theorem finishes (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (legal : (LinuxA64.target testPolicy (binary extra)).legal input choice)
    (handler : A64.Adequacy.HandlerOk svc) :
    ∃ t, A64.HwRun svc (domain extra) (LinuxA64.initial (binary extra) input choice) t ∧
      ¬ InD (domain extra) t :=
  let bound := ready extra
  finishedRun handler (body extra input choice legal) (bound.loaded input choice legal)
    (bound.protectedCode input choice legal)

/-- Compare the process exit observations under the checked SVC contract,
    with independent ELF, stack, and random bytes on each side. -/
theorem independentExit (leftInput rightInput : Linux.Input)
    (same : leftInput.SameInvocation rightInput)
    (left : LinuxA64.Choice) (right : LinuxA64.Choice)
    (leftLegal : (LinuxA64.target testPolicy armLeft).legal leftInput left)
    (rightLegal : (LinuxA64.target testPolicy armRight).legal rightInput right)
    (handler : A64.Adequacy.HandlerOk svc) {l r : Arm64.State}
    (runL : A64.HwRun svc (domain false) (LinuxA64.initial armLeft leftInput left) l)
    (runR : A64.HwRun svc (domain true) (LinuxA64.initial armRight rightInput right) r)
    (endL : ¬ InD (domain false) l) (endR : ¬ InD (domain true) r) :
    l.status = r.status ∧ l.trace = r.trace := by
  obtain ⟨exitL, traceL, _, _⟩ := whole false leftInput left leftLegal handler l runL endL
  obtain ⟨exitR, traceR, _, _⟩ := whole true rightInput right rightLegal handler r runR endR
  exact ⟨by rw [exitL, exitR, same.1], traceL.trans traceR.symm⟩

set_option maxRecDepth 32000 in
example (handler : A64.Adequacy.HandlerOk svc) :
    let left : LinuxA64.Choice := ⟨lowerStack armLeft, {}⟩
    let right : LinuxA64.Choice := ⟨upperStack armRight, {}⟩
    let inputR := { sample with randomBytes := 99 }
    ∃ l r,
      A64.HwRun svc (domain false) (LinuxA64.initial armLeft sample left) l ∧
      A64.HwRun svc (domain true) (LinuxA64.initial armRight inputR right) r ∧
      (¬ InD (domain false) l) ∧ (¬ InD (domain true) r) ∧
      l.status = r.status ∧ l.trace = r.trace := by
  intro left right inputR
  have legalL : (LinuxA64.target testPolicy armLeft).legal sample left :=
    ⟨rfl, armLeftLegal⟩
  have legalR : (LinuxA64.target testPolicy armRight).legal inputR right :=
    ⟨rfl, armRightLegal.withRandomBytes 99⟩
  obtain ⟨l, runL, endL⟩ := finishes false sample left legalL handler
  obtain ⟨r, runR, endR⟩ := finishes true inputR right legalR handler
  exact ⟨l, r, runL, runR, endL, endR,
    independentExit sample inputR ⟨rfl,rfl⟩ left right legalL legalR handler runL runR endL endR⟩

section
set_option maxRecDepth 32000

private def leafBytes (extra : Bool) : ByteArray :=
  if extra then deployment_elf "aarch64-leaf-right.elf" else deployment_elf "aarch64-leaf-left.elf"

private def leafElf (extra : Bool) : Elf :=
  (parseElfWith LinuxA64.pageRules 183 (leafBytes extra)).getD (binary extra)

private def leafCode (extra : Bool) : Code :=
  if extra then ⟨0x180078, #[0x91000400, 0x91000400, 0xd65f03c0]⟩
  else ⟨0x100078, #[0x91000800, 0xd65f03c0]⟩

private def leafDom (extra : Bool) : Dom :=
  [((leafCode extra).base, 4 * (leafCode extra).words.size)]

private def leafCert : NoCompiler.Rel.Cert := { outs := [0], zone := 0 }

private theorem leafBound (extra : Bool) : codeCheck (leafElf extra) (leafCode extra) = true := by
  cases extra <;> decide +kernel

private theorem leafChecked :
    A64.Rel.check (leafCode false) (leafDom false) (leafCode false).base
      (leafCode true) (leafDom true) (leafCode true).base leafCert = true := by decide +kernel

example : A64.Rel.check (leafCode false) (leafDom false) (leafCode false).base
    { (leafCode true) with words := (leafCode true).words.set! 0 0x91000800 }
    (leafDom true) (leafCode true).base leafCert = false := by decide +kernel

private def addX0 (n : BitVec 12) : Arm64.Instr :=
  .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) n false

private def retX30 : Arm64.Instr := .ret (.gpr 30#5)

private inductive LeafInstr : Arm64.Instr → Prop
  | add (n : BitVec 12) : LeafInstr (addX0 n)
  | ret : LeafInstr retX30

private theorem leafFetch (extra : Bool) (p : Word) (w : BitVec 32)
    (inside : (leafDom extra).mem p) (fetch : (leafCode extra).fetch p = some w) :
    ∃ i, Arm64.decode w = some i ∧ LeafInstr i := by
  unfold Code.fetch at fetch
  by_cases hal : (p - (leafCode extra).base).toNat % 4 = 0
  · rw [ite_eq_left hal] at fetch
    have hb : (p - (leafCode extra).base).toNat < 4 * (leafCode extra).words.size := by
      simpa [Shared.Dom.mem, leafDom] using inside
    cases extra
    · change (p - (leafCode false).base).toNat < 8 at hb
      have hi : (p - (leafCode false).base).toNat / 4 = 0 ∨
          (p - (leafCode false).base).toNat / 4 = 1 := by omega
      rcases hi with h|h <;> rw [h] at fetch
      · exact ⟨addX0 2, congrArg Arm64.decode (Option.some.inj fetch.symm), .add 2⟩
      · exact ⟨retX30, congrArg Arm64.decode (Option.some.inj fetch.symm), .ret⟩
    · change (p - (leafCode true).base).toNat < 12 at hb
      have hi : (p - (leafCode true).base).toNat / 4 = 0 ∨
          (p - (leafCode true).base).toNat / 4 = 1 ∨
          (p - (leafCode true).base).toNat / 4 = 2 := by omega
      rcases hi with h|h|h <;> rw [h] at fetch
      · exact ⟨addX0 1, congrArg Arm64.decode (Option.some.inj fetch.symm), .add 1⟩
      · exact ⟨addX0 1, congrArg Arm64.decode (Option.some.inj fetch.symm), .add 1⟩
      · exact ⟨retX30, congrArg Arm64.decode (Option.some.inj fetch.symm), .ret⟩
  · rw [ite_eq_right hal] at fetch
    contradiction

private def project (s : Arm64.State) : Arm64.State :=
  { pc := s.pc, status := s.status,
    regs := (RegFile.empty.write 30 (xr s 30)).write 0 (xr s 0) }

private theorem execAddX0 (n : BitVec 12) (s : Arm64.State) :
    A64.exec (addX0 n) s = (s.writeReg64 (.gpr 0#5) (xr s 0 + n.zeroExtend 64)).advancePC := by
  change (s.writeReg64 (.gpr 0#5) (AddWithCarry64 (xr s 0) (n.zeroExtend 64) false).1).advancePC = _
  rw [awc_add]

private theorem projectExec {i : Arm64.Instr} (kind : LeafInstr i) (s : Arm64.State) :
    A64.exec i (project s) = project (A64.exec i s) := by
  cases kind with
  | add n =>
    rw [execAddX0, execAddX0]
    simp [project, xr, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
    funext idx
    by_cases h : idx = 0#5 <;> simp only [h, ↓reduceIte]
  | ret =>
    simp [retX30, exec_ret, project, xr, State.readReg64, State.setPC, RegFile.read, RegFile.write]

private theorem projectRun (extra : Bool) {s t : Arm64.State}
    (run : A64.Rel.Run (leafCode extra) (leafDom extra) s t) :
    A64.Rel.Run (leafCode extra) (leafDom extra) (project s) (project t) := by
  induction run with
  | done outside => exact .done outside
  | @step s u t inside step _ ih =>
    have fetched : ∀ w, (leafCode extra).fetch s.pc = some w →
        ∃ i, Arm64.decode w = some i ∧ LeafInstr i := fun w h => leafFetch extra s.pc w inside.1 h
    refine .step inside ?_ ih
    cases step with
    | exec live hi _ next =>
      unfold instrAt at hi
      cases h : (leafCode extra).fetch s.pc with
      | none => simp [h] at hi
      | some w =>
        obtain ⟨i, decoded, kind⟩ := fetched w h
        simp only [h, Option.bind_some, decoded, Option.some.injEq] at hi
        subst i
        rw [← projectExec kind]
        exact .exec live (by simp [instrAt, project, h, decoded])
          (by cases kind <;> trivial) (by rw [projectExec kind]; exact next)
    | ext _ hi _ _ =>
      unfold extAt at hi
      cases h : (leafCode extra).fetch s.pc with
      | none => simp [h] at hi
      | some w =>
        obtain ⟨_, decoded, _⟩ := fetched w h
        simp [h, decodeAll, decoded] at hi
    | svc _ hi _ _ =>
      unfold instrAt at hi
      cases h : (leafCode extra).fetch s.pc with
      | none => simp [h] at hi
      | some w =>
        obtain ⟨i, decoded, kind⟩ := fetched w h
        simp only [h, Option.bind_some, decoded, Option.some.injEq] at hi
        subst i
        cases kind

private def leafEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (arg link : Word) : Arm64.State :=
  let s := (LinuxA64.initial (leafElf extra) input choice).writeReg64 (.gpr 0#5) arg
  s.writeReg64 (.gpr 30#5) link

/-- The ordinary relational checker compares the separately loaded AArch64
leaf bodies. Each entry has its own stack and initial memory. The function
call supplies the shared x0 argument and return address in x30. -/
theorem checkedIndependentArmLeaves
    (leftInput rightInput : Linux.Input) (left right : LinuxA64.Choice)
    (_leftLegal : (LinuxA64.target testPolicy (leafElf false)).legal leftInput left)
    (_rightLegal : (LinuxA64.target testPolicy (leafElf true)).legal rightInput right)
    (arg link : Word) (outsideL : ¬ (leafDom false).mem link)
    (outsideR : ¬ (leafDom true).mem link) (linkAligned : aligned link 4)
    {l r : Arm64.State} :
    let l₀ := leafEntry false leftInput left arg link
    let r₀ := leafEntry true rightInput right arg link
    (leafCode false).LoadedA l₀.mem ∧ (leafCode true).LoadedA r₀.mem ∧
    (A64.Rel.Run (leafCode false) (leafDom false) l₀ l →
      A64.Rel.Run (leafCode true) (leafDom true) r₀ r →
      l.pc = r.pc ∧ l.status = r.status ∧ xr l 0 = xr r 0) := by
  intro l₀ r₀
  refine ⟨LinuxA64.loaded (leafBound false) leftInput left.toLayout,
    LinuxA64.loaded (leafBound true) rightInput right.toLayout, ?_⟩
  intro runL runR
  have oneEntry : project r₀ = (project l₀).setPC (leafCode true).base := rfl
  have entry : A64.Rel.RelEntry (leafDom false) (leafDom true) (project l₀) :=
    ⟨rfl,outsideL,outsideR,linkAligned⟩
  have pre : A64.Rel.Pre leafCert (project l₀) := by
    simp [A64.Rel.Pre, NoCompiler.Rel.Gen.Pre, leafCert]
  have obs := A64.Rel.check_sound leafChecked (project l₀) _ _ ⟨rfl, entry, pre⟩
    (projectRun false runL) (oneEntry ▸ projectRun true runR)
  exact ⟨obs.1, obs.2.1, by
    have h := obs.2.2.1 0 (by decide)
    simpa [A64.reg, project, xr, RegFile.read, RegFile.write] using h⟩

private theorem leafLayouts :
    Linux.Legal testPolicy (leafElf false) sample (lowerStack (leafElf false)) ∧
    Linux.Legal testPolicy (leafElf true) sample (upperStack (leafElf true)) := by
  refine ⟨?_,?_⟩
  all_goals constructor
  all_goals first
    | intro seg member
      have hdrL : (leafElf false).segments = [⟨0x100000,0,128,128,5⟩] := rfl
      have hdrR : (leafElf true).segments = [⟨0x180000,0,132,132,5⟩] := rfl
      simp only [hdrL, hdrR, List.mem_singleton] at member
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair member
      exact List.mem_append_right _ member

example :
    ∃ left right, (LinuxA64.target testPolicy (leafElf false)).legal sample left ∧
      (LinuxA64.target testPolicy (leafElf true)).legal {sample with randomBytes := 99} right ∧
      left.sp ≠ right.sp := by
  refine ⟨⟨lowerStack (leafElf false), {}⟩, ⟨upperStack (leafElf true), {}⟩,
    ⟨rfl,leafLayouts.1⟩, ⟨rfl,leafLayouts.2.withRandomBytes 99⟩, ?_⟩
  decide +kernel


private theorem addRun {extra : Bool} {s t : Arm64.State} (n : BitVec 12)
    (inside : InD (leafDom extra) s) (atAdd : instrAt (leafCode extra) s.pc = some (addX0 n))
    (tail : A64.Rel.Run (leafCode extra) (leafDom extra)
      ((s.writeReg64 (.gpr 0#5) (xr s 0 + n.zeroExtend 64)).advancePC) t) :
    A64.Rel.Run (leafCode extra) (leafDom extra) s t := by
  have live : (A64.exec (addX0 n) s).status = .Running := by
    rw [execAddX0]
    exact inside.2
  rw [← execAddX0] at tail
  exact .step inside (.exec inside.2 atAdd trivial live) tail

private theorem retRun {extra : Bool} {s : Arm64.State}
    (inside : InD (leafDom extra) s) (atRet : instrAt (leafCode extra) s.pc = some retX30)
    (outside : ¬ (leafDom extra).mem (xr s 30)) :
    A64.Rel.Run (leafCode extra) (leafDom extra) s (s.setPC (xr s 30)) := by
  have effect : A64.exec retX30 s = s.setPC (xr s 30) := exec_ret _ _
  have live : (A64.exec retX30 s).status = .Running := by
    rw [effect]
    exact inside.2
  rw [← effect]
  exact .step inside (.exec inside.2 atRet trivial live) (.done (by
    rw [effect]
    exact fun h => outside h.1))

example (arg : Word) :
    let left := leafEntry false sample ⟨lowerStack (leafElf false), {}⟩ arg 0
    let right := leafEntry true {sample with randomBytes := 99}
      ⟨upperStack (leafElf true), {}⟩ arg 0
    ∃ l r, A64.Rel.Run (leafCode false) (leafDom false) left l ∧
      A64.Rel.Run (leafCode true) (leafDom true) right r ∧ xr l 0 = xr r 0 := by
  intro left right
  let l₁ := (left.writeReg64 (.gpr 0#5) (xr left 0 + 2)).advancePC
  let r₁ := (right.writeReg64 (.gpr 0#5) (xr right 0 + 1)).advancePC
  let r₂ := (r₁.writeReg64 (.gpr 0#5) (xr r₁ 0 + 1)).advancePC
  have runL : A64.Rel.Run (leafCode false) (leafDom false) left (l₁.setPC 0) := by
    apply addRun 2 ⟨(by change (leafDom false).mem 0x100078; decide),rfl⟩
      (by change instrAt (leafCode false) 0x100078 = _; decide)
    exact retRun ⟨(by change (leafDom false).mem 0x10007c; decide),rfl⟩
      (by change instrAt (leafCode false) 0x10007c = _; decide)
      (by change ¬ (leafDom false).mem 0; decide)
  have runR : A64.Rel.Run (leafCode true) (leafDom true) right (r₂.setPC 0) := by
    apply addRun 1 ⟨(by change (leafDom true).mem 0x180078; decide),rfl⟩
      (by change instrAt (leafCode true) 0x180078 = _; decide)
    apply addRun 1 ⟨(by change (leafDom true).mem 0x18007c; decide),rfl⟩
      (by change instrAt (leafCode true) 0x18007c = _; decide)
    exact retRun ⟨(by change (leafDom true).mem 0x180080; decide),rfl⟩
      (by change instrAt (leafCode true) 0x180080 = _; decide)
      (by change ¬ (leafDom true).mem 0; decide)
  have obs := (checkedIndependentArmLeaves sample {sample with randomBytes := 99}
    ⟨lowerStack (leafElf false), {}⟩ ⟨upperStack (leafElf true), {}⟩
    ⟨rfl,leafLayouts.1⟩ ⟨rfl,leafLayouts.2.withRandomBytes 99⟩ arg 0
    (by decide) (by decide) (by decide)).2.2 runL runR
  exact ⟨_,_,runL,runR,obs.2.2⟩


end

end NoCompiler.Deployment.Fixtures.Arm
