import RelTests.DeploymentFixtures
import NoCompiler.ISA.RV64.Lemmas

namespace NoCompiler.Deployment.Fixtures
open RV64

private def binary (extra : Bool) : Elf := if extra then rvRight else rvLeft
private def code (extra : Bool) : Code := if extra then rvRightCode else rvLeftCode
private def domain (extra : Bool) : Dom := [((code extra).base,4*(code extra).words.size)]
private def sysLoadPc (extra : Bool) : Word := (code extra).base + if extra then 8 else 4
private def grant (_ : Linux.Input) (s : State) : Perm := ⟨[⟨s.reg Reg.sp,8⟩],[]⟩
private def outcome (a : Linux.Input) (s t : State) : Prop :=
  t.exit = some (BitVec.ofNat 64 a.argv.length) ∧
  t.trace = [.exit (BitVec.ofNat 64 a.argv.length)] ∧ t.mem = s.mem

private theorem imageOK (extra : Bool) : codeCheck (binary extra) (code extra) = true := by
  cases extra
  · exact rvLeftOk
  · exact rvRightOk

set_option maxRecDepth 32000 in
private theorem ready (extra : Bool) :
    Ready (LinuxRV64.target testPolicy (binary extra)) (code extra)
      (fun _ => LinuxRV64.pages (binary extra)) grant :=
  (LinuxRV64.ready (by cases extra <;> rfl) (imageOK extra)
    (fun _ _ legal => Linux.argcGrantFits legal)).2

private theorem advance {c : Code} {P : Perm} {D : Dom} {s t : State} {i : Instr}
    (inD : D.mem s.pc) (live : s.exit = none) (fetch : c.instr s.pc = some i)
    (ok : InstrOk P i s) (effect : exec i s = some t) :
    Reach c P D (· = t) s := by
  apply Reach.exec_step inD live fetch ok
  rw [effect, Reach.opt_some]
  exact .done rfl

private theorem exitFinish {c : Code} {P : Perm} {D : Dom} {s : State} {v : Word}
    (inside : D.mem s.pc) (live : s.exit = none) (fetch : c.instr s.pc = some .ecall)
    (number : s.reg Reg.a7 = sysExit) (result : s.reg Reg.a0 = v) (trace : s.trace = []) :
    Exec c P D (fun t => t.exit = some v ∧ t.trace = [.exit v] ∧ t.mem = s.mem) s := by
  have differentRead : s.reg Reg.a7 ≠ sysRead := by rw [number]; decide
  have differentWrite : s.reg Reg.a7 ≠ sysWrite := by rw [number]; decide
  have safe : SysOk P s := ⟨fun h => (differentWrite h).elim,fun h => (differentRead h).elim⟩
  apply Reach.sys_step inside live fetch safe ⟨_,Sys.exit (.inl number)⟩
  intro t h
  cases h with
  | writeOk _ n _ _ _ => exact (differentWrite n).elim
  | writeErr _ n _ _ => exact (differentWrite n).elim
  | readOk _ n _ _ => exact (differentRead n).elim
  | readErr _ n _ _ => exact (differentRead n).elim
  | exit _ => exact .done ⟨.inr (by simp [State.emit,State.halt]), by simp [State.emit,State.halt,result,trace]⟩

private theorem body (extra : Bool) :
    (LinuxRV64.target testPolicy (binary extra)).Covers
      (fun a s => Exec (code extra) (grant a s) (domain extra) (outcome a s) s) := by
  intro a w legal
  let s := LinuxRV64.initial (binary extra) a w
  let n := BitVec.ofNat 64 a.argv.length
  let t := (s.setReg Reg.a0 n).setPc (s.pc+4)
  let u := (if extra then t.setReg Reg.a0 n else t).setPc (sysLoadPc extra)
  let v := (u.setReg Reg.a7 sysExit).setPc (u.pc+4)
  have entry : s.pc = (code extra).base := by
    change (binary extra).entry = (code extra).base
    cases extra <;> decide +kernel
  have live : s.exit = none := rfl
  have read : read64 s.mem (s.reg Reg.sp) = n := Linux.argc legal.2
  have sp : aligned (s.reg Reg.sp) 8 := by
    have h := legal.2.spAligned
    change w.sp.toNat % 8 = 0
    change w.sp.toNat % 16 = 0 at h
    omega
  have readInstr : InstrOk (grant a s) (.load .ld Reg.a0 Reg.sp 0) s := by
    change (grant a s).canRead (s.reg Reg.sp + 0#64) 8
    rw [BitVec.add_zero]
    apply Shared.Perm.canRead_of_covers (r := ⟨s.reg Reg.sp,8⟩)
    · simp [grant]
    · simp [Shared.Region.covers]
  have load : exec (.load .ld Reg.a0 Reg.sp 0) s = some t := by
    have adr : ea s Reg.sp 0 = s.reg Reg.sp := by
      change s.reg Reg.sp + (0 : BitVec 12).signExtend 64 = _
      rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
    simp only [exec]
    change (if aligned (ea s Reg.sp 0) 8 then
      some ((s.setReg Reg.a0 (read64 s.mem (ea s Reg.sp 0))).setPc (s.pc+4)) else none) = _
    rw [adr,ite_eq_left sp,read]
  have inBase : (domain extra).mem (code extra).base := by cases extra <;> decide
  have fetch0 : (code extra).instr (code extra).base = some (.load .ld Reg.a0 Reg.sp 0) := by cases extra <;> decide
  have r0 := advance (P := grant a s) (entry.symm ▸ inBase) live (entry.symm ▸ fetch0) readInstr load
  have tpc : t.pc = (code extra).base+4 := congrArg (·+4) entry
  have r1 : Reach (code extra) (grant a s) (domain extra) (· = u) t := by
    cases h : extra
    · have eq : t = u := by
        simp only [u,h]
        have p : t.pc = sysLoadPc false := by simpa [h,sysLoadPc] using tpc
        exact (show t.setPc t.pc = t from rfl).symm.trans (congrArg t.setPc p)
      exact .done eq
    · have dt : (domain true).mem t.pc := by rw [tpc,h]; decide
      have fetch : (code true).instr ((code extra).base+4) = some (.iop .addi Reg.a0 Reg.a0 0) := by rw [h]; decide
      have eff : exec (.iop .addi Reg.a0 Reg.a0 0) t = some u := by
        have p : t.pc+4 = sysLoadPc extra := by rw [tpc,h]; decide
        have value : t.reg Reg.a0 = n := by simp [t,Reg.a0]
        simp only [exec,evalI,value,p,u,h, ↓reduceIte]
        rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide,BitVec.add_zero]
      have ft : (code true).instr t.pc = some (.iop .addi Reg.a0 Reg.a0 0) := by rw [tpc]; exact fetch
      exact advance dt live ft trivial eff
  have d2 : (domain extra).mem (sysLoadPc extra) := by cases extra <;> decide
  have f2 : (code extra).instr (sysLoadPc extra) = some (.iop .addi Reg.a7 0 93) := by cases extra <;> decide
  have ulive : u.exit = none := by cases h : extra <;> simp [u,h,t,State.setPc,State.setReg,Reg.a0,live]
  have r2 : Reach (code extra) (grant a s) (domain extra) (· = v) u :=
    advance (s := u) d2 ulive f2 trivial (by
      simp only [exec,evalI]
      rw [show u.reg 0 = 0 by simp [State.reg]]
      rfl)
  have d3 : (domain extra).mem (sysLoadPc extra+4) := by cases extra <;> decide
  have f3 : (code extra).instr (sysLoadPc extra+4) = some .ecall := by cases extra <;> decide
  have vlive : v.exit = none := ulive
  have result : v.reg Reg.a0 = n := by
    cases h : extra <;> simp [v,u,h,t,Reg.a0,Reg.a7]
  have trace : v.trace = [] := by cases h : extra <;> simp [v,u,t,h,State.setPc,State.setReg,Reg.a0,Reg.a7,s,LinuxRV64.initial]
  have r3 := exitFinish (P := grant a s) (s := v) (v := n) d3 vlive f3 rfl result trace
  have mem : v.mem = s.mem := by cases h : extra <;> simp [v,u,t,h,State.setPc,State.setReg,Reg.a0,Reg.a7]
  have finalRun : Exec (code extra) (grant a s) (domain extra) (outcome a s) v :=
    Exec.mono (fun _ ⟨ret,events,bytes⟩ => ⟨ret,events,bytes.trans mem⟩) r3
  exact r0.trans fun _ e => e.symm ▸ r1.trans fun _ e => e.symm ▸ r2.trans fun _ e => e.symm ▸ finalRun

/-- Apply the existing machine theorem directly to the ELF-derived state. -/
theorem rvWhole (extra : Bool) (a : Linux.Input) (w : LinuxRV64.Choice)
    (legal : (LinuxRV64.target testPolicy (binary extra)).legal a w) :
    let s := LinuxRV64.initial (binary extra) a w
    ∀ t, HwRun (domain extra) s t → Final (domain extra) t → outcome a s t := by
  intro s t run final
  have bound := ready extra
  exact (body extra a w legal).hw_final (bound.loaded a w legal)
    (Pages.protect (bound.executable a w legal) (bound.capabilities a w legal)) run final

private theorem finishedRun {c : Code} {P : Perm} {D : Dom} {Q : State → Prop}
    {s : State} (h : Exec c P D Q s) (loaded : c.Loaded s.mem)
    (protectedCode : Protected c P) (alignedCode : aligned c.base 4) :
    ∃ t, HwRun D s t ∧ Final D t := by
  induction h with
  | done hq => exact ⟨_, .refl, hq.1⟩
  | step inside next _ ih =>
    obtain ⟨u, step⟩ := next
    obtain ⟨t, run, final⟩ := ih u step (step.loaded protectedCode loaded)
    exact ⟨t, .step inside (step.toHw loaded alignedCode) run, final⟩

theorem rvFinishes (extra : Bool) (input : Linux.Input) (choice : LinuxRV64.Choice)
    (legal : (LinuxRV64.target testPolicy (binary extra)).legal input choice) :
    ∃ t, HwRun (domain extra) (LinuxRV64.initial (binary extra) input choice) t ∧
      Final (domain extra) t :=
  let bound := ready extra
  finishedRun (body extra input choice legal) (bound.loaded input choice legal)
    (Pages.protect (bound.executable input choice legal) (bound.capabilities input choice legal))
    bound.aligned

/-- Compare the process exit observations of the two independently loaded ELFs.
    Each execution uses the permissions and loaded bytes of its own ELF. -/
theorem rvIndependentExit (leftInput rightInput : Linux.Input)
    (same : leftInput.SameInvocation rightInput)
    (left : LinuxRV64.Choice) (right : LinuxRV64.Choice)
    (leftLegal : (LinuxRV64.target testPolicy rvLeft).legal leftInput left)
    (rightLegal : (LinuxRV64.target testPolicy rvRight).legal rightInput right)
    {l r : State}
    (runL : HwRun (domain false) (LinuxRV64.initial rvLeft leftInput left) l)
    (runR : HwRun (domain true) (LinuxRV64.initial rvRight rightInput right) r)
    (endL : Final (domain false) l) (endR : Final (domain true) r) :
    l.exit = r.exit ∧ l.trace = r.trace := by
  obtain ⟨exitL, traceL, _⟩ := rvWhole false leftInput left leftLegal l runL endL
  obtain ⟨exitR, traceR, _⟩ := rvWhole true rightInput right rightLegal r runR endR
  exact ⟨by rw [exitL, exitR, same.1], by rw [traceL, traceR, same.1]⟩

set_option maxRecDepth 32000 in
example :
    let left : LinuxRV64.Choice := ⟨lowerStack rvLeft, fun _ => 0⟩
    let right : LinuxRV64.Choice := ⟨upperStack rvRight, fun _ => 0⟩
    let inputR := { sample with randomBytes := 99 }
    ∃ l r,
      HwRun (domain false) (LinuxRV64.initial rvLeft sample left) l ∧
      HwRun (domain true) (LinuxRV64.initial rvRight inputR right) r ∧
      (Final (domain false) l) ∧ (Final (domain true) r) ∧
      l.exit = r.exit ∧ l.trace = r.trace := by
  intro left right inputR
  have legalL : (LinuxRV64.target testPolicy rvLeft).legal sample left :=
    ⟨rfl, lowerLegal⟩
  have legalR : (LinuxRV64.target testPolicy rvRight).legal inputR right :=
    ⟨rfl, rvRightLegal.withRandomBytes 99⟩
  obtain ⟨l, runL, endL⟩ := rvFinishes false sample left legalL
  obtain ⟨r, runR, endR⟩ := rvFinishes true inputR right legalR
  exact ⟨l, r, runL, runR, endL, endR,
    rvIndependentExit sample inputR ⟨rfl,rfl⟩ left right legalL legalR runL runR endL endR⟩

end NoCompiler.Deployment.Fixtures
