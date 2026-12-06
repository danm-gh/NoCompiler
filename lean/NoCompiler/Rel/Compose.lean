import NoCompiler.Rel.CallProof
import NoCompiler.A64.Sound.Call

/-! Equal decoding at a shared address gives the same permission-checked step in both images. -/

namespace NoCompiler.Rel

theorem step_iff_of_same_decode {L R : Code} {P : Perm} {s t : State}
    (same : L.instr s.pc = R.instr s.pc) : Step L P s t ↔ Step R P s t := by
  have go (a b : Code) (eq : a.instr s.pc = b.instr s.pc) (h : Step a P s t) : Step b P s t := by
    cases h with
    | exec live hi allowed hx => exact .exec live (eq ▸ hi) allowed hx
    | sys live hi allowed hx => exact .sys live (eq ▸ hi) allowed hx
  exact ⟨go L R same, go R L same.symm⟩

/-- Translate RV64's native reachability judgment to the common composition logic. -/
theorem reach_iff_core {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State} :
    Reach c P D Q s ↔ Core.Reach (Step c P) (fun t => D.mem t.pc) Q s := by
  constructor
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih => exact .step hd hex ih
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih => exact .step hd hex ih

/-- Run a callee checked under a smaller executable domain and resume the caller.
    The postcondition can carry saved registers, stack permissions and the link address. -/
theorem reach_of_call {c : Code} {P PC : Perm} {caller callee : Dom}
    {entry returned post : State → Prop} {s : State}
    (transfer : Reach c P caller entry s)
    (inside : callee.sub caller) (permissions : PC.le P)
    (body : ∀ u, entry u → Exec c PC callee returned u)
    (resume : ∀ u, Final callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  reach_iff_core_live.mpr <|
    rv64Target.call (reach_iff_core_live.mp transfer) inside permissions
      (fun u hu => exec_iff_core_live.mp (body u hu))
      (fun u hout hret => reach_iff_core_live.mp (resume u (not_inD_iff_final.mp hout) hret))

/-- A shared derivation establishes the same exit postcondition for both RV64 images. -/
theorem exec_of_common_reach {L R : Code} {P : Perm} {DL DR : Dom}
    {Q : State → Prop} {s : State}
    (h : Core.CommonReach (Step L P) (Step R P)
      (fun t => DL.mem t.pc) (fun t => DR.mem t.pc) Q s)
    (exit : ∀ t, Q t → Final DL t ∧ Final DR t) : Exec L P DL Q s ∧ Exec R P DR Q s :=
  ⟨(reach_iff_core.mpr h.sound.1).mono (fun t hq => ⟨(exit t hq).1, hq⟩),
   (reach_iff_core.mpr h.sound.2).mono (fun t hq => ⟨(exit t hq).2, hq⟩)⟩

end NoCompiler.Rel

namespace NoCompiler.A64.Rel

/-- AAPCS64 integer register and return-link conventions. -/
def a64Abi : Core.Abi 64 NoCompiler.Reg where
  sp := 31
  link := 30
  preserved := A64.preservedRegs
  stackAlignment := 16
  linkTarget := id
  linkOk := fun link => decide (NoCompiler.aligned link 4)

theorem a64Abi_preserves (s t : Arm64.State) :
    a64Abi.preserves A64.reg s t ↔
      ∀ r ∈ A64.preservedRegs, A64.reg t r = A64.reg s r :=
  Iff.rfl

theorem a64Abi_checkEntry_eq (callee : Dom) (parent : Perm) (stackBytes : Nat) (sp link : Word) :
    a64Abi.checkEntry callee parent stackBytes sp link =
      NoCompiler.Rel.abi64Ok 16 4 callee parent stackBytes sp link :=
  rfl

/-- Thin `Core.CallTarget` adapter for AArch64 (`sp` 16-byte aligned, `x30` 4-byte aligned). -/
@[reducible] def a64Target : Core.CallTarget where
  State := Arm64.State
  Image := Code
  Perm := Perm
  Dom := Dom
  Word := Word
  Reg := BitVec 5
  decWord := inferInstance
  step := Step
  inD := InD
  domSub := Shared.Dom.sub
  permLe := Shared.Perm.le
  pc := Arm64.State.pc
  live := fun s => s.status = .Running
  liveOk := fun s => decide (s.status = .Running)
  live_sound := of_decide_eq_true
  sp := Arm64.State.sp
  link := fun s => s.readReg64 (.gpr 30#5)
  reg := fun s r => s.readReg64 (.gpr r)
  abiOk := fun callee P stackBytes s =>
    a64Abi.checkEntry callee P stackBytes s.sp (s.readReg64 (.gpr 30#5))
  AbiHolds := fun callee P stackBytes s =>
    NoCompiler.Rel.Abi64Holds 16 4 callee P stackBytes s.sp (s.readReg64 (.gpr 30#5))
  abi_sound := NoCompiler.Rel.abi64_sound
  loansOk := NoCompiler.Rel.checkLoans
  loans_sound := NoCompiler.Rel.checkLoans_sound
  inD_mono := fun sub h => ⟨sub _ h.1, h.2⟩
  step_mono := fun le h => h.mono le
  step_restrict := fun _ h h' => h.of_le h'

/-- Compose the actual transfer, a callee using a delegated permission, and
    the caller continuation without unfolding the callee's proof. -/
theorem reach_of_call {c : Code} {P PC : Perm} {caller callee : Dom}
    {entry returned post : Arm64.State → Prop} {s : Arm64.State}
    (transfer : Reach c P caller entry s)
    (inside : callee.sub caller) (permissions : PC.le P)
    (body : ∀ u, entry u → Exec c PC callee returned u)
    (resume : ∀ u, ¬ InD callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  a64Target.call transfer inside permissions body resume

/-- Checked AArch64 call composition carrying caller-side facts `extra` across the boundary. -/
theorem checkedCallWith {c : Code} {P : Perm} {caller : Dom}
    {contract : Core.CallContract a64Target} {extra returned post : Arm64.State → Prop}
    {s : Arm64.State}
    (transfer : Reach c P caller (fun u => contract.check P u = true ∧ extra u) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → extra u → Exec c contract.loans contract.callee returned u)
    (resume : ∀ u, ¬ InD contract.callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  a64Target.checkedCallWith transfer inside body resume

/-- Checked AArch64 call composition through the shared `Core.CallContract` interface. -/
theorem checkedCall {c : Code} {P : Perm} {caller : Dom}
    {contract : Core.CallContract a64Target} {returned post : Arm64.State → Prop} {s : Arm64.State}
    (transfer : Reach c P caller (fun u => contract.check P u = true) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → Exec c contract.loans contract.callee returned u)
    (resume : ∀ u, ¬ InD contract.callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  a64Target.checkedCall transfer inside body resume

/-- Checked AArch64 call with a return contract: the callee exits at the checked `x30`. -/
theorem checkedCallReturn {c : Code} {P : Perm} {caller : Dom}
    {contract : Core.CallContract a64Target} {ra : Word}
    {extra : Arm64.State → Prop} {returned : Arm64.State → Arm64.State → Prop}
    {post : Arm64.State → Prop} {s : Arm64.State}
    (ret : contract.returnAddr = some ra)
    (transfer : Reach c P caller (fun u => contract.check P u = true ∧ extra u) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → extra u →
      Exec c contract.loans contract.callee (fun v => v.pc = ra ∧ returned u v) u)
    (resume : ∀ u v, contract.Holds P u → extra u → u.readReg64 (.gpr 30#5) = ra →
      v.pc = ra → returned u v → Reach c P caller post v) :
    Reach c P caller post s :=
  a64Target.checkedCallReturn ret transfer inside body resume

theorem step_iff_of_same_decode {L R : Code} {P : Perm} {s t : Arm64.State}
    (same : instrAt L s.pc = instrAt R s.pc) (ext : extAt L s.pc = extAt R s.pc) :
    Step L P s t ↔ Step R P s t := by
  have go (a b : Code) (eq : instrAt a s.pc = instrAt b s.pc)
      (ee : extAt a s.pc = extAt b s.pc) (h : Step a P s t) : Step b P s t := by
    cases h with
    | exec live hi allowed hx => exact .exec live (eq ▸ hi) allowed hx
    | ext live hi allowed hx => exact .ext live (ee ▸ hi) allowed hx
    | svc live hi allowed hx => exact .svc live (eq ▸ hi) allowed hx
  exact ⟨go L R same ext, go R L same.symm ext.symm⟩

theorem step_iff_of_same_fetch {L R : Code} {P : Perm} {s t : Arm64.State}
    (same : L.fetch s.pc = R.fetch s.pc) : Step L P s t ↔ Step R P s t :=
  step_iff_of_same_decode (by unfold instrAt; rw [same]) (by unfold extAt; rw [same])

/-- Lift an AArch64 `Reach` proof from a slice image into a linked image matching fetch on `subDom`. -/
theorem liftImage {subImg fullImg : Code} {P : Perm} {subDom fullDom : Dom}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (incl : subDom.sub fullDom)
    (sameFetch : ∀ pc, subDom.mem pc → subImg.fetch pc = fullImg.fetch pc)
    (run : Reach subImg P subDom Q s) :
    Reach fullImg P fullDom Q s :=
  a64Target.liftImage incl (fun u _ hd => step_iff_of_same_fetch (sameFetch u.pc hd.1)) run

/-- Lift an AArch64 callee `Exec` proof from a slice image into a linked image matching fetch. -/
theorem liftExec {subImg fullImg : Code} {P : Perm} {dom : Dom}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (sameFetch : ∀ pc, dom.mem pc → subImg.fetch pc = fullImg.fetch pc)
    (run : Exec subImg P dom Q s) :
    Exec fullImg P dom Q s :=
  a64Target.liftExec (fun u _ hd => step_iff_of_same_fetch (sameFetch u.pc hd.1)) run

/-- Replay a bounded loop using a proof for one iteration and an invariant over
    the two concrete AArch64 states. The invariant may carry selected vector lanes,
    scalar registers and memory facts without requiring equality of scratch state.
    The zero-iteration case must establish the actual exit on both sides. -/
theorem exec_of_loop {L R : Code} {PL PR : Perm} {DL DR : Dom}
    (inv : Nat → Arm64.State → Arm64.State → Prop)
    (iteration : ∀ n l r, inv (n + 1) l r →
      ∃ l' r', Reach L PL DL (· = l') l ∧ Reach R PR DR (· = r') r ∧ inv n l' r')
    (exit : ∀ l r, inv 0 l r → ¬ InD DL l ∧ ¬ InD DR r)
    {n : Nat} {l r : Arm64.State} (entry : inv n l r) :
    ∃ l' r', Exec L PL DL (· = l') l ∧ Exec R PR DR (· = r') r ∧ inv 0 l' r' := by
  obtain ⟨l', r', hl, hr, h⟩ := Core.pairedLoop inv iteration n l r entry
  obtain ⟨xl, xr⟩ := exit l' r' h
  exact ⟨l', r', hl.mono (fun _ eq => ⟨eq.symm ▸ xl, eq⟩),
                hr.mono (fun _ eq => ⟨eq.symm ▸ xr, eq⟩), h⟩

end NoCompiler.A64.Rel
