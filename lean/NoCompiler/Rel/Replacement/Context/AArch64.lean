import NoCompiler.ISA.AArch64.Lower
import NoCompiler.Rel.Replacement.Checker.GenAArch64
import NoCompiler.Rel.Replacement.Context
import NoCompiler.Rel.Replacement.Composition.Safe

namespace NoCompiler.Rel.ReplaceCtxA64
open NoCompiler Shared Core NoCompiler.Rel.Replace

abbrev L : IsaLowering 64 := A64.Lower.isa

attribute [local instance] IsaLowering.decR

def live (s : Arm64.State) : Bool := decide (s.status = .Running)

theorem pc_eq (s : Arm64.State) : Ctx.pcOf L s = s.pc := rfl

theorem inside (D : Dom) (s : Arm64.State) :
    Ctx.inX (L := L) (fun p => decide (D.mem p)) live s ↔ A64.InD D s := by
  change (decide (D.mem s.pc) = true ∧ decide (s.status = .Running) = true) ↔ A64.InD D s
  simp [A64.InD, decide_eq_true_eq]

theorem checkedStep_iff {c : Code} {P : Shared.Perm 64} {s t : Arm64.State} {i : Arm64.Instr}
    (fetch : A64.instrAt c s.pc = some i) (ordinary : i ≠ .system false 0#16) :
    A64.Step c P s t ↔ Ctx.step L (A64.instrAt c) P s t := by
  constructor
  · intro h
    cases h with
    | exec hs hi hok ht =>
      rw [fetch] at hi; cases hi
      refine ⟨i, fetch, hok, ?_⟩
      change A64.Lower.execute i s = some (A64.exec i s)
      simp [A64.Lower.execute, hs, ht]
    | ext _ he _ _ => rw [A64.extAt_none_of_instrAt fetch] at he; cases he
    | svc _ hi _ _ => rw [fetch] at hi; cases hi; contradiction
  · rintro ⟨j, hj, hok, h⟩
    change A64.instrAt c s.pc = some j at hj
    rw [fetch] at hj; cases hj
    change A64.Lower.execute i s = some t at h
    unfold A64.Lower.execute at h
    split at h
    · rename_i ok
      cases h
      exact .exec ok.1 fetch hok ok.2
    · contradiction

theorem safe_of_checked {c : Code} {D : Dom} {P : Shared.Perm 64} {Q : Arm64.State → Prop}
    {s : Arm64.State} (h : A64.Exec c P D Q s) :
    Safe.SafeS (A64.Step c (Shared.Perm.top 64)) (A64.Step c P) (A64.InD D) s ∧
    Safe.FaultFreeS (A64.Step c (Shared.Perm.top 64)) (A64.InD D) s ∧
    Core.Exec (A64.Step c (Shared.Perm.top 64)) (A64.InD D) Q s := by
  exact Safe.safe_of_reach (U := A64.Step c (Shared.Perm.top 64))
    (C := A64.Step c P) (inD := A64.InD D)
    (fun _ _ _ _ hp hu => A64.Rel.step_restrict hp hu)
    (fun _ _ hp => A64.Rel.step_top hp) (fun _ hEnd => hEnd.1) h

/-- These micro-ops preserve memory and the native auxiliary state. -/
private def stableOp : A64.Lower.Op → Bool
  | .setPc .. | .branch .. | .guard .. => true
  | .setReg d _ => decide (d ≠ .sp)
  | .opaque .running ds _ | .opaque (.value _) ds _ => decide (.sp ∉ ds)
  | _ => false

private theorem setRegs_mem : ∀ (ds : List A64.Lower.Slot) (xs : List Word)
    (u : MState 64 A64.Lower.Slot Arm64.State), (u.setRegs ds xs).mem = u.mem
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, x :: xs, u => setRegs_mem ds xs (u.setReg d x)

private theorem setRegs_sp : ∀ (ds : List A64.Lower.Slot) (xs : List Word)
    (u : MState 64 A64.Lower.Slot Arm64.State), .sp ∉ ds →
    (u.setRegs ds xs).reg .sp = u.reg .sp
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | d :: ds, x :: xs, u, noSp => by
    have distinct : (A64.Lower.Slot.sp : A64.Lower.Slot) ≠ d :=
      fun eq => noSp (List.mem_cons.mpr (Or.inl eq))
    have rest : A64.Lower.Slot.sp ∉ ds := fun h => noSp (List.mem_cons_of_mem _ h)
    exact (setRegs_sp ds xs (u.setReg d x) rest).trans (by simp [MState.setReg, distinct])

private theorem stableOp_frame {op : A64.Lower.Op} {u v : MState 64 A64.Lower.Slot Arm64.State}
    (safe : stableOp op = true) (h : (MOp.exec1 A64.Lower.sem u op).1 = .ok v) :
    v.mem = u.mem ∧ v.aux = u.aux ∧ v.reg .sp = u.reg .sp ∧ v.flags = u.flags := by
  cases op <;> try (simp only [stableOp] at safe; contradiction)
  all_goals simp only [MOp.exec1, MOp.step] at h
  case setReg d expr =>
    have hd : d ≠ .sp := of_decide_eq_true safe
    cases h
    exact ⟨rfl, rfl, by simp [MState.setReg, Ne.symm hd], rfl⟩
  case setPc => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  case branch =>
    split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  case guard =>
    split at h <;> cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  case «opaque» op ds rs =>
    cases op <;> simp only [stableOp, A64.Lower.sem] at safe h <;> try contradiction
    all_goals cases h; exact ⟨setRegs_mem _ _ _, rfl, setRegs_sp _ _ _ (of_decide_eq_true safe), rfl⟩

private theorem stableOps_frame : ∀ (ops : List A64.Lower.Op)
    {u v : MState 64 A64.Lower.Slot Arm64.State},
    ops.all stableOp = true → (MOp.run A64.Lower.sem ops u).1 = .ok v →
    v.mem = u.mem ∧ v.aux = u.aux ∧ v.reg .sp = u.reg .sp ∧ v.flags = u.flags
  | [], _, _, _, h => by
    simp only [MOp.run_nil, Out.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | op :: rest, u, v, safe, h => by
    obtain ⟨hop, hrest⟩ := Bool.and_eq_true_iff.mp safe
    rw [MOp.run_cons] at h
    rcases outcome : MOp.exec1 A64.Lower.sem u op with ⟨result, events⟩
    rw [outcome] at h
    cases result with
    | ok middle =>
      have first := stableOp_frame hop (by rw [outcome])
      have last := stableOps_frame rest hrest (by simpa only [seqR] using h)
      exact ⟨last.1.trans first.1, last.2.1.trans first.2.1, last.2.2.1.trans first.2.2.1, last.2.2.2.trans first.2.2.2⟩
    | fault => simp [seqR] at h
    | trap _ => simp [seqR] at h

private theorem stableOp_events {op : A64.Lower.Op} (u : MState 64 A64.Lower.Slot Arm64.State)
    (safe : stableOp op = true) : (MOp.exec1 A64.Lower.sem u op).2 = [] := by
  cases op <;> try (simp only [stableOp] at safe; contradiction)
  all_goals simp only [MOp.exec1, MOp.step]
  all_goals first | rfl | split <;> rfl

theorem frameEvents (ops : List A64.Lower.Op) (u : MState 64 A64.Lower.Slot Arm64.State)
    (safe : ops.all stableOp = true) : (MOp.run A64.Lower.sem ops u).2 = [] := by
  induction ops generalizing u with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨hop, hrest⟩ := Bool.and_eq_true_iff.mp safe
    have first := stableOp_events u hop
    rw [MOp.run_cons]
    rcases outcome : MOp.exec1 A64.Lower.sem u op with ⟨result, events⟩
    rw [outcome] at first
    cases first
    cases result <;> simp [seqR, ih _ hrest]

def frameInstr (i : Arm64.Instr) : Bool :=
  (A64.Lower.lower i).any fun ops => ops.all stableOp

theorem frameInstr_events {i : Arm64.Instr} {ops : List A64.Lower.Op}
    (framed : frameInstr i = true) (lowered : A64.Lower.lower i = some ops) (s : Arm64.State) :
    (MOp.run L.I ops (L.view s)).2 = [] := by
  exact frameEvents ops _ (by simpa [frameInstr, lowered] using framed)

def frameCheck (c : Code) (D : Dom) : Bool :=
  (List.range c.words.size).all fun k =>
    let pc := c.base + BitVec.ofNat 64 (4 * k)
    if D.mem pc then
      (Arm64.decode c.words[k]!).any fun i => decide (i ≠ .system false 0#16) && frameInstr i
    else true

private theorem frameCheck_fetch {c : Code} {D : Dom} {pc : Word} {w : BitVec 32}
    (h : frameCheck c D = true) (hd : D.mem pc) (hw : c.fetch pc = some w) :
    ∃ i, Arm64.decode w = some i ∧ i ≠ .system false 0#16 ∧ frameInstr i = true := by
  simp only [Code.fetch] at hw
  split at hw
  · rename_i al
    let k := (pc - c.base).toNat / 4
    change c.words[k]? = some w at hw
    have size : k < c.words.size := by
      by_cases hk : k < c.words.size
      · exact hk
      · rw [Array.getElem?_eq_none (by omega)] at hw
        contradiction
    have val : c.words[k]! = w := by
      rw [Array.getElem?_eq_getElem size] at hw
      rw [getElem!_pos c.words k size]
      exact Option.some.inj hw
    have addr : c.base + BitVec.ofNat 64 (4 * k) = pc := by
      have e : 4 * k = (pc - c.base).toNat := by unfold k; omega
      rw [e, BitVec.ofNat_toNat]
      bv_omega
    have row := List.all_eq_true.mp h k (List.mem_range.mpr size)
    simp only [addr, ite_eq_left hd, val] at row
    cases hi : Arm64.decode w with
    | none => simp [hi] at row
    | some i =>
      simp only [hi, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at row
      exact ⟨i, rfl, row⟩
  · contradiction

theorem frameStep {c : Code} {D : Dom} {s u : Arm64.State}
    (framed : frameCheck c D = true) (hIn : D.mem s.pc)
    (hs : A64.Step c (Shared.Perm.top 64) s u) :
    (L.view u).mem = (L.view s).mem ∧ (L.view u).aux = (L.view s).aux ∧ u.sp = s.sp ∧ (L.view u).flags = (L.view s).flags := by
  have fetch : ∃ w, c.fetch s.pc = some w := by
    cases hs with
    | exec _ hi _ _ => exact ⟨_, (Option.bind_eq_some_iff.mp hi).choose_spec.1⟩
    | ext _ hi _ _ => exact ⟨_, (Option.bind_eq_some_iff.mp hi).choose_spec.1⟩
    | svc _ hi _ _ => exact ⟨_, (Option.bind_eq_some_iff.mp hi).choose_spec.1⟩
  obtain ⟨w, hw⟩ := fetch
  obtain ⟨i, hi, ordinary, checked⟩ := frameCheck_fetch framed hIn hw
  have decoded : A64.instrAt c s.pc = some i := by simp [A64.instrAt, hw, hi]
  have hExec := (checkedStep_iff decoded ordinary).mp hs
  obtain ⟨j, hj, _, hr⟩ := hExec
  change A64.instrAt c s.pc = some j at hj
  rw [decoded] at hj
  cases hj
  cases hl : A64.Lower.lower i with
  | none => simp [frameInstr, hl] at checked
  | some ops =>
    have hframe : ops.all stableOp = true := by simpa [frameInstr, hl] using checked
    have he := L.run_ok_of_exec hl hr
    exact stableOps_frame ops hframe he

theorem frameRun {c : Code} {D : Dom} {s t : Arm64.State}
    (framed : frameCheck c D = true) (run : A64.Rel.Run c D s t) :
    (L.view t).mem = (L.view s).mem ∧ (L.view t).aux = (L.view s).aux ∧ t.sp = s.sp ∧ (L.view t).flags = (L.view s).flags := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step s u t hIn hs _ ih =>
    have last := frameStep framed hIn.1 hs
    exact ⟨ih.1.trans last.1, ih.2.1.trans last.2.1, ih.2.2.1.trans last.2.2.1, ih.2.2.2.trans last.2.2.2⟩

/-- The row checker uses a self-edge at a marked SVC. The real step is supplied by the environment. -/
def rowInstruction (c : Code) (pc : Word) : Option Arm64.Instr :=
  if A64.instrAt c pc = some (.system false 0#16) then some (.b 0) else A64.instrAt c pc

theorem rowStep_iff {c : Code} {P : Shared.Perm 64} {s t : Arm64.State}
    (fetch : ∃ i, rowInstruction c s.pc = some i)
    (ordinary : A64.instrAt c s.pc ≠ some (.system false 0#16)) :
    A64.Step c P s t ↔ Ctx.step L (rowInstruction c) P s t := by
  obtain ⟨i, hi⟩ := fetch
  have actual : A64.instrAt c s.pc = some i := by simpa [rowInstruction, ordinary] using hi
  have nonSvc : i ≠ .system false 0#16 := fun he => ordinary (he ▸ actual)
  rw [checkedStep_iff actual nonSvc]
  unfold Ctx.step
  rw [pc_eq, rowInstruction, ite_eq_right ordinary]

theorem syscall_sp {s t : Arm64.State} (h : A64.sysEnv.step s t) : t.sp = s.sp := by
  obtain ⟨c, _, _, h⟩ := A64.sysEnv.sound _ _ h
  unfold A64.SysCall.Allowed at h
  split at h
  · rw [h]; rfl
  · exact h.2.2.1

/-- Exit returns a unique AArch64 state, leaving the loaded image untouched. -/
theorem exitStep_iff {c : Code} {P : Shared.Perm 64} {s t : Arm64.State}
    (running : s.status = .Running) (fetch : A64.instrAt c s.pc = some (.system false 0#16))
    (number : A64.xr s 8 = 93) :
    A64.Step c P s t ↔ t = s.setStatus (.Exited (A64.xr s 0)) := by
  let call : A64.SysCall := { num := 93, exits := true }
  have member : call ∈ A64.linuxCalls := by simp [call, A64.linuxCalls]
  constructor
  · intro h
    cases h with
    | exec _ hi permitted _ =>
      rw [fetch] at hi; cases hi; exact False.elim permitted
    | ext _ he _ _ => rw [A64.extAt_none_of_instrAt fetch] at he; cases he
    | svc _ _ _ step =>
      obtain ⟨d, hd, num, allowed⟩ := A64.sysEnv.sound _ _ step
      change d ∈ A64.linuxCalls at hd
      rw [number] at num
      simp only [A64.linuxCalls, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> first | exact allowed | contradiction
  · rintro rfl
    exact .svc running fetch ⟨call, member, number, fun _ h => False.elim h⟩
      ⟨call, member, number, rfl⟩

theorem agree_exit {V : A64.Lower.Slot → Bool} {F : FlagBit → Bool}
    {Z : Word → Prop} {s t : Arm64.State}
    (agree : MAgree V F Z (L.view s) (L.view t)) (out : V (.gpr 0) = true) :
    MAgree V F Z (L.view (s.setStatus (.Exited (A64.xr s 0))))
      (L.view (t.setStatus (.Exited (A64.xr t 0)))) := by
  have statusEq : A64.xr s 0 = A64.xr t 0 := agree.reg (.gpr 0) out
  exact ⟨agree.reg, agree.flag, agree.mem, agree.pc, by
    change ((L.view s).aux.setStatus (.Exited (A64.xr s 0))) =
      ((L.view t).aux.setStatus (.Exited (A64.xr t 0)))
    rw [agree.aux, statusEq]⟩

theorem noFootprint {σ : Typed.Sig} (caps : σ.entryCaps = []) (stack : σ.stack = 0)
    (T : Typed.TokEnv) (a : Typed.Val × Typed.TokFp) (s : Arm64.State) (c : Code) :
    A64.Mapped ((A64.Sig.spec σ T).perm a s) s.mem ∧
    A64.Protected c ((A64.Sig.spec σ T).perm a s) := by
  have rd : ∀ x, ¬ ((A64.Sig.spec σ T).perm a s).readable x := by
    intro x
    simp [A64.Sig.spec, A64.Spec.perm, Shared.Perm.readable, Typed.Sig.readRegions,
      Typed.Sig.writeRegions, caps, A64.Spec.stackRegion, stack, Shared.Region.mem]
  have wr : ∀ x, ¬ ((A64.Sig.spec σ T).perm a s).writable x := by
    intro x
    simp [A64.Sig.spec, A64.Spec.perm, Shared.Perm.writable,
      Typed.Sig.writeRegions, caps, A64.Spec.stackRegion, stack, Shared.Region.mem]
  exact ⟨⟨fun x h => (rd x h).elim, fun x h => (wr x h).elim⟩, fun x h => (wr x h).elim⟩

theorem splitEntry {s t : Arm64.State} {X : Rel.Cert} {Z : Word → Prop} {F : FlagBit → Bool}
    (agree : MAgree (fun _ => true) F Z (L.view s) (L.view t))
    (running : s.status = .Running) (split : X.entryMemR ≠ 0) :
    Rel.Gen.SplitEntry (M := A64.Rel.mach) X s.pc s t := by
  have aux : (A64.Lower.view s).aux = (A64.Lower.view t).aux := agree.aux
  have vs : s.vregs = t.vregs := by
    have h := congrArg (fun a : Arm64.State => a.vregs) aux
    exact h
  have liveEq : s.status = t.status := by
    have h := congrArg (fun a : Arm64.State => a.status) aux
    exact h
  refine ⟨agree.pc.symm, (show t.status = .Running from liveEq.symm.trans running), trivial, ?_, ?_, fun h => (split h).elim⟩
  · intro r hr
    let n : Reg := ⟨r, hr⟩
    change A64.Rel.regN t r = A64.Rel.regN s r
    rw [A64.Rel.regN, dite_eq_left hr, A64.Rel.regN, dite_eq_left hr]
    by_cases sp : r = 31
    · simpa [A64.reg, n, sp] using (show t.sp = s.sp from (agree.reg .sp rfl).symm)
    · have general : r < 31 := by omega
      simpa [A64.reg, n, general, A64.Lower.view] using (show t.regs.read (BitVec.ofNat 5 r) = s.regs.read (BitVec.ofNat 5 r) from
        (agree.reg (.gpr (BitVec.ofNat 5 r)) rfl).symm)
  · intro r _
    change A64.Rel.vxw t r = A64.Rel.vxw s r
    simp [A64.Rel.vxw, A64.Rel.vreg, vs]

end NoCompiler.Rel.ReplaceCtxA64
