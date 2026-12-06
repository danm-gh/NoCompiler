import NoCompiler.ISA.AArch64.Typed.Checker

/-!
What a SIMD/FP data-processing step does (audit A-11), read off upstream's `execInstWithSvc`:

* `Eff s g v s'`: if the step runs on, it leaves memory, sp and every general register but `g`
  as they were, writes at most the vector register `v`, and goes on to the next instruction
  (FPSR and the flags may change);
* `Unif F`: the step faults for every state or for none (whether upstream models the form
  depends only on the instruction's fields), so `simdRuns`, one evaluation at the empty state,
  decides it for all.

Both by following the structure of the semantics (`eff_split`, `unif_split`): no value is
computed.
-/
namespace NoCompiler.A64
open Arm64

/-- The four values of a 2-bit field (by the kernel; no `bv_decide`, whose proofs add axioms). -/
theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases this with h | h | h | h
  · exact .inl (BitVec.eq_of_toNat_eq (by simp [h]))
  · exact .inr (.inl (BitVec.eq_of_toNat_eq (by simp [h])))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq (by simp [h]))))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq (by simp [h]))))

/-! ### What a step changes -/

def Eff (s : Arm64.State) (g : Option Arm64.Reg) (v : Option (BitVec 5)) (s' : Arm64.State) : Prop :=
  s'.status = .Running →
  s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
  (∀ i : BitVec 5, (∀ r, g = some r → r ≠ .gpr i) → s'.regs.read i = s.regs.read i) ∧
  (∀ j, v ≠ some j → s'.vregs.read j = s.vregs.read j)

namespace Eff

theorem ite' {s : Arm64.State} {g v} {c : Prop} [Decidable c] {a b : Arm64.State}
    (ha : c → Eff s g v a) (hb : ¬ c → Eff s g v b) : Eff s g v (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem exc (s : Arm64.State) (g v) (t : Arm64.State) (m : String) :
    Eff s g v { t with status := .Exception m } := by intro h; cases h

theorem setStatus (s : Arm64.State) (g v) (t : Arm64.State) (m : String) :
    Eff s g v (t.setStatus (.Exception m)) := by intro h; cases h

theorem vw (s : Arm64.State) (g) (rd : BitVec 5) (x : BitVec 128) :
    Eff s g (some rd) (s.writeVReg128 rd x).advancePC := by
  intro _
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun j hj => ?_⟩
  have : j ≠ rd := fun e => hj (by rw [e])
  simp [State.advancePC, State.writeVReg128, VRegFile.read, VRegFile.write, this]

theorem vwf (s : Arm64.State) (g) (rd : BitVec 5) (x : BitVec 128) (fl : BitVec 32) :
    Eff s g (some rd) ((s.writeVReg128 rd x).orFpsr fl).advancePC := by
  intro _
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun j hj => ?_⟩
  have : j ≠ rd := fun e => hj (by rw [e])
  simp [State.advancePC, State.orFpsr, State.writeVReg128, VRegFile.read, VRegFile.write, this]

theorem res (s : Arm64.State) (g) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    Eff s g (some rd) (applySimdResult s rd r) := by
  cases r with
  | error m => exact exc _ _ _ _ _
  | ok x => exact vw _ _ _ _

theorem sat (s : Arm64.State) (g) (rd : BitVec 5) (r : Except String (BitVec 128))
    (fl : Option (BitVec 32)) : Eff s g (some rd) (applySimdSatResult s rd r fl) := by
  cases r with
  | error m => exact exc _ _ _ _ _
  | ok x => cases fl with
    | none => exact vw _ _ _ _
    | some f => exact vwf _ _ _ _ _

theorem gw (s : Arm64.State) (v) (rd : BitVec 5) (x : BitVec 64) :
    Eff s (some (Reg.fromZRBits rd)) v (s.writeReg64 (Reg.fromZRBits rd) x).advancePC := by
  intro _
  unfold Reg.fromZRBits
  by_cases h31 : rd = 31#5
  · subst h31
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [h31, beq_iff_eq, ↓reduceIte, ite_false]
    refine ⟨rfl, rfl, rfl, fun i hi => ?_, fun _ _ => rfl⟩
    have hj : i ≠ rd := fun e => (hi _ rfl) (by rw [e])
    simp [State.advancePC, State.writeReg64, RegFile.read, RegFile.write, hj, h31]

theorem gwf (s : Arm64.State) (v) (rd : BitVec 5) (x : BitVec 64) (fl : BitVec 32) :
    Eff s (some (Reg.fromZRBits rd)) v ((s.writeReg64 (Reg.fromZRBits rd) x).orFpsr fl).advancePC :=
  gw s v rd x

theorem ps (s : Arm64.State) (g v) (p : PState) (fl : BitVec 32) :
    Eff s g v ((s.setPState p).orFpsr fl).advancePC := by
  intro _
  exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem vgw (s : Arm64.State) (g) (rd : BitVec 5) (x : BitVec 128) :
    Eff s g (some rd) (s.writeVReg128 rd x).advancePC := vw s g rd x

end Eff

/-- Split the semantics' `if`s and close each branch by what it writes. -/
macro "eff_split" : tactic => `(tactic| repeat' (first
  | exact Eff.vw _ _ _ _
  | exact Eff.vwf _ _ _ _ _
  | exact Eff.res _ _ _ _
  | exact Eff.sat _ _ _ _ _
  | exact Eff.gw _ _ _ _
  | exact Eff.gwf _ _ _ _ _
  | exact Eff.ps _ _ _ _ _
  | exact Eff.exc _ _ _ _ _
  | exact Eff.setStatus _ _ _ _ _
  | refine Eff.ite' (fun _ => ?_) (fun _ => ?_)
  | (exfalso; simp_all; done)))

/-! ### Faulting does not depend on the state -/

def Unif (F : Arm64.State → Arm64.State) : Prop :=
  (∀ s, (F s).status = .Running ↔ s.status = .Running) ∨ (∀ s, (F s).status ≠ .Running)

def UnifE {α β : Type} (F : α → Except String β) : Prop :=
  (∀ x, ∃ y, F x = .ok y) ∨ (∀ x, ∃ m, F x = .error m)

abbrev V128 := BitVec 128

/-- A state that runs on whatever it steps from. -/
def RunsOn (F : Arm64.State → Arm64.State) : Prop := ∀ s, (F s).status = .Running ↔ s.status = .Running

namespace Unif

theorem ite {c : Prop} [Decidable c] {A B : Arm64.State → Arm64.State}
    (ha : Unif A) (hb : Unif B) : Unif (fun s => if c then A s else B s) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem iteS {c : Arm64.State → Prop} [∀ s, Decidable (c s)] {A B : Arm64.State → Arm64.State}
    (ha : RunsOn A) (hb : RunsOn B) : Unif (fun s => if c s then A s else B s) := by
  left; intro s; by_cases h : c s <;> simp [h, ha s, hb s]

theorem runs {A : Arm64.State → Arm64.State} (h : RunsOn A) : Unif A := .inl h

theorem exc (m : Arm64.State → String) : Unif (fun s => { s with status := .Exception (m s) }) := by
  right; intro s h; cases h

theorem excC (m : String) : Unif (fun s => { s with status := .Exception m }) := exc fun _ => m

theorem sat3 (rd : BitVec 5) (E : V128 → V128 → V128 → Except String V128)
    (hE : UnifE (fun x : V128 × V128 × V128 => E x.1 x.2.1 x.2.2)) (a b c : Arm64.State → V128)
    (f : Arm64.State → Option (BitVec 32)) :
    Unif (fun s => applySimdSatResult s rd (E (a s) (b s) (c s)) (f s)) := by
  rcases hE with h | h
  · left; intro s
    obtain ⟨y, hy⟩ := h (a s, b s, c s)
    simp only at hy
    simp only [applySimdSatResult, hy]
    cases f s <;> rfl
  · right; intro s
    obtain ⟨m, hm⟩ := h (a s, b s, c s)
    simp only at hm
    simp only [applySimdSatResult, hm]
    intro h; cases h

theorem sat2 (rd : BitVec 5) (E : V128 → V128 → Except String V128)
    (hE : UnifE (fun x : V128 × V128 => E x.1 x.2)) (a b : Arm64.State → V128)
    (f : Arm64.State → Option (BitVec 32)) :
    Unif (fun s => applySimdSatResult s rd (E (a s) (b s)) (f s)) := by
  rcases hE with h | h
  · left; intro s
    obtain ⟨y, hy⟩ := h (a s, b s)
    simp only at hy
    simp only [applySimdSatResult, hy]
    cases f s <;> rfl
  · right; intro s
    obtain ⟨m, hm⟩ := h (a s, b s)
    simp only at hm
    simp only [applySimdSatResult, hm]
    intro h; cases h

theorem res1 (rd : BitVec 5) (E : V128 → Except String V128)
    (hE : UnifE E) (a : Arm64.State → V128) :
    Unif (fun s => applySimdResult s rd (E (a s))) := by
  rcases hE with h | h
  · left; intro s
    obtain ⟨y, hy⟩ := h (a s)
    simp only [applySimdResult, hy]; rfl
  · right; intro s
    obtain ⟨m, hm⟩ := h (a s)
    simp only [applySimdResult, hm]
    intro h; cases h

end Unif

namespace RunsOn
theorem vw (rd : BitVec 5) (X : Arm64.State → V128) :
    RunsOn (fun s => (s.writeVReg128 rd (X s)).advancePC) := fun _ => Iff.rfl
theorem vwf (rd : BitVec 5) (X : Arm64.State → V128) (F : Arm64.State → BitVec 32) :
    RunsOn (fun s => ((s.writeVReg128 rd (X s)).orFpsr (F s)).advancePC) := fun _ => Iff.rfl
theorem gw (r : Arm64.Reg) (X : Arm64.State → BitVec 64) :
    RunsOn (fun s => (s.writeReg64 r (X s)).advancePC) := fun s => by cases r <;> rfl
theorem gwf (r : Arm64.Reg) (X : Arm64.State → BitVec 64) (F : Arm64.State → BitVec 32) :
    RunsOn (fun s => ((s.writeReg64 r (X s)).orFpsr (F s)).advancePC) := fun s => by cases r <;> rfl
theorem ps (P : Arm64.State → PState) (F : Arm64.State → BitVec 32) :
    RunsOn (fun s => ((s.setPState (P s)).orFpsr (F s)).advancePC) := fun _ => Iff.rfl
end RunsOn

namespace UnifE
theorem ite {α β : Type} {c : Prop} [Decidable c] {A B : α → Except String β}
    (ha : UnifE A) (hb : UnifE B) : UnifE (fun x => if c then A x else B x) := by
  by_cases h : c <;> simp [h, ha, hb]
theorem ok {α β : Type} (Y : α → β) : UnifE (fun x => (Except.ok (Y x) : Except String β)) :=
  .inl fun _ => ⟨_, rfl⟩
theorem err {α β : Type} (m : α → String) : UnifE (fun x => (Except.error (m x) : Except String β)) :=
  .inr fun _ => ⟨_, rfl⟩
end UnifE

macro "unif_split" : tactic => `(tactic| repeat' (first
  | exact Unif.runs (RunsOn.vw _ _)
  | exact Unif.runs (RunsOn.vwf _ _ _)
  | exact Unif.runs (RunsOn.gw _ _)
  | exact Unif.runs (RunsOn.gwf _ _ _)
  | exact Unif.runs (RunsOn.ps _ _)
  | exact Unif.exc _
  | exact Unif.excC _
  | refine Unif.ite ?_ ?_
  | refine Unif.iteS ?_ ?_
  | exact RunsOn.vw _ _
  | exact RunsOn.vwf _ _ _
  | exact RunsOn.gw _ _
  | exact RunsOn.gwf _ _ _
  | exact RunsOn.ps _ _
  | refine UnifE.ite ?_ ?_
  | exact UnifE.ok _
  | exact UnifE.err _
  | split))


/-! ### Memory, whether or not the step faults (for `Adequacy`) -/

def MemK (s s' : Arm64.State) : Prop := s'.mem = s.mem

theorem MemK.ite {s : Arm64.State} {c : Prop} [Decidable c] {a b : Arm64.State}
    (ha : MemK s a) (hb : MemK s b) : MemK s (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

theorem MemK.res (s : Arm64.State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    MemK s (applySimdResult s rd r) := by cases r <;> rfl

theorem MemK.sat (s : Arm64.State) (rd : BitVec 5) (r : Except String (BitVec 128))
    (fl : Option (BitVec 32)) : MemK s (applySimdSatResult s rd r fl) := by
  cases r <;> (try cases fl) <;> rfl

macro "mem_split" : tactic => `(tactic| repeat' (first
  | rfl
  | exact MemK.res _ _ _
  | exact MemK.sat _ _ _ _
  | refine MemK.ite ?_ ?_))


/-! ### The flags, for the classes that do not set them -/

def FlK (s s' : Arm64.State) : Prop := s'.status = .Running → s'.pstate = s.pstate

theorem FlK.ite {s : Arm64.State} {c : Prop} [Decidable c] {a b : Arm64.State}
    (ha : FlK s a) (hb : FlK s b) : FlK s (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

theorem FlK.exc (s : Arm64.State) (t : Arm64.State) (m : String) :
    FlK s { t with status := .Exception m } := by intro h; cases h

theorem FlK.res (s : Arm64.State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    FlK s (applySimdResult s rd r) := by cases r <;> (intro h; first | rfl | cases h)

theorem FlK.sat (s : Arm64.State) (rd : BitVec 5) (r : Except String (BitVec 128))
    (fl : Option (BitVec 32)) : FlK s (applySimdSatResult s rd r fl) := by
  cases r <;> (try cases fl) <;> (intro h; first | rfl | cases h)

macro "flk_split" : tactic => `(tactic| repeat' (first
  | (intro _; rfl)
  | exact FlK.exc _ _ _
  | exact FlK.res _ _ _
  | exact FlK.sat _ _ _ _
  | refine FlK.ite ?_ ?_))

/-! ### The helpers that may report an unmodeled form -/

set_option maxHeartbeats 2000000 in
theorem evalThreeSame_unif (q u : Bool) (size : BitVec 2) (opc : BitVec 5) :
    UnifE (fun x : V128 × V128 × V128 => evalSimdThreeSameExt q u size opc x.1 x.2.1 x.2.2) := by
  unfold evalSimdThreeSameExt; dsimp only; unif_split

set_option maxHeartbeats 2000000 in
theorem evalTwoReg_unif (q u : Bool) (size : BitVec 2) (opc : BitVec 5) :
    UnifE (fun x : V128 × V128 => evalSimdTwoRegMiscExt q u size opc x.1 x.2) := by
  unfold evalSimdTwoRegMiscExt; dsimp only; unif_split

set_option maxHeartbeats 2000000 in
theorem evalModImm_unif (q op : Bool) (immb : BitVec 3) (opc rn : BitVec 5) :
    UnifE (fun x : V128 => evalSimdModImmExt q op immb opc rn x) := by
  unfold evalSimdModImmExt; dsimp only; unif_split

set_option maxHeartbeats 2000000 in
theorem evalImmShift_unif (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) :
    UnifE (fun x : V128 × V128 => evalSimdImmShiftNonZeroExt q op immh immb opc x.1 x.2) := by
  unfold evalSimdImmShiftNonZeroExt; dsimp only; unif_split

/-! ### Each instruction class -/

set_option maxHeartbeats 2000000 in
theorem threeSame_eff (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdThreeSame q u size rm opc rn rd) s) := by
  have hs := bv2_cases size
  unfold A64.exec execInstWithSvc; dsimp only
  rcases hs with rfl | rfl | rfl | rfl <;> cases u <;> eff_split

set_option maxHeartbeats 2000000 in
theorem threeSame_unif (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5) :
    Unif (fun s => exec (.simdThreeSame q u size rm opc rn rd) s) := by
  have hs := bv2_cases size
  unfold A64.exec execInstWithSvc; dsimp only
  rcases hs with rfl | rfl | rfl | rfl <;> cases u <;> unif_split
  all_goals exact Unif.sat3 _ (evalSimdThreeSameExt _ _ _ _) (evalThreeSame_unif _ _ _ _) _ _ _ _

set_option maxHeartbeats 2000000 in
theorem twoReg_eff (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdTwoRegMisc q u size opc rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem across_eff (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdAcrossLanes q u size opc rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem permute_eff (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 3) (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdPermute q size rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem ext_eff (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdExt q rm imm4 rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem tbl_eff (q : Bool) (rm : BitVec 5) (len : BitVec 2) (tbx : Bool) (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdTbl q rm len tbx rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem addp_eff (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdAddpScalar rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem dupS_eff (imm5 rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdDupScalar imm5 rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem pmull_eff (q is64 : Bool) (rm rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdPmull q is64 rm rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem threeDiff_eff (q u : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.simdThreeDiff q u size rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem fp1_eff (ft : BitVec 2) (opc : BitVec 6) (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.fpDataProc1 ft opc rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem fp2_eff (ft : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.fpDataProc2 ft rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem fpImm_eff (ft : BitVec 2) (imm8 : BitVec 8) (rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.fpImm ft imm8 rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem fpSel_eff (ft : BitVec 2) (rm : BitVec 5) (c : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.fpCondSelect ft rm c rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem fp3_eff (ft : BitVec 2) (o1 : Bool) (rm : BitVec 5) (o0 : Bool) (ra rn rd : BitVec 5) (s : Arm64.State) :
    Eff s none (some rd) (exec (.fpDataProc3 ft o1 rm o0 ra rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem fcmp_eff (ft : BitVec 2) (rm : BitVec 5) (op : BitVec 2) (rn : BitVec 5) (opc2 : BitVec 5) (s : Arm64.State) :
    Eff s none (none) (exec (.fpCompare ft rm op rn opc2) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 2000000 in
theorem fccmp_eff (ft : BitVec 2) (rm : BitVec 5) (c : BitVec 4) (rn : BitVec 5) (op : Bool) (nzcv : BitVec 4) (s : Arm64.State) :
    Eff s none (none) (exec (.fpCondCompare ft rm c rn op nzcv) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 4000000 in
theorem fmov_eff (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5) (s : Arm64.State) :
    let c := opc = 0b110 ∨ opc = 0b000 ∨ opc = 0b001 ∨ opc = 0b100 ∨ opc = 0b101
    Eff s (if c then some (Reg.fromZRBits rd) else none) (if c then none else some rd)
      (exec (.fmovGprVec sf ft rmode opc rn rd) s) := by
  intro c
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, c]
  by_cases hc : opc = 0b110 ∨ opc = 0b000 ∨ opc = 0b001 ∨ opc = 0b100 ∨ opc = 0b101 <;>
    simp only [hc, ↓reduceIte] <;> eff_split

set_option maxHeartbeats 4000000 in
theorem fcvt_eff (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (scale : BitVec 6) (rn rd : BitVec 5)
    (s : Arm64.State) :
    Eff s (if rmode = 0b11 then some (Reg.fromZRBits rd) else none) (if rmode = 0b11 then none else some rd)
      (exec (.fpFixedConv sf ft rmode opc scale rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32]
  by_cases hc : rmode = 0b11 <;> simp only [hc, ↓reduceIte] <;> eff_split

set_option maxHeartbeats 4000000 in
theorem insDup_eff (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    let c := op = false ∧ (imm4 = 0b0111 ∨ imm4 = 0b0101)
    Eff s (if c then some (Reg.fromZRBits rd) else none) (if c then none else some rd)
      (exec (.simdInsDup q op imm5 imm4 rn rd) s) := by
  intro c
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg, c]
  by_cases hc : op = false ∧ (imm4 = 0b0111 ∨ imm4 = 0b0101) <;>
    simp only [hc, ↓reduceIte] <;> eff_split

set_option maxHeartbeats 4000000 in
theorem immShift_eff (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5)
    (s : Arm64.State) : Eff s none (some rd) (exec (.simdImmShift q op immh immb opc rn rd) s) := by
  unfold A64.exec execInstWithSvc; dsimp only [State.writeVReg64, State.writeVReg32]; eff_split

set_option maxHeartbeats 4000000 in
theorem twoReg_unif (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) :
    Unif (fun s => exec (.simdTwoRegMisc q u size opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split
  all_goals exact Unif.sat2 _ (evalSimdTwoRegMiscExt _ _ _ _) (evalTwoReg_unif _ _ _ _) _ _ _

set_option maxHeartbeats 4000000 in
theorem across_unif (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) :
    Unif (fun s => exec (.simdAcrossLanes q u size opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem permute_unif (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 3) (rn rd : BitVec 5) :
    Unif (fun s => exec (.simdPermute q size rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem ext_unif (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) :
    Unif (fun s => exec (.simdExt q rm imm4 rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem tbl_unif (q : Bool) (rm : BitVec 5) (len : BitVec 2) (tbx : Bool) (rn rd : BitVec 5) :
    Unif (fun s => exec (.simdTbl q rm len tbx rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem addp_unif (rn rd : BitVec 5) :
    Unif (fun s => exec (.simdAddpScalar rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem dupS_unif (imm5 rn rd : BitVec 5) :
    Unif (fun s => exec (.simdDupScalar imm5 rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem pmull_unif (q is64 : Bool) (rm rn rd : BitVec 5) :
    Unif (fun s => exec (.simdPmull q is64 rm rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem threeDiff_unif (q u : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) :
    Unif (fun s => exec (.simdThreeDiff q u size rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fp1_unif (ft : BitVec 2) (opc : BitVec 6) (rn rd : BitVec 5) :
    Unif (fun s => exec (.fpDataProc1 ft opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fp2_unif (ft : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) :
    Unif (fun s => exec (.fpDataProc2 ft rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fpImm_unif (ft : BitVec 2) (imm8 : BitVec 8) (rd : BitVec 5) :
    Unif (fun s => exec (.fpImm ft imm8 rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fpSel_unif (ft : BitVec 2) (rm : BitVec 5) (c : BitVec 4) (rn rd : BitVec 5) :
    Unif (fun s => exec (.fpCondSelect ft rm c rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fp3_unif (ft : BitVec 2) (o1 : Bool) (rm : BitVec 5) (o0 : Bool) (ra rn rd : BitVec 5) :
    Unif (fun s => exec (.fpDataProc3 ft o1 rm o0 ra rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fcmp_unif (ft : BitVec 2) (rm : BitVec 5) (op : BitVec 2) (rn : BitVec 5) (opc2 : BitVec 5) :
    Unif (fun s => exec (.fpCompare ft rm op rn opc2) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fccmp_unif (ft : BitVec 2) (rm : BitVec 5) (c : BitVec 4) (rn : BitVec 5) (op : Bool) (nzcv : BitVec 4) :
    Unif (fun s => exec (.fpCondCompare ft rm c rn op nzcv) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fmov_unif (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5) :
    Unif (fun s => exec (.fmovGprVec sf ft rmode opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem fcvt_unif (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (scale : BitVec 6) (rn rd : BitVec 5) :
    Unif (fun s => exec (.fpFixedConv sf ft rmode opc scale rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem insDup_unif (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) :
    Unif (fun s => exec (.simdInsDup q op imm5 imm4 rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split

set_option maxHeartbeats 4000000 in
theorem immShift_unif (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5) :
    Unif (fun s => exec (.simdImmShift q op immh immb opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  unif_split
  all_goals first
    | exact Unif.res1 _ (evalSimdModImmExt _ _ _ _ _) (evalModImm_unif _ _ _ _ _) _
    | exact Unif.sat2 _ (evalSimdImmShiftNonZeroExt _ _ _ _ _) (evalImmShift_unif _ _ _ _ _) _ _ _


/-! ### Memory (all classes) -/

set_option maxHeartbeats 4000000 in
theorem threeSame_mem (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdThreeSame q u size rm opc rn rd) s).mem = s.mem := by
  have hs := bv2_cases size
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  rcases hs with rfl | rfl | rfl | rfl <;> cases u <;> mem_split

set_option maxHeartbeats 4000000 in
theorem twoReg_mem (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdTwoRegMisc q u size opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem across_mem (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdAcrossLanes q u size opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem permute_mem (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 3) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdPermute q size rm opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem ext_mem (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdExt q rm imm4 rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem tbl_mem (q : Bool) (rm : BitVec 5) (len : BitVec 2) (tbx : Bool) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdTbl q rm len tbx rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem addp_mem (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdAddpScalar rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem dupS_mem (imm5 rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdDupScalar imm5 rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem pmull_mem (q is64 : Bool) (rm rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdPmull q is64 rm rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem threeDiff_mem (q u : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdThreeDiff q u size rm opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fp1_mem (ft : BitVec 2) (opc : BitVec 6) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.fpDataProc1 ft opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fp2_mem (ft : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.fpDataProc2 ft rm opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fpImm_mem (ft : BitVec 2) (imm8 : BitVec 8) (rd : BitVec 5) (s : Arm64.State) :
    (exec (.fpImm ft imm8 rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fpSel_mem (ft : BitVec 2) (rm : BitVec 5) (c : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.fpCondSelect ft rm c rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fp3_mem (ft : BitVec 2) (o1 : Bool) (rm : BitVec 5) (o0 : Bool) (ra rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.fpDataProc3 ft o1 rm o0 ra rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fcmp_mem (ft : BitVec 2) (rm : BitVec 5) (op : BitVec 2) (rn : BitVec 5) (opc2 : BitVec 5) (s : Arm64.State) :
    (exec (.fpCompare ft rm op rn opc2) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fccmp_mem (ft : BitVec 2) (rm : BitVec 5) (c : BitVec 4) (rn : BitVec 5) (op : Bool) (nzcv : BitVec 4) (s : Arm64.State) :
    (exec (.fpCondCompare ft rm c rn op nzcv) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fmov_mem (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.fmovGprVec sf ft rmode opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem fcvt_mem (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (scale : BitVec 6) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.fpFixedConv sf ft rmode opc scale rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem insDup_mem (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdInsDup q op imm5 imm4 rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split

set_option maxHeartbeats 4000000 in
theorem immShift_mem (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5) (s : Arm64.State) :
    (exec (.simdImmShift q op immh immb opc rn rd) s).mem = s.mem := by
  show MemK s _
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  mem_split


/-! ### Flags kept (all classes but the compares) -/

set_option maxHeartbeats 4000000 in
theorem threeSame_flk (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdThreeSame q u size rm opc rn rd) s) := by
  have hs := bv2_cases size
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  rcases hs with rfl | rfl | rfl | rfl <;> cases u <;> flk_split

set_option maxHeartbeats 4000000 in
theorem twoReg_flk (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdTwoRegMisc q u size opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem across_flk (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdAcrossLanes q u size opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem permute_flk (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 3) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdPermute q size rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem ext_flk (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdExt q rm imm4 rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem tbl_flk (q : Bool) (rm : BitVec 5) (len : BitVec 2) (tbx : Bool) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdTbl q rm len tbx rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem addp_flk (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdAddpScalar rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem dupS_flk (imm5 rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdDupScalar imm5 rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem pmull_flk (q is64 : Bool) (rm rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdPmull q is64 rm rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem threeDiff_flk (q u : Bool) (size : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdThreeDiff q u size rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem fp1_flk (ft : BitVec 2) (opc : BitVec 6) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.fpDataProc1 ft opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem fp2_flk (ft : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.fpDataProc2 ft rm opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem fpImm_flk (ft : BitVec 2) (imm8 : BitVec 8) (rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.fpImm ft imm8 rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem fpSel_flk (ft : BitVec 2) (rm : BitVec 5) (c : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.fpCondSelect ft rm c rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem fp3_flk (ft : BitVec 2) (o1 : Bool) (rm : BitVec 5) (o0 : Bool) (ra rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.fpDataProc3 ft o1 rm o0 ra rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem fmov_flk (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.fmovGprVec sf ft rmode opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem fcvt_flk (sf : Bool) (ft rmode : BitVec 2) (opc : BitVec 3) (scale : BitVec 6) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.fpFixedConv sf ft rmode opc scale rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem insDup_flk (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdInsDup q op imm5 imm4 rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

set_option maxHeartbeats 4000000 in
theorem immShift_flk (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5) (s : Arm64.State) :
    FlK s (exec (.simdImmShift q op immh immb opc rn rd) s) := by
  unfold A64.exec execInstWithSvc
  dsimp only [State.writeVReg64, State.writeVReg32, State.writeReg32, State.writeReg]
  flk_split

/-- `access` of `simdImmShift`, without unfolding the whole match. -/
theorem access_immShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5)
    (s : Arm64.State) : access (.simdImmShift q op immh immb opc rn rd) s =
      if (immh = 0 ∧ opc.getLsbD 0 = true) ∨ (immh ≠ 0 ∧ opc = 0b11101) then .none else .pure := rfl

end NoCompiler.A64
