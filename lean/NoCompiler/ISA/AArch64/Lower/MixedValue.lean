import NoCompiler.ISA.AArch64.Lower.VectorProjection

namespace NoCompiler.A64.Lower

def mixedVector : Arm64.Instr → Bool
  | .fmovGprVec .. | .fpFixedConv .. | .simdInsDup .. => true
  | _ => false

abbrev MixedOp := { i : Arm64.Instr // mixedVector i = true }

def mixedOp? (i : Arm64.Instr) : Option MixedOp :=
  if h : mixedVector i = true then some ⟨i, h⟩ else none

/-- Explicit GPR inputs and outputs for the mixed FP and vector datapath.
The native evaluator determines whether the particular encoding completes. -/
def MixedOp.source (op : MixedOp) : Arm64.Reg :=
  match op.val with
  | .fmovGprVec _ _ _ _ rn _ | .fpFixedConv _ _ _ _ _ rn _ | .simdInsDup _ _ _ _ rn _ =>
    Arm64.Reg.fromZRBits rn
  | _ => .xzr

def MixedOp.destination (op : MixedOp) : Arm64.Reg :=
  match op.val with
  | .fmovGprVec _ _ rmode code _ rd =>
    if code == 0b110#3 || code == 0#3 || code == 1#3 ||
      (rmode == 0#2 && (code == 4#3 || code == 5#3)) then Arm64.Reg.fromZRBits rd else .xzr
  | .fpFixedConv _ _ rmode _ _ _ rd =>
    if rmode == 3#2 then Arm64.Reg.fromZRBits rd else .xzr
  | .simdInsDup _ o _ imm4 _ rd =>
    if !o && (imm4 == 7#4 || imm4 == 5#4) then Arm64.Reg.fromZRBits rd else .xzr
  | _ => .xzr

def MixedOp.eval (op : MixedOp) (s : Arm64.State) (v : Word) : Arm64.State :=
  A64.exec op.val ((vectorInput s).writeReg64 op.source v)

def mixedResult (op : MixedOp) (s out : Arm64.State) : Arm64.State :=
  vectorResult (s.writeReg64 op.destination (out.readReg64 op.destination)) out

private theorem copied_source (s t : Arm64.State) (r : Arm64.Reg) :
    (t.writeReg64 r (s.readReg64 r)).readReg64 r = s.readReg64 r := by
  cases r with
  | xzr => rfl
  | sp => rfl
  | gpr i => by_cases h : i = 31#5 <;> simp [Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, h]

private theorem copied_destination (s t : Arm64.State) (r : Arm64.Reg) (v : Word) :
    s.writeReg64 r ((t.writeReg64 r v).readReg64 r) = s.writeReg64 r v := by
  cases r with
  | xzr => rfl
  | sp => rfl
  | gpr i => by_cases h : i = 31#5 <;> simp [Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, h]

private theorem write_status (t : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (t.writeReg64 r v).status = t.status := by cases r <;> rfl

private theorem write_vector (t : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (t.writeReg64 r v).vregs = t.vregs := by cases r <;> rfl

private theorem input_vregs (t : Arm64.State) (r : Arm64.Reg) (v : Word) :
    ((vectorInput t).writeReg64 r v).vregs = t.vregs := write_vector _ _ _

private theorem read_result (s t : Arm64.State) (r : Arm64.Reg) (v : Word) (fpsr : BitVec 32) :
    s.writeReg64 r ((((t.writeReg64 r v).orFpsr fpsr).advancePC).readReg64 r) =
      s.writeReg64 r v := by
  cases r with
  | xzr => rfl
  | sp => rfl
  | gpr i => by_cases h : i = 31#5 <;> simp [Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.orFpsr, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, h]

private def mixedFinish (s : Arm64.State) (dst : Arm64.Reg) (out : Arm64.State) : Arm64.State :=
  if out.status = .Running then
    (vectorResult (s.writeReg64 dst (out.readReg64 dst)) out).advancePC
  else vectorResult s out

private def mixedInput (s : Arm64.State) (src : Arm64.Reg) : Arm64.State :=
  (vectorInput s).writeReg64 src (s.readReg64 src)

private theorem mixed_fault (s : Arm64.State) (src dst : Arm64.Reg) (msg : String) :
    s.setStatus (.Exception msg) =
      mixedFinish s dst ((mixedInput s src).setStatus (.Exception msg)) := by
  cases src <;> simp [mixedFinish, mixedInput, vectorResult, vectorInput,
    Arm64.State.setStatus, Arm64.State.writeReg64, exception_not_running]

private theorem mixed_vec (s : Arm64.State) (hs : s.status = .Running) (src : Arm64.Reg)
    (rd : Arm64.VReg) (v : BitVec 128) :
    (s.writeVReg128 rd v).advancePC =
      mixedFinish s .xzr (((mixedInput s src).writeVReg128 rd v).advancePC) := by
  cases src <;> simp [mixedFinish, mixedInput, vectorResult, vectorInput,
    Arm64.State.writeReg64, Arm64.State.writeVReg128, Arm64.State.advancePC, hs]

private theorem mixed_vec_flags (s : Arm64.State) (hs : s.status = .Running) (src : Arm64.Reg)
    (rd : Arm64.VReg) (v : BitVec 128) (flags : BitVec 32) :
    ((s.writeVReg128 rd v).orFpsr flags).advancePC =
      mixedFinish s .xzr ((((mixedInput s src).writeVReg128 rd v).orFpsr flags).advancePC) := by
  cases src <;> simp [mixedFinish, mixedInput, vectorResult, vectorInput,
    Arm64.State.writeReg64, Arm64.State.writeVReg128, Arm64.State.advancePC, Arm64.State.orFpsr, hs]

private theorem mixed_gpr (s : Arm64.State) (hs : s.status = .Running) (src dst : Arm64.Reg)
    (v : Word) :
    (s.writeReg64 dst v).advancePC =
      mixedFinish s dst (((mixedInput s src).writeReg64 dst v).advancePC) := by
  have hread : (((mixedInput s src).writeReg64 dst v).advancePC).readReg64 dst =
      ((mixedInput s src).writeReg64 dst v).readReg64 dst := by cases dst <;> rfl
  have hstatus : (((mixedInput s src).writeReg64 dst v).advancePC).status = .Running := by
    change ((mixedInput s src).writeReg64 dst v).status = _
    rw [write_status, mixedInput, write_status]
    exact hs
  simp only [mixedFinish, hstatus, ↓reduceIte, hread, copied_destination]
  cases dst <;> cases src <;>
    simp [mixedInput, vectorInput, vectorResult, Arm64.State.writeReg64, Arm64.State.advancePC]
  all_goals repeat' (first | rfl | split)

private theorem mixed_gpr_flags (s : Arm64.State) (hs : s.status = .Running) (src dst : Arm64.Reg)
    (v : Word) (flags : BitVec 32) :
    ((s.writeReg64 dst v).orFpsr flags).advancePC =
      mixedFinish s dst ((((mixedInput s src).writeReg64 dst v).orFpsr flags).advancePC) := by
  have hstatus : ((((mixedInput s src).writeReg64 dst v).orFpsr flags).advancePC).status = .Running := by
    change ((mixedInput s src).writeReg64 dst v).status = _
    rw [write_status, mixedInput, write_status]
    exact hs
  simp only [mixedFinish, hstatus, ↓reduceIte, read_result]
  cases dst <;> cases src <;>
    simp [mixedInput, vectorInput, vectorResult, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.orFpsr]
  all_goals repeat' (first | rfl | split)


private theorem mixedInput_vregs (s : Arm64.State) (src : Arm64.Reg) :
    (mixedInput s src).vregs = s.vregs := input_vregs _ _ _

private theorem mixedInput_read (s : Arm64.State) (src : Arm64.Reg) :
    (mixedInput s src).readReg64 src = s.readReg64 src := copied_source _ _ _

private theorem fmov_result (s : Arm64.State) (hs : s.status = .Running)
    (sf : Bool) (ft rm : BitVec 2) (opc : BitVec 3) (rn rd : Arm64.VReg) :
    let op : MixedOp := ⟨.fmovGprVec sf ft rm opc rn rd, rfl⟩
    A64.exec op.val s =
      mixedFinish s op.destination (A64.exec op.val (mixedInput s op.source)) := by
  simp only [MixedOp.source, MixedOp.destination, A64.exec, Arm64.execInstWithSvc,
    Arm64.State.readVReg64, Arm64.State.readVReg32, Arm64.State.readVReg128,
    Arm64.State.readReg32, mixedInput_vregs, mixedInput_read]
  by_cases h6 : (opc == 6#3) = true
  · simp only [h6, Bool.true_or, ↓reduceIte]
    by_cases hv0 : (!sf && ft == 0#2 && rm == 0#2) = true
    · simp only [hv0, ↓reduceIte]
      exact mixed_gpr s hs _ _ _
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : (sf && ft == 1#2 && rm == 0#2) = true
    · simp only [hv1, ↓reduceIte]
      exact mixed_gpr s hs _ _ _
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : (sf && ft == 2#2 && rm == 1#2) = true
    · simp only [hv2, ↓reduceIte]
      exact mixed_gpr s hs _ _ _
    simp only [hv2, Bool.false_eq_true, ↓reduceIte]
    exact mixed_fault s _ _ _
  simp only [h6, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
  by_cases h7 : (opc == 7#3) = true
  · have ho : opc = 7#3 := beq_iff_eq.mp h7
    subst opc
    simp only [BitVec.reduceBEq, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hv0 : (!sf && ft == 0#2 && rm == 0#2) = true
    · simp only [hv0, ↓reduceIte]
      exact mixed_vec s hs _ _ _
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : (sf && ft == 1#2 && rm == 0#2) = true
    · simp only [hv1, ↓reduceIte]
      exact mixed_vec s hs _ _ _
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : (sf && ft == 2#2 && rm == 1#2) = true
    · simp only [hv2, ↓reduceIte]
      exact mixed_vec s hs _ _ _
    simp only [hv2, Bool.false_eq_true, ↓reduceIte]
    exact mixed_fault s _ _ _
  simp only [h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h01 : (opc == 0#3 || opc == 1#3) = true
  · simp only [h01, Bool.true_or, ↓reduceIte]
    by_cases hv0 : (!sf && ft == 0#2) = true
    · simp only [hv0, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : (sf && ft == 0#2) = true
    · simp only [hv1, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : (!sf && ft == 1#2) = true
    · simp only [hv2, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv2, Bool.false_eq_true, ↓reduceIte]
    by_cases hv3 : (sf && ft == 1#2) = true
    · simp only [hv3, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv3, Bool.false_eq_true, ↓reduceIte]
    exact mixed_fault s _ _ _
  simp only [h01, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
  by_cases h45 : (rm == 0#2 && (opc == 4#3 || opc == 5#3)) = true
  · simp only [h45, ↓reduceIte]
    by_cases hv0 : (!sf && ft == 0#2) = true
    · simp only [hv0, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : (sf && ft == 0#2) = true
    · simp only [hv1, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : (!sf && ft == 1#2) = true
    · simp only [hv2, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv2, Bool.false_eq_true, ↓reduceIte]
    by_cases hv3 : (sf && ft == 1#2) = true
    · simp only [hv3, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv3, Bool.false_eq_true, ↓reduceIte]
    exact mixed_fault s _ _ _
  simp only [h45, Bool.false_eq_true, ↓reduceIte]
  by_cases h23 : (rm == 0#2 && (opc == 2#3 || opc == 3#3)) = true
  · simp only [h23, ↓reduceIte]
    by_cases hv0 : (!sf && ft == 0#2) = true
    · simp only [hv0, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : (sf && ft == 0#2) = true
    · simp only [hv1, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : (!sf && ft == 1#2) = true
    · simp only [hv2, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv2, Bool.false_eq_true, ↓reduceIte]
    by_cases hv3 : (sf && ft == 1#2) = true
    · simp only [hv3, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv3, Bool.false_eq_true, ↓reduceIte]
    exact mixed_fault s _ _ _
  simp only [h23, Bool.false_eq_true, ↓reduceIte]
  exact mixed_fault s _ _ _


private theorem fixed_result (s : Arm64.State) (hs : s.status = .Running)
    (sf : Bool) (ft rm : BitVec 2) (opc : BitVec 3) (scale : BitVec 6) (rn rd : Arm64.VReg) :
    let op : MixedOp := ⟨.fpFixedConv sf ft rm opc scale rn rd, rfl⟩
    A64.exec op.val s =
      mixedFinish s op.destination (A64.exec op.val (mixedInput s op.source)) := by
  simp only [MixedOp.source, MixedOp.destination, A64.exec, Arm64.execInstWithSvc,
    Arm64.State.readVReg64, Arm64.State.readVReg32, Arm64.State.readVReg128,
    Arm64.State.readReg32, mixedInput_vregs, mixedInput_read]
  by_cases hscl : (!sf && scale.toNat < 32) = true
  · simp only [hscl, ↓reduceIte]
    exact mixed_fault s _ _ _
  simp only [hscl, Bool.false_eq_true, ↓reduceIte]
  by_cases hi : (rm == 3#2 && (opc == 0#3 || opc == 1#3)) = true
  · have hr := (Bool.and_eq_true_iff.mp hi).1
    simp only [hi, ↓reduceIte]
    simp only [hr, ↓reduceIte]
    by_cases hv0 : (!sf && ft == 0#2) = true
    · simp only [hv0, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : (sf && ft == 0#2) = true
    · simp only [hv1, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : (!sf && ft == 1#2) = true
    · simp only [hv2, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv2, Bool.false_eq_true, ↓reduceIte]
    by_cases hv3 : (sf && ft == 1#2) = true
    · simp only [hv3, ↓reduceIte]
      exact mixed_gpr_flags s hs _ _ _ _
    simp only [hv3, Bool.false_eq_true, ↓reduceIte]
    exact mixed_fault s _ _ _

  simp only [hi, Bool.false_eq_true, ↓reduceIte]
  by_cases hv : (rm == 0#2 && (opc == 2#3 || opc == 3#3)) = true
  · have hr : rm = 0#2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hv).1
    have hdst : (rm == 3#2) = false := by rw [hr]; decide
    simp only [hv, hdst, Bool.false_eq_true, ↓reduceIte]
    by_cases hv0 : (!sf && ft == 0#2) = true
    · simp only [hv0, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    by_cases hv1 : (sf && ft == 0#2) = true
    · simp only [hv1, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    by_cases hv2 : (!sf && ft == 1#2) = true
    · simp only [hv2, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv2, Bool.false_eq_true, ↓reduceIte]
    by_cases hv3 : (sf && ft == 1#2) = true
    · simp only [hv3, ↓reduceIte]
      exact mixed_vec_flags s hs _ _ _ _
    simp only [hv3, Bool.false_eq_true, ↓reduceIte]
    exact mixed_fault s _ _ _

  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  exact mixed_fault s _ _ _

private theorem ins_result (s : Arm64.State) (hs : s.status = .Running)
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : Arm64.VReg) :
    let o : MixedOp := ⟨.simdInsDup q op imm5 imm4 rn rd, rfl⟩
    A64.exec o.val s =
      mixedFinish s o.destination (A64.exec o.val (mixedInput s o.source)) := by
  simp only [MixedOp.source, MixedOp.destination, A64.exec, Arm64.execInstWithSvc,
    Arm64.State.readVReg128, mixedInput_vregs, mixedInput_read]
  by_cases hz : (imm5.extractLsb' 0 4 == 0#4) = true
  · simp only [hz, ↓reduceIte]
    exact mixed_fault s _ _ _
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  let esize : Nat := if imm5.extractLsb' 0 1 == 1#1 then 8
    else if imm5.extractLsb' 0 2 == 2#2 then 16
    else if imm5.extractLsb' 0 3 == 4#3 then 32 else 64
  by_cases hid : (!op && imm4 == 1#4 && !(esize == 64 && !q)) = true
  · have h4 : imm4 = 1#4 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hid).1).2
    simp only [esize] at hid
    simp only [hid, ↓reduceIte]
    simp only [h4, BitVec.reduceBEq, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact mixed_vec s hs _ _ _
  simp only [esize] at hid
  simp only [hid, Bool.false_eq_true, ↓reduceIte]
  by_cases hdup : (!op && imm4 == 0#4 && !(esize == 64 && !q)) = true
  · have h4 : imm4 = 0#4 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hdup).1).2
    simp only [esize] at hdup
    simp only [hdup, ↓reduceIte]
    simp only [h4, BitVec.reduceBEq, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact mixed_vec s hs _ _ _
  simp only [esize] at hdup
  simp only [hdup, Bool.false_eq_true, ↓reduceIte]

  by_cases hins : (q && !op && imm4 == 3#4) = true
  · have h4 : imm4 = 3#4 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hins).2
    simp only [hins, ↓reduceIte]
    simp only [h4, BitVec.reduceBEq, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact mixed_vec s hs _ _ _
  simp only [hins, Bool.false_eq_true, ↓reduceIte]
  by_cases hu : (!op && imm4 == 7#4 && ((q && esize == 64) || (!q && esize < 64))) = true
  · obtain ⟨hop, h4⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1
    have hi4 : imm4 = 7#4 := beq_iff_eq.mp h4
    simp only [esize] at hu
    simp only [hu, ↓reduceIte]
    simp only [hi4, hop, BitVec.reduceBEq, Bool.true_or, Bool.true_and,
      ↓reduceIte]
    cases q <;> exact mixed_gpr s hs _ _ _
  simp only [esize] at hu
  simp only [hu, Bool.false_eq_true, ↓reduceIte]
  by_cases hsig : (!op && imm4 == 5#4 && ((q && esize < 64) || (!q && esize < 32))) = true
  · obtain ⟨hop, h4⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hsig).1
    have hi4 : imm4 = 5#4 := beq_iff_eq.mp h4
    simp only [esize] at hsig
    simp only [hsig, ↓reduceIte]
    simp only [hi4, hop, BitVec.reduceBEq, Bool.false_or, Bool.true_and,
      ↓reduceIte]
    cases q <;> exact mixed_gpr s hs _ _ _
  simp only [esize] at hsig
  simp only [hsig, Bool.false_eq_true, ↓reduceIte]

  by_cases hi : (q && op) = true
  · have hop : op = true := (Bool.and_eq_true_iff.mp hi).2
    simp only [hi, ↓reduceIte]
    simp only [hop, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact mixed_vec s hs _ _ _
  simp only [hi, Bool.false_eq_true, ↓reduceIte]
  exact mixed_fault s _ _ _

theorem mixed_result (op : MixedOp) (s : Arm64.State) (hs : s.status = .Running) :
    let out := op.eval s (s.readReg64 op.source)
    A64.exec op.val s =
      if out.status = .Running then (mixedResult op s out).advancePC
      else vectorResult s out := by
  change A64.exec op.val s =
    mixedFinish s op.destination (A64.exec op.val (mixedInput s op.source))
  rcases op with ⟨i, hi⟩
  cases i <;> simp only [mixedVector] at hi <;> try contradiction
  case fmovGprVec => exact fmov_result s hs _ _ _ _ _ _
  case fpFixedConv => exact fixed_result s hs _ _ _ _ _ _ _
  case simdInsDup => exact ins_result s hs _ _ _ _ _ _

end NoCompiler.A64.Lower
