import NoCompiler.ISA.AArch64.Machine

/-!
One-step effects of the instruction forms of the two crc32 bodies (`Unzip.Code`), as state
equalities: a register write is `setR`, the flags `setFl`, then `advancePC` or a new pc. A
segment of a run is then composed by rewriting with these, without unfolding upstream's
evaluator again. Registers are named by number (`x31` is never one of them); a load is
stated with its fault branch (`ldOk`), since a step needs a running result.
-/
namespace NoCompiler.Unzip

open Arm64

/-- `s` with general-purpose register `i` (`i ≠ 31`) set to `v`. -/
def setR (s : Arm64.State) (i : BitVec 5) (v : BitVec 64) : Arm64.State :=
  { s with regs := s.regs.write i v }

/-- `s` with the flags `p`. -/
def setFl (s : Arm64.State) (p : PState) : Arm64.State := { s with pstate := p }

/-- Register `i` of `s`. -/
abbrev rg (s : Arm64.State) (i : BitVec 5) : BitVec 64 := s.regs.regs i

section simp
variable (s : Arm64.State) (i j : BitVec 5) (v w : BitVec 64) (p q : PState) (a : BitVec 64)

@[simp] theorem setR_regs : (setR s i v).regs.regs j = if j = i then v else s.regs.regs j := rfl
@[simp] theorem setR_mem : (setR s i v).mem = s.mem := rfl
@[simp] theorem setR_sp : (setR s i v).sp = s.sp := rfl
@[simp] theorem setR_pc : (setR s i v).pc = s.pc := rfl
@[simp] theorem setR_status : (setR s i v).status = s.status := rfl
@[simp] theorem setR_pstate : (setR s i v).pstate = s.pstate := rfl
@[simp] theorem setFl_regs : (setFl s p).regs = s.regs := rfl
@[simp] theorem setFl_mem : (setFl s p).mem = s.mem := rfl
@[simp] theorem setFl_sp : (setFl s p).sp = s.sp := rfl
@[simp] theorem setFl_pc : (setFl s p).pc = s.pc := rfl
@[simp] theorem setFl_status : (setFl s p).status = s.status := rfl
@[simp] theorem setFl_pstate : (setFl s p).pstate = p := rfl
@[simp] theorem advancePC_regs : s.advancePC.regs = s.regs := rfl
@[simp] theorem advancePC_mem : s.advancePC.mem = s.mem := rfl
@[simp] theorem advancePC_sp : s.advancePC.sp = s.sp := rfl
@[simp] theorem advancePC_pc : s.advancePC.pc = s.pc + 4#64 := rfl
@[simp] theorem advancePC_status : s.advancePC.status = s.status := rfl
@[simp] theorem advancePC_pstate : s.advancePC.pstate = s.pstate := rfl
@[simp] theorem setPC_regs : (s.setPC a).regs = s.regs := rfl
@[simp] theorem setPC_mem : (s.setPC a).mem = s.mem := rfl
@[simp] theorem setPC_sp : (s.setPC a).sp = s.sp := rfl
@[simp] theorem setPC_pc : (s.setPC a).pc = a := rfl
@[simp] theorem setPC_status : (s.setPC a).status = s.status := rfl
@[simp] theorem setPC_pstate : (s.setPC a).pstate = s.pstate := rfl

/-! Normal form: `setPC` outermost, then `setFl`, then the `setR`s (by index, each once). -/
theorem advancePC_eq : s.advancePC = s.setPC (s.pc + 4#64) := rfl
@[simp] theorem setPC_setPC : (s.setPC a).setPC w = s.setPC w := rfl
@[simp] theorem setR_setPC : setR (s.setPC a) i v = (setR s i v).setPC a := rfl
@[simp] theorem setFl_setPC : setFl (s.setPC a) p = (setFl s p).setPC a := rfl
@[simp] theorem setR_setFl : setR (setFl s p) i v = setFl (setR s i v) p := rfl
@[simp] theorem setFl_setFl : setFl (setFl s p) q = setFl s q := rfl
@[simp] theorem setR_setR_same : setR (setR s i v) i w = setR s i w := by
  simp only [setR, RegFile.write]; congr; funext k; split <;> rfl
theorem setR_comm (h : i ≠ j) : setR (setR s i v) j w = setR (setR s j w) i v := by
  simp only [setR, RegFile.write]; congr; funext k
  by_cases e : k = j <;> by_cases e' : k = i <;> simp_all
@[simp] theorem setR_self : setR s i (s.regs.regs i) = s := by
  simp only [setR, RegFile.write]
  cases s with | mk regs => cases regs; congr; funext k; split <;> simp_all
@[simp] theorem setPC_self : s.setPC s.pc = s := rfl
end simp

/-- A faulting step: the status is an exception. -/
def fault (s : Arm64.State) (m : String) : Arm64.State := s.setStatus (.Exception m)

@[simp] theorem fault_status (s : Arm64.State) (m : String) : (fault s m).status ≠ .Running := by
  simp [fault, Arm64.State.setStatus]

/-- The flags of `x - y` (64-bit `SUBS`, `CMP`). -/
def subsFl (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~ y) true).2

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~ y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_setWidth]
  omega

theorem awc_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_setWidth]
  omega

/-- The unfolding used by every lemma below. -/
macro "step_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp [A64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, Arm64.State.readReg64, Arm64.State.readReg32, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg32, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.setPState, Arm64.Memory.readSized, Arm64.RegFile.read,
    NoCompiler.Unzip.setR, NoCompiler.Unzip.setFl, NoCompiler.Unzip.rg,
    NoCompiler.Unzip.fault, NoCompiler.Unzip.subsFl, evalAddSub, evalLogical,
    shiftVal, shift32, shift64, NoCompiler.Unzip.awc_sub, NoCompiler.Unzip.awc_add, $xs,*]
   all_goals (repeat' split) <;> simp_all))

/-! ### Loads -/

theorem exec_ldrb_off (s : Arm64.State) (t n : BitVec 5) (off : BitVec 64) (ht : t ≠ 31#5)
    (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) s =
      if s.mem.canRead (rg s n + off) 1 then
        (setR s t ((s.mem.read8 (rg s n + off)).setWidth 64)).advancePC
      else fault s "permission fault" := by
  step_simp [ht, hn]
theorem exec_ldrb_post (s : Arm64.State) (t n : BitVec 5) (off : BitVec 64) (ht : t ≠ 31#5)
    (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off)) s =
      if s.mem.canRead (rg s n) 1 then
        (setR (setR s n (rg s n + off)) t ((s.mem.read8 (rg s n)).setWidth 64)).advancePC
      else fault s "permission fault" := by
  step_simp [ht, hn]
theorem exec_ldr_post (s : Arm64.State) (t n : BitVec 5) (off : BitVec 64) (ht : t ≠ 31#5)
    (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.ldr .W64 .X64 false (.gpr t) (.PostIndex (.gpr n) off)) s =
      if s.mem.canRead (rg s n) 8 then
        (setR (setR s n (rg s n + off)) t (s.mem.read64 (rg s n))).advancePC
      else fault s "permission fault" := by
  step_simp [ht, hn]
theorem exec_ldr_lsl3 (s : Arm64.State) (t n m : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    A64.exec (Arm64.Instr.ldr .W64 .X64 false (.gpr t) (.RegOffset (.gpr n) (.gpr m) .UXTX 3)) s =
      if s.mem.canRead (rg s n + extendVal .W64 (rg s m) .UXTX 3) 8 then
        (setR s t (s.mem.read64 (rg s n + extendVal .W64 (rg s m) .UXTX 3))).advancePC
      else fault s "permission fault" := by
  step_simp [ht, hn, hm]

/-! ### Data processing -/

theorem exec_cmp_imm (s : Arm64.State) (n : BitVec 5) (imm : BitVec 12) (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s =
      (setFl s (subsFl (rg s n) (imm.setWidth 64))).advancePC := by
  step_simp [hn]
theorem exec_subs_imm (s : Arm64.State) (d n : BitVec 5) (imm : BitVec 12) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) s =
      (setFl (setR s d (rg s n - imm.setWidth 64)) (subsFl (rg s n) (imm.setWidth 64))).advancePC := by
  step_simp [hd, hn]
theorem exec_sub_imm (s : Arm64.State) (d n : BitVec 5) (imm : BitVec 12) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s =
      (setR s d (rg s n - imm.setWidth 64)).advancePC := by
  step_simp [hd, hn]
theorem exec_add_imm (s : Arm64.State) (d n : BitVec 5) (imm : BitVec 12) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s =
      (setR s d (rg s n + imm.setWidth 64)).advancePC := by
  step_simp [hd, hn]
theorem exec_mvn_w (s : Arm64.State) (d m : BitVec 5) (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    A64.exec (Arm64.Instr.logicalShift .W32 .ORN (.gpr d) .xzr (.gpr m) .LSL 0) s =
      (setR s d ((~~~ (rg s m).setWidth 32).setWidth 64)).advancePC := by
  step_simp [hd, hm]
theorem exec_mov (s : Arm64.State) (d m : BitVec 5) (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    A64.exec (Arm64.Instr.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s =
      (setR s d (rg s m)).advancePC := by
  step_simp [hd, hm]
theorem exec_eor_w (s : Arm64.State) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    A64.exec (Arm64.Instr.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0) s =
      (setR s d (((rg s n).setWidth 32 ^^^ (rg s m).setWidth 32).setWidth 64)).advancePC := by
  step_simp [hd, hn, hm]
theorem exec_eor_w_lsr8 (s : Arm64.State) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    A64.exec (Arm64.Instr.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSR 8) s =
      (setR s d (((rg s n).setWidth 32 ^^^ ((rg s m).setWidth 32 >>> 8)).setWidth 64)).advancePC := by
  have e : ∀ x : BitVec 64, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) >>> 8)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 x) >>> 8 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases h1 : i < 32 <;> by_cases h2 : 8 + i < 32 <;> simp [h1, h2, hi] <;> omega
  step_simp [hd, hn, hm, e]
theorem exec_and_imm (s : Arm64.State) (d n : BitVec 5) (mask : BitVec 64) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) :
    A64.exec (Arm64.Instr.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) s =
      (setR s d (rg s n &&& mask)).advancePC := by
  step_simp [hd, hn]
theorem exec_crc32 (s : Arm64.State) (sz : MemWidth) (d n m : BitVec 5) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    A64.exec (Arm64.Instr.crc32 false sz (.gpr d) (.gpr n) (.gpr m)) s =
      (setR s d ((evalCrc32 false sz ((rg s n).setWidth 32) (rg s m)).setWidth 64)).advancePC := by
  step_simp [hd, hn, hm]

/-! ### Branches -/

theorem exec_bcond (s : Arm64.State) (c : CondCode) (off : BitVec 64) :
    A64.exec (Arm64.Instr.bCond c off) s =
      if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := by
  step_simp []
theorem exec_cbz (s : Arm64.State) (t : BitVec 5) (off : BitVec 64) (ht : t ≠ 31#5) :
    A64.exec (Arm64.Instr.cbz .W64 false (.gpr t) off) s =
      if rg s t = 0#64 then s.setPC (s.pc + off) else s.advancePC := by
  step_simp [ht]
theorem exec_ret (s : Arm64.State) :
    A64.exec (Arm64.Instr.ret (.gpr 30#5)) s = s.setPC (rg s 30#5) := by
  step_simp []

/-! ### The epilogue (`sp`-based) -/

theorem exec_ldp_off_sp (s : Arm64.State) (a b : BitVec 5) (off : BitVec 64) (ha : a ≠ 31#5)
    (hb : b ≠ 31#5) :
    A64.exec (Arm64.Instr.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) s =
      if s.spAligned then
        if s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8#64) 8 then
          (setR (setR s a (s.mem.read64 (s.sp + off))) b (s.mem.read64 (s.sp + off + 8#64))).advancePC
        else fault s "permission fault"
      else fault s "SP alignment fault" := by
  step_simp [ha, hb]
theorem exec_ldp_post_sp (s : Arm64.State) (a b : BitVec 5) (off : BitVec 64) (ha : a ≠ 31#5)
    (hb : b ≠ 31#5) :
    A64.exec (Arm64.Instr.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off)) s =
      if s.spAligned then
        if s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8 then
          ({ setR (setR s a (s.mem.read64 s.sp)) b (s.mem.read64 (s.sp + 8#64)) with
              sp := s.sp + off } : Arm64.State).advancePC
        else fault s "permission fault"
      else fault s "SP alignment fault" := by
  step_simp [ha, hb]
theorem exec_ldr_off_sp (s : Arm64.State) (t : BitVec 5) (off : BitVec 64) (ht : t ≠ 31#5) :
    A64.exec (Arm64.Instr.ldr .W64 .X64 false (.gpr t) (.Offset .sp off)) s =
      if s.spAligned then
        if s.mem.canRead (s.sp + off) 8 then (setR s t (s.mem.read64 (s.sp + off))).advancePC
        else fault s "permission fault"
      else fault s "SP alignment fault" := by
  step_simp [ht]

end NoCompiler.Unzip
