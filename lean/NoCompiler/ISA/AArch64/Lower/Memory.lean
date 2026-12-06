import NoCompiler.ISA.AArch64.Lower.Address
import NoCompiler.ISA.AArch64.Lower.Control

namespace NoCompiler.A64.Lower

open Shared

def writeback (addr : Arm64.AddrMode) : List Op :=
  (address addr).2.elim [] fun (r, e) => write r e

def load (w : Arm64.RegWidth) (size : Arm64.MemWidth) (signed : Bool) (rt : Arm64.Reg)
    (addr : Arm64.AddrMode) : List Op :=
  [.guard (spAligned addr.baseReg), .load .scratch (accessSize size signed) (address addr).1] ++
    writeback addr ++ write rt (width w (.reg .scratch)) ++ [.setReg .scratch (.lit 0), .setPc nextPc]

def store (size : Arm64.MemWidth) (rt : Arm64.Reg) (addr : Arm64.AddrMode) : List Op :=
  [.guard (spAligned addr.baseReg), .store (accessSize size) (address addr).1 (read rt)] ++
    writeback addr ++ [.setPc nextPc]

def applyWriteback (s : Arm64.State) (wb : Option (Arm64.Reg × Word)) : Arm64.State :=
  match wb with
  | none => s
  | some (r, val) => s.writeReg64 r val

theorem run_writeback (s : Arm64.State) (addr : Arm64.AddrMode) :
    MOp.run sem (writeback addr) (view s) =
      (.ok (view (applyWriteback s (Arm64.evalAddrMode s addr).2)), []) := by
  cases addr <;> simp [writeback, address, applyWriteback, Arm64.evalAddrMode, run_write,
    baseOffset, VExp.eval, BinOp.eval]

theorem run_writeback_scratch (s : Arm64.State) (addr : Arm64.AddrMode) (v : Word) :
    MOp.run sem (writeback addr) ((view s).setReg .scratch v) =
      (.ok ((view (applyWriteback s (Arm64.evalAddrMode s addr).2)).setReg .scratch v), []) := by
  cases addr <;> simp [writeback, address, applyWriteback, Arm64.evalAddrMode,
    run_write_raw, put_scratch, put_view, baseOffset, VExp.eval, BinOp.eval, eval_read_scratch]

theorem evalAddrMode_setMem (s : Arm64.State) (m : Arm64.Memory) (addr : Arm64.AddrMode) :
    Arm64.evalAddrMode (s.setMem m) addr = Arm64.evalAddrMode s addr := by
  have hr (r : Arm64.Reg) : (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl
  cases addr <;> simp [Arm64.evalAddrMode, hr]

theorem run_load_one (s : Arm64.State) (d : Slot) (size : Arm64.MemWidth)
    (signed : Bool) (a : Exp) :
    let ea := a.eval (view s)
    MOp.exec1 sem (view s) (.load d (accessSize size signed) a) =
      if s.mem.canRead ea size.bytes then
        (.ok ((view s).setReg d (s.mem.readSized size signed ea)), [.rd ea size.bytes])
      else (.fault, [.rd ea size.bytes]) := by
  have h (a : Word) (n : Nat) : sem.accessOk (view s).aux false a n = s.mem.canRead a n :=
    erase_canRead _ _ _
  simp only [MOp.exec1, MOp.step, h, accessSize, Nat.mod_one, decide_true, Bool.and_true]
  change (if s.mem.canRead _ _ then
    (Out.ok ((view s).setReg d (Shared.loadVal (A64.Rel.view s.mem) (accessSize size signed) _)), _)
      else (Out.fault, [_])) = _
  rw [loadVal_readSized]

theorem run_store_one (s : Arm64.State) (size : Arm64.MemWidth) (a data : Exp) :
    let ea := a.eval (view s)
    let val := data.eval (view s)
    MOp.exec1 sem (view s) (.store (accessSize size) a data) =
      if s.mem.canWrite ea size.bytes then
        (.ok (view (s.setMem (s.mem.writeSized size ea val))), [.wr ea size.bytes])
      else (.fault, [.wr ea size.bytes]) := by
  have h (a : Word) (n : Nat) : sem.accessOk (view s).aux true a n = s.mem.canWrite a n :=
    erase_canWrite _ _ _
  simp only [MOp.exec1, MOp.step, h, accessSize, Nat.mod_one, decide_true, Bool.and_true]
  rw [view_setMem, erase_writeSized, A64.Rel.view_writeSized]
  rfl

theorem run_load_commit (s : Arm64.State) (w : Arm64.RegWidth) (rt : Arm64.Reg)
    (v : Word) :
    MOp.run sem (write rt (width w (.reg .scratch)) ++ [.setReg .scratch (.lit 0), .setPc nextPc])
        ((view s).setReg .scratch v) =
      (.ok (view (s.writeReg w rt v).advancePC), []) := by
  have hv : (width w (.reg .scratch)).eval ((view s).setReg .scratch v) =
      match w with | .W64 => v | .W32 => (v.truncate 32).zeroExtend 64 := by
    rw [eval_width]
    cases w <;> simp [VExp.eval, MState.setReg]
  rw [MOp.run_append, run_write_raw, hv, put_scratch, put_view]
  clear hv
  have hw : s.writeReg64 rt (match w with | .W64 => v | .W32 => (v.truncate 32).zeroExtend 64) =
      s.writeReg w rt v := by cases w <;> rfl
  rw [hw]
  simp only [seqR, MOp.run_cons _ (.setReg Slot.scratch (.lit 0)), MOp.exec1, MOp.step, VExp.eval,
    clear_scratch, List.nil_append]
  rw [run_pc]
  rfl

/-- A64 checks the old SP before attempting a physical read. The saved value
survives writeback even when the load destination aliases the base register. -/
theorem run_load (s : Arm64.State) (w : Arm64.RegWidth) (size : Arm64.MemWidth) (signed : Bool)
    (rt : Arm64.Reg) (addr : Arm64.AddrMode) :
    let ea := A64.ea s addr
    MOp.run sem (load w size signed rt addr) (view s) =
      if Arm64.checkAddrSPAligned s addr && s.mem.canRead ea size.bytes then
        (.ok (view (A64.exec (.ldr w size signed rt addr) s)), [.rd ea size.bytes])
      else (.fault, if Arm64.checkAddrSPAligned s addr then [.rd ea size.bytes] else []) := by
  have hea : (address addr).1.eval (view s) = A64.ea s addr :=
    congrArg Prod.fst (eval_address s addr)
  simp only [load, List.cons_append, List.nil_append, MOp.run_cons _ (.guard _), MOp.exec1,
    MOp.step, eval_spAligned, Arm64.checkAddrSPAligned]
  by_cases hsp : Arm64.checkRegSPAligned s addr.baseReg = true
  · simp only [hsp, Bool.true_and, ↓reduceIte, seqR, List.nil_append]
    rw [MOp.run_cons, run_load_one, hea]
    by_cases hread : s.mem.canRead (A64.ea s addr) size.bytes = true
    · simp only [hread, ↓reduceIte, seqR]
      have htail := MOp.run_append sem (writeback addr)
        (write rt (width w (.reg .scratch)) ++ [.setReg .scratch (.lit 0), .setPc nextPc])
        ((view s).setReg .scratch (s.mem.readSized size signed (A64.ea s addr)))
      simp only [run_writeback_scratch, seqR, List.nil_append, run_load_commit] at htail
      simp only [List.append_assoc, htail, List.append_nil]
      simp [A64.exec, Arm64.execInstWithSvc, Arm64.execLdr, A64.ea, Arm64.checkAddrSPAligned, hsp,
        show s.mem.canRead (Arm64.evalAddrMode s addr).1 size.bytes = true from hread, applyWriteback]
      cases (Arm64.evalAddrMode s addr).2 with
      | none => rfl
      | some wb => cases wb; rfl
    · simp only [Bool.eq_false_iff.mpr hread, Bool.false_eq_true, ↓reduceIte, seqR]
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, seqR]

theorem run_store (s : Arm64.State) (size : Arm64.MemWidth) (rt : Arm64.Reg)
    (addr : Arm64.AddrMode) :
    let ea := A64.ea s addr
    MOp.run sem (store size rt addr) (view s) =
      if Arm64.checkAddrSPAligned s addr && s.mem.canWrite ea size.bytes then
        (.ok (view (A64.exec (.str size rt addr) s)), [.wr ea size.bytes])
      else (.fault, if Arm64.checkAddrSPAligned s addr then [.wr ea size.bytes] else []) := by
  have hea : (address addr).1.eval (view s) = A64.ea s addr :=
    congrArg Prod.fst (eval_address s addr)
  simp only [store, List.cons_append, List.nil_append, MOp.run_cons _ (.guard _), MOp.exec1,
    MOp.step, eval_spAligned, Arm64.checkAddrSPAligned]
  by_cases hsp : Arm64.checkRegSPAligned s addr.baseReg = true
  · simp only [hsp, Bool.true_and, ↓reduceIte, seqR, List.nil_append]
    rw [MOp.run_cons, run_store_one, hea, eval_read]
    by_cases hwrite : s.mem.canWrite (A64.ea s addr) size.bytes = true
    · simp only [hwrite, ↓reduceIte, seqR]
      simp only [MOp.run_append, run_writeback, evalAddrMode_setMem, seqR,
        run_pc, List.append_nil]
      simp [A64.exec, Arm64.execInstWithSvc, Arm64.execStr, A64.ea, Arm64.checkAddrSPAligned, hsp,
        show s.mem.canWrite (Arm64.evalAddrMode s addr).1 size.bytes = true from hwrite, applyWriteback]
      cases (Arm64.evalAddrMode s addr).2 with
      | none => rfl
      | some wb => cases wb; rfl
    · simp only [Bool.eq_false_iff.mpr hwrite, Bool.false_eq_true, ↓reduceIte, seqR]
  · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, seqR]

end NoCompiler.A64.Lower
