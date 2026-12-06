import NoCompiler.ISA.AArch64.Lower.Memory

namespace NoCompiler.A64.Lower

open Shared

def intPairSize : Arm64.RegWidth → Arm64.MemWidth
  | .W32 => .W32
  | .W64 => .X64

def pairNext (size : Arm64.MemWidth) (addr : Arm64.AddrMode) : Exp :=
  .bin .add (address addr).1 (.lit (BitVec.ofNat 64 size.bytes))

theorem eval_pairNext (s : Arm64.State) (size : Arm64.MemWidth) (addr : Arm64.AddrMode) :
    (pairNext size addr).eval (view s) = A64.ea s addr + BitVec.ofNat 64 size.bytes := by
  have hea : (address addr).1.eval (view s) = A64.ea s addr :=
    congrArg Prod.fst (eval_address s addr)
  simp only [pairNext, VExp.eval, BinOp.eval, hea]

/-- Preflight both native permissions before either access, so a failed
second range leaves an empty trace, as in the A64 pair instructions. -/
def pairGuard (wr : Bool) (size : Arm64.MemWidth) (addr : Arm64.AddrMode) : List Op :=
  [.guard (spAligned addr.baseReg),
   .setReg .scratch (address addr).1,
   .opaque (.pairPerm wr size.bytes) [.scratch] [.scratch],
   .guard (.eq (.reg .scratch) (.lit 1#64)),
   .setReg .scratch (.lit 0#64)]

def pairOk (s : Arm64.State) (wr : Bool) (sz : Arm64.MemWidth) (addr : Arm64.AddrMode) :
    Bool :=
  let ea := A64.ea s addr
  Arm64.checkAddrSPAligned s addr &&
    (physicalPerm s.mem wr ea sz.bytes &&
     physicalPerm s.mem wr (ea + BitVec.ofNat 64 sz.bytes) sz.bytes)

theorem run_pairGuard (s : Arm64.State) (wr : Bool) (size : Arm64.MemWidth)
    (addr : Arm64.AddrMode) :
    MOp.run sem (pairGuard wr size addr) (view s) =
      (if pairOk s wr size addr then .ok (view s) else .fault, []) := by
  have hreg (v : Word) : ((view s).setReg .scratch v).reg .scratch = v := by simp [MState.setReg]
  have hperm (a : Word) :
      physicalPerm (view s).aux.mem wr a size.bytes = physicalPerm s.mem wr a size.bytes := by
    cases wr <;> simp [physicalPerm, view]
  have haux (v : Word) : ((view s).setReg .scratch v).aux = (view s).aux := rfl
  have hela : (address addr).1.eval (view s) = A64.ea s addr :=
    congrArg Prod.fst (eval_address s addr)
  simp only [pairGuard, pairOk, MOp.run_cons _ (.guard _), MOp.exec1, MOp.step,
    eval_spAligned, Arm64.checkAddrSPAligned]
  by_cases hs : Arm64.checkRegSPAligned s addr.baseReg = true
  · simp only [hs, Bool.true_and, ↓reduceIte, seqR, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step,
      hela, List.map_cons, List.map_nil, hreg, haux, sem, List.headD_cons, hperm,
      MState.setRegs, List.append_nil]
    by_cases h1 : physicalPerm s.mem wr (A64.ea s addr) size.bytes = true <;>
      by_cases h2 : physicalPerm s.mem wr
          (A64.ea s addr + BitVec.ofNat 64 size.bytes) size.bytes = true <;>
      simp [CExp.eval, VExp.eval, MState.setReg, view, h1, h2]
    funext r
    cases r <;> rfl
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, Bool.false_and, ↓reduceIte, seqR]

theorem perm_write_byte (m : Arm64.Memory) (a : Word) (v : Byte) (x : Word) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Arm64.Memory.write8 Arm64.Memory.perm
  by_cases h : x = a
  · subst x
    cases hm : m.cells a with
    | none => simp [hm, Arm64.Memory.rawPerm]
    | some c =>
      rcases c with ⟨p,b⟩
      cases p <;> simp [hm, Arm64.Memory.rawPerm, Arm64.Perm.rwx]
  · simp [h]

private theorem perm_write_sized (m : Arm64.Memory) (size : Arm64.MemWidth)
    (a : Word) (v : Word) (x : Word) : (m.writeSized size a v).perm x = m.perm x := by
  cases size <;> simp only [Arm64.Memory.writeSized, Arm64.Memory.write16,
    Arm64.Memory.write32, Arm64.Memory.write64, perm_write_byte]

theorem canWrite_after_store (m : Arm64.Memory) (size : Arm64.MemWidth)
    (a : Word) (v : Word) (p : Word) (n : Nat) :
    (m.writeSized size a v).canWrite p n = m.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, perm_write_sized, ih]

def storePair (w : Arm64.RegWidth) (rt1 rt2 : Arm64.Reg) (addr : Arm64.AddrMode) : List Op :=
  let size := intPairSize w
  pairGuard true size addr ++
    ([.store (accessSize size) (address addr).1 (read rt1),
      .store (accessSize size) (pairNext size addr) (read rt2)] ++
     (writeback addr ++ [.setPc nextPc]))

theorem run_storePair (s : Arm64.State) (w : Arm64.RegWidth) (rt1 rt2 : Arm64.Reg)
    (addr : Arm64.AddrMode) :
    let size := intPairSize w
    let ea := A64.ea s addr
    let eb := ea + BitVec.ofNat 64 size.bytes
    MOp.run sem (storePair w rt1 rt2 addr) (view s) =
      if pairOk s true size addr then
        (.ok (view (A64.exec (.stp w rt1 rt2 addr) s)), [.wr ea size.bytes, .wr eb size.bytes])
      else (.fault, []) := by
  have ha : (address addr).1.eval (view s) = A64.ea s addr :=
    congrArg Prod.fst (eval_address s addr)
  have hr (m : Arm64.Memory) (r : Arm64.Reg) : (s.setMem m).readReg64 r = s.readReg64 r := by
    cases r <;> rfl
  simp only [storePair, MOp.run_append sem (pairGuard true (intPairSize w) addr), run_pairGuard]
  by_cases h : pairOk s true (intPairSize w) addr = true
  · obtain ⟨hsp, hw1, hw2⟩ := by
      simpa [pairOk, physicalPerm, Bool.and_eq_true] using h
    simp only [h, ↓reduceIte, seqR, List.nil_append, List.cons_append, List.nil_append]
    rw [MOp.run_cons, run_store_one, ha, eval_read]
    simp only [hw1, ↓reduceIte, seqR]
    rw [MOp.run_cons, run_store_one, eval_pairNext, eval_read, hr]
    simp only [A64.ea, evalAddrMode_setMem] at hw1 hw2 ⊢
    have hmem (q : Arm64.State) (m : Arm64.Memory) : (q.setMem m).mem = m := rfl
    simp only [hmem, canWrite_after_store, hw2, ↓reduceIte, seqR]
    simp only [MOp.run_append sem (writeback addr), run_writeback, evalAddrMode_setMem,
      seqR, List.nil_append, run_pc]
    cases w <;> simp only [intPairSize, Arm64.MemWidth.bytes, A64.exec, Arm64.execInstWithSvc,
      Arm64.execStp, hsp] at hw1 hw2 ⊢
    all_goals simp [hw1, hw2, applyWriteback]
    all_goals cases (Arm64.evalAddrMode s addr).2 with
      | none => rfl
      | some wb => cases wb; rfl
  · simp [h, seqR]

def loadPairSize (w : Arm64.RegWidth) (signed : Bool) : Arm64.MemWidth :=
  if signed then .W32 else intPairSize w

def loadPairWidth (w : Arm64.RegWidth) (signed : Bool) : Arm64.RegWidth :=
  if signed then .W64 else w

private def savedPair (s : Arm64.State) (v1 v2 : Word) : MState 64 Slot Arm64.State :=
  ((view s).setReg .scratch v1).setReg .pairSecond v2

private theorem eval_read_pair (s : Arm64.State) (v1 v2 : Word) (r : Arm64.Reg) :
    (read r).eval (savedPair s v1 v2) = s.readReg64 r := by
  cases r with
  | gpr i => by_cases h : i = 31#5 <;> simp [read, view, VExp.eval, MState.setReg,
      Arm64.State.readReg64, h, savedPair]
  | sp => rfl
  | xzr => rfl

private theorem put_savedPair (s : Arm64.State) (v1 v2 : Word) (r : Arm64.Reg) (v : Word) :
    put (savedPair s v1 v2) r v = savedPair (s.writeReg64 r v) v1 v2 := by
  rw [savedPair, put_temp _ r .pairSecond (.inr rfl), put_scratch, put_view]
  rfl

private theorem run_writeback_pair (s : Arm64.State) (addr : Arm64.AddrMode) (v1 v2 : Word) :
    MOp.run sem (writeback addr) (savedPair s v1 v2) =
      (.ok (savedPair (applyWriteback s (Arm64.evalAddrMode s addr).2) v1 v2), []) := by
  cases addr <;> simp [writeback, address, applyWriteback, Arm64.evalAddrMode,
    run_write_raw, put_savedPair, baseOffset, VExp.eval, BinOp.eval, eval_read_pair]

private theorem eval_pairNext_scratch (s : Arm64.State) (size : Arm64.MemWidth)
    (addr : Arm64.AddrMode) (v : Word) :
    (pairNext size addr).eval ((view s).setReg .scratch v) =
      A64.ea s addr + BitVec.ofNat 64 size.bytes := by
  cases addr <;> simp [pairNext, address, baseOffset, A64.ea, Arm64.evalAddrMode, VExp.eval,
    BinOp.eval, eval_read_scratch, eval_extendShift_raw]

theorem run_load_second (s : Arm64.State) (size : Arm64.MemWidth)
    (signed : Bool) (addr : Arm64.AddrMode) (v : Word) :
    let ea := A64.ea s addr + BitVec.ofNat 64 size.bytes
    MOp.exec1 sem ((view s).setReg .scratch v) (.load .pairSecond (accessSize size signed) (pairNext size addr)) =
      if s.mem.canRead ea size.bytes then
        (.ok (savedPair s v (s.mem.readSized size signed ea)), [.rd ea size.bytes])
      else (.fault, [.rd ea size.bytes]) := by
  have h (a : Word) (n : Nat) :
      sem.accessOk (((view s).setReg .scratch v).aux) false a n = s.mem.canRead a n :=
    erase_canRead _ _ _
  simp only [MOp.exec1, MOp.step, h, accessSize, Nat.mod_one, decide_true, Bool.and_true,
    eval_pairNext_scratch]
  change (if s.mem.canRead _ _ then
    (Out.ok (savedPair s v (Shared.loadVal (A64.Rel.view s.mem) (accessSize size signed) _)), _)
      else (Out.fault, [_])) = _
  rw [loadVal_readSized]

private def commitPair (w : Arm64.RegWidth) (rt1 rt2 : Arm64.Reg) : List Op :=
  write rt1 (width w (.reg .scratch)) ++
    (write rt2 (width w (.reg .pairSecond)) ++
      [.setReg .scratch (.lit 0), .setReg .pairSecond (.lit 0), .setPc nextPc])

private theorem run_commitPair (s : Arm64.State) (w : Arm64.RegWidth) (rt1 rt2 : Arm64.Reg)
    (v1 v2 : Word) :
    MOp.run sem (commitPair w rt1 rt2) (savedPair s v1 v2) =
      (.ok (view ((s.writeReg w rt1 v1).writeReg w rt2 v2).advancePC), []) := by
  have h1 (q : Arm64.State) : ((savedPair q v1 v2).reg .scratch) = v1 := by
    simp [savedPair, MState.setReg]
  have h2 (q : Arm64.State) : ((savedPair q v1 v2).reg .pairSecond) = v2 := by
    simp [savedPair, MState.setReg]
  have hclear (q : Arm64.State) :
      (((savedPair q v1 v2).setReg .scratch 0).setReg .pairSecond 0) = view q := by
    simp only [savedPair, MState.setReg, view, MState.mk.injEq, and_true]
    funext r
    cases r <;> rfl
  simp only [commitPair, MOp.run_append, run_write_raw, eval_width, VExp.eval, h1, h2,
    put_savedPair, seqR, List.nil_append]
  simp only [MOp.run_cons _ (.setReg Slot.scratch _), MOp.run_cons _ (.setReg Slot.pairSecond _),
    MOp.exec1, MOp.step, VExp.eval, seqR, hclear, run_pc, List.nil_append]
  cases w <;> rfl

def loadPair (w : Arm64.RegWidth) (signed : Bool) (rt1 rt2 : Arm64.Reg) (addr : Arm64.AddrMode) :
    List Op :=
  let size := loadPairSize w signed
  pairGuard false size addr ++
    ([.load .scratch (accessSize size signed) (address addr).1,
      .load .pairSecond (accessSize size signed) (pairNext size addr)] ++
      (writeback addr ++ commitPair (loadPairWidth w signed) rt1 rt2))

theorem run_loadPair (s : Arm64.State) (w : Arm64.RegWidth) (signed : Bool) (rt1 rt2 : Arm64.Reg)
    (addr : Arm64.AddrMode) :
    let size := loadPairSize w signed
    let ea := A64.ea s addr
    let eb := ea + BitVec.ofNat 64 size.bytes
    MOp.run sem (loadPair w signed rt1 rt2 addr) (view s) =
      if pairOk s false size addr then
        (.ok (view (A64.exec (.ldp w signed rt1 rt2 addr) s)), [.rd ea size.bytes, .rd eb size.bytes])
      else (.fault, []) := by
  have ha : (address addr).1.eval (view s) = A64.ea s addr :=
    congrArg Prod.fst (eval_address s addr)
  simp only [loadPair, MOp.run_append sem (pairGuard false (loadPairSize w signed) addr), run_pairGuard]
  by_cases h : pairOk s false (loadPairSize w signed) addr = true
  · obtain ⟨hsp, hr1, hr2⟩ := by
      simpa [pairOk, physicalPerm, Bool.and_eq_true] using h
    simp only [h, ↓reduceIte, seqR, List.nil_append, List.cons_append]
    rw [MOp.run_cons, run_load_one, ha]
    simp only [hr1, ↓reduceIte, seqR]
    rw [MOp.run_cons, run_load_second]
    simp only [hr2, ↓reduceIte, seqR]
    simp only [MOp.run_append sem (writeback addr), run_writeback_pair,
      seqR, run_commitPair, List.append_nil]
    cases w <;> cases signed <;>
      simp only [loadPairSize, loadPairWidth, intPairSize, Arm64.MemWidth.bytes,
        A64.exec, Arm64.execInstWithSvc, Arm64.execLdp, hsp, A64.ea, Bool.false_eq_true, ↓reduceIte] at hr1 hr2 ⊢
    all_goals simp [hr1, hr2, applyWriteback]
    all_goals cases (Arm64.evalAddrMode s addr).2 with
      | none => rfl
      | some wb => cases wb; rfl
  · simp [h, seqR]

/-- Splitting the pointwise permission check uses modular address addition.
The equivalence also holds when the pair crosses address zero. -/
private theorem pair_range (p : Word → Prop) (a : Word) (n : Nat) :
    (∀ i, i < 2 * n → p (a + BitVec.ofNat 64 i)) ↔
      (∀ i, i < n → p (a + BitVec.ofNat 64 i)) ∧
      (∀ j, j < n → p (a + BitVec.ofNat 64 n + BitVec.ofNat 64 j)) := by
  have he (j : Nat) : a + BitVec.ofNat 64 (n + j) =
      a + BitVec.ofNat 64 n + BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun j hj => he j ▸ h (n + j) (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases h : i < n
    · exact h1 i h
    · have e : i = n + (i - n) := by omega
      rw [e, he]
      exact h2 _ (by omega)

private theorem trace_pair (P : Perm) (first second : Ev 64) :
    (∀ e ∈ [first, second], e.allowedBy P) ↔ first.allowedBy P ∧ second.allowedBy P := by
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp)⟩
  · rintro ⟨h1, h2⟩ e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> assumption

theorem loadPair_perm (P : Perm) (s : Arm64.State) (w signed rt1 rt2 addr) :
    let size := loadPairSize w signed
    let a := A64.ea s addr
    let b := a + BitVec.ofNat 64 size.bytes
    InstrOk P (.ldp w signed rt1 rt2 addr) s ↔
      ∀ e ∈ [Ev.rd a size.bytes, Ev.rd b size.bytes], e.allowedBy P := by
  dsimp only
  rw [trace_pair]
  cases w <;> cases signed <;>
    first | exact pair_range P.readable (A64.ea s addr) 4 | exact pair_range P.readable (A64.ea s addr) 8

theorem storePair_perm (P : Perm) (s : Arm64.State) (w rt1 rt2 addr) :
    let size := intPairSize w
    let a := A64.ea s addr
    let b := a + BitVec.ofNat 64 size.bytes
    InstrOk P (.stp w rt1 rt2 addr) s ↔
      ∀ e ∈ [Ev.wr a size.bytes, Ev.wr b size.bytes], e.allowedBy P := by
  dsimp only
  rw [trace_pair]
  cases w <;>
    first | exact pair_range P.writable (A64.ea s addr) 4 | exact pair_range P.writable (A64.ea s addr) 8

end NoCompiler.A64.Lower
