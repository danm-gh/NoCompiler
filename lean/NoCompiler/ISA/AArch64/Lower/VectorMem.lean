import NoCompiler.ISA.AArch64.Lower.Replicate
import NoCompiler.ISA.AArch64.Lower.Pair
import NoCompiler.ISA.AArch64.Lower.Span

namespace NoCompiler.A64.Lower

open Shared

def lowSize : Arm64.SimdMemSize → Arm64.MemWidth
  | .B8 => .B8
  | .H16 => .H16
  | .S32 => .W32
  | .D64 | .Q128 => .X64

def wide : Arm64.SimdMemSize → Bool
  | .Q128 => true
  | _ => false

def atOffset (off : Nat) : Exp :=
  .bin .add (.reg .addressTemp) (.lit (BitVec.ofNat 64 off))

def addressView (s : Arm64.State) (a : Word) : MState 64 Slot Arm64.State :=
  (view s).setReg .addressTemp a

def vecTrace (wr : Bool) (sz : Arm64.SimdMemSize) (ea : Word) : List (Ev 64) :=
  let event := if wr then Ev.wr else Ev.rd
  event ea (lowSize sz).bytes ::
    if wide sz then [event (ea + 8#64) 8] else []

def loadVec (sz : Arm64.SimdMemSize) (vt : BitVec 5) (off : Nat) : List Op :=
  [.load .scratch (accessSize (lowSize sz)) (atOffset off)] ++
    ((if wide sz then [.load .pairSecond (accessSize .X64) (atOffset (off + 8))] else []) ++
     [.opaque (.packVector (wide sz) vt) [] (if wide sz then [.scratch, .pairSecond] else [.scratch]),
      .setReg .scratch (.lit 0), .setReg .pairSecond (.lit 0)])

def storeVec (sz : Arm64.SimdMemSize) (vt : BitVec 5) (off : Nat) : List Op :=
  [.opaque (.splitVector vt) [.scratch, .pairSecond] [],
   .store (accessSize (lowSize sz)) (atOffset off) (.reg .scratch)] ++
    ((if wide sz then [.store (accessSize .X64) (atOffset (off + 8)) (.reg .pairSecond)] else []) ++
      [.setReg .scratch (.lit 0), .setReg .pairSecond (.lit 0)])

theorem readSimd_low (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (ea : Word) :
    let lo := m.readSized (lowSize sz) false ea
    let hi := m.readSized .X64 false (ea + 8#64)
    m.readSimdSized sz ea = if wide sz then hi ++ lo else lo.zeroExtend 128 := by
  cases sz <;> simp [Arm64.Memory.readSimdSized, Arm64.Memory.readSized, Arm64.Memory.read128,
    lowSize, wide, BitVec.zeroExtend]

theorem writeSimd_low (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (ea : Word) (v : BitVec 128) :
    let lo := v.truncate 64
    let hi := (v >>> 64).truncate 64
    let m' := m.writeSized (lowSize sz) ea lo
    m.writeSimdSized sz ea v = if wide sz then m'.writeSized .X64 (ea + 8#64) hi else m' := by
  cases sz <;> simp [Arm64.Memory.writeSimdSized, Arm64.Memory.writeSized, Arm64.Memory.write128,
    lowSize, wide, BitVec.truncate_eq_setWidth, BitVec.setWidth_ushiftRight_eq_extractLsb]
  rfl

theorem vecPhys (s : Arm64.State) (wr : Bool) (sz : Arm64.SimdMemSize) (ea : Word) :
    physicalPerm s.mem wr ea sz.bytes =
      (physicalPerm s.mem wr ea (lowSize sz).bytes &&
        if wide sz then physicalPerm s.mem wr (ea + 8#64) 8 else true) := by
  cases sz <;> simp [lowSize, wide, Arm64.SimdMemSize.bytes, Arm64.MemWidth.bytes]
  exact physical_split s.mem wr ea 8 8

theorem vecTrace_perm (P : Perm) (wr : Bool) (sz : Arm64.SimdMemSize) (ea : Word) :
    (if wr then P.canWrite ea sz.bytes else P.canRead ea sz.bytes) ↔
      ∀ e ∈ vecTrace wr sz ea, e.allowedBy P := by
  cases wr <;> cases sz <;>
    simp [vecTrace, lowSize, wide, Ev.allowedBy] <;>
    first | rfl
          | exact range_split P.readable ea 8 8
          | exact range_split P.writable ea 8 8

private theorem atOffset_eval (m : MState 64 Slot Arm64.State) (off : Nat) :
    (atOffset off).eval m = m.reg .addressTemp + BitVec.ofNat 64 off := rfl

private theorem loadChunk (s : Arm64.State) (m : MState 64 Slot Arm64.State)
    (d : Slot) (sz : Arm64.MemWidth) (a : Exp) (ea : Word)
    (ha : a.eval m = ea) (hmeta : m.aux.mem = eraseBytes s.mem)
    (hmem : m.mem = A64.Rel.view s.mem) (hp : s.mem.canRead ea sz.bytes = true) :
    MOp.exec1 sem m (.load d (accessSize sz) a) =
      (.ok (m.setReg d (s.mem.readSized sz false ea)), [.rd ea sz.bytes]) := by
  have hphysical : sem.accessOk m.aux false ea sz.bytes = true := by
    change m.aux.mem.canRead ea sz.bytes = true
    rw [hmeta, erase_canRead, hp]
  simp only [MOp.exec1, MOp.step, ha, accessSize, hphysical, Nat.mod_one, decide_true,
    Bool.and_true, ↓reduceIte, hmem]
  rw [← loadVal_readSized]
  rfl

private def unpacking (s : Arm64.State) (a lo : Word) (hi : Option Word) :
    MState 64 Slot Arm64.State :=
  hi.elim ((addressView s a).setReg .scratch lo)
    (fun h => ((addressView s a).setReg .scratch lo).setReg .pairSecond h)

private def unpack (hi : Option Word) (lo : Word) : BitVec 128 :=
  hi.elim (lo.zeroExtend 128) (fun h => h ++ lo)

private theorem pack_done (s : Arm64.State) (vt : BitVec 5) (a lo : Word) (hi : Option Word) :
    MOp.run sem [.opaque (.packVector hi.isSome vt) []
        (if hi.isSome then [.scratch, .pairSecond] else [.scratch]),
      .setReg .scratch (.lit 0), .setReg .pairSecond (.lit 0)] (unpacking s a lo hi) =
      (.ok (addressView (s.writeVReg128 vt (unpack hi lo)) a), []) := by
  cases hi <;>
    simp [unpacking, addressView, unpack, MOp.run_cons, MOp.exec1, MOp.step, sem, MState.setRegs,
      MState.setReg, VExp.eval, seqR, view, Arm64.State.writeVReg128]
  all_goals
    constructor
    · funext r
      cases r <;> rfl
    · rfl

theorem run_loadVec (s : Arm64.State) (sz : Arm64.SimdMemSize) (vt : BitVec 5) (a : Word)
    (off : Nat) (hp : s.mem.canRead (a + BitVec.ofNat 64 off) sz.bytes = true) :
    let ea := a + BitVec.ofNat 64 off
    MOp.run sem (loadVec sz vt off) (addressView s a) =
      (.ok (addressView (s.writeVReg128 vt (s.mem.readSimdSized sz ea)) a), vecTrace false sz ea) := by
  let ea := a + BitVec.ofNat 64 off
  have hp' := hp
  change physicalPerm s.mem false ea sz.bytes = true at hp'
  rw [vecPhys] at hp'
  have ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp hp'
  have ha (k : Nat) : (atOffset k).eval (addressView s a) = a + BitVec.ofNat 64 k := by
    simp [atOffset_eval, addressView, MState.setReg]
  have ha' (k : Nat) (val : Word) :
      (atOffset k).eval ((addressView s a).setReg .scratch val) = a + BitVec.ofNat 64 k := by
    simp [atOffset_eval, addressView, MState.setReg]
  have hfirst := loadChunk s (addressView s a) .scratch (lowSize sz)
    (atOffset off) ea (ha off) rfl rfl hlo
  let lo := s.mem.readSized (lowSize sz) false ea
  simp only [loadVec, List.cons_append, List.nil_append]
  rw [MOp.run_cons, hfirst]
  by_cases hwide : wide sz = true
  · simp only [hwide, ↓reduceIte] at hhi ⊢
    simp only [List.cons_append, List.nil_append, seqR]
    rw [MOp.run_cons]
    have hn : (atOffset (off + 8)).eval ((addressView s a).setReg .scratch lo) =
        ea + 8#64 := by rw [ha', add_offset]
    rw [loadChunk s _ .pairSecond .X64 _ _ hn rfl rfl hhi]
    have hpack := pack_done s vt a lo (some (s.mem.readSized .X64 false (ea + 8#64)))
    simp only [Option.isSome_some, ↓reduceIte, unpacking, Option.elim_some] at hpack
    simp only [seqR, hpack, List.append_nil]
    rw [readSimd_low]
    simp [hwide, vecTrace, unpack, ea, lo]
  · have hf : wide sz = false := Bool.eq_false_iff.mpr hwide
    have hpack := pack_done s vt a lo none
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unpacking, Option.elim_none] at hpack
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.nil_append, seqR]
    rw [hpack, readSimd_low]
    simp [hf, vecTrace, unpack, ea, lo]

private theorem split_done (s : Arm64.State) (a : Word) (vt : BitVec 5) :
    let v := s.readVReg128 vt
    MOp.exec1 sem (addressView s a) (.opaque (.splitVector vt) [.scratch, .pairSecond] []) =
      (.ok (unpacking s a (v.truncate 64) (some ((v >>> 64).truncate 64))), []) := rfl

private theorem run_clear_vec (s : Arm64.State) (a lo hi : Word) :
    MOp.run sem [.setReg .scratch (.lit 0), .setReg .pairSecond (.lit 0)]
        (unpacking s a lo (some hi)) =
      (.ok (addressView s a), []) := by
  simp only [unpacking, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, seqR, MOp.run_nil,
    List.append_nil]
  simp only [Option.elim_some, addressView, MState.setReg, MState.mk.injEq, view,
    Out.ok.injEq, Prod.mk.injEq, and_true]
  funext r
  cases r <;> rfl

private theorem storeChunk (s : Arm64.State) (a lo hi : Word) (sz : Arm64.MemWidth)
    (off : Nat) (high : Bool) (hp : s.mem.canWrite (a + BitVec.ofNat 64 off) sz.bytes = true) :
    let ea := a + BitVec.ofNat 64 off
    let v := if high then hi else lo
    let d := if high then Slot.pairSecond else .scratch
    MOp.exec1 sem (unpacking s a lo (some hi)) (.store (accessSize sz) (atOffset off) (.reg d)) =
      (.ok (unpacking (s.setMem (s.mem.writeSized sz ea v)) a lo (some hi)), [.wr ea sz.bytes]) := by
  let m := unpacking s a lo (some hi)
  let ea := a + BitVec.ofNat 64 off
  have he : (atOffset off).eval m = ea := by
    simp [m, ea, atOffset_eval, unpacking, addressView, MState.setReg]
  have hm : sem.accessOk m.aux true ea sz.bytes = true := by
    change (eraseBytes s.mem).canWrite ea sz.bytes = true
    rw [erase_canWrite, hp]
  have hv : (.reg (if high then .pairSecond else .scratch) : Exp).eval m =
      (if high then hi else lo) := by
    cases high <;> simp [m, VExp.eval, unpacking, addressView, MState.setReg]
  change MOp.exec1 sem m _ = _
  simp only [MOp.exec1, MOp.step, he, accessSize, hm, Nat.mod_one, decide_true,
    Bool.and_true, ↓reduceIte, hv]
  have hmem : m.mem = A64.Rel.view s.mem := rfl
  rw [hmem, ← A64.Rel.view_writeSized, unpacking, addressView, view_setMem, erase_writeSized]
  rfl

theorem run_storeVec (s : Arm64.State) (sz : Arm64.SimdMemSize) (vt : BitVec 5) (a : Word)
    (off : Nat) (hp : s.mem.canWrite (a + BitVec.ofNat 64 off) sz.bytes = true) :
    let ea := a + BitVec.ofNat 64 off
    let t := s.setMem (s.mem.writeSimdSized sz ea (s.readVReg128 vt))
    MOp.run sem (storeVec sz vt off) (addressView s a) =
      (.ok (addressView t a), vecTrace true sz ea) := by
  let ea := a + BitVec.ofNat 64 off
  let v := s.readVReg128 vt
  let lo := v.truncate 64
  let hi := (v >>> 64).truncate 64
  have hp' := hp
  change physicalPerm s.mem true ea sz.bytes = true at hp'
  rw [vecPhys] at hp'
  obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp hp'
  simp only [storeVec, List.cons_append, List.nil_append, MOp.run_cons _ (.opaque ..),
    split_done, seqR, List.nil_append]
  have hstore := storeChunk s a lo hi (lowSize sz) off false hlo
  simp only [Bool.false_eq_true, ↓reduceIte, lo, hi, v] at hstore
  simp only [MOp.run_cons _ (.store _ _ _)]
  rw [hstore]
  simp only [seqR]
  by_cases hw : wide sz = true
  · simp only [hw, ↓reduceIte, List.cons_append, List.nil_append] at hhi ⊢
    have ha : a + BitVec.ofNat 64 (off + 8) = ea + 8#64 := by rw [add_offset]
    have h2 : (s.setMem (s.mem.writeSized (lowSize sz) ea lo)).mem.canWrite
        (a + BitVec.ofNat 64 (off + 8)) 8 = true := by
      rw [ha]
      change (s.mem.writeSized (lowSize sz) ea lo).canWrite _ _ = true
      rw [canWrite_after_store]
      exact hhi
    have hstore2 := storeChunk _ a lo hi .X64 (off + 8) true h2
    simp only [↓reduceIte, ha, lo, hi, v, ea] at hstore2
    simp only [MOp.run_cons _ (.store _ _ _)]
    rw [hstore2]
    simp only [seqR, run_clear_vec, List.append_nil]
    rw [writeSimd_low]
    simp [hw, vecTrace]
    rfl
  · simp only [hw]
    rw [writeSimd_low]
    simp [hw, vecTrace]
    exact ⟨congrArg Prod.fst (run_clear_vec _ a lo hi), congrArg Prod.snd (run_clear_vec _ a lo hi)⟩

end NoCompiler.A64.Lower
