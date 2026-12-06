import NoCompiler.ISA.AArch64.Lower.VectorMem

namespace NoCompiler.A64.Lower

open Shared

def groupOps (write : Bool) (sz : Arm64.SimdMemSize) (off : Nat) :
    List (BitVec 5) → List Op
  | [] => []
  | v :: vs => (if write then storeVec sz v off else loadVec sz v off) ++
      groupOps write sz (off + sz.bytes) vs

def groupTrace (write : Bool) (sz : Arm64.SimdMemSize) (a : Word) :
    List (BitVec 5) → List (Ev 64)
  | [] => []
  | _ :: vs => vecTrace write sz a ++ groupTrace write sz (a + BitVec.ofNat 64 sz.bytes) vs

def groupEffect (write : Bool) (sz : Arm64.SimdMemSize) (a : Word) (s : Arm64.State) :
    List (BitVec 5) → Arm64.State
  | [] => s
  | v :: vs =>
    let s' := if write then s.setMem (s.mem.writeSimdSized sz a (s.readVReg128 v))
             else s.writeVReg128 v (s.mem.readSimdSized sz a)
    groupEffect write sz (a + BitVec.ofNat 64 sz.bytes) s' vs

private theorem canWrite_after_vec (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (a : Word)
    (v : BitVec 128) (b : Word) (n : Nat) :
    (m.writeSimdSized sz a v).canWrite b n = m.canWrite b n := by
  rw [writeSimd_low]
  by_cases h : wide sz = true <;> simp [h, canWrite_after_store]

theorem run_group (write : Bool) (sz : Arm64.SimdMemSize) (vs : List (BitVec 5))
    (s : Arm64.State) (a : Word) (off : Nat)
    (hp : physicalPerm s.mem write (a + BitVec.ofNat 64 off) (vs.length * sz.bytes) = true) :
    let ea := a + BitVec.ofNat 64 off
    MOp.run sem (groupOps write sz off vs) (addressView s a) =
      (.ok (addressView (groupEffect write sz ea s vs) a), groupTrace write sz ea vs) := by
  induction vs generalizing s off with
  | nil => exact MOp.run_nil ..
  | cons v vs ih =>
    have hs : (v :: vs).length * sz.bytes = sz.bytes + vs.length * sz.bytes := by
      simp [Nat.add_mul, Nat.add_comm]
    rw [hs, physical_split] at hp
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hp
    simp only [groupOps, groupTrace, groupEffect, MOp.run_append sem (if write then storeVec sz v off else loadVec sz v off)]
    cases write
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_loadVec s sz v a off h1]
      simp only [seqR]
      have h' := ih (s.writeVReg128 v (s.mem.readSimdSized sz (a + BitVec.ofNat 64 off))) (off + sz.bytes)
      rw [add_offset] at h'
      rw [h' h2]
    · simp only [↓reduceIte]
      rw [run_storeVec s sz v a off h1]
      simp only [seqR]
      have h' := ih (s.setMem (s.mem.writeSimdSized sz (a + BitVec.ofNat 64 off) (s.readVReg128 v))) (off + sz.bytes)
      rw [add_offset] at h'
      have hw : physicalPerm (s.setMem (s.mem.writeSimdSized sz (a + BitVec.ofNat 64 off) (s.readVReg128 v))).mem
          true (a + BitVec.ofNat 64 off + BitVec.ofNat 64 sz.bytes) (vs.length * sz.bytes) = true := by
        change (s.mem.writeSimdSized sz (a + BitVec.ofNat 64 off) (s.readVReg128 v)).canWrite _ _ = true
        rw [canWrite_after_vec]
        exact h2
      rw [h' hw]

private def permFor (P : Perm) (write : Bool) : Word → Prop :=
  if write then P.writable else P.readable

theorem groupTrace_perm (P : Perm) (write : Bool) (sz : Arm64.SimdMemSize)
    (a : Word) (vs : List (BitVec 5)) :
    (if write then P.canWrite a (vs.length * sz.bytes) else P.canRead a (vs.length * sz.bytes)) ↔
      ∀ e ∈ groupTrace write sz a vs, e.allowedBy P := by
  induction vs generalizing a with
  | nil => cases write <;> simp [groupTrace, Shared.Perm.canRead, Shared.Perm.canWrite]
  | cons v vs ih =>
    have hperm (n : Nat) :
        (if write then P.canWrite a n else P.canRead a n) =
          (∀ i, i < n → permFor P write (a + BitVec.ofNat 64 i)) := by
      cases write <;> rfl
    rw [hperm]
    rw [show (v :: vs).length * sz.bytes = sz.bytes + vs.length * sz.bytes by
      simp [Nat.add_mul, Nat.add_comm]]
    rw [range_split]
    have h1 : (∀ i, i < sz.bytes → permFor P write (a + BitVec.ofNat 64 i)) ↔
        ∀ e ∈ vecTrace write sz a, e.allowedBy P := by
      rw [← hperm]
      exact vecTrace_perm P write sz a
    have h2 : (∀ j, j < vs.length * sz.bytes → permFor P write
        (a + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 j)) ↔
        ∀ e ∈ groupTrace write sz (a + BitVec.ofNat 64 sz.bytes) vs, e.allowedBy P := by
      cases write <;> exact ih _
    rw [h1, h2]
    simp [groupTrace, List.mem_append, or_imp, forall_and]


/-- Check the full native permission span before emitting any memory event. -/
def vectorPrepare (write : Bool) (n : Nat) (addr : Arm64.AddrMode) : List Op :=
  [.guard (spAligned addr.baseReg),
   .setReg .addressTemp (address addr).1,
   .opaque (.checkSpan write n) [.scratch] [.addressTemp],
   .guard (.eq (.reg .scratch) (.lit 1#64)),
   .setReg .scratch (.lit 0#64)]

def vectorOk (s : Arm64.State) (write : Bool) (n : Nat) (addr : Arm64.AddrMode) : Bool :=
  Arm64.checkAddrSPAligned s addr && physicalPerm s.mem write (A64.ea s addr) n

theorem run_vectorPrepare (s : Arm64.State) (write : Bool) (n : Nat) (addr : Arm64.AddrMode) :
    MOp.run sem (vectorPrepare write n addr) (view s) =
      (if vectorOk s write n addr then .ok (addressView s (A64.ea s addr)) else .fault, []) := by
  have hperm (a : Word) :
      physicalPerm (view s).aux.mem write a n = physicalPerm s.mem write a n := by
    cases write <;> simp [physicalPerm, view]
  have hea : (address addr).1.eval (view s) = A64.ea s addr :=
    congrArg Prod.fst (eval_address s addr)
  simp only [vectorPrepare, vectorOk, MOp.run_cons _ (.guard _), MOp.exec1, MOp.step,
    eval_spAligned, Arm64.checkAddrSPAligned]
  by_cases hs : Arm64.checkRegSPAligned s addr.baseReg = true
  · simp only [hs, Bool.true_and, ↓reduceIte, seqR, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step,
      hea, List.map_cons, List.map_nil, MState.setReg, sem, List.headD_cons, hperm,
      MState.setRegs, List.append_nil]
    by_cases hp : physicalPerm s.mem write (A64.ea s addr) n = true <;>
      simp [CExp.eval, VExp.eval, MState.setReg, addressView, view, hp]
    funext r
    cases r <;> rfl
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, Bool.false_and, ↓reduceIte, seqR]

theorem run_clear_address (s : Arm64.State) (a : Word) :
    MOp.run sem [.setReg .addressTemp (.lit 0#64)] (addressView s a) = (.ok (view s), []) := by
  simp only [addressView, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step, VExp.eval, seqR,
    List.append_nil, MState.setReg, MState.mk.injEq, view, Out.ok.injEq, Prod.mk.injEq,
    and_true]
  funext r
  cases r <;> rfl

end NoCompiler.A64.Lower
