import RelTests.PersonRqTk

/-!
# person requant, fast 76-byte candidate: the path checker's goals, proved in the kernel

`nocompiler equiv prove requant_orig.s:rq requant_fast.s:rq` (person's GCC requant against the 76 B
candidate, signature ranges `-2^31 ≤ x, m < 2^31`, `-31 ≤ s ≤ 31`) leaves seven goals the path
checker does not decide (`goals.lem`). Each is a `HandGoal`: no environment satisfies the path's
literals together with the negated equality of the two results. Proved here with standard axioms
only (`bv_decide` is not used): the words go to integers (`RelTests.PersonRqTk`), the product of
the two sign-extended words is an integer with its exact bounds, and `omega` decides the rest.
-/

open NoCompiler NoCompiler.Rel

namespace RelTests.PersonRqGoals

set_option maxHeartbeats 4000000 in
theorem goal_2 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.addw (.rwop NoCompiler.RWOp.sraw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.lit 0x0#64)) (.lit 0x0#64)) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31)) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63)) (.lit 0x1#64)) 1))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), true), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, hs0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have ex := RqK.sext_of _ hx
  have em := RqK.sext_of _ hm
  have es := RqK.sext_of _ hs
  simp only [RqK.slt_true, RqK.slt_false] at hs0 hlo hhi
  rw [es] at hs0 hlo hhi
  simp only [RqK.ti_sext, BitVec.reduceToInt] at hs0 hlo hhi
  have hneg : BitVec.slt (ρ.w 12) 0#64 = false := by
    rw [RqK.slt_false, es, RqK.ti_sext]; simp only [BitVec.reduceToInt]; omega
  simp only [hneg, Bool.cond_false, BitVec.one_mul] at hsat hn
  have hamt : BitVec.setWidth 32 (ρ.w 12) &&& 31#32 = BitVec.setWidth 32 (ρ.w 12) :=
    RqK.amt31 _ (by rw [BitVec.toInt_eq_toNat_cond] at hs0 hhi; split at hs0 <;> omega)
  rw [hamt] at h1 hn hsat
  rw [em] at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 10) <<< BitVec.setWidth 32 (ρ.w 12) = y at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 hn hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_false] at hsat
  have hb := hb3 hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 hn hP
  rw [← hP] at hb1 hb2 hb
  rq_int hn
  rq_int h1
  omega

set_option maxHeartbeats 4000000 in
theorem goal_7 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31)) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63)) (.lit 0x1#64)) 1) (.lit 0xffffffff80000001#64)) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31) (.lit 0x7fffffff#64)), true), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, h2, hs0, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have ex := RqK.sext_of _ hx
  have em := RqK.sext_of _ hm
  have es := RqK.sext_of _ hs
  simp only [RqK.slt_true, RqK.slt_false] at hs0 hlo hhi
  rw [es] at hs0 hlo hhi
  simp only [RqK.ti_sext, BitVec.reduceToInt] at hs0 hlo hhi
  have hneg : BitVec.slt (ρ.w 12) 0#64 = false := by
    rw [RqK.slt_false, es, RqK.ti_sext]; simp only [BitVec.reduceToInt]; omega
  simp only [hneg, Bool.cond_false, BitVec.one_mul] at hsat
  have hamt : BitVec.setWidth 32 (ρ.w 12) &&& 31#32 = BitVec.setWidth 32 (ρ.w 12) :=
    RqK.amt31 _ (by rw [BitVec.toInt_eq_toNat_cond] at hs0 hhi; split at hs0 <;> omega)
  rw [hamt] at h1 h2 hsat
  rw [em] at h1 h2 hsat
  generalize BitVec.setWidth 32 (ρ.w 10) <<< BitVec.setWidth 32 (ρ.w 12) = y at h1 h2 hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 h2 hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_iff] at hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 h2 hP
  rw [hsat.1, hsat.2] at hP
  rq_int h2
  omega

set_option maxHeartbeats 4000000 in
theorem goal_4 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sra (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31))) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63)) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12)) (.lit 0x1#64))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.rwop NoCompiler.RWOp.sraw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.lit 0x0#64)))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), false), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have ex := RqK.sext_of _ hx
  have em := RqK.sext_of _ hm
  have es := RqK.sext_of _ hs
  have e12 : ρ.w 12 = 0#64 := by
    rw [RqK.slt_false, es, RqK.ti_sext] at hn0 hp0
    simp only [BitVec.reduceToInt] at hn0 hp0
    rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext]; simp only [BitVec.reduceToInt]; omega
  simp only [e12, BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceShiftLeft, BitVec.reduceSLT, BitVec.reduceNot, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight', BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.sshiftRight_zero, BitVec.mul_zero, BitVec.zero_mul, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add, Bool.cond_true, Bool.cond_false] at h1 hn hsat
  rw [em] at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 10) = y at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 hn hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_false] at hsat
  have hb := hb3 hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 hn hP
  rw [← hP] at hb1 hb2 hb
  rq_int hn
  rq_int h1
  omega

set_option maxHeartbeats 4000000 in
theorem goal_5 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sra (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0x40000000#64)) 31))) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0x40000000#64)) 63)) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12)) (.lit 0x1#64))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.sraw (.lit 0x7fffffff#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.lit 0x1#64)) (.lit 0x0#64)))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0x40000000#64)) 31) (.lit 0x7fffffff#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, h2, hn0, hp0, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have ex := RqK.sext_of _ hx
  have em := RqK.sext_of _ hm
  have es := RqK.sext_of _ hs
  simp only [hn0, Bool.cond_true, BitVec.mul_zero, BitVec.reduceSetWidth, BitVec.reduceAnd,
    BitVec.shiftLeft_eq', BitVec.reduceToNat, BitVec.shiftLeft_zero] at hsat
  simp only [BitVec.reduceSetWidth, BitVec.add_zero] at h2
  rw [em] at h2 hsat
  generalize BitVec.setWidth 32 (ρ.w 10) = y at h2 hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h2 hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_iff] at hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h2 hP
  rw [hsat.1, hsat.2] at hP
  rq_int h2
  omega

set_option maxHeartbeats 4000000 in
theorem goal_6 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sra (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31))) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63)) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12)) (.lit 0x1#64))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.rwop NoCompiler.RWOp.sraw (.lit 0x7fffffff#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.lit 0x0#64)))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31) (.lit 0x7fffffff#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, h2, hn0, hp0, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have ex := RqK.sext_of _ hx
  have em := RqK.sext_of _ hm
  have es := RqK.sext_of _ hs
  simp only [hn0, Bool.cond_false, BitVec.one_mul] at hsat
  simp only [RqK.slt_true, RqK.slt_false] at hn0 hp0 hlo hhi
  rw [es] at hn0 hp0 hlo hhi
  simp only [RqK.ti_sext, BitVec.reduceToInt] at hn0 hp0 hlo hhi
  have hamt : BitVec.setWidth 32 (ρ.w 12) &&& 31#32 = BitVec.setWidth 32 (ρ.w 12) :=
    RqK.amt31 _ (by rw [BitVec.toInt_eq_toNat_cond] at hn0 hhi; split at hn0 <;> omega)
  rw [hamt] at h2 hsat
  rw [em] at h2 hsat
  generalize BitVec.setWidth 32 (ρ.w 10) <<< BitVec.setWidth 32 (ρ.w 12) = y at h2 hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h2 hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_iff] at hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h2 hP
  rw [hsat.1, hsat.2] at hP
  rq_int h2
  omega

end RelTests.PersonRqGoals

#print axioms RelTests.PersonRqGoals.goal_2
#print axioms RelTests.PersonRqGoals.goal_7
#print axioms RelTests.PersonRqGoals.goal_4
#print axioms RelTests.PersonRqGoals.goal_5
#print axioms RelTests.PersonRqGoals.goal_6
