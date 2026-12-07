import RelTests.PersonRqTk

/-!
# person requant, fast candidate: goal_8 … goal_12 (the product negative, not saturated)

The goals the path checker raises after goal_2 … goal_7 are proved (`s > 0`: goal_8, goal_9,
goal_10; `s = 0`: goal_11). goal_12 is goal_8 without the literal
`srai(P + 2^30, 31) <s 0x7fffffff`: the kernel route's check (`checkVH`, the table and the hand
goals, no search) meets it without that literal. Standard axioms only.
-/

open NoCompiler NoCompiler.Rel

namespace RelTests.PersonRqGoals

set_option maxHeartbeats 4000000 in
theorem goal_8 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.sraw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.lit 0x0#64)) (.b2w (.br NoCompiler.BrOp.blt (.shw NoCompiler.ShWOp.srliw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) 31) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.andn (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64))))) (.lit 0x0#64)) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31)) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63)) (.lit 0x1#64)) 1))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31) (.lit 0x7fffffff#64)), true), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), true), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, h2, hs0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  simp only [hamt] at h1 h2 hn hsat
  rw [em] at h1 h2 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 10) <<< BitVec.setWidth 32 (ρ.w 12) = y at h1 h2 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 h2 hn hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_false] at hsat
  have hb := hb3 hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 h2 hn hP
  rw [← hP] at hb1 hb2 hb
  rq_int hn
  simp only [BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceNeg, BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight, BitVec.reduceShiftLeftShiftLeft, BitVec.reduceSShiftRight, BitVec.reduceUShiftRight, BitVec.reduceSLT, BitVec.reduceNot, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight', BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.sshiftRight_zero, BitVec.mul_zero, BitVec.zero_mul, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add, Bool.cond_true, Bool.cond_false] at h1 h2
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 18446744072635809793#64) 63 >>> 33 + 18446744072635809793#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1 h2
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [RqK.slt_true, RqK.slt_false] at h2
  simp only [BitVec.reduceToInt] at h2
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1
  all_goals
    rename_i hc
    try simp only [Bool.not_eq_true] at hc
    rq_int hc
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem goal_9 : HandGoal [((.br NoCompiler.BrOp.blt (.shw NoCompiler.ShWOp.srliw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) 31) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.andn (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64))), false), ((.br NoCompiler.BrOp.blt (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31) (.lit 0x7fffffff#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), true), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, h2, hs0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  simp only [hamt] at h1 h2 hn hsat
  rw [em] at h1 h2 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 10) <<< BitVec.setWidth 32 (ρ.w 12) = y at h1 h2 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 h2 hn hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_false] at hsat
  have hb := hb3 hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 h2 hn hP
  rw [← hP] at hb1 hb2 hb
  rq_int hn
  simp only [BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceNeg, BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight, BitVec.reduceShiftLeftShiftLeft, BitVec.reduceSShiftRight, BitVec.reduceUShiftRight, BitVec.reduceSLT, BitVec.reduceNot, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight', BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.sshiftRight_zero, BitVec.mul_zero, BitVec.zero_mul, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add, Bool.cond_true, Bool.cond_false] at h1 h2
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 18446744072635809793#64) 63 >>> 33 + 18446744072635809793#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1 h2
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [RqK.slt_true, RqK.slt_false] at h2
  simp only [BitVec.reduceToInt] at h2
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  · rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem goal_10 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.sraw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.lit 0x0#64)) (.lit 0x1#64)) (.lit 0x0#64)) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63) (.lit 0xffffffff#64)) 1))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31) (.lit 0x7fffffff#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), true), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, h2, hs0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  simp only [hamt] at h1 h2 hn hsat
  rw [em] at h1 h2 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 10) <<< BitVec.setWidth 32 (ρ.w 12) = y at h1 h2 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 h2 hn hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_false] at hsat
  have hb := hb3 hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 h2 hn hP
  rw [← hP] at hb1 hb2 hb
  rq_int hn
  simp only [BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceNeg, BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight, BitVec.reduceShiftLeftShiftLeft, BitVec.reduceSShiftRight, BitVec.reduceUShiftRight, BitVec.reduceSLT, BitVec.reduceNot, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight', BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.sshiftRight_zero, BitVec.mul_zero, BitVec.zero_mul, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add, Bool.cond_true, Bool.cond_false] at h1 h2
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 18446744072635809793#64) 63 >>> 33 + 18446744072635809793#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1 h2
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [RqK.slt_true, RqK.slt_false] at h2
  simp only [BitVec.reduceToInt] at h2
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  · rq_int h1
    omega

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
theorem goal_11 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sra (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31))) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63)) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12)) (.lit 0x1#64))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.sraw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.b2w (.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.add (.shw NoCompiler.ShWOp.srliw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) 31) (.shw NoCompiler.ShWOp.sraiw (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.lit 0xffffffffffffffff#64)) 1)) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.andn (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))))) (.lit 0x0#64))))) (.lit 0x0#64)))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), false), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have ex := RqK.sext_of _ hx
  have em := RqK.sext_of _ hm
  have es := RqK.sext_of _ hs
  have e12 : ρ.w 12 = 0#64 := by
    rw [RqK.slt_false, es, RqK.ti_sext] at hn0 hp0
    simp only [BitVec.reduceToInt] at hn0 hp0
    rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext]; simp only [BitVec.reduceToInt]; omega
  simp only [e12, BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceNeg, BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight, BitVec.reduceShiftLeftShiftLeft, BitVec.reduceSShiftRight, BitVec.reduceUShiftRight, BitVec.reduceSLT, BitVec.reduceNot, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight', BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.sshiftRight_zero, BitVec.mul_zero, BitVec.zero_mul, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add, Bool.cond_true, Bool.cond_false] at h1 hn hsat
  rw [em] at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 10) = y at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 hn hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_false] at hsat
  have hb := hb3 hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 hn hP
  rw [← hP] at hb1 hb2 hb
  rq_int hn
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 18446744072635809793#64) 63 >>> 33 + 18446744072635809793#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1
  all_goals
    rename_i hc
    try simp only [Bool.not_eq_true] at hc
    rq_int hc
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem goal_12 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.sraw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.lit 0x0#64)) (.b2w (.br NoCompiler.BrOp.blt (.shw NoCompiler.ShWOp.srliw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) 31) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.andn (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.lit 0xffffffffffffffff#64)) (.lit 0x0#64))))) (.lit 0x0#64)) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 31)) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.var 12))) (.lit 0x40000000#64)) 63)) (.lit 0x1#64)) 1))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), true), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  goal_unfold_k
  obtain ⟨h1, hs0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  simp only [hamt] at h1 hn hsat
  rw [em] at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 10) <<< BitVec.setWidth 32 (ρ.w 12) = y at h1 hn hsat
  generalize BitVec.setWidth 32 (ρ.w 11) = m at h1 hn hsat
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  rw [RqK.sat_false] at hsat
  have hb := hb3 hsat
  generalize BitVec.signExtend 64 m * BitVec.signExtend 64 y = P at h1 hn hP
  rw [← hP] at hb1 hb2 hb
  rq_int hn
  simp only [BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceNeg, BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight, BitVec.reduceShiftLeftShiftLeft, BitVec.reduceSShiftRight, BitVec.reduceUShiftRight, BitVec.reduceSLT, BitVec.reduceNot, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight', BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.sshiftRight_zero, BitVec.mul_zero, BitVec.zero_mul, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add, Bool.cond_true, Bool.cond_false] at h1
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 18446744072635809793#64) 63 >>> 33 + 18446744072635809793#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1
  all_goals
    rename_i hc
    try simp only [Bool.not_eq_true] at hc
    rq_int hc
    rq_int h1
    omega

end RelTests.PersonRqGoals

#print axioms RelTests.PersonRqGoals.goal_8
#print axioms RelTests.PersonRqGoals.goal_9
#print axioms RelTests.PersonRqGoals.goal_10
#print axioms RelTests.PersonRqGoals.goal_11
#print axioms RelTests.PersonRqGoals.goal_12
