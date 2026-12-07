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

end RelTests.PersonRqGoals

#print axioms RelTests.PersonRqGoals.goal_2
#print axioms RelTests.PersonRqGoals.goal_7
