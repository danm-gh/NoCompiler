import RelTests.PersonRqGoal3b

/-! person requant, fast candidate: goal_3, cases `s = -21 … -31` and the split on `s` (see `PersonRqGoal3a`). -/

open NoCompiler NoCompiler.Rel

namespace RelTests.PersonRqGoals

set_option maxHeartbeats 4000000 in
theorem goal_3_c21 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551595#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c22 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551594#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c23 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551593#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c24 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551592#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c25 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551591#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c26 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551590#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c27 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551589#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c28 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551588#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c29 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551587#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c30 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551586#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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
theorem goal_3_c31 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551585#64) : False := by
  simp only [lits_3] at h
  goal_unfold_at
  obtain ⟨h1, hn0, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
  have em := RqK.sext_of _ hm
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

theorem goal_3 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sra (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.rop NoCompiler.ROp.mul (.lit 0x2#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0x40000000#64)) 31))) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0x40000000#64)) 63)) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12)) (.lit 0x1#64))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.add (.rwop NoCompiler.RWOp.sraw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.b2w (.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.add (.shw NoCompiler.ShWOp.srliw (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) 31) (.shw NoCompiler.ShWOp.sraiw (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))) (.lit 0xffffffffffffffff#64)) 1)) (.rwop NoCompiler.RWOp.addw (.rop NoCompiler.ROp.andn (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.sh NoCompiler.ShOp.srli (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64))) (.lit 0xffffffffc0000001#64)) 63) 33)) (.lit 0xffffffffc0000001#64)) 31) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.sll (.lit 0x1#64) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 12))))) (.lit 0x0#64))))) (.lit 0x0#64)))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.lit 0x0#64) (.var 12)), false), ((.br NoCompiler.BrOp.blt (.rop NoCompiler.ROp.mul (.var 11) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12))))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.xor (.var 11) (.lit 0xffffffff80000000#64)) (.rop NoCompiler.ROp.xor (.lit 0xffffffff80000000#64) (.rwop NoCompiler.RWOp.sllw (.var 10) (.rop NoCompiler.ROp.mul (.lit 0x1#64) (.ite (.br NoCompiler.BrOp.blt (.var 12) (.lit 0x0#64)) (.lit 0x0#64) (.var 12)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 10) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 10) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 11) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 11) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.var 12) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rwop NoCompiler.RWOp.addw (.var 12) (.lit 0x0#64)))) (.lit 0x0#64)), true), ((.br NoCompiler.BrOp.blt (.var 12) (.lit 0xffffffffffffffe1#64)), false), ((.br NoCompiler.BrOp.blt (.lit 0x1f#64) (.var 12)), false)] := by
  intro ρ h
  have h0 : ∀ q ∈ lits_3, q.1.B ρ = q.2 := h
  goal_unfold_at
  obtain ⟨_, hn0, _, _, _, _, _, hs, hlo, _⟩ := h
  have es := RqK.sext_of _ hs
  simp only [RqK.slt_true, RqK.slt_false] at hn0 hlo
  rw [es] at hn0 hlo
  simp only [RqK.ti_sext, BitVec.reduceToInt] at hn0 hlo
  have hk : (BitVec.setWidth 32 (ρ.w 12)).toInt = -1 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -2 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -3 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -4 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -5 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -6 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -7 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -8 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -9 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -10 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -11 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -12 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -13 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -14 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -15 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -16 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -17 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -18 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -19 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -20 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -21 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -22 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -23 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -24 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -25 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -26 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -27 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -28 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -29 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -30 ∨ (BitVec.setWidth 32 (ρ.w 12)).toInt = -31 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · exact goal_3_c1 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c2 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c3 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c4 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c5 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c6 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c7 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c8 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c9 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c10 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c11 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c12 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c13 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c14 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c15 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c16 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c17 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c18 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c19 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c20 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c21 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c22 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c23 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c24 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c25 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c26 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c27 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c28 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c29 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c30 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)
  · exact goal_3_c31 ρ h0 (by rw [es]; apply BitVec.eq_of_toInt_eq; rw [RqK.ti_sext, hk]; rfl)

end RelTests.PersonRqGoals

#print axioms RelTests.PersonRqGoals.goal_3
