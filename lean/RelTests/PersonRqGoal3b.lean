import RelTests.PersonRqGoal3a

/-! person requant, fast candidate: goal_3, cases `s = -11 … -20` (see `PersonRqGoal3a`). -/

open NoCompiler NoCompiler.Rel

namespace RelTests.PersonRqGoals

set_option maxHeartbeats 4000000 in
theorem goal_3_c11 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551605#64) : False := by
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
theorem goal_3_c12 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551604#64) : False := by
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
theorem goal_3_c13 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551603#64) : False := by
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
theorem goal_3_c14 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551602#64) : False := by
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
theorem goal_3_c15 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551601#64) : False := by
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
theorem goal_3_c16 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551600#64) : False := by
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
theorem goal_3_c17 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551599#64) : False := by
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
theorem goal_3_c18 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551598#64) : False := by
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
theorem goal_3_c19 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551597#64) : False := by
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
theorem goal_3_c20 (ρ : Env) (h : ∀ q ∈ lits_3, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551596#64) : False := by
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

end RelTests.PersonRqGoals
