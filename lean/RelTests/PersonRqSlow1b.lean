import RelTests.PersonRqSlow1a

/-! person requant, fast candidate: slow_1, cases `s = -8 … -15` (see `PersonRqSlow1a`). -/

open NoCompiler NoCompiler.Rel

namespace RelTests.PersonRqGoals

set_option maxHeartbeats 4000000 in
theorem slow_1_c8 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551608#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem slow_1_c9 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551607#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem slow_1_c10 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551606#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem slow_1_c11 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551605#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem slow_1_c12 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551604#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem slow_1_c13 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551603#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem slow_1_c14 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551602#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

set_option maxHeartbeats 4000000 in
theorem slow_1_c15 (ρ : Env) (h : ∀ q ∈ lits_s1, q.1.B ρ = q.2) (e12 : ρ.w 12 = 18446744073709551601#64) : False := by
  simp only [lits_s1] at h
  goal_unfold_at
  obtain ⟨h1, hp0, hn, hsat, hx, hm, hs, hlo, hhi⟩ := h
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
  generalize hE3 : BitVec.sshiftRight (P + BitVec.sshiftRight (P + 1073741824#64) 63 >>> 33 + 1073741824#64) 31 = V at h1
  generalize hE1 : BitVec.sshiftRight (P + 1073741824#64) 31 = A at h1
  generalize hE2 : BitVec.sshiftRight (P + 1073741824#64) 63 = B at h1
  have hV := congrArg BitVec.toInt hE3
  have hA := congrArg BitVec.toInt hE1
  have hB := congrArg BitVec.toInt hE2
  rq_int hV
  rq_int hA
  rq_int hB
  simp only [Bool.cond_eq_ite] at h1
  rcases Int.lt_or_le V.toInt 0 with hVs | hVs <;>
  split at h1 <;> split at h1
  all_goals
    rename_i hc hd
    try simp only [Bool.not_eq_true] at hc
    try simp only [Bool.not_eq_true] at hd
    rq_int hc
    rq_int hd
    rq_int h1
    omega

end RelTests.PersonRqGoals
