import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Step
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Mem

/-!
The stack below the entry sp (`Spec.stackRegion`): an access the rules place there
(`Fn.stackFor`) is allowed and mapped, its address is `sp₀ + c` when the rules know `c`
(`Fn.offOf`), and its bytes miss the slots it does not overlap.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem sum_terms_on {ι : Val} {x : Var} :
    ∀ (ts : List (Int × Var)), ts.all (fun t => t.2 == x) = true →
      (ts.map fun t => t.1 * ι t.2).sum = (ts.map (·.1)).sum * ι x
  | [], _ => by simp
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.sum_cons, h.1]
    rw [sum_terms_on ts h.2, Int.add_mul]

theorem offOf_sound {f : Fn} {e : IExpr} {c : Int} (h : f.offOf e = some c) (ι : Val) :
    ∃ x, f.spVar = some x ∧ e.eval ι = ι x + c := by
  unfold Fn.offOf at h
  cases hx : f.spVar with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases h
      refine ⟨x, rfl, ?_⟩
      simp only [IExpr.eval]
      rw [sum_terms_on _ hc.1, hc.2]; omega
    · cases h

/-- The facts `stackFor` entails about an access: the bytes are in the stack region, below
    2^64, allowed and mapped. -/
theorem stackFor_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {e : IExpr} {n : Nat} {w : Word}
    (hw : HasInt ι w e) (hc : f.stackFor S e n = true) :
    (reg E.s0 Reg.sp).toNat - f.sig.stack ≤ w.toNat ∧ w.toNat + n ≤ (reg E.s0 Reg.sp).toNat ∧
      (w.toNat : Int) = e.eval ι ∧
      (∀ i < n, (Spec.stackRegion E.s0 f.sig.stack).mem (w + BitVec.ofNat 64 i)) := by
  unfold Fn.stackFor at hc
  cases hx : f.spVar with
  | none => rw [hx] at hc; cases hc
  | some x =>
    rw [hx] at hc
    simp only [Bool.and_eq_true] at hc
    have h1 := h.ent C.sigOk C.caps hc.1
    have h2 := h.ent C.sigOk C.caps hc.2
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit,
      IExpr.eval_var] at h1 h2
    rw [C.spv x hx] at h1 h2
    have hsp := (reg E.s0 Reg.sp).isLt
    have hb := C.spBound
    have he : (w.toNat : Int) = e.eval ι := hw.toNat_eq (by omega) (by omega)
    refine ⟨by omega, by omega, he, fun i hi => ?_⟩
    simp only [Shared.Region.mem, Spec.stackRegion]
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : w.toNat + i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt this,
      Nat.mod_eq_of_lt (show f.sig.stack < 2 ^ 64 by omega)]
    have h3 : (2 ^ 64 - f.sig.stack + (reg E.s0 Reg.sp).toNat) % 2 ^ 64 =
        (reg E.s0 Reg.sp).toNat - f.sig.stack := by omega
    rw [h3]
    omega

theorem canWrite_of_bytes (m : Memory) : ∀ (n : Nat) (a : Word),
    (∀ i < n, m.canWrite (a + BitVec.ofNat 64 i) 1 = true) → m.canWrite a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Memory.canWrite, Memory.allPerm,
      Bool.and_true, Bool.and_eq_true] at h0
    have ih := canWrite_of_bytes m n (a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this)
    simp only [Memory.canWrite, Memory.allPerm, Bool.and_eq_true] at ih ⊢
    exact ⟨h0, ih⟩

theorem stack_access {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {e : IExpr} {n : Nat} {w : Word}
    (hn : 0 < n) (hw : HasInt ι w e) (hc : f.stackFor S e n = true) :
    P.canRead w n ∧ s.mem.canRead w n = true ∧ P.canWrite w n ∧ s.mem.canWrite w n = true := by
  have := hn
  obtain ⟨-, -, -, hr⟩ := stackFor_sound C h hw hc
  have hwr : ∀ i < n, P.writable (w + BitVec.ofNat 64 i) := fun i hi => C.stackW _ (hr i hi)
  have hrd : ∀ i < n, P.readable (w + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨r, hr', hm⟩ := hwr i hi
    exact ⟨r, List.mem_append_right _ hr', hm⟩
  exact ⟨hrd, canRead_of_bytes _ n w (fun i hi => C.mapped _ (hrd i hi)), hwr,
    canWrite_of_bytes _ n w (fun i hi => C.mappedW _ (hwr i hi))⟩

/-- The address of `sp₀ + c` as a word. -/
theorem slot_addr {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) {x : Var} (hx : f.spVar = some x) {w : Word} {c : Int}
    (hw : (w.toNat : Int) = ι x + c) : w = reg E.s0 Reg.sp + BitVec.ofInt 64 c := by
  rw [C.spv x hx] at hw
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have := (reg E.s0 Reg.sp).isLt
  have := w.isLt
  omega

/-- Two byte ranges below 2^64 that do not overlap share no address. -/
theorem ne_of_apart {a b : Word} {i j m n : Nat} (hi : i < m) (hj : j < n)
    (ha : a.toNat + m ≤ 2 ^ 64) (hb : b.toNat + n ≤ 2 ^ 64)
    (hd : a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) :
    a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a.toNat + i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat + j < 2 ^ 64 by omega)] at this
  omega

end NoCompiler.A64
