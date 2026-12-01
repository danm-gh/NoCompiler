import NoCompiler.A64.Sound.Basic
import NoCompiler.Typed.Sound.Word

/-
How the rules' value types follow the evaluator: reading an operand, writing a register,
AddWithCarry's result and Z flag, and the state updates that leave the invariant alone.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### AddWithCarry -/

theorem awc_sub (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub]
  omega

theorem awc_add (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
  simp only [AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem awc_z (x y : Word) (c : Bool) :
    (AddWithCarry64 x y c).2.z = ((AddWithCarry64 x y c).1 == 0#64) := by
  simp [AddWithCarry64]

/-- The result of an add or subtract: `x − y` or `x + y`. -/
theorem awc_res (sub : Bool) (x y : Word) :
    (AddWithCarry64 x (if sub then ~~~y else y) sub).1 = if sub then x - y else x + y := by
  cases sub
  · simp [awc_add]
  · simp [awc_sub]

theorem hasInt_awc {ι : Val} {sub : Bool} {x y : Word} {a b : IExpr} (ha : HasInt ι x a)
    (hb : HasInt ι y b) :
    HasInt ι (AddWithCarry64 x (if sub then ~~~y else y) sub).1 (if sub then a.sub b else a.add b) := by
  rw [awc_res]; cases sub
  · exact hasInt_add ha hb
  · exact hasInt_sub ha hb

/-- A word is zero exactly when its type is 0 modulo 2^64. -/
theorem zero_iff {ι : Val} {w : Word} {e : IExpr} (h : HasInt ι w e) :
    w = 0#64 ↔ (Constr.eqMod e (.lit 0)).holds ι := by
  simp only [Constr.holds, Constr.eqMod, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, Int.sub_zero,
    decide_eq_true_eq]
  unfold HasInt at h
  have := w.isLt
  constructor
  · intro e0; subst e0; simp at h; omega
  · intro hz
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    have : ((w.toNat : Int)) % 2 ^ 64 = 0 := by omega
    omega

/-- The Z flag of `a − b` (or `a + b`) as the condition fact says it. -/
theorem flagZ_iff {ι : Val} {fl : Flags} {s : Arm64.State} (h : FlagsOk ι (some fl) s) :
    s.pstate.z = true ↔
      (Constr.eqMod (if fl.sub then fl.a else fl.a.add fl.b) (if fl.sub then fl.b else .lit 0)).holds ι := by
  obtain ⟨wa, wb, ha, hb, hp⟩ := h
  rw [hp, awc_z, beq_iff_eq]
  have hr := hasInt_awc (sub := fl.sub) ha hb
  rw [zero_iff hr]
  cases hs : fl.sub <;>
    simp [hs, Constr.holds, Constr.eqMod, Constr.eval, IExpr.eval_sub, IExpr.eval_add, IExpr.eval_lit] at * <;>
    constructor <;> intro h <;> omega

/-! ### Reading and writing registers -/

theorem readTy_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f E S s ι)
    {r : Arm64.Reg} {e : IExpr} (hr : readTy S r = some e) : HasInt ι (s.readReg64 r) e := by
  cases r with
  | xzr => simp only [readTy] at hr; cases hr; exact hasInt_zero ι
  | sp =>
    simp only [readTy, src?, Option.bind_some] at hr
    rw [readReg64_src? (show src? .sp = some Reg.sp from rfl)]
    exact h.regs _ (lookup_mem hr)
  | gpr i =>
    simp only [readTy] at hr
    cases hq : src? (.gpr i) with
    | none => rw [hq] at hr; cases hr
    | some q =>
      rw [hq, Option.bind_some] at hr
      rw [readReg64_src? hq]
      exact h.regs _ (lookup_mem hr)

theorem FlagsOk.of_pstate {ι : Val} {fl : Option Flags} {s s' : Arm64.State}
    (h : FlagsOk ι fl s) (hp : s'.pstate = s.pstate) : FlagsOk ι fl s' := by
  cases fl with
  | none => trivial
  | some fl => obtain ⟨wa, wb, ha, hb, e⟩ := h; exact ⟨wa, wb, ha, hb, hp ▸ e⟩

/-- Writing a register (or the zero register) as the rules' `write` says. -/
theorem Holds.write {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {rd : Arm64.Reg} {e : IExpr} {v : Word} (hw : write S rd e = some S')
    (hv : HasInt ι v e) : Holds f E S' (s.writeReg64 rd v) ι := by
  cases rd with
  | xzr => simp only [A64.write] at hw; cases hw; rw [writeReg64_xzr]; exact h
  | sp => simp [A64.write, gpr?] at hw
  | gpr i =>
    simp only [A64.write] at hw
    cases hq : gpr? (.gpr i) with
    | none => rw [hq] at hw; cases hw
    | some q =>
      rw [hq] at hw; simp only [Option.map_some] at hw; cases hw
      obtain ⟨hm, hvr, hsp, hrun, -, hps⟩ := writeReg64_gpr_fields (s := s) hq v
      exact h.setReg (by rw [reg_writeReg64 hq]; simpa using hv)
        (fun r hr => by rw [reg_writeReg64 hq]; simp [hr]) (h.flags.of_pstate hps) hm hvr hsp (hrun.trans h.run)

theorem Holds.advancePC {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) : Holds f E S s.advancePC ι :=
  ⟨fun p hp => h.regs p hp, h.facts, h.flags.of_pstate rfl, h.prot, h.mem, h.vregs, h.sp, h.run⟩

theorem Holds.setPC {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (p : Word) : Holds f E S (s.setPC p) ι :=
  ⟨fun q hq => h.regs q hq, h.facts, h.flags.of_pstate rfl, h.prot, h.mem, h.vregs, h.sp, h.run⟩

theorem Holds.setPState {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (ps : PState) {fl : Option Flags} (hf : FlagsOk ι fl (s.setPState ps)) :
    Holds f E { S with flags := fl } (s.setPState ps) ι :=
  ⟨fun q hq => h.regs q hq, h.facts, hf, h.prot, h.mem, h.vregs, h.sp, h.run⟩

theorem Holds.writeAny {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {rd : Arm64.Reg} {x : Var} (hw : writeAny S rd x = some S') {v : Word}
    (hv : ι x = v.toNat) : Holds f E S' (s.writeReg64 rd v) ι := by
  unfold A64.writeAny at hw
  cases hw' : A64.write S rd (.var x) with
  | none => rw [hw'] at hw; cases hw
  | some S1 =>
    rw [hw', Option.map_some] at hw; cases hw
    refine (h.write hw' (by simp [HasInt, hv])).addFacts ?_
    have := v.isLt
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp [Constr.holds, Constr.eval, Constr.lt, hv, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega

theorem target_sound {f : Fn} {k j : Nat} {off : Word} (h : f.target k off = some j) :
    f.pcOf k + off = f.pcOf j ∧ j < f.size := by
  unfold Fn.target at h
  dsimp only at h
  split at h
  · cases h; rename_i hc; exact ⟨hc.1.symm, hc.2⟩
  · cases h

theorem pcOf_succ (f : Fn) (k : Nat) : f.pcOf k + 4#64 = f.pcOf (k + 1) := by
  unfold Fn.pcOf
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

end NoCompiler.A64
