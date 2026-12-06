import NoCompiler.Typed.Sem
import NoCompiler.Mem
import NoCompiler.Lemmas
import NoCompiler.Shared.Access

/-
Address and memory facts that do not mention the checker (no Check/CheckBase import), so
that adding a rule does not rebuild them: 64-bit wrap-around arithmetic on addresses,
region and stack membership, byte reads, and the meaning of capabilities in memory.
-/
namespace NoCompiler.Typed

export Shared (sub_lt_iff toNat_add_ofNat diff_toNat)

/-- `Shared.toNat_ofInt_of` at width 64 (the width is not determined by the arguments). -/
theorem toNat_ofInt_of {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 64) :
    ((BitVec.ofInt 64 a).toNat : Int) = a := Shared.toNat_ofInt_of h0 h1

/-- Words below the entry `sp` (`Shared.below_toNat`). -/
theorem below_sp_toNat (sp : Word) (d o : Nat) (h1 : d ≤ sp.toNat) (h2 : sp.toNat - d + o < 2 ^ 64) :
    (sp - BitVec.ofNat 64 d + BitVec.ofNat 64 o).toNat = sp.toNat - d + o :=
  Shared.below_toNat sp d o h1 h2

/-- `sp0 − d` as a number (`Shared.sub_ofNat_toNat`). -/
theorem sp_sub_toNat (sp : Word) (d : Nat) (h : d ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 d).toNat = sp.toNat - d := Shared.sub_ofNat_toNat sp d h

/-- Membership in a capability's region, for a region inside the address space. -/
theorem region_mem_iff {ι : Val} {b : BytesCap} (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι)
    (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ 64) (x : Word) :
    (b.region ι).mem x ↔ b.base.eval ι ≤ x.toNat ∧ (x.toNat : Int) < b.base.eval ι + b.len.eval ι :=
  Shared.Region.ofInt_mem_iff h0 h1 h2 x

/-- The stack region below the entry `sp`, by numbers. -/
theorem stack_mem_iff (s0 : State) (K : Nat) (hK : K ≤ (s0.reg Reg.sp).toNat) (x : Word) :
    (Spec.stackRegion s0 K).mem x ↔
      (s0.reg Reg.sp).toNat - K ≤ x.toNat ∧ x.toNat < (s0.reg Reg.sp).toNat :=
  Shared.Region.below_mem_iff (s0.reg Reg.sp) K hK x


/-- Equal bytes give equal words (instead of `unfold read64; congr 1`, which is slow). -/
theorem read64_congr {m m' : Word → Byte} {a : Word}
    (h : ∀ k, k < 8 → m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) :
    read64 m a = read64 m' a := by
  unfold read64; rw [readLE_congr h]

export Shared (add_ofNat_add)

/-- A field's bytes are in the region, so it depends on memory only there. -/
theorem field_congr {ι : Val} {b : BytesCap} {fd : Field} {m m' : Word → Byte}
    (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ 64)
    (hf : Cap.Field.holds ι m b fd) (hm : ∀ x, (b.region ι).mem x → m x = m' x) :
    Cap.Field.holds ι m' b fd :=
  Shared.CapW.fieldHolds_congr (k := 8) (by decide) h0 h1 h2 hf hm

/-- Validity depends on memory only in the footprint. -/
theorem Cap.valid_congr {T : TokEnv} {ι : Val} {F : TokFp} {c : Cap} {m m' : Word → Byte}
    (hv : c.valid T ι F m) (hm : ∀ x, c.fp ι F x → m x = m' x) : c.valid T ι F m' :=
  Shared.CapW.valid_congr (k := 8) (by decide) hv hm

/-- The integer a loaded word stands for: signed for the sign-extending loads. -/
def ldInt (op : LdOp) (v : Word) : Int :=
  match op with
  | .lb | .lh | .lw => v.toInt
  | _ => v.toNat

theorem ldInt_hasInt (ι : Val) (op : LdOp) (v : Word) (x : Var) (hx : ι x = ldInt op v) :
    HasInt ι v (.var x) := by
  unfold HasInt
  simp only [IExpr.eval_var, hx]
  have := BitVec.toInt_eq_toNat_cond v
  cases op <;> simp only [ldInt] <;> (try split at this) <;> omega

end NoCompiler.Typed
