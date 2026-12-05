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
    Cap.Field.holds ι m' b fd := by
  unfold Cap.Field.holds at hf ⊢
  split at hf
  · rename_i hby
    rw [if_pos hby]
    obtain ⟨k1, k2⟩ := hf
    refine ⟨k1, ?_⟩
    have hA := toNat_ofInt_of (a := b.base.eval ι + fd.off) (by omega) (by omega)
    rw [← hm _ (by rw [region_mem_iff h0 h1 h2]; omega)]; exact k2
  rename_i hby
  rw [if_neg hby]
  obtain ⟨k1, k2, k3⟩ := hf
  refine ⟨k1, k2, ?_⟩
  have hA := toNat_ofInt_of (a := b.base.eval ι + fd.off) (by omega) (by omega)
  have : read64 m' (BitVec.ofInt 64 (b.base.eval ι + fd.off)) =
      read64 m (BitVec.ofInt 64 (b.base.eval ι + fd.off)) := by
    refine (read64_congr fun j hj => ?_).symm
    apply hm
    rw [region_mem_iff h0 h1 h2]
    have := toNat_add_ofNat (A := BitVec.ofInt 64 (b.base.eval ι + fd.off)) (i := j) (by omega)
    omega
  rw [this]; exact k3

/-- Validity depends on memory only in the footprint. -/
theorem Cap.valid_congr {T : TokEnv} {ι : Val} {F : TokFp} {c : Cap} {m m' : Word → Byte}
    (hv : c.valid T ι F m) (hm : ∀ x, c.fp ι F x → m x = m' x) : c.valid T ι F m' := by
  unfold Cap.valid at *
  intro hg
  have hv := hv hg
  have hg' : c.guard.eval ι = true := hg
  split at hv
  · rename_i b hk
    obtain ⟨h0, h1, h2, hf, hu⟩ := hv
    refine ⟨h0, h1, h2, fun fd hfd => field_congr h0 h1 h2 (hf fd hfd) (fun x hx => hm x ?_), hu⟩
    unfold Cap.fp Cap.regions; rw [if_pos hg', hk]; exact ⟨_, List.mem_singleton_self _, hx⟩
  · rename_i t hk
    refine (T t).local_ _ _ _ (fun x hx => hm x ?_) hv
    unfold Cap.fp Cap.regions; rw [if_pos hg', hk]; exact hx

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
