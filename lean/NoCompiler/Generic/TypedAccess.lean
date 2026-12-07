import NoCompiler.Generic.TypedMemory
import NoCompiler.Shared.Cap

/-!
M6 (docs/implementation/layered-soundness.md): the typed access checks, proved once for every
address width `w`. An ISA checker decides them with its own entailment; the lemmas turn an
accepted check into the machine facts the access needs: the address is aligned, the access lies
in the capability's region, and that region is one the signature's permission grants.
-/
namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Shared

/-- The alignment check of an access at `a`: none needed, or `align ∣ a` entailed. -/
def alignCheck (ent : Constr → Bool) (align : Nat) (a : IExpr) : Bool :=
  align ≤ 1 || ent (.dvd align a)

variable {w : Nat}

theorem alignCheck_sound {ent : Constr → Bool} {ι : Val} (hent : ∀ p, ent p = true → p.holds ι)
    {align : Nat} {a : IExpr} {addr : BitVec w} (halign : 1 ≤ align)
    (ha : (addr.toNat : Int) = a.eval ι) (h : alignCheck ent align a = true) :
    addr.toNat % align = 0 := by
  unfold alignCheck at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | hd
  · have : align = 1 := by omega
    subst this; exact Nat.mod_one _
  · have hd := hent _ hd
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hd
    rw [← ha, ← Int.natCast_emod] at hd
    exact_mod_cast hd

/-- An accepted byte-capability range check: the policy holds, the address is the access's
    number (no wrap-around) and the capability's region covers the `n` accessed bytes. -/
theorem byteAccessCheck_covers {ent : Constr → Bool} {ι : Val}
    (hent : ∀ p, ent p = true → p.holds ι) {enabled : Bool} {b : BytesCap} {a : IExpr}
    {addr : BitVec w} {n : Nat} (hn : 1 ≤ n)
    (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w)
    (ha : HasIntW w ι addr a)
    (h : byteAccessCheck ent enabled b a (.lit n) = true) :
    enabled = true ∧ (addr.toNat : Int) = a.eval ι ∧ (CapW.bytesRegion w ι b).covers addr n := by
  obtain ⟨⟨hen, hlo⟩, hhi⟩ := byteAccessCheck_spec.mp h
  have hlo := hent _ hlo
  have hhi := hent _ hhi
  simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, decide_eq_true_eq] at hlo hhi
  have hea : (addr.toNat : Int) = a.eval ι := ha.toNat_eq (by omega) (by omega)
  exact ⟨hen, hea, Region.ofInt_covers h0 h1 h2 (by omega) (by omega)⟩

/-- The region of an unguarded-here entry byte capability is one the signature grants: a
    write region if the capability is exclusive, a read region otherwise. -/
theorem entryCap_region_mem {σ : Sig} {ι : Val} {F : TokFpW w} {c : Cap} {b : BytesCap}
    (hc : c ∈ σ.entryCaps) (hk : c.kind = .bytes b) (hg : c.guard.eval ι = true) :
    CapW.bytesRegion w ι b ∈
      (if c.exclusive then SigW.writeRegions σ ι F else SigW.readRegions σ ι F) := by
  have hr : CapW.bytesRegion w ι b ∈ CapW.regions ι F c := by
    simp [CapW.regions, hg, hk]
  split
  · exact List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hc, by simp_all⟩, hr⟩
  · exact List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hc, by simp_all⟩, hr⟩

end NoCompiler.Generic.Typed
