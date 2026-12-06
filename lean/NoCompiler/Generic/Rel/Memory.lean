import NoCompiler.Shared.MOp
import NoCompiler.Rel.NormSound

/-! Relational load and store terms over the shared 64-bit little-endian memory. -/
namespace NoCompiler.Generic.Rel

open NoCompiler.Rel (Tm Env nf)
open Shared (Access)

private def loadOp (a : Access) : Option LdOp :=
  match a.bytes, a.signed with
  | 1, false => some .lbu
  | 1, true => some .lb
  | 2, false => some .lhu
  | 2, true => some .lh
  | 4, false => some .lwu
  | 4, true => some .lw
  | 8, _ => some .ld
  | _, _ => none

private theorem loadOp_sound {acc : Access} {op : LdOp} (h : loadOp acc = some op)
    (mem : Word → Byte) (addr : Word) :
    NoCompiler.loadVal op mem addr = Shared.loadVal mem acc addr := by
  rcases acc with ⟨bytes, align, signed⟩
  rcases bytes with _ | _ | _ | _ | _ | _ | _ | _ | _ | bytes <;>
    cases signed <;> simp [loadOp] at h
  all_goals
    subst op
    simp [NoCompiler.loadVal, Shared.loadVal, read8, read16, read32, read64]

/-- Apply Gen's current path-specific resolver to a supported access. The resolver supplies
    the value. The lowering's access guard and alignment still govern whether a load succeeds. -/
def loadTerm (resolve : LdOp → Tm → Tm → Tm) (acc : Access) (mem addr : Tm) : Option Tm :=
  (loadOp acc).map fun op => resolve op mem addr

theorem loadTerm_sound {resolve : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hresolve : ∀ op m a, (resolve op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {acc : Access} {mem addr value : Tm} (h : loadTerm resolve acc mem addr = some value) :
    value.W ρ = Shared.loadVal (mem.M ρ) acc (addr.W ρ) := by
  obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (congrArg NoCompiler.Rel.V.W (hresolve op mem addr)).trans
    (loadOp_sound hop (mem.M ρ) (addr.W ρ))

/-- A store of the low bytes of its source, with native 64-bit address wraparound. -/
def storeTerm (acc : Access) (mem addr value : Tm) : Tm :=
  nf (.st acc.bytes mem addr value)

theorem storeTerm_sound (ρ : Env) (acc : Access) (mem addr value : Tm) :
    (storeTerm acc mem addr value).M ρ =
      Shared.writeLE (mem.M ρ) (addr.W ρ) (value.W ρ).toNat acc.bytes := by
  change ((nf (Tm.st acc.bytes mem addr value)).eval ρ).M = _
  rw [NoCompiler.Rel.nf_eval]
  exact Tm.M_st ρ _ _ _ _

end NoCompiler.Generic.Rel
