import NoCompiler.ISA.RV64.Rel.Runtime.Memcpy
import NoCompiler.Rel.Composition.LinkedData

open NoCompiler NoCompiler.Rel
namespace LinkedRuntimeTests

private def empty : Perm := ⟨[], []⟩

example (s : State) : ¬ Runtime.Memcpy.WordAccess empty s := by
  intro h
  obtain ⟨region, member, _⟩ := h.write 0 (by decide)
  cases member

example (P : Perm) (s : State) (wrong : s.reg 12 ≠ 4) :
    ¬ Runtime.Memcpy.WordAccess P s := fun h => wrong h.count

-- A signed load is deliberately outside the current implementation binding,
-- even though another separately proved contract might admit it.
example : ¬ Runtime.Memcpy.WordLeaf ⟨0x1000, #[0x0005a283, 0x00552023, 0x00008067]⟩ 0x1000 := by
  intro h
  have invalid : ¬ (⟨0x1000, #[0x0005a283, 0x00552023, 0x00008067]⟩ : Code).instr 0x1000 =
      some (.load .lwu 5 11 0) := by decide +kernel
  exact invalid h.load

example (mem : Word → Byte) (addr : Word) :
    ¬ (LinkedData.LoadedBytes mem addr #[0x11] ∧ LinkedData.LoadedBytes mem addr #[0x22]) := by
  intro ⟨a,b⟩
  have bad : ¬ ((0x11 : Byte) = 0x22) := by decide
  exact bad ((a 0 (by decide)).symm.trans (b 0 (by decide)))

#print axioms Runtime.Memcpy.WordLeaf.run
#print axioms LinkedData.pairedLoad
end LinkedRuntimeTests
