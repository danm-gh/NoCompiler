import NoCompiler.Rel.Composition
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Call

/-! Two exact AdvSIMD ADD instructions composed with V0 live across the cut. -/
open NoCompiler.A64 Arm64
open NoCompiler (Code Dom Word)
namespace LoopCarry
def add : Instr := .simdThreeSame true false 2 2 16 0 0
def code : Code := ⟨0x1000, #[0x4ea28400, 0x4ea28400]⟩
def dom : Dom := [(0x1000, 8)]
def pcAt : Nat → Word
  | 0 => 0x1008
  | 1 => 0x1004
  | _ => 0x1000
def inv (n : Nat) (l r : State) : Prop :=
  n ≤ 2 ∧ l.pc = pcAt n ∧ r.pc = pcAt n ∧
  l.status = .Running ∧ r.status = .Running ∧ l.readVReg128 0#5 = r.readVReg128 0#5 ∧ l.readVReg128 2#5 = r.readVReg128 2
theorem twoAdds (PL PR : NoCompiler.Perm) {l r : State} (entry : inv 2 l r) :
    ∃ lf rf, Exec code PL dom (· = lf) l ∧ Exec code PR dom (· = rf) r ∧ inv 0 lf rf := by
  apply NoCompiler.A64.Rel.exec_of_loop inv ?_ ?_ entry
  · intro n l r h
    obtain ⟨hn, lp, rp, ll, rl, hv0, hv2⟩ := h
    have casesN : n = 0 ∨ n = 1 := by omega
    have one (P : NoCompiler.Perm) (s : State) (hp : s.pc = pcAt (n + 1)) (live : s.status = .Running) :
        Reach code P dom (· = NoCompiler.A64.exec add s) s := by
      have hd : dom.mem s.pc := by rcases casesN with rfl | rfl <;> rw [hp] <;> decide
      have hi : instrAt code s.pc = some add := by rcases casesN with rfl | rfl <;> rw [hp] <;> rfl
      have ok : InstrOk P add s := trivial
      have next : (NoCompiler.A64.exec add s).status = .Running := live
      exact NoCompiler.Core.Reach.one ⟨hd, live⟩ ⟨_, .exec live hi ok next⟩ (fun _ h => step_det hi ok h)
    refine ⟨_, _, one PL l lp ll, one PR r rp rl, by omega, ?_, ?_, ll, rl, ?_⟩
    · change l.pc + 4 = _
      rw [lp]
      rcases casesN with rfl | rfl <;> rfl
    · change r.pc + 4 = _
      rw [rp]
      rcases casesN with rfl | rfl <;> rfl
    · unfold State.readVReg128 VRegFile.read at hv0 hv2
      constructor <;> simp [NoCompiler.A64.exec, add, execInstWithSvc, State.readVReg128, State.writeVReg128,
        State.advancePC, VRegFile.read, VRegFile.write] <;> simp [hv0, hv2]
  · intro l r h
    exact ⟨fun hd => (by decide : ¬ dom.mem (pcAt 0)) (h.2.1 ▸ hd.1),
      fun hd => (by decide : ¬ dom.mem (pcAt 0)) (h.2.2.1 ▸ hd.1)⟩
end LoopCarry
#print axioms LoopCarry.twoAdds
