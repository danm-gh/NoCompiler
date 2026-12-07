import Unzip.Prog.Cert

/-!
# Bitfield moves whose destination may differ

`A64.Lower` lowers every bitfield move as reading its destination
(`value (.bitfield ..) rd [rd, rn]`), as BFM does; UBFM and SBFM (`ubfx`, `sxtw`, `lsr #n`, ...)
do not read it (`evalBitfield` uses the destination only for BFM). Where the destination may
differ (x9/x10 after crc32 returns), the row check would mark the result as differing. Such a pc
is a one-instruction region instead (`bfEntries`): `bfOk` checks the instruction (the same on
both sides, not BFM, the source agreeing) and the successor's agreeing set, and `bf_step`
shows the two steps agree there.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.A64.Lower (Slot view)

theorem evalBitfield_dst {w : Arm64.Width} {op : Arm64.BitfieldOp} (hop : op ≠ .BFM)
    (d d' src : BitVec 64) (immr imms : Nat) :
    Arm64.evalBitfield w op d src immr imms = Arm64.evalBitfield w op d' src immr imms := by
  cases op
  · rfl
  · exact absurd rfl hop
  · rfl

/-- The slot a register names (`xzr` names none). -/
def slotOf : Arm64.Reg → Option Slot
  | .gpr i => if i = 31#5 then none else some (.gpr i)
  | .sp => some .sp
  | .xzr => none

/-- A source register agrees under `V`. -/
def srcOk (V : Slot → Bool) : Arm64.Reg → Bool
  | .gpr i => i == 31#5 || V (.gpr i)
  | .sp => V .sp
  | .xzr => true

theorem readReg_congr {V : Slot → Bool} {F : FlagBit → Bool} {Z : Word → Prop} {l r : Arm64.State}
    (ag : MAgree V F Z (view l) (view r)) {rn : Arm64.Reg} (h : srcOk V rn = true)
    (w : Arm64.Width) : l.readReg w rn = r.readReg w rn := by
  have key : l.readReg64 rn = r.readReg64 rn := by
    cases rn with
    | gpr i =>
      simp only [Arm64.State.readReg64]
      by_cases h31 : i = 31#5
      · simp [h31]
      · have h' : V (.gpr i) = true := by simpa [srcOk, h31] using h
        have := ag.reg (.gpr i) h'
        simp only [view] at this
        simp [h31, this]
    | sp =>
      simp only [Arm64.State.readReg64]
      have := ag.reg .sp h
      simpa [view] using this
    | xzr => rfl
  cases w <;> simp [Arm64.State.readReg, Arm64.State.readReg32, key]

theorem exec_bitfield (w : Arm64.Width) (op : Arm64.BitfieldOp) (rd rn : Arm64.Reg) (immr imms : Nat)
    (s : Arm64.State) :
    A64.exec (.bitfield w op rd rn immr imms) s = Arm64.execBitfield w op rd rn immr imms s := rfl

/-- **One UBFM/SBFM step from two states agreeing on `V`** (the source agreeing): the results
    agree on `V` and on the destination. -/
theorem bf_agree {w : Arm64.Width} {op : Arm64.BitfieldOp} (hop : op ≠ .BFM) {rd rn : Arm64.Reg}
    {immr imms : Nat} {V : Slot → Bool} {F : FlagBit → Bool} {Z : Word → Prop}
    {l r : Arm64.State} (ag : MAgree V F Z (view l) (view r)) (hrn : srcOk V rn = true)
    {V' : Slot → Bool} (hV : ∀ x, V' x = true → V x = true ∨ slotOf rd = some x) :
    MAgree V' F Z (view (A64.exec (.bitfield w op rd rn immr imms) l))
      (view (A64.exec (.bitfield w op rd rn immr imms) r)) := by
  rw [exec_bitfield, exec_bitfield]
  have hsrc := readReg_congr ag hrn w
  have hres : Arm64.evalBitfield w op (l.readReg w rd) (l.readReg w rn) immr imms =
      Arm64.evalBitfield w op (r.readReg w rd) (r.readReg w rn) immr imms := by
    rw [hsrc]; exact evalBitfield_dst hop _ _ _ _ _
  simp only [Arm64.execBitfield] at hres ⊢
  generalize Arm64.evalBitfield w op (l.readReg w rd) (l.readReg w rn) immr imms = vl at hres ⊢
  generalize Arm64.evalBitfield w op (r.readReg w rd) (r.readReg w rn) immr imms = vr at hres ⊢
  subst hres
  have aux := ag.aux
  have pc := ag.pc
  simp only [view] at aux pc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hV x hx with hx | hx
    · cases x with
      | gpr j =>
        have e := ag.reg (.gpr j) hx
        simp only [view] at e ⊢
        cases rd <;> simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64,
          Arm64.RegFile.read, Arm64.RegFile.write] at e ⊢ <;> (try split) <;> simp_all
      | sp =>
        have e := ag.reg .sp hx
        simp only [view] at e ⊢
        cases rd <;> simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64] at e ⊢ <;>
          simp_all
      | _ => simp [view]
    · cases rd with
      | gpr i =>
        by_cases h31 : i = 31#5
        · simp [slotOf, h31] at hx
        · simp only [slotOf, h31, ↓reduceIte, Option.some.injEq] at hx
          subst hx
          simp [view, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64,
            Arm64.RegFile.read, Arm64.RegFile.write, h31]
      | sp =>
        simp only [slotOf, Option.some.injEq] at hx
        subst hx
        simp [view, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      | xzr => simp [slotOf] at hx
  · intro f hf
    have e := ag.flag f hf
    simpa [view, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64] using e
  · intro a ha
    have e := ag.mem a ha
    simpa [view, A64.mem, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64] using e
  · simp [view, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, pc]
  · simp only [view, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
    cases rd <;> simpa using aux

end NoCompiler.Unzip.Prog
