import Unzip.Stepper
import Unzip.Norm
import Unzip.Glue
import NoCompiler.ISA.AArch64.Rel.Spec

/-!
# The patched crc32 refines the original's (the loop region)

A cut-point simulation (`Core.RelSim`) between the original's region after `get_crc_table`
(`codeL`, from `0x21cb30` to the end of the function) and the patched one (`codeR`), at five
pairs of cut points (entry, 8-byte loop head, tail test, byte loop head, done). Related states
agree everywhere except the pc, x9 and x10. Each pair of segments is walked one instruction at a
time (`Unzip.Seg`), the table lookups being `crcByte` (`Unzip.Glue.byte_step`, from `TableOk`)
and the `crc32x`/`crc32b` instructions `crcBytes`/`crcByte` (`NoCompiler.Crc.Arm64`).
-/
namespace NoCompiler.Unzip.Code

open NoCompiler NoCompiler.Unzip Arm64 NoCompiler.Crc

/-- The original's region: `0x21cb30` (after `bl get_crc_table`) to the end (`ret`), 62 words. -/
def DL : Dom := [(0x21cb30#64, 0xf8)]
/-- The patched region: the same entry to its `ret`, 18 words. -/
def DR : Dom := [(0x21cb30#64, 0x48)]

def cutsL : List Word := [0x21cb30#64, 0x21cb3c#64, 0x21cbf4#64, 0x21cbf8#64, 0x21cc14#64]
def cutsR : List Word := [0x21cb30#64, 0x21cb3c#64, 0x21cb50#64, 0x21cb54#64, 0x21cb64#64]

/-- Inside a segment: in the region, not a cut point. -/
def IL (p : Word) : Prop := DL.mem p ∧ p ∉ cutsL
def IR (p : Word) : Prop := DR.mem p ∧ p ∉ cutsR
instance : DecidablePred IL := fun p => by unfold IL; infer_instance
instance : DecidablePred IR := fun p => by unfold IR; infer_instance

/-- The return address the epilogue reloads (saved by the prologue at `sp + 8`) is outside both
    regions: the caller's code. -/
def RetOk (s : Arm64.State) : Prop :=
  ¬ DL.mem (s.mem.read64 (s.sp + 8#64)) ∧ ¬ DR.mem (s.mem.read64 (s.sp + 8#64))

/-- The entry facts kept along the loops (the base state of every cut point). -/
structure Base (b : Arm64.State) : Prop where
  live : b.status = .Running
  table : TableOk b.mem (rg b 0#5)
  ret : RetOk b

/-- A pair of cut points `pL`, `pR`: both states are `b` with the same flags and x8, x19, x20. -/
def Cut (pL pR : Word) (l r : Arm64.State) : Prop :=
  ∃ b fl x8 x9 x10 x19 x20 a c, Base b ∧ l = St b pL fl x8 x9 x10 x19 x20 ∧
    r = St b pR fl x8 a c x19 x20

/-- After the return: the states agree except x9 and x10, at a pc outside both regions. -/
def Exit (l r : Arm64.State) : Prop :=
  l.pc = r.pc ∧ l.status = r.status ∧ l.sp = r.sp ∧ l.mem = r.mem ∧
    (∀ j, j ≠ 9#5 → j ≠ 10#5 → rg l j = rg r j) ∧ ¬ DL.mem l.pc ∧ ¬ DR.mem l.pc

def Inv (l r : Arm64.State) : Prop :=
  Cut 0x21cb30#64 0x21cb30#64 l r ∨ Cut 0x21cb3c#64 0x21cb3c#64 l r ∨
    Cut 0x21cbf4#64 0x21cb50#64 l r ∨ Cut 0x21cbf8#64 0x21cb54#64 l r ∨
    Cut 0x21cc14#64 0x21cb64#64 l r ∨ Exit l r

abbrev SL := A64.Step codeL (Shared.Perm.top 64)
abbrev SR := A64.Step codeR (Shared.Perm.top 64)

/-- What a segment proof shows. -/
def SegOk (l r : Arm64.State) : Prop :=
  ∀ l', Core.Run SL (Seg l IL) l l' → ∃ r', Core.Run SR (Seg r IR) r r' ∧ Inv l' r'

section
variable {l : Arm64.State} {b : Arm64.State} {pc : Word} {fl : PState} {x8 x9 x10 x19 x20 : Word}
theorem inL (hI : IL pc) (hs : b.status = .Running) : Seg l IL (St b pc fl x8 x9 x10 x19 x20) :=
  Seg.inner hI hs
theorem inR (hI : IR pc) (hs : b.status = .Running) : Seg l IR (St b pc fl x8 x9 x10 x19 x20) :=
  Seg.inner hI hs
theorem outL (hI : ¬ IL pc) : ¬ IL (St b pc fl x8 x9 x10 x19 x20).pc := hI
theorem outR (hI : ¬ IR pc) : ¬ IR (St b pc fl x8 x9 x10 x19 x20).pc := hI
end

/-! ## Segment E: `cmp x19, #8; mvn w8, w21; b.lo T` against `mvn; cmp; b.lo T` -/

theorem seg_E {l r : Arm64.State} (h : Cut 0x21cb30#64 0x21cb30#64 l r) : SegOk l r := by
  obtain ⟨b, fl, x8, x9, x10, x19, x20, a, c, hb, rfl, rfl⟩ := h
  intro l' run
  have hs := hb.live
  have w := walk run Seg.start (sL9 _ rfl hs)
  simp only [St_advancePC, St_setFl, St_rg19, BitVec.reduceAdd] at w
  have w := walk w (inL (by decide) hs) (sL10 _ rfl hs)
  simp only [St_advancePC, St_setR8, St_rg21, BitVec.reduceAdd] at w
  refine fwd Seg.start (sR9 _ rfl hs) ?_
  simp only [St_advancePC, St_setR8, St_rg21, BitVec.reduceAdd]
  refine fwd (inR (by decide) hs) (sR10 _ rfl hs) ?_
  simp only [St_advancePC, St_setFl, St_rg19, BitVec.reduceAdd]
  rcases walk_ite w (inL (by decide) hs) (sL11 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · simp only [St_setPC, St_pstate] at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) (inR (by decide) hs) (sR11 _ rfl hs) ?_
    simp only [St_setPC]
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩))
  · simp only [St_advancePC, St_pstate, BitVec.reduceAdd] at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) (inR (by decide) hs) (sR11 _ rfl hs) ?_
    simp only [St_advancePC, BitVec.reduceAdd]
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩)

end NoCompiler.Unzip.Code

