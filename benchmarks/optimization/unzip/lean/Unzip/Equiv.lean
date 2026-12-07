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

theorem innerD {l s : Arm64.State} (p : Word) (hp : s.pc = p) (hI : IL p)
    (hs : s.status = .Running) : Seg l IL s := Seg.inner (hp ▸ hI) hs
theorem innerDR {l s : Arm64.State} (p : Word) (hp : s.pc = p) (hI : IR p)
    (hs : s.status = .Running) : Seg l IR s := Seg.inner (hp ▸ hI) hs

/-- Normalize states to `St`. -/
macro "nrm" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [St_advancePC, St_setFl, St_setPC, St_setR8, St_setR9, St_setR10, St_setR19,
    St_setR20, St_rg8, St_rg9, St_rg10, St_rg19, St_rg20, St_rg0, St_rg21, St_mem, St_pstate,
    St_sp, BitVec.reduceAdd, BitVec.reduceSetWidth] $[$loc]?)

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

theorem seg_H8 {l r : Arm64.State} (h : Cut 0x21cb3c#64 0x21cb3c#64 l r) : SegOk l r := by
  obtain ⟨b, fl, x8, x9, x10, x19, x20, a, c, hb, rfl, rfl⟩ := h
  intro l' run
  have hs := hb.live
  have tb := hb.table
  obtain ⟨hr0, w⟩ := walk_if run Seg.start (sL12 _ rfl hs)
  nrm at w hr0
  have w := walk w (inL (by decide) hs) (sL13 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL14 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL15 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL16 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL17 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL18 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr1, w⟩ := walk_if w (inL (by decide) hs) (sL19 _ rfl hs)
  nrm at w hr1
  have w := walk w (inL (by decide) hs) (sL20 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL21 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL22 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL23 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr2, w⟩ := walk_if w (inL (by decide) hs) (sL24 _ rfl hs)
  nrm at w hr2
  have w := walk w (inL (by decide) hs) (sL25 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL26 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL27 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL28 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr3, w⟩ := walk_if w (inL (by decide) hs) (sL29 _ rfl hs)
  nrm at w hr3
  have w := walk w (inL (by decide) hs) (sL30 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL31 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL32 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL33 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr4, w⟩ := walk_if w (inL (by decide) hs) (sL34 _ rfl hs)
  nrm at w hr4
  have w := walk w (inL (by decide) hs) (sL35 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL36 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL37 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL38 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr5, w⟩ := walk_if w (inL (by decide) hs) (sL39 _ rfl hs)
  nrm at w hr5
  have w := walk w (inL (by decide) hs) (sL40 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL41 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL42 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL43 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr6, w⟩ := walk_if w (inL (by decide) hs) (sL44 _ rfl hs)
  nrm at w hr6
  have w := walk w (inL (by decide) hs) (sL45 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL46 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL47 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL48 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  obtain ⟨hr7, w⟩ := walk_if w (inL (by decide) hs) (sL49 _ rfl hs)
  nrm at w hr7
  have w := walk w (inL (by decide) hs) (sL50 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL51 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL52 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL53 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL54 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL55 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  have hr8 := canRead8 hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7
  refine fwd_if (by simpa using hr8) Seg.start (sR12 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR13 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR14 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR15 _ rfl hs) ?_
  nrm
  simp only [sw_sw, BitVec.add_zero] at w
  simp only [crc32x_eq, read64_bytes, crcBytes, List.foldl_cons, List.foldl_nil]
  rcases walk_ite w (inL (by decide) hs) (sL56 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · nrm at w hc
    have e := walk_end w (outL (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) (inR (by decide) hs) (sR16 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this) ?_
    exact .inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩)
  · nrm at w hc
    have w := walk w (inL (by decide) hs) (sL57 _ rfl hs)
    nrm at w
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) (inR (by decide) hs) (sR16 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩))

/-! ## Segment T: `cbz x19, D` on both sides -/

theorem seg_T {l r : Arm64.State} (h : Cut 0x21cbf4#64 0x21cb50#64 l r) : SegOk l r := by
  obtain ⟨b, fl, x8, x9, x10, x19, x20, a, c, hb, rfl, rfl⟩ := h
  intro l' run
  have hs := hb.live
  rcases walk_ite run Seg.start (sL58 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · nrm at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) Seg.start (sR17 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inr (.inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩))))
  · nrm at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) Seg.start (sR17 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩)))

/-! ## Segment H1: one byte through the table against one `crc32b` -/

theorem seg_H1 {l r : Arm64.State} (h : Cut 0x21cbf8#64 0x21cb54#64 l r) : SegOk l r := by
  obtain ⟨b, fl, x8, x9, x10, x19, x20, a, c, hb, rfl, rfl⟩ := h
  intro l' run
  have hs := hb.live
  have tb := hb.table
  obtain ⟨hr, w⟩ := walk_if run Seg.start (sL59 _ rfl hs)
  nrm at w hr
  have w := walk w (inL (by decide) hs) (sL60 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL61 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL62 _ rfl hs)
  nrm at w
  obtain ⟨-, w⟩ := walk_if w (inL (by decide) hs) (sL63 _ rfl hs)
  nrm at w
  have w := walk w (inL (by decide) hs) (sL64 _ rfl hs)
  nrm at w
  simp only [byte_step tb] at w
  refine fwd_if (by simpa using hr) Seg.start (sR18 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR19 _ rfl hs) ?_
  nrm
  refine fwd (inR (by decide) hs) (sR20 _ rfl hs) ?_
  nrm
  simp only [crc32b_eq, sw_sw8]
  rcases walk_ite w (inL (by decide) hs) (sL65 _ rfl hs) with ⟨hc, w⟩ | ⟨hc, w⟩
  · nrm at w hc
    have e := walk_end w (outL (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this)
    subst e
    refine fwd_pos (by simpa using hc) (inR (by decide) hs) (sR21 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide))
      (fun h => by have := (St_inj h).2.2.2.2.2.2; simp at this) ?_
    exact .inr (.inr (.inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩)))
  · nrm at w hc
    have e := walk_end w (outL (by decide)) (fun h => by have := (St_inj h).1; simp at this)
    subst e
    refine fwd_neg (by simpa using hc) (inR (by decide) hs) (sR21 _ rfl hs) ?_
    nrm
    refine fwd_end (outR (by decide)) (fun h => by have := (St_inj h).1; simp at this) ?_
    exact .inr (.inr (.inr (.inr (.inl ⟨b, _, _, _, _, _, _, _, _, hb, rfl, rfl⟩))))

/-! ## Segment D: the same epilogue on both sides (`mvn w0, w8`, reload, `ret`) -/

theorem seg_D {l r : Arm64.State} (h : Cut 0x21cc14#64 0x21cb64#64 l r) : SegOk l r := by
  obtain ⟨b, fl, x8, x9, x10, x19, x20, a, c, hb, rfl, rfl⟩ := h
  intro l' run
  have hs := hb.live
  have w := walk run Seg.start (sL66 _ rfl hs)
  obtain ⟨h1, h2, w⟩ := walk_if2 w (innerD 0x21cc18#64 (by simp) (by decide) hs)
    (sL67 _ (by simp) hs)
  obtain ⟨h3, h4, w⟩ := walk_if2 w (innerD 0x21cc1c#64 (by simp) (by decide) hs)
    (sL68 _ (by simp) hs)
  obtain ⟨h5, h6, w⟩ := walk_if2 w (innerD 0x21cc20#64 (by simp) (by decide) hs)
    (sL69 _ (by simp) hs)
  have w := walk w (innerD 0x21cc24#64 (by simp) (by decide) hs) (sL70 _ (by simp) hs)
  simp only [Arm64.State.spAligned, setR_sp, advancePC_sp, St_sp, setR_mem, advancePC_mem,
    St_mem] at h1 h2 h3 h4 h5 h6
  have hret := hb.ret
  have e := walk_end w (fun h => hret.1 (by simpa [rg] using h.1))
    (fun h => hret.1 (by have := congrArg (·.pc) h; simp [rg] at this; rw [this]; decide))
  subst e
  refine fwd Seg.start (sR22 _ rfl hs) ?_
  refine fwd_if2 (by simpa [Arm64.State.spAligned] using h1) (by simpa using h2)
    (innerDR 0x21cb68#64 (by simp) (by decide) hs) (sR23 _ (by simp) hs) ?_
  refine fwd_if2 (by simpa [Arm64.State.spAligned] using h3) (by simpa using h4)
    (innerDR 0x21cb6c#64 (by simp) (by decide) hs) (sR24 _ (by simp) hs) ?_
  refine fwd_if2 (by simpa [Arm64.State.spAligned] using h5) (by simpa using h6)
    (innerDR 0x21cb70#64 (by simp) (by decide) hs) (sR25 _ (by simp) hs) ?_
  refine fwd (innerDR 0x21cb74#64 (by simp) (by decide) hs) (sR26 _ (by simp) hs) ?_
  refine fwd_end (fun h => hret.2 (by simpa [rg] using h.1))
    (fun h => hret.2 (by have := congrArg (·.pc) h; simp [rg] at this; rw [this]; decide)) ?_
  refine .inr (.inr (.inr (.inr (.inr ⟨by simp [rg], by simp, by simp, by simp, ?_, ?_, ?_⟩))))
  · intro j h9 h10
    simp [St, rg, h9, h10]
  · simpa [rg] using hret.1
  · simpa [rg] using hret.2

end NoCompiler.Unzip.Code
