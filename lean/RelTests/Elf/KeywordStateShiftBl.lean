import NoCompiler.Rel.Composition.ImageStep

namespace «KeywordStateShiftBl»
open NoCompiler
open NoCompiler.A64
def word_0 : BitVec 32 := 0x940186c1#32

def image : Code := ⟨0x25444c#64, #[word_0]⟩
def domain : Dom := [(0x25444c#64, 4)]

def entries : List (Word × BitVec 32) := [(0x25444c#64, word_0)]

abbrev binds (c : Code) : Prop := c.Binds entries

theorem imageBinds : binds image := by decide +kernel

theorem bound_0 {c : Code} (h : binds c) : c.fetch 0x25444c#64 = some word_0 :=
  h.fetch (by decide +kernel)

theorem fetch_0 : image.fetch 0x25444c#64 = some word_0 := bound_0 imageBinds

private theorem decoded_0 : (decodeAll word_0).isSome := by decide +kernel
def instruction_0 : Arm64.Instr ⊕ Ext.Instr := (decodeAll word_0).get decoded_0
theorem decode_0 : decodeAll word_0 = some instruction_0 :=
  (Option.some_get decoded_0).symm

theorem step_0 {c : Code} {P : Perm} {D : Dom} {s : Arm64.State}
    (fetch : c.fetch 0x25444c#64 = some word_0) (pc : s.pc = 0x25444c#64)
    (inside : D.mem 0x25444c#64) (live : s.status = .Running)
    (allowed : A64.Rel.ImageStep.ok P instruction_0 s)
    (next : (A64.Rel.ImageStep.run instruction_0 s).status = .Running) :
    A64.Reach c P D (· = A64.Rel.ImageStep.run instruction_0 s) s ∧
      A64.Rel.ImageStep.Preserves instruction_0 s (A64.Rel.ImageStep.run instruction_0 s) :=
  A64.Rel.ImageStep.aarch64 fetch decode_0 pc inside live allowed next

structure PathConditions (c : Code) (P : Perm) (D : Dom) (s : Nat → Arm64.State) : Prop where
  fetch_25444c : c.fetch 0x25444c#64 = some word_0
  pc_25444c : (s 0).pc = 0x25444c#64
  domain_25444c : D.mem 0x25444c#64
  live_25444c : (s 0).status = .Running
  access_25444c : A64.Rel.ImageStep.ok P instruction_0 (s 0)
  run_25444c : A64.Rel.ImageStep.run instruction_0 (s 0) = s 1
  finalLive : (s 1).status = .Running

private theorem pathStep_0 {c P D s} (h : PathConditions c P D s) :
    A64.Reach c P D (· = s 1) (s 0) := by
  have next : (A64.Rel.ImageStep.run instruction_0 (s 0)).status = .Running := h.run_25444c.symm ▸ h.finalLive
  exact h.run_25444c ▸ (step_0 h.fetch_25444c h.pc_25444c h.domain_25444c h.live_25444c h.access_25444c next).1

theorem path {c P D s} (h : PathConditions c P D s) :
    A64.Reach c P D (· = s 1) (s 0) := by
  exact pathStep_0 h

end «KeywordStateShiftBl»
