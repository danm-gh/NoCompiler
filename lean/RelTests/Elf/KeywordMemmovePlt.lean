import NoCompiler.Rel.Composition.ImageStep

namespace «KeywordMemmovePlt»
open NoCompiler
open NoCompiler.A64
def word_0 : BitVec 32 := 0xf0000130#32
def word_1 : BitVec 32 := 0xf9431611#32
def word_2 : BitVec 32 := 0x9118a210#32
def word_3 : BitVec 32 := 0xd61f0220#32

def image : Code := ⟨0x2b5f50#64, #[word_0, word_1, word_2, word_3]⟩
def domain : Dom := [(0x2b5f50#64, 16)]

def entries : List (Word × BitVec 32) := [(0x2b5f50#64, word_0), (0x2b5f54#64, word_1), (0x2b5f58#64, word_2), (0x2b5f5c#64, word_3)]

abbrev binds (c : Code) : Prop := c.Binds entries

theorem imageBinds : binds image := by decide +kernel

theorem bound_0 {c : Code} (h : binds c) : c.fetch 0x2b5f50#64 = some word_0 :=
  h.fetch (by decide +kernel)

theorem fetch_0 : image.fetch 0x2b5f50#64 = some word_0 := bound_0 imageBinds

private theorem decoded_0 : (decodeAll word_0).isSome := by decide +kernel
def instruction_0 : Arm64.Instr ⊕ Ext.Instr := (decodeAll word_0).get decoded_0
theorem decode_0 : decodeAll word_0 = some instruction_0 :=
  (Option.some_get decoded_0).symm

theorem step_0 {c : Code} {P : Perm} {D : Dom} {s : Arm64.State}
    (fetch : c.fetch 0x2b5f50#64 = some word_0) (pc : s.pc = 0x2b5f50#64)
    (inside : D.mem 0x2b5f50#64) (live : s.status = .Running)
    (allowed : A64.Rel.ImageStep.ok P instruction_0 s)
    (next : (A64.Rel.ImageStep.run instruction_0 s).status = .Running) :
    A64.Reach c P D (· = A64.Rel.ImageStep.run instruction_0 s) s ∧
      A64.Rel.ImageStep.Preserves instruction_0 s (A64.Rel.ImageStep.run instruction_0 s) :=
  A64.Rel.ImageStep.aarch64 fetch decode_0 pc inside live allowed next

theorem bound_1 {c : Code} (h : binds c) : c.fetch 0x2b5f54#64 = some word_1 :=
  h.fetch (by decide +kernel)

theorem fetch_1 : image.fetch 0x2b5f54#64 = some word_1 := bound_1 imageBinds

private theorem decoded_1 : (decodeAll word_1).isSome := by decide +kernel
def instruction_1 : Arm64.Instr ⊕ Ext.Instr := (decodeAll word_1).get decoded_1
theorem decode_1 : decodeAll word_1 = some instruction_1 :=
  (Option.some_get decoded_1).symm

theorem step_1 {c : Code} {P : Perm} {D : Dom} {s : Arm64.State}
    (fetch : c.fetch 0x2b5f54#64 = some word_1) (pc : s.pc = 0x2b5f54#64)
    (inside : D.mem 0x2b5f54#64) (live : s.status = .Running)
    (allowed : A64.Rel.ImageStep.ok P instruction_1 s)
    (next : (A64.Rel.ImageStep.run instruction_1 s).status = .Running) :
    A64.Reach c P D (· = A64.Rel.ImageStep.run instruction_1 s) s ∧
      A64.Rel.ImageStep.Preserves instruction_1 s (A64.Rel.ImageStep.run instruction_1 s) :=
  A64.Rel.ImageStep.aarch64 fetch decode_1 pc inside live allowed next

theorem bound_2 {c : Code} (h : binds c) : c.fetch 0x2b5f58#64 = some word_2 :=
  h.fetch (by decide +kernel)

theorem fetch_2 : image.fetch 0x2b5f58#64 = some word_2 := bound_2 imageBinds

private theorem decoded_2 : (decodeAll word_2).isSome := by decide +kernel
def instruction_2 : Arm64.Instr ⊕ Ext.Instr := (decodeAll word_2).get decoded_2
theorem decode_2 : decodeAll word_2 = some instruction_2 :=
  (Option.some_get decoded_2).symm

theorem step_2 {c : Code} {P : Perm} {D : Dom} {s : Arm64.State}
    (fetch : c.fetch 0x2b5f58#64 = some word_2) (pc : s.pc = 0x2b5f58#64)
    (inside : D.mem 0x2b5f58#64) (live : s.status = .Running)
    (allowed : A64.Rel.ImageStep.ok P instruction_2 s)
    (next : (A64.Rel.ImageStep.run instruction_2 s).status = .Running) :
    A64.Reach c P D (· = A64.Rel.ImageStep.run instruction_2 s) s ∧
      A64.Rel.ImageStep.Preserves instruction_2 s (A64.Rel.ImageStep.run instruction_2 s) :=
  A64.Rel.ImageStep.aarch64 fetch decode_2 pc inside live allowed next

theorem bound_3 {c : Code} (h : binds c) : c.fetch 0x2b5f5c#64 = some word_3 :=
  h.fetch (by decide +kernel)

theorem fetch_3 : image.fetch 0x2b5f5c#64 = some word_3 := bound_3 imageBinds

private theorem decoded_3 : (decodeAll word_3).isSome := by decide +kernel
def instruction_3 : Arm64.Instr ⊕ Ext.Instr := (decodeAll word_3).get decoded_3
theorem decode_3 : decodeAll word_3 = some instruction_3 :=
  (Option.some_get decoded_3).symm

theorem step_3 {c : Code} {P : Perm} {D : Dom} {s : Arm64.State}
    (fetch : c.fetch 0x2b5f5c#64 = some word_3) (pc : s.pc = 0x2b5f5c#64)
    (inside : D.mem 0x2b5f5c#64) (live : s.status = .Running)
    (allowed : A64.Rel.ImageStep.ok P instruction_3 s)
    (next : (A64.Rel.ImageStep.run instruction_3 s).status = .Running) :
    A64.Reach c P D (· = A64.Rel.ImageStep.run instruction_3 s) s ∧
      A64.Rel.ImageStep.Preserves instruction_3 s (A64.Rel.ImageStep.run instruction_3 s) :=
  A64.Rel.ImageStep.aarch64 fetch decode_3 pc inside live allowed next

structure PathConditions (c : Code) (P : Perm) (D : Dom) (s : Nat → Arm64.State) : Prop where
  fetch_2b5f50 : c.fetch 0x2b5f50#64 = some word_0
  pc_2b5f50 : (s 0).pc = 0x2b5f50#64
  domain_2b5f50 : D.mem 0x2b5f50#64
  live_2b5f50 : (s 0).status = .Running
  access_2b5f50 : A64.Rel.ImageStep.ok P instruction_0 (s 0)
  run_2b5f50 : A64.Rel.ImageStep.run instruction_0 (s 0) = s 1
  fetch_2b5f54 : c.fetch 0x2b5f54#64 = some word_1
  pc_2b5f54 : (s 1).pc = 0x2b5f54#64
  domain_2b5f54 : D.mem 0x2b5f54#64
  live_2b5f54 : (s 1).status = .Running
  access_2b5f54 : A64.Rel.ImageStep.ok P instruction_1 (s 1)
  run_2b5f54 : A64.Rel.ImageStep.run instruction_1 (s 1) = s 2
  fetch_2b5f58 : c.fetch 0x2b5f58#64 = some word_2
  pc_2b5f58 : (s 2).pc = 0x2b5f58#64
  domain_2b5f58 : D.mem 0x2b5f58#64
  live_2b5f58 : (s 2).status = .Running
  access_2b5f58 : A64.Rel.ImageStep.ok P instruction_2 (s 2)
  run_2b5f58 : A64.Rel.ImageStep.run instruction_2 (s 2) = s 3
  fetch_2b5f5c : c.fetch 0x2b5f5c#64 = some word_3
  pc_2b5f5c : (s 3).pc = 0x2b5f5c#64
  domain_2b5f5c : D.mem 0x2b5f5c#64
  live_2b5f5c : (s 3).status = .Running
  access_2b5f5c : A64.Rel.ImageStep.ok P instruction_3 (s 3)
  run_2b5f5c : A64.Rel.ImageStep.run instruction_3 (s 3) = s 4
  finalLive : (s 4).status = .Running

private theorem pathStep_0 {c P D s} (h : PathConditions c P D s) :
    A64.Reach c P D (· = s 1) (s 0) := by
  have next : (A64.Rel.ImageStep.run instruction_0 (s 0)).status = .Running := h.run_2b5f50.symm ▸ h.live_2b5f54
  exact h.run_2b5f50 ▸ (step_0 h.fetch_2b5f50 h.pc_2b5f50 h.domain_2b5f50 h.live_2b5f50 h.access_2b5f50 next).1

private theorem pathStep_1 {c P D s} (h : PathConditions c P D s) :
    A64.Reach c P D (· = s 2) (s 1) := by
  have next : (A64.Rel.ImageStep.run instruction_1 (s 1)).status = .Running := h.run_2b5f54.symm ▸ h.live_2b5f58
  exact h.run_2b5f54 ▸ (step_1 h.fetch_2b5f54 h.pc_2b5f54 h.domain_2b5f54 h.live_2b5f54 h.access_2b5f54 next).1

private theorem pathStep_2 {c P D s} (h : PathConditions c P D s) :
    A64.Reach c P D (· = s 3) (s 2) := by
  have next : (A64.Rel.ImageStep.run instruction_2 (s 2)).status = .Running := h.run_2b5f58.symm ▸ h.live_2b5f5c
  exact h.run_2b5f58 ▸ (step_2 h.fetch_2b5f58 h.pc_2b5f58 h.domain_2b5f58 h.live_2b5f58 h.access_2b5f58 next).1

private theorem pathStep_3 {c P D s} (h : PathConditions c P D s) :
    A64.Reach c P D (· = s 4) (s 3) := by
  have next : (A64.Rel.ImageStep.run instruction_3 (s 3)).status = .Running := h.run_2b5f5c.symm ▸ h.finalLive
  exact h.run_2b5f5c ▸ (step_3 h.fetch_2b5f5c h.pc_2b5f5c h.domain_2b5f5c h.live_2b5f5c h.access_2b5f5c next).1

theorem path {c P D s} (h : PathConditions c P D s) :
    A64.Reach c P D (· = s 4) (s 0) := by
  refine (pathStep_0 h).trans ?_
  rintro _ rfl
  refine (pathStep_1 h).trans ?_
  rintro _ rfl
  refine (pathStep_2 h).trans ?_
  rintro _ rfl
  exact pathStep_3 h

end «KeywordMemmovePlt»
