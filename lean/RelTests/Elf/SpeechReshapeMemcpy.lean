import NoCompiler.Rel.Composition.ImageStep

namespace «SpeechReshapeMemcpy»
open NoCompiler
def word_0 : BitVec 32 := 0x44097#32
def word_1 : BitVec 32 := 0xd10080e7#32
def word_2 : BitVec 32 := 0x48513#32

def image : Code := ⟨0x78978#64, #[word_0, word_1, word_2]⟩
def domain : Dom := [(0x78978#64, 12)]

def entries : List (Word × BitVec 32) := [(0x78978#64, word_0), (0x7897c#64, word_1), (0x78980#64, word_2)]

abbrev binds (c : Code) : Prop := c.Binds entries

theorem imageBinds : binds image := by decide +kernel

theorem bound_0 {c : Code} (h : binds c) : c.fetch 0x78978#64 = some word_0 :=
  h.fetch (by decide +kernel)

theorem fetch_0 : image.fetch 0x78978#64 = some word_0 := bound_0 imageBinds

private theorem decoded_0 : (NoCompiler.decode word_0).isSome := by decide +kernel
def instruction_0 : Instr := (NoCompiler.decode word_0).get decoded_0
theorem decode_0 : NoCompiler.decode word_0 = some instruction_0 :=
  (Option.some_get decoded_0).symm

theorem step_0 {c : Code} {P : Perm} {D : Dom} {s t : State}
    (fetch : c.fetch 0x78978#64 = some word_0) (pc : s.pc = 0x78978#64)
    (inside : D.mem 0x78978#64) (live : s.exit = none)
    (allowed : InstrOk P instruction_0 s) (run : exec instruction_0 s = some t) :
    Reach c P D (· = t) s ∧ Rel.ImageStep.Preserves instruction_0 s t :=
  Rel.ImageStep.rv64 fetch decode_0 pc inside live allowed run

theorem bound_1 {c : Code} (h : binds c) : c.fetch 0x7897c#64 = some word_1 :=
  h.fetch (by decide +kernel)

theorem fetch_1 : image.fetch 0x7897c#64 = some word_1 := bound_1 imageBinds

private theorem decoded_1 : (NoCompiler.decode word_1).isSome := by decide +kernel
def instruction_1 : Instr := (NoCompiler.decode word_1).get decoded_1
theorem decode_1 : NoCompiler.decode word_1 = some instruction_1 :=
  (Option.some_get decoded_1).symm

theorem step_1 {c : Code} {P : Perm} {D : Dom} {s t : State}
    (fetch : c.fetch 0x7897c#64 = some word_1) (pc : s.pc = 0x7897c#64)
    (inside : D.mem 0x7897c#64) (live : s.exit = none)
    (allowed : InstrOk P instruction_1 s) (run : exec instruction_1 s = some t) :
    Reach c P D (· = t) s ∧ Rel.ImageStep.Preserves instruction_1 s t :=
  Rel.ImageStep.rv64 fetch decode_1 pc inside live allowed run

theorem bound_2 {c : Code} (h : binds c) : c.fetch 0x78980#64 = some word_2 :=
  h.fetch (by decide +kernel)

theorem fetch_2 : image.fetch 0x78980#64 = some word_2 := bound_2 imageBinds

private theorem decoded_2 : (NoCompiler.decode word_2).isSome := by decide +kernel
def instruction_2 : Instr := (NoCompiler.decode word_2).get decoded_2
theorem decode_2 : NoCompiler.decode word_2 = some instruction_2 :=
  (Option.some_get decoded_2).symm

theorem step_2 {c : Code} {P : Perm} {D : Dom} {s t : State}
    (fetch : c.fetch 0x78980#64 = some word_2) (pc : s.pc = 0x78980#64)
    (inside : D.mem 0x78980#64) (live : s.exit = none)
    (allowed : InstrOk P instruction_2 s) (run : exec instruction_2 s = some t) :
    Reach c P D (· = t) s ∧ Rel.ImageStep.Preserves instruction_2 s t :=
  Rel.ImageStep.rv64 fetch decode_2 pc inside live allowed run

structure PathConditions (c : Code) (P : Perm) (D : Dom) (s : Nat → NoCompiler.State) : Prop where
  fetch_78978 : c.fetch 0x78978#64 = some word_0
  pc_78978 : (s 0).pc = 0x78978#64
  domain_78978 : D.mem 0x78978#64
  live_78978 : (s 0).exit = none
  access_78978 : InstrOk P instruction_0 (s 0)
  run_78978 : exec instruction_0 (s 0) = some (s 1)
  fetch_7897c : c.fetch 0x7897c#64 = some word_1
  pc_7897c : (s 1).pc = 0x7897c#64
  domain_7897c : D.mem 0x7897c#64
  live_7897c : (s 1).exit = none
  access_7897c : InstrOk P instruction_1 (s 1)
  run_7897c : exec instruction_1 (s 1) = some (s 2)
  fetch_78980 : c.fetch 0x78980#64 = some word_2
  pc_78980 : (s 2).pc = 0x78980#64
  domain_78980 : D.mem 0x78980#64
  live_78980 : (s 2).exit = none
  access_78980 : InstrOk P instruction_2 (s 2)
  run_78980 : exec instruction_2 (s 2) = some (s 3)

private theorem pathStep_0 {c P D s} (h : PathConditions c P D s) :
    NoCompiler.Reach c P D (· = s 1) (s 0) := by
  exact (step_0 h.fetch_78978 h.pc_78978 h.domain_78978 h.live_78978 h.access_78978 h.run_78978).1

private theorem pathStep_1 {c P D s} (h : PathConditions c P D s) :
    NoCompiler.Reach c P D (· = s 2) (s 1) := by
  exact (step_1 h.fetch_7897c h.pc_7897c h.domain_7897c h.live_7897c h.access_7897c h.run_7897c).1

private theorem pathStep_2 {c P D s} (h : PathConditions c P D s) :
    NoCompiler.Reach c P D (· = s 3) (s 2) := by
  exact (step_2 h.fetch_78980 h.pc_78980 h.domain_78980 h.live_78980 h.access_78980 h.run_78980).1

theorem path {c P D s} (h : PathConditions c P D s) :
    NoCompiler.Reach c P D (· = s 3) (s 0) := by
  refine (pathStep_0 h).trans ?_
  rintro _ rfl
  refine (pathStep_1 h).trans ?_
  rintro _ rfl
  exact pathStep_2 h

end «SpeechReshapeMemcpy»
