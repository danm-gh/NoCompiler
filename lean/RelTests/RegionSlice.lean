import NoCompiler.Rel.Composition.RegionSlice

/-! Slice checks over linked images: domain containment, word embedding, layouts with padding,
and the cases a check must reject (a modified word, a domain outside, a misplaced segment). -/

namespace RelTests.RegionSlice
open NoCompiler

/-- `nop; add x0, x0, #1` and `ret`: two linked ranges. -/
def head : Code := ⟨0x1000, #[0xd503201f#32, 0x91000400#32]⟩
def tail : Code := ⟨0x2000, #[0xd65f03c0#32]⟩
def headDom : Dom := [(0x1000, 8)]
def tailDom : Dom := [(0x2000, 4)]

/-- The containing image: both ranges and the padding between them, written as a layout. -/
def layout : List Slice.Segment := [.words head.words, .fill 1022 0#32, .words tail.words]
def linked : Code := ⟨0x1000, head.words ++ Array.replicate 1022 0#32 ++ tail.words⟩
theorem laidOut : linked = ⟨0x1000, Slice.flat layout⟩ := rfl
def linkedDom : Dom := [(0x1000, 8), (0x2000, 4)]

theorem headSlice : Slice linked linkedDom head headDom := Slice.ofSegments laidOut (by decide +kernel)
theorem tailSlice : Slice linked linkedDom tail tailDom :=
  Slice.ofSegments laidOut (by decide +kernel)

/-- A layout check never builds the concatenation: a padding of a million words. -/
def far : Code := ⟨0x1000, Slice.flat [.words head.words, .fill 1000000 0#32, .words tail.words]⟩
theorem farTail : Slice far [(0x1000, 8), (0x1000 + 4 * 1000002, 4)] ⟨0x1000 + 4 * 1000002, tail.words⟩
    [(0x1000 + 4 * 1000002, 4)] := Slice.ofSegments rfl (by decide +kernel)

/-- Proofs over a slice lift to the containing image (A64 and RV64). -/
example {P : Perm} {Q : Arm64.State → Prop} {s : Arm64.State}
    (run : A64.Exec head P headDom Q s) : A64.Reach linked P linkedDom Q s := headSlice.a64Exec run
example {P : Perm} {Q : State → Prop} {s : State}
    (run : Exec tail P tailDom Q s) : Reach linked P linkedDom Q s := tailSlice.rv64Exec run

/-! ### Rejected slices -/

/-- Adjacent ranges, with no padding: the direct check. -/
def adjacent : Code := ⟨0x1000, head.words ++ #[0xd65f03c0#32]⟩
def adjacentDom : Dom := [(0x1000, 12)]
theorem adjacentHead : Slice adjacent adjacentDom head headDom := Slice.ofCheck (by decide +kernel)
theorem adjacentTail : Slice adjacent adjacentDom ⟨0x1008, tail.words⟩ [(0x1008, 4)] :=
  Slice.ofCheck (by decide +kernel)

/-- One modified word in the containing image (`add x0, x0, #2`). -/
def modified : Code := ⟨0x1000, #[0xd503201f#32, 0x91000800#32, 0xd65f03c0#32]⟩
example : Slice.check modified adjacentDom head headDom = false := by decide +kernel
example : Slice.segments 0x1000 [.words #[0xd503201f#32, 0x91000800#32], .fill 1022 0#32, .words tail.words]
    linkedDom head headDom = false := by decide +kernel
example : ¬ modified.Binds head.entries := by decide +kernel
/-- The modified word is fetched where the slice has the original one. -/
example : modified.fetch 0x1004 ≠ head.fetch 0x1004 := by decide +kernel

/-- A slice domain reaching past the containing domain. -/
example : Slice.check adjacent headDom head [(0x1000, 12)] = false := by decide +kernel
example : Slice.segments 0x1000 layout linkedDom head [(0x1000, 12)] = false := by decide +kernel
/-- A slice placed at the wrong address in the layout. -/
example : Slice.segments 0x1000 layout linkedDom ⟨0x2004, tail.words⟩ [(0x2004, 4)] = false := by
  decide +kernel
/-- Shifting a slice by one word is caught by the embedding check (not only by the domain). -/
example : Slice.check adjacent [(0x1000, 0x2000)] ⟨0x1004, head.words⟩ [(0x1004, 4)] = false := by
  decide +kernel

/-- A generated ELF range is one range; proof domains often split it. Adjacent ranges cover it,
    a gap does not. -/
example : Dom.subB [(0x1000, 12)] [(0x1008, 4), (0x1000, 4), (0x1004, 4)] = true := by decide +kernel
example : Dom.subB [(0x1000, 12)] [(0x1000, 4), (0x1008, 4)] = false := by decide +kernel
example : Dom.subB [(0x1000, 12)] [(0x1000, 4), (0x1004, 7)] = false := by decide +kernel
/-- A range wrapping past `2^64` is covered from both ends. -/
example : Dom.subB [(0xfffffffffffffffc, 8)] [(0, 4), (0xfffffffffffffffc, 4)] = true := by decide +kernel

/-- ELF ranges: a generated sub-range's entries are covered by the containing range's. -/
example : (head.entries.all fun e => (head.entries ++ tail.entries).contains e) = true := by decide +kernel

end RelTests.RegionSlice
