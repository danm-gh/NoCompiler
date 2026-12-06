import NoCompiler.Rel.Replacement.Mixed.Sys
import NoCompiler.Rel.Replacement.Mixed.Miss

/-!
Generic pieces for generated L4 instances (`nocompiler-rel l4`, docs/implementation/replacement-notes.md §17).

`segCovers`: a Bool check that the segment `s` of a segment list is the one `Elf.segmentAt` finds
for every address of `[lo, hi)`: `s` is in the list, its pages contain the range, and every
segment after it (found first, `segmentAt` searches the reversed list) has pages disjoint from the
range. `segmentAt_of_covers` is its soundness.
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Deployment

/-- Field-wise equality of segments. -/
def segEq (t s : Segment) : Bool :=
  t.address == s.address && t.fileOffset == s.fileOffset && t.fileSize == s.fileSize &&
    t.memorySize == s.memorySize && t.flags == s.flags

theorem segEq_eq {t s : Segment} (h : segEq t s = true) : t = s := by
  cases t; cases s
  simp only [segEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  subst h1 h2 h3 h4 h5; rfl

/-- `s` occurs in `segs`, its pages contain `[lo, hi)`, and the segments after it miss it. -/
def segCovers (page : PageRules) (s : Segment) (lo hi : Nat) : List Segment → Bool
  | [] => false
  | t :: rest =>
    (segEq t s && decide (s.pageStart page ≤ lo ∧ hi ≤ s.pageEnd page) &&
        rest.all fun u => decide (u.pageEnd page ≤ lo ∨ hi ≤ u.pageStart page)) ||
      segCovers page s lo hi rest

theorem find_reverse_covers {page : PageRules} {s : Segment} {lo hi x : Nat}
    (hx : lo ≤ x ∧ x < hi) : ∀ {segs : List Segment}, segCovers page s lo hi segs = true →
    segs.reverse.find? (fun t => t.pagesContain page x) = some s
  | [], h => by simp [segCovers] at h
  | t :: rest, h => by
    simp only [segCovers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    rw [List.reverse_cons, List.find?_append]
    rcases h with ⟨⟨he, hc⟩, hr⟩ | h
    · cases segEq_eq he
      have hnone : rest.reverse.find? (fun t => t.pagesContain page x) = none := by
        rw [List.find?_eq_none]
        intro u hu
        have := hr u (List.mem_reverse.mp hu)
        simp only [Segment.pagesContain, decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not]
        omega
      rw [hnone]
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      have : s.pagesContain page x = true := by
        simp only [Segment.pagesContain, decide_eq_true_eq]; omega
      rw [this]
    · rw [find_reverse_covers hx h]; rfl

/-- **Soundness of `segCovers`.** -/
theorem segmentAt_of_covers {elf : Elf} {s : Segment} {lo hi : Nat}
    (h : segCovers elf.page s lo hi elf.segments = true) (x : Word) (h1 : lo ≤ x.toNat)
    (h2 : x.toNat < hi) : elf.segmentAt x = some s :=
  find_reverse_covers ⟨h1, h2⟩ h

end NoCompiler.Rel.ReplaceMixed
