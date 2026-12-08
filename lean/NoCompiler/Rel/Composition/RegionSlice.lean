import NoCompiler.Rel.Composition
import NoCompiler.Rel.Composition.ImageStep

/-!
Proof regions checked against a smaller code image ("slice") and reused inside a containing
image. A slice needs two facts, both decided by the kernel without native code:

* its domain lies inside the containing domain (`Dom.subB`, interval containment), and
* every instruction word of the slice image is fetched unchanged from the containing image
  (`Code.Binds` of the slice's own `entries`), so the containing image *embeds* the slice.

The second check is the same `Binds` judgement that `nocompiler typed image-proof` emits for an
ELF address range: a slice generated from one ELF range embeds in every image that binds the
words of that range. Neither check names a PC, a word count or a benchmark shape.

Lifting needs only embedding (`Some w ↦ Some w`), not equal fetch everywhere: a run of the slice
only executes words the slice fetches, and the containing image decodes those identically.
-/

namespace NoCompiler

namespace Code

/-- The instruction words of `c` at their virtual addresses. -/
def entries (c : Code) : List (Word × BitVec 32) :=
  List.ofFn (n := c.words.size) fun i => (c.base + BitVec.ofNat 64 (4 * i.val), c.words[i])

/-- Whatever `c` fetches is one of its `entries`. -/
theorem mem_entries_of_fetch {c : Code} {p : Word} {w : BitVec 32} (h : c.fetch p = some w) :
    (p, w) ∈ c.entries := by
  unfold fetch at h
  simp only at h
  split at h
  · rename_i align
    obtain ⟨inBound, hw⟩ := Array.getElem?_eq_some_iff.1 h
    refine List.mem_ofFn.2 ⟨⟨(p - c.base).toNat / 4, inBound⟩, ?_⟩
    have four : 4 * ((p - c.base).toNat / 4) = (p - c.base).toNat := by omega
    simp only [four, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm c.base,
      BitVec.sub_add_cancel]
    exact congrArg _ hw
  · cases h

/-- `small`'s words are fetched unchanged from `large` at every address of `D`. -/
def Embeds (small large : Code) (D : Dom) : Prop :=
  ∀ p, D.mem p → ∀ w, small.fetch p = some w → large.fetch p = some w

/-- Binding a slice's own entries is embedding, on any domain. -/
theorem Binds.embeds {small large : Code} (h : large.Binds small.entries) (D : Dom) :
    small.Embeds large D :=
  fun _ _ _ fetched => h.fetch (mem_entries_of_fetch fetched)

/-- A sub-list of bound entries is bound (an ELF range inside a larger generated range). -/
theorem Binds.sub {c : Code} {small large : List (Word × BitVec 32)}
    (cover : small.all (fun e => large.contains e) = true) (h : c.Binds large) :
    c.Binds small := by
  unfold Binds at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro e he
  exact h e (List.elem_iff.1 (List.all_eq_true.1 cover e he))

theorem Embeds.mono {small large : Code} {D E : Dom} (h : small.Embeds large E) (sub : D.sub E) :
    small.Embeds large D :=
  fun p hp => h p (sub p hp)

end Code

/-- `n` bytes from `b` are covered by the ranges of `E`: greedily, from the first range holding
    `b` to its end, at most `fuel` ranges. Adjacent ranges cover a range that spans them. -/
def Dom.coverB (E : Dom) : Nat → Word → Nat → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => false
  | fuel + 1, b, n + 1 => E.any fun q =>
      decide ((b - q.1).toNat < q.2) &&
        let k := min (n + 1) (q.2 - (b - q.1).toNat)
        Dom.coverB E fuel (b + BitVec.ofNat 64 k) (n + 1 - k)

/-- Every range of `D` is covered by the ranges of `E`. Kernel-decidable. -/
def Dom.subB (D E : Dom) : Bool := D.all fun r => E.coverB (E.length + 1) r.1 r.2

theorem Dom.mem_of_coverB {E : Dom} : ∀ {fuel : Nat} {b : Word} {n : Nat},
    E.coverB fuel b n = true → ∀ x : Word, (x - b).toNat < n → E.mem x
  | _, _, 0, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | 0, _, _ + 1, h, _, _ => by simp [coverB] at h
  | fuel + 1, b, n + 1, h, x, hx => by
    simp only [coverB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨q, hq, start, rest⟩ := h
    generalize hk : min (n + 1) (q.2 - (b - q.1).toNat) = k at rest
    by_cases near : (x - b).toNat < k
    · unfold Shared.Dom.mem
      refine List.any_eq_true.2 ⟨q, hq, decide_eq_true ?_⟩
      have split : x - q.1 = (x - b) + (b - q.1) := by bv_omega
      rw [split, BitVec.toNat_add]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · refine Dom.mem_of_coverB rest x ?_
      have kfit : k < 2 ^ 64 := by have := (x - b).isLt; omega
      have e : x - (b + BitVec.ofNat 64 k) = (x - b) - BitVec.ofNat 64 k := by bv_omega
      rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt kfit]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt kfit]
      omega

theorem Dom.sub_of_subB {D E : Dom} (h : D.subB E = true) : D.sub E := by
  intro x hx
  unfold Shared.Dom.mem at hx
  obtain ⟨r, hr, hxr⟩ := List.any_eq_true.1 hx
  exact Dom.mem_of_coverB (List.all_eq_true.1 h r hr) x (of_decide_eq_true hxr)

/-- A code image `part` with domain `partDom`, contained in `image` with domain `domain`. -/
structure Slice (image : Code) (domain : Dom) (part : Code) (partDom : Dom) : Prop where
  inside : partDom.sub domain
  embeds : part.Embeds image partDom

namespace Slice

/-- The decidable slice check: domain containment and the slice's words bound in `image`. -/
def check (image : Code) (domain : Dom) (part : Code) (partDom : Dom) : Bool :=
  partDom.subB domain && part.entries.all fun e => decide (image.fetch e.1 = some e.2)

theorem ofCheck {image part : Code} {domain partDom : Dom}
    (h : check image domain part partDom = true) : Slice image domain part partDom := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨Dom.sub_of_subB h.1, Code.Binds.embeds h.2 partDom⟩

/-- A slice from a binding proved elsewhere (e.g. a generated ELF range's `binds`). -/
theorem ofBinds {image part : Code} {domain partDom : Dom}
    (inside : partDom.sub domain) (h : image.Binds part.entries) : Slice image domain part partDom :=
  ⟨inside, h.embeds partDom⟩

theorem mono {image part : Code} {domain partDom D : Dom}
    (s : Slice image domain part partDom) (sub : D.sub partDom) : Slice image domain part D :=
  ⟨fun p hp => s.inside p (sub p hp), s.embeds.mono sub⟩

/-! ### Images laid out from segments

Linked proof images are concatenations of ELF ranges and padding. Deciding `check` on such an
image makes the kernel materialize the whole concatenation (`Array.append` pushes elementwise).
`segments` decides the same slice from the layout instead: it compares the slice's words with
its own segment and only adds up the sizes of the segments before it. -/

/-- A piece of a linked image: words of an ELF range, or `n` copies of a fill word. -/
inductive Segment where
  | words (ws : Array (BitVec 32))
  | fill (n : Nat) (w : BitVec 32)

def Segment.toArray : Segment → Array (BitVec 32)
  | .words ws => ws
  | .fill n w => Array.replicate n w

/-- The length, read without building a fill. -/
def Segment.size : Segment → Nat
  | .words ws => ws.size
  | .fill n _ => n

theorem Segment.size_toArray : ∀ g : Segment, g.toArray.size = g.size
  | .words _ => rfl
  | .fill n w => Array.size_replicate (n := n) (v := w)

/-- The left-nested concatenation `((s₀ ++ s₁) ++ s₂) ++ …`, as linked images are written. -/
def flat : List Segment → Array (BitVec 32)
  | [] => #[]
  | a :: rest => rest.foldl (fun acc g => acc ++ g.toArray) a.toArray

/-- Word offset of segment `k`. -/
def offsetOf (segs : List Segment) (k : Nat) : Nat :=
  ((segs.take k).map Segment.size).sum

private theorem foldl_keep (l : List Segment) (acc : Array (BitVec 32)) (j : Nat)
    (hj : j < acc.size) : (l.foldl (fun acc g => acc ++ g.toArray) acc)[j]? = acc[j]? := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by rw [Array.size_append]; omega), Array.getElem?_append_left hj]

private theorem foldl_segment (l : List Segment) (acc : Array (BitVec 32)) (k i : Nat)
    (hk : k < l.length) (hi : i < l[k].size) :
    (l.foldl (fun acc g => acc ++ g.toArray) acc)[acc.size + offsetOf l k + i]? = l[k].toArray[i]? := by
  induction l generalizing acc k with
  | nil => cases hk
  | cons b l ih =>
    cases k with
    | zero =>
      simp only [List.foldl_cons, offsetOf, List.take_zero, List.map_nil, List.sum_nil,
        Nat.add_zero, List.getElem_cons_zero] at hi ⊢
      rw [foldl_keep _ _ _ (by rw [Array.size_append, Segment.size_toArray]; omega),
        Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    | succ k =>
      simp only [List.foldl_cons, List.getElem_cons_succ] at hi ⊢
      have e : acc.size + offsetOf (b :: l) (k + 1) + i =
          (acc ++ b.toArray).size + offsetOf l k + i := by
        simp only [offsetOf, List.take_succ_cons, List.map_cons, List.sum_cons, Array.size_append,
          Segment.size_toArray]
        omega
      rw [e]
      exact ih _ k (by simpa using hk) hi

theorem flat_segment (segs : List Segment) (k i : Nat) (hk : k < segs.length)
    (hi : i < segs[k].size) : (flat segs)[offsetOf segs k + i]? = segs[k].toArray[i]? := by
  cases segs with
  | nil => cases hk
  | cons a rest =>
    have h := foldl_segment (a :: rest) #[] k i hk hi
    simp only [List.foldl_cons, Array.empty_append, Array.size_empty, Nat.zero_add] at h
    exact h

/-- The slice is segment `k` of the layout (a words segment), placed at its offset. -/
def segmentAt (base : Word) (segs : List Segment) (part : Code) (k : Nat) : Bool :=
  match segs[k]? with
  | some (.words ws) => decide (ws = part.words) &&
      decide (part.base = base + BitVec.ofNat 64 (4 * offsetOf segs k)) &&
      decide (4 * (offsetOf segs k + ws.size) ≤ 2 ^ 64)
  | _ => false

/-- Decide a slice of the image `⟨base, flat segs⟩` from its layout. -/
def segments (base : Word) (segs : List Segment) (domain : Dom) (part : Code)
    (partDom : Dom) : Bool :=
  partDom.subB domain && (List.range segs.length).any (segmentAt base segs part)

theorem embeds_of_segmentAt {base : Word} {segs : List Segment} {part : Code} {k : Nat}
    (h : segmentAt base segs part k = true) (D : Dom) : part.Embeds ⟨base, flat segs⟩ D := by
  intro p _ w fetched
  unfold segmentAt at h
  cases hs : segs[k]? with
  | none => rw [hs] at h; cases h
  | some g =>
    cases g with
    | fill n v => rw [hs] at h; cases h
    | words seg =>
    rw [hs] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨same, placed⟩, fit⟩ := h
    obtain ⟨hk, hseg⟩ := List.getElem?_eq_some_iff.1 hs
    have hmem := Code.mem_entries_of_fetch fetched
    obtain ⟨⟨i, hi⟩, hpw⟩ := List.mem_ofFn.1 hmem
    simp only [Prod.mk.injEq] at hpw
    obtain ⟨hp, hw⟩ := hpw
    subst hp hw
    have hi' : i < seg.size := by rw [same]; exact hi
    have off : (part.base + BitVec.ofNat 64 (4 * i) - base).toNat = 4 * (offsetOf segs k + i) := by
      rw [placed, show base + BitVec.ofNat 64 (4 * offsetOf segs k) + BitVec.ofNat 64 (4 * i) - base =
        BitVec.ofNat 64 (4 * (offsetOf segs k + i)) by
          rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel, ← BitVec.ofNat_add]
          congr 1; omega]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsz : i < segs[k].size := by rw [hseg]; exact hi'
    unfold Code.fetch
    simp only [off]
    rw [ite_eq_left (by omega), show 4 * (offsetOf segs k + i) / 4 = offsetOf segs k + i by omega,
      flat_segment segs k i hk hsz]
    simp only [hseg, Segment.toArray, same]
    rw [Array.getElem?_eq_getElem hi]
    rfl

theorem ofSegments {image part : Code} {domain partDom : Dom} {base : Word}
    {segs : List Segment} (layout : image = ⟨base, flat segs⟩)
    (h : segments base segs domain part partDom = true) : Slice image domain part partDom := by
  simp only [segments, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨inside, k, _, hk⟩ := h
  subst layout
  exact ⟨Dom.sub_of_subB inside, embeds_of_segmentAt hk partDom⟩

end Slice
end NoCompiler

namespace NoCompiler.A64

theorem Step.fetched {c : Code} {P : Perm} {s t : Arm64.State} (h : Step c P s t) :
    ∃ w, c.fetch s.pc = some w := by
  cases h with
  | exec _ hi _ _ | svc _ hi _ _ =>
    unfold instrAt at hi
    cases hf : c.fetch s.pc with
    | none => rw [hf] at hi; cases hi
    | some w => exact ⟨w, rfl⟩
  | ext _ hi _ _ =>
    unfold extAt at hi
    cases hf : c.fetch s.pc with
    | none => rw [hf] at hi; cases hi
    | some w => exact ⟨w, rfl⟩

/-- Inside an embedded slice, a step of the slice is a step of the containing image and back. -/
theorem Slice.step_iff {image part : Code} {domain partDom : Dom} {P : Perm} {s t : Arm64.State}
    (sl : NoCompiler.Slice image domain part partDom) (inside : partDom.mem s.pc) {w : BitVec 32}
    (fetched : part.fetch s.pc = some w) : Step part P s t ↔ Step image P s t :=
  have same := (sl.embeds _ inside w fetched).trans fetched.symm
  Rel.step_iff_of_same_decode (by unfold instrAt; rw [same]) (by unfold extAt; rw [same])

/-- Lift a slice's reachability proof into the containing image and domain. -/
theorem _root_.NoCompiler.Slice.a64Reach {image part : Code} {domain partDom : Dom} {P : Perm}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (sl : NoCompiler.Slice image domain part partDom) (run : Reach part P partDom Q s) :
    Reach image P domain Q s := by
  induction run with
  | done h => exact .done h
  | step here next _ ih =>
    obtain ⟨u, st⟩ := next
    obtain ⟨w, fw⟩ := st.fetched
    have same := fun v => A64.Slice.step_iff (P := P) (t := v) sl here.1 fw
    exact .step ⟨sl.inside _ here.1, here.2⟩ ⟨u, (same u).mp st⟩
      (fun v h => ih v ((same v).mpr h))

/-- A slice's `Exec` as reachability of its postcondition in the containing image. -/
theorem _root_.NoCompiler.Slice.a64Exec {image part : Code} {domain partDom : Dom} {P : Perm}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (sl : NoCompiler.Slice image domain part partDom) (run : Exec part P partDom Q s) :
    Reach image P domain Q s :=
  Core.Reach.mono (fun _ h => h.2) (sl.a64Reach run)

end NoCompiler.A64

namespace NoCompiler

theorem Step.fetched {c : Code} {P : Perm} {s t : State} (h : Step c P s t) :
    ∃ w, c.fetch s.pc = some w := by
  obtain ⟨_, hi, _, _⟩ := h.instrOk
  unfold Code.instr at hi
  cases hf : c.fetch s.pc with
  | none => rw [hf] at hi; cases hi
  | some w => exact ⟨w, rfl⟩

/-- RV64: lift a slice's reachability proof into the containing image and domain. -/
theorem Slice.rv64Reach {image part : Code} {domain partDom : Dom} {P : Perm}
    {Q : State → Prop} {s : State}
    (sl : Slice image domain part partDom) (run : Reach part P partDom Q s) :
    Reach image P domain Q s := by
  induction run with
  | done h => exact .done h
  | step here next _ ih =>
    obtain ⟨u, st⟩ := next
    obtain ⟨w, fw⟩ := st.fetched
    have same : ∀ v, Step part P _ v ↔ Step image P _ v := fun v =>
      Rel.step_iff_of_same_decode (by unfold Code.instr; rw [(sl.embeds _ here w fw).trans fw.symm])
    exact .step (sl.inside _ here) ⟨u, (same u).mp st⟩ (fun v h => ih v ((same v).mpr h))

/-- RV64: a slice's `Exec` as reachability of its postcondition in the containing image. -/
theorem Slice.rv64Exec {image part : Code} {domain partDom : Dom} {P : Perm}
    {Q : State → Prop} {s : State}
    (sl : Slice image domain part partDom) (run : Exec part P partDom Q s) :
    Reach image P domain Q s :=
  (sl.rv64Reach run).mono (fun _ h => h.2)

end NoCompiler
