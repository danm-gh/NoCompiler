import NoCompiler.Rel.Replacement.Context

/-!
The context table of a large program, checked segment by segment (docs/implementation/replacement-notes.md §5;
v4/oom-log.md, 2026-12-06 04:50).

`Ctx.ctxOk` over a list of pcs costs O(n²) kernel steps for n covered pcs (`okPt` searches the
list; an array literal is indexed in O(index)). Here the table is a search tree of segments
(`STree`), each a separate constant: a base, a length, a granule `g` (the instruction alignment),
the rows (`ITree`, indexed on the low bit: O(log n) per lookup) and the segment's own code
maps. Covered pcs, agreeing sets and code are looked up through the tree, so checking one
segment (`segOk`, one `decide`) never unfolds another segment's rows or code.
`rowsOk_of_segs` assembles `Ctx.RowsOk` from one theorem per segment (`STree.All`, proved by an
anonymous constructor) without evaluating anything over the whole program.

Nothing here depends on an ISA: the rows are of any type `ρ` decoded by `dec`, the code maps of a
segment are linked to the program's by the hypothesis `hcode` (an ISA's image layout).
-/
namespace NoCompiler.Rel.Replace
open NoCompiler.Shared NoCompiler.Core

/-- Values by index, split on the low bit at each level: a lookup is O(log n) kernel steps. -/
inductive ITree (α : Type) where
  | nil
  | leaf (a : α)
  | node (l r : ITree α)

def ITree.get {α : Type} : ITree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, i => if i == 0 then some a else none
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

variable {w : Nat} {L : IsaLowering w}

/-- One segment of the table: the covered pcs `base + g * i` for `i < n`, their rows, and the
    two programs' instructions there. -/
structure Seg (L : IsaLowering w) (ρ : Type) where
  base : BitVec w
  n : Nat
  rows : ITree ρ
  codeL : BitVec w → Option L.Instr
  codeR : BitVec w → Option L.Instr

namespace Seg
variable {ρ : Type}

/-- The index of `q` in the segment, if it is one of its pcs. -/
def idx (g : Nat) (s : Seg L ρ) (q : BitVec w) : Option Nat :=
  let off := (q - s.base).toNat
  if off % g == 0 && off / g < s.n then some (off / g) else none

theorem idx_some {g : Nat} {s : Seg L ρ} {q : BitVec w} {i : Nat} (h : s.idx g q = some i) :
    (q - s.base).toNat = g * i ∧ i < s.n := by
  unfold idx at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    cases h
    exact ⟨by have := Nat.div_add_mod (q - s.base).toNat g; omega, hc.2⟩
  · cases h
end Seg

/-- Segments as a search tree on their bases (O(log #segments) per lookup). Soundness does not
    depend on the order: `find` returns only a segment that holds `q`. -/
inductive STree (L : IsaLowering w) (ρ : Type) where
  | leaf
  | node (s : Seg L ρ) (l r : STree L ρ)

namespace STree
variable {ρ : Type}

def find (g : Nat) : STree L ρ → BitVec w → Option (Seg L ρ × Nat)
  | .leaf, _ => none
  | .node s l r, q =>
    match s.idx g q with
    | some i => some (s, i)
    | none => if q.toNat < s.base.toNat then l.find g q else r.find g q

/-- A property of every segment of the tree, as nested conjunctions (proved by one anonymous
    constructor of per-segment theorems; nothing is evaluated over the tree). -/
def All (P : Seg L ρ → Prop) : STree L ρ → Prop
  | .leaf => True
  | .node s l r => P s ∧ l.All P ∧ r.All P

theorem find_some {g : Nat} {P : Seg L ρ → Prop} :
    ∀ {t : STree L ρ}, t.All P → ∀ {q s i}, t.find g q = some (s, i) → P s ∧ s.idx g q = some i
  | .leaf, _, _, _, _, h => by cases h
  | .node s0 l r, ⟨h0, hl, hr⟩, q, s, i, h => by
    unfold find at h
    split at h
    · rename_i i' hi
      cases h
      exact ⟨h0, hi⟩
    · split at h
      · exact find_some hl h
      · exact find_some hr h
end STree

/-- A segmented table: the tree, the granule, the row decoding, and the agreeing set at pcs no
    segment covers (region entries, exits). -/
structure SegTable (L : IsaLowering w) (ρ : Type) where
  t : STree L ρ
  g : Nat
  dec : ρ → Ab L.R
  dflt : BitVec w → Ab L.R
  entry : BitVec w → Bool
  domL : BitVec w → Bool
  domR : BitVec w → Bool
  ret : BitVec w → Bool := fun _ => false
  out : Ab L.R := (fun _ => false, fun _ => false)
  jt : BitVec w → List (BitVec w) := fun _ => []
  ar : L.X → Nat := fun _ => 0

namespace SegTable
variable {ρ : Type} (T : SegTable L ρ)

/-- The row at `q`. -/
def row (q : BitVec w) : Option ρ :=
  match T.t.find T.g q with
  | some (s, i) => s.rows.get i
  | none => none

/-- The context certificate of the table: a pc is covered when it has a row. -/
def cert : Ctx.Cert L where
  cov q := (T.row q).isSome
  agr q := match T.row q with
    | some r => T.dec r
    | none => T.dflt q
  entry := T.entry
  domL := T.domL
  domR := T.domR
  ret := T.ret
  out := T.out
  jt := T.jt
  ar := T.ar

variable [DecidableEq L.Instr]

/-- **The check of one segment** (one `decide`): every pc of `s` with a row passes `rowOk`,
    with the segment's own code maps. -/
def segOk (regs : List L.R) (s : Seg L ρ) : Bool :=
  (List.range s.n).all fun i =>
    (s.rows.get i).isNone ||
      Ctx.rowOk T.cert s.codeL s.codeR regs (s.base + BitVec.ofNat w (T.g * i))

/-- The segment's code is the program's at the segment's pcs. -/
def CodeAgrees (codeL codeR : BitVec w → Option L.Instr) (s : Seg L ρ) : Prop :=
  ∀ i < s.n, codeL (s.base + BitVec.ofNat w (T.g * i)) = s.codeL (s.base + BitVec.ofNat w (T.g * i)) ∧
    codeR (s.base + BitVec.ofNat w (T.g * i)) = s.codeR (s.base + BitVec.ofNat w (T.g * i))

/-- Bool form of `CodeAgrees` (one `decide` per segment). -/
def codeOk (codeL codeR : BitVec w → Option L.Instr) (s : Seg L ρ) : Bool :=
  (List.range s.n).all fun i =>
    codeL (s.base + BitVec.ofNat w (T.g * i)) == s.codeL (s.base + BitVec.ofNat w (T.g * i)) &&
      codeR (s.base + BitVec.ofNat w (T.g * i)) == s.codeR (s.base + BitVec.ofNat w (T.g * i))

theorem codeAgrees_of {codeL codeR : BitVec w → Option L.Instr} {s : Seg L ρ}
    (h : T.codeOk codeL codeR s = true) : T.CodeAgrees codeL codeR s := by
  intro i hi
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this

omit [DecidableEq L.Instr] in
theorem rowOk_congr [DecidableEq L.Instr] {C : Ctx.Cert L} {cL cR cL' cR' : BitVec w → Option L.Instr}
    {regs : List L.R} {p : BitVec w} (hL : cL p = cL' p) (hR : cR p = cR' p) :
    Ctx.rowOk C cL cR regs p = Ctx.rowOk C cL' cR' regs p := by
  unfold Ctx.rowOk; rw [hL, hR]

/-- **Assembly.** Every segment checked (`segOk`) and its code the program's (`CodeAgrees`):
    `Ctx.RowsOk` for the table's certificate. `T.g * T.n` must fit in the word (`hfit`) so that
    the index of a pc names that pc. -/
theorem rowsOk_of_segs {codeL codeR : BitVec w → Option L.Instr} {regs : List L.R}
    (hfit : T.t.All fun s => T.g * s.n < 2 ^ w)
    (hseg : T.t.All fun s => T.segOk regs s = true)
    (hcode : T.t.All (T.CodeAgrees codeL codeR)) :
    Ctx.RowsOk T.cert codeL codeR regs := by
  intro p hp
  simp only [cert, Option.isSome_iff_exists] at hp
  obtain ⟨r, hr⟩ := hp
  unfold row at hr
  split at hr
  · rename_i s i hf
    have all3 : T.t.All fun s => (T.g * s.n < 2 ^ w ∧ T.segOk regs s = true) ∧
        T.CodeAgrees codeL codeR s := by
      clear hf
      revert hfit hseg hcode
      generalize T.t = t
      induction t with
      | leaf => intros; trivial
      | node s0 l r ihl ihr =>
        rintro ⟨f0, fl, fr⟩ ⟨s0', sl, sr⟩ ⟨c0, cl, cr⟩
        exact ⟨⟨⟨f0, s0'⟩, c0⟩, ihl fl sl cl, ihr fr sr cr⟩
    obtain ⟨⟨⟨hf0, hs⟩, hc⟩, hi⟩ := STree.find_some all3 hf
    obtain ⟨hoff, hin⟩ := Seg.idx_some hi
    have hpe : p = s.base + BitVec.ofNat w (T.g * i) := by
      have hlt : T.g * i < 2 ^ w :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hin)) hf0
      have e : p - s.base = BitVec.ofNat w (T.g * i) := by
        apply BitVec.eq_of_toNat_eq
        rw [hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [← e, BitVec.add_comm, BitVec.sub_add_cancel]
    have row := List.all_eq_true.mp hs i (List.mem_range.mpr hin)
    rw [hr] at row
    simp only [Option.isNone_some, Bool.false_or] at row
    obtain ⟨hcl, hcr⟩ := hc i hin
    rw [hpe, rowOk_congr hcl hcr]
    exact row
  · cases hr

/-- `rowsOk_of_segs` with the code agreement as one Bool per segment. -/
theorem rowsOk_of_segsB {codeL codeR : BitVec w → Option L.Instr} {regs : List L.R}
    (hfit : T.t.All fun s => T.g * s.n < 2 ^ w)
    (hseg : T.t.All fun s => T.segOk regs s = true ∧ T.codeOk codeL codeR s = true) :
    Ctx.RowsOk T.cert codeL codeR regs := by
  have split : ∀ t : STree L ρ, t.All (fun s => T.segOk regs s = true ∧ T.codeOk codeL codeR s = true) →
      t.All (fun s => T.segOk regs s = true) ∧ t.All (T.CodeAgrees codeL codeR) := by
    intro t
    induction t with
    | leaf => intro; exact ⟨trivial, trivial⟩
    | node s0 l r ihl ihr =>
      rintro ⟨⟨h1, h2⟩, hl, hr⟩
      exact ⟨⟨h1, (ihl hl).1, (ihr hr).1⟩, ⟨T.codeAgrees_of h2, (ihl hl).2, (ihr hr).2⟩⟩
  exact T.rowsOk_of_segs hfit (split _ hseg).1 (split _ hseg).2

end SegTable

end NoCompiler.Rel.Replace
