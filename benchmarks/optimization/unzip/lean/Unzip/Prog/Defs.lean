import NoCompiler.Rel.ReplaceCtxA64
import NoCompiler.Rel.Replacement.Context.Seg

/-!
# The context table of unzip's `.text`: shared definitions

The generated modules (`gen/ctx.py`: `S*.lean` the segments, `Table.lean` the search trees,
`Check*.lean` one kernel check per segment) use these. A row is a bit mask of the registers that
may differ at its pc (bit `r`: `x<r>`; bit 31: the flags); everything else agrees.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Rel.Replace
open NoCompiler.A64.Lower (Slot)

abbrev L : IsaLowering 64 := NoCompiler.Rel.ReplaceCtxA64.L

instance : DecidableEq L.Instr := inferInstanceAs (DecidableEq Arm64.Instr)

/-- The agreeing set of a row: every slot but the masked general registers, every flag unless
    bit 31. -/
def dec (m : Nat) : Ab Slot :=
  (fun s => match s with
    | .gpr i => !m.testBit i.toNat
    | _ => true,
   fun _ => !m.testBit 31)

/-- x9 and x10. -/
def x9x10 : Nat := 2 ^ 9 + 2 ^ 10

/-- Declared targets of the dynamic jumps, as a search tree on the pc. -/
inductive JTree where
  | leaf
  | node (k : Word) (v : List Word) (l r : JTree)

def JTree.find : JTree → Word → List Word
  | .leaf, _ => []
  | .node k v l r, q => if q = k then v else if q.toNat < k.toNat then l.find q else r.find q

/-- Known values of the original's registers at a pc (`Ctx.Cert.kv`: an `adrp` page carried to
    the loads that use it), as a search tree on the pc. -/
inductive KTree where
  | leaf
  | node (k : Word) (v : List (Slot × Word)) (l r : KTree)

def KTree.find : KTree → Word → List (Slot × Word)
  | .leaf, _ => []
  | .node k v l r, q => if q = k then v else if q.toNat < k.toNat then l.find q else r.find q

/-- The domain: `.text` from `main` (the start-up stubs before it, `.init`, `.fini` and `.plt` are
    outside; a call there leaves the domain). -/
def inText (q : Word) : Bool := decide (0x21b404 ≤ q.toNat ∧ q.toNat < 0x233fe0)

def regs : List Slot :=
  (List.range 32).map (fun i => Slot.gpr (BitVec.ofNat 5 i)) ++
    [.sp, .scratch, .pairSecond, .addressTemp]

theorem regs_complete : ∀ r, r ∈ regs := by
  intro r
  cases r with
  | gpr i =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.isLt, by simp⟩)
  | _ => simp [regs]

end NoCompiler.Unzip.Prog
