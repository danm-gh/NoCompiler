import Unzip.Prog.Defs

/-! The known-value table's type (`Ctx.Cert.kv`, `Table.kvTree`). Kept out of `Defs`, which the
segments import. -/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Rel.Replace
open NoCompiler.A64.Lower (Slot)

/-- Known values of the original's registers at a pc (`Ctx.Cert.kv`: an `adrp` page carried to
    the loads that use it), as a search tree on the pc. -/
inductive KTree where
  | leaf
  | node (k : Word) (v : List (Slot × Word)) (l r : KTree)

def KTree.find : KTree → Word → List (Slot × Word)
  | .leaf, _ => []
  | .node k v l r, q => if q = k then v else if q.toNat < k.toNat then l.find q else r.find q

end NoCompiler.Unzip.Prog
