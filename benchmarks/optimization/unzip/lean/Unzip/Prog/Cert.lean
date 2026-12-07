import Unzip.Prog.Table

/-!
# The context certificate of unzip's `.text`

`T` is the table (`gen/ctx.py`): rows (`tree`), the declared targets of the dynamic jumps
(`jtTree`), the declared exits (`exits`: returns into libc), and the region entries: crc32's
first instruction (the `cbz` whose target differs), the pc after `bl get_crc_table`, and the
bitfield moves whose destination may differ (`bfEntries`, one instruction each). At a pc
without a row x9 and x10 may differ (at a bitfield entry: what `bfMask` says). `cWL`/`cWR` are
the two programs' instructions in `.text`, read from the segments.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Rel.Replace

def T : SegTable L Nat where
  t := tree
  g := 4
  dec := dec
  dflt := fun q => dec ((bfMask.lookup q).getD x9x10)
  entry := fun q => q == 0x21cb0c#64 || q == 0x21cb30#64 || bfEntries.contains q
  domL := inText
  domR := inText
  ret := fun q => exits.contains q
  out := dec x9x10
  jt := jtTree.find
  ar := fun x => match x with | .running => 1 | .value _ => 1 | _ => 0

/-- The instruction of the original (`cWL`) and of the patched program (`cWR`) at a pc of `.text`
    from `main` on. -/
def cWL (p : Word) : Option Arm64.Instr :=
  match tree.find 4 p with
  | some (s, _) => s.codeL p
  | none => none

def cWR (p : Word) : Option Arm64.Instr :=
  match tree.find 4 p with
  | some (s, _) => s.codeR p
  | none => none

theorem All.leaf' {P : Seg L Nat → Prop} : (STree.leaf : STree L Nat).All P := trivial

theorem All.node' {P : Seg L Nat → Prop} {s : Seg L Nat} {l r : STree L Nat} (h : P s)
    (hl : l.All P) (hr : r.All P) : (STree.node s l r).All P := ⟨h, hl, hr⟩

theorem All.imp {P Q : Seg L Nat → Prop} (h : ∀ s, P s → Q s) :
    ∀ {t : STree L Nat}, t.All P → t.All Q
  | .leaf, _ => trivial
  | .node _ _ _, ⟨h0, hl, hr⟩ => ⟨h _ h0, All.imp h hl, All.imp h hr⟩

end NoCompiler.Unzip.Prog
