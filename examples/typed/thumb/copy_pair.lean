-- Typed Thumb-2 Lean record for `copy_pair` in `fixtures/armv7em/kernels-cortex-m{4,7}.elf`.
open NoCompiler.Typed (Sig IExpr Constr)

def regVar : List (Reg4 × Typed.Var) :=
  [(14, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8), (10, 9), (11, 10), (13, 11)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)

def v (x : Typed.Var) : IExpr := ⟨0, [(1, x)]⟩

def bytes (x : Typed.Var) (n : Int) (m : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨v x, ⟨n, []⟩, m, false, []⟩⟩, []⟩

def sigCopy : Sig :=
  { params := [0, 1], inRegs := [(0, v 0), (1, v 1)],
    borrow := [bytes 0 8 .rw, bytes 1 8 .ro],
    pre := .and (.dvd 4 (v 0)) (.dvd 4 (v 1)) }

def fn_copy_pair : Fn where
  sig := sigCopy
  entry := 0x800000c#32
  offsets := [0, 4, 8, 10]
  regVar := regVar
  fresh := 12
  types :=
    [(0, { regs := kept ++ [(0, v 0), (1, v 1)], facts := [sigCopy.pre] }),
     (1, { regs := kept ++ [(0, v 0)], facts := [sigCopy.pre] }),
     (2, { regs := kept ++ [(0, v 0)], facts := [sigCopy.pre] })]
