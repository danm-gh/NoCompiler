import NoCompiler.Generic.Rel.Memory

open NoCompiler NoCompiler.Rel NoCompiler.Generic.Rel

private def endAddr : Word := 0xffffffffffffffff
private def mem64 (addr : Word) : Byte :=
  if addr = endAddr then 0x80 else if addr = 0 then 0x12 else 0
private def env : Env := { Env.zero with m := fun _ => mem64 }
private def resolveRead (op : LdOp) (mem addr : Tm) : Tm := nf (.ld op mem addr)
private def readTerm (bytes : Nat) (signed : Bool) : Option Word :=
  (loadTerm resolveRead ⟨bytes, 1, signed⟩ (.mvar 0) (.lit endAddr)).map (·.W env)

example : readTerm 2 false = some 0x1280 := by decide +kernel
example : readTerm 1 true = some 0xffffffffffffff80 := by decide +kernel
example : readTerm 3 false = none := by decide +kernel

private def stored := storeTerm ⟨2, 1, false⟩ (.mvar 0) (.lit endAddr) (.lit 0x3412)
example : (stored.M env) endAddr = 0x12 := by decide +kernel
example : (stored.M env) 0 = 0x34 := by decide +kernel
example : (stored.M env) 1 = 0 := by decide +kernel

-- The builder passes the chosen signed opcode and symbolic address to the resolver.
example : loadTerm (fun op _ addr => .ld op (.mvar 1) addr) ⟨1, 1, true⟩
    (.mvar 0) (.lit endAddr) = some (.ld .lb (.mvar 1) (.lit endAddr)) := rfl

private def mem32 (addr : BitVec 32) : Byte :=
  if addr = 0xfffffffe then 0x34 else if addr = 0xffffffff then 0x80 else 0
private def env32 : Env :=
  { Env.zero with
    m := fun _ a => if a.toNat < 2 ^ 32 then mem32 (a.truncate 32) else 0 }

private def edge : Tm := .lit 0xfffffffe

example : ((loadTerm resolveRead ⟨2, 2, true⟩ (.mvar 0) edge).map fun t =>
    (t.W env32).setWidth 32) = some (0xffff8034 : BitVec 32) := by decide +kernel

example : Shared.loadVal mem32 ⟨2, 2, true⟩ (0xfffffffe : BitVec 32) = 0xffff8034 :=
  by decide +kernel


private def lastStore := storeTerm ⟨2, 2, false⟩ (.mvar 0) edge (.lit 0x6102)

example : lastStore.M env32 0xfffffffe = 0x02 := by decide +kernel
example : lastStore.M env32 0xffffffff = 0x61 := by decide +kernel
example : lastStore.M env32 0 = 0 := by decide +kernel
example : lastStore.M env32 0x100000000 = 0 := by decide +kernel


example : alignedOffset 4 (.var 3) (.rop .add (.var 3) (.lit 0xfffffffffffffffc)) = true :=
  by decide +kernel
example : alignedOffset 4 (.var 3) (.rop .add (.var 3) (.lit 2)) = false :=
  by decide +kernel
example : alignedOffset 4 (.var 3) (.rop .add (.var 2) (.lit 4)) = false :=
  by decide +kernel

#print axioms NoCompiler.Generic.Rel.loadTerm_sound
#print axioms NoCompiler.Generic.Rel.storeTerm_sound
#print axioms NoCompiler.Generic.Rel.readLE_lowWidth
#print axioms NoCompiler.Generic.Rel.loadTerm_lowWidth
#print axioms NoCompiler.Generic.Rel.writeLE_lowWidth
#print axioms NoCompiler.Generic.Rel.storeTerm_lowWidth
#print axioms NoCompiler.Generic.Rel.storeTerm_outsideWidth
#print axioms NoCompiler.Generic.Rel.alignedOffset_mod
