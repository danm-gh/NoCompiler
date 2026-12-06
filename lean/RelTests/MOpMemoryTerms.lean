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

#print axioms NoCompiler.Generic.Rel.loadTerm_sound
#print axioms NoCompiler.Generic.Rel.storeTerm_sound
