import NoCompiler.ISA.RV64.Mixed.Process

open NoCompiler
open NoCompiler.Rel.RV64Mixed

private def syscallImage : Image := ⟨0x2000, #[0x73, 0, 0, 0]⟩
private def permissions : Perm := ⟨[], [⟨0x3000, 1⟩]⟩
private def reader : NoCompiler.Rel.RV64Mixed.State :=
  { integer := ⟨fun r => if r = Reg.a7 then sysRead else if r = Reg.a1 then 0x3000
                 else if r = Reg.a2 then 1 else 4, 0x2000, fun _ => 0, [], none⟩
    fp := fun _ => 42 }

private theorem allowedRead : SysOk permissions reader.integer := by
  constructor
  · intro h
    exact False.elim ((by decide : sysRead ≠ sysWrite) h)
  · intro _ i hi
    have bound : i < 1 := hi
    have iz : i = 0 := by omega
    subst i
    refine ⟨⟨0x3000,1⟩,by simp [permissions], ?_⟩
    change (0 : Word).toNat < 1
    decide

private def dataRead : NoCompiler.State :=
  ((reader.integer.sysRet 1).setMem (writeBytes reader.integer.mem 0x3000 [0xa5])).emit
    (.read 4 [0xa5])

example : ProcessStep syscallImage permissions reader {reader with integer := dataRead} := by
  exact .syscall (by decide +kernel) rfl allowedRead
    (.readOk [0xa5] rfl (by decide) (by decide))

example : ProcessStep syscallImage permissions reader {reader with integer := reader.integer.sysRet (-4)} := by
  exact .syscall (by decide +kernel) rfl allowedRead (.readErr 4 rfl (by decide) (by decide))

example : dataRead.mem 0x3000 = 0xa5 ∧ dataRead.pc = 0x2004 ∧ dataRead.trace = [.read 4 [0xa5]] :=
  ⟨rfl,rfl,rfl⟩

private def exiting : NoCompiler.Rel.RV64Mixed.State :=
  {reader with integer := (reader.integer.setReg Reg.a7 sysExitGroup).setReg Reg.a0 7}
private def halted : NoCompiler.Rel.RV64Mixed.State :=
  {exiting with integer := (exiting.integer.halt 7).emit (.exit 7)}

example : ProcessStep syscallImage permissions exiting halted := by
  have access : SysOk permissions exiting.integer := by
    constructor
    · intro h
      exact False.elim ((by decide : sysExitGroup ≠ sysWrite) h)
    · intro h
      exact False.elim ((by decide : sysExitGroup ≠ sysRead) h)
  exact .syscall (by decide +kernel) rfl access (.exit (.inr rfl))

example : ¬ ProcessIn [(0x2000,4)] halted := by
  rintro ⟨_, live⟩
  change some (7 : Word) = none at live
  cases live

example : ¬ ∃ t, Step syscallImage permissions exiting t := by
  rintro ⟨t,h⟩
  exact h.notSyscall (by decide +kernel)
