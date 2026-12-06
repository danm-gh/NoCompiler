import RelTests.DeploymentMemoryChecks

namespace NoCompiler.Deployment.Fixtures.Memory

private def rvCopy (extra : Bool) : Code := if extra then rvCopyR else rvCopyL
private def temporary (extra : Bool) : Reg := if extra then 13 else 12

private theorem reachTo {c : Code} {P : Perm} {D : Dom} {s t : State} {i : Instr}
    (inside : D.mem s.pc) (live : s.exit = none) (fetch : c.instr s.pc = some i)
    (access : InstrOk P i s) (effect : exec i s = some t) :
    Reach c P D (· = t) s := by
  apply Reach.exec_step inside live fetch access
  rw [effect, Reach.opt_some]
  exact .done rfl

private theorem rvCopyExec (extra : Bool) (s : State) (P : Perm)
    (pc : s.pc = (rvCopy extra).base) (live : s.exit = none)
    (srcAligned : aligned (s.reg Reg.a1) 8) (dstAligned : aligned (s.reg Reg.a0) 8)
    (rd : P.canRead (s.reg Reg.a1) 8) (wr : P.canWrite (s.reg Reg.a0) 8)
    (linkAligned : aligned (s.reg Reg.ra) 4)
    (returns : ¬ (body (rvCopy extra)).mem (s.reg Reg.ra)) :
    Exec (rvCopy extra) P (body (rvCopy extra))
      (fun t => t.mem = writeLE s.mem (s.reg Reg.a0) (read64 s.mem (s.reg Reg.a1)).toNat 8) s := by
  let v := read64 s.mem (s.reg Reg.a1)
  let u := (s.setReg (temporary extra) v).setPc ((rvCopy extra).base + 4)
  let t := (u.setMem (writeLE s.mem (s.reg Reg.a0) v.toNat 8)).setPc ((rvCopy extra).base + 8)
  have uLive : u.exit = none := by cases extra <;> exact live
  have tLive : t.exit = none := uLive
  have dst : u.reg Reg.a0 = s.reg Reg.a0 := by
    cases extra <;> simp [u, temporary, State.reg, State.setReg, State.setPc, State.upd, Reg.a0]
  have value : u.reg (temporary extra) = v := by
    cases extra <;> simp [u, temporary, State.reg, State.setReg, State.setPc, State.upd]
  have link : t.reg Reg.ra = s.reg Reg.ra := by
    cases extra <;> simp [t, u, temporary, State.reg, State.setReg, State.setPc, State.setMem,
      State.upd, Reg.ra]
  have srcEA : ea s Reg.a1 0 = s.reg Reg.a1 := by simp [ea]
  have dstEA : ea u Reg.a0 0 = s.reg Reg.a0 := by simp [ea, dst]
  have loadFetch : (rvCopy extra).instr s.pc = some (.load .ld (temporary extra) Reg.a1 0) := by
    rw [pc]
    cases extra <;> decide
  have storeFetch : (rvCopy extra).instr u.pc = some (.store .sd Reg.a0 (temporary extra) 0) := by
    change (rvCopy extra).instr ((rvCopy extra).base + 4) = _
    cases extra <;> decide
  have retFetch : (rvCopy extra).instr t.pc = some (.jalr 0 Reg.ra 0) := by
    change (rvCopy extra).instr ((rvCopy extra).base + 8) = _
    cases extra <;> decide
  have d0 : (body (rvCopy extra)).mem s.pc := by rw [pc]; cases extra <;> decide
  have d1 : (body (rvCopy extra)).mem u.pc := by
    change (body (rvCopy extra)).mem ((rvCopy extra).base + 4)
    cases extra <;> decide
  have d2 : (body (rvCopy extra)).mem t.pc := by
    change (body (rvCopy extra)).mem ((rvCopy extra).base + 8)
    cases extra <;> decide
  have r0 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = u) s := by
    apply reachTo d0 live loadFetch
    · change P.canRead (ea s Reg.a1 0) 8
      rwa [srcEA]
    · change aligned (s.reg Reg.a1) LdOp.ld.width at srcAligned
      simp only [exec]
      rw [srcEA, ite_eq_left srcAligned, pc]
      rfl
  have r1 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = t) u := by
    apply reachTo d1 uLive storeFetch
    · change P.canWrite (ea u Reg.a0 0) 8
      rwa [dstEA]
    · change aligned (s.reg Reg.a0) StOp.sd.width at dstAligned
      simp only [exec]
      rw [dstEA, ite_eq_left dstAligned, value]
      have next : u.pc + 4 = (rvCopy extra).base + 8 := by
        change (rvCopy extra).base + 4 + 4 = _
        rw [BitVec.add_assoc]
        rfl
      rw [next]
      cases extra <;> rfl
  have r2 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = t.setPc (s.reg Reg.ra)) t := by
    apply reachTo d2 tLive retFetch trivial
    simp only [exec, State.setReg, ↓reduceIte, jumpTo, link]
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
    rw [Rel.and_not_one_of_aligned linkAligned, ite_eq_left linkAligned]
  exact r0.trans fun _ h => h ▸ r1.trans fun _ h' => h' ▸
    r2.trans fun _ h'' => h'' ▸ .done ⟨.inl returns, rfl⟩

section
set_option maxRecDepth 32000

private def rvCopyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-copy-right.elf"
    else deployment_elf "rv64-copy-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvCopyBound (extra : Bool) : codeCheck (rvCopyElf extra) (rvCopy extra) = true := by
  cases extra <;> decide +kernel

private def rvCopyGrant (_ : Linux.Input) (s : State) : Perm :=
  ⟨[⟨s.reg Reg.a1,8⟩], [⟨s.reg Reg.a0,8⟩]⟩

private theorem rvCopyEffect (extra : Bool) (input : Linux.Input) (choice : LinuxRV64.Choice)
    (legal : (LinuxRV64.target testPolicy (rvCopyElf extra)).legal input choice) :
    let s := LinuxRV64.initial (rvCopyElf extra) input choice
    Linux.GrantFits (rvCopyElf extra) choice.toLayout (rvCopyGrant input s) →
    aligned (s.reg Reg.a1) 8 → aligned (s.reg Reg.a0) 8 →
    aligned (s.reg Reg.ra) 4 → ¬ (body (rvCopy extra)).mem (s.reg Reg.ra) →
    ∀ t, HwRun (body (rvCopy extra)) s t → Final (body (rvCopy extra)) t →
      t.mem = writeLE s.mem (s.reg Reg.a0) (read64 s.mem (s.reg Reg.a1)).toNat 8 := by
  intro s fits ha hb hra ret t run final
  have rd : (rvCopyGrant input s).canRead (s.reg Reg.a1) 8 :=
    Shared.Perm.canRead_of_covers (r := ⟨s.reg Reg.a1,8⟩) (by simp [rvCopyGrant]) (by simp [Shared.Region.covers])
  have wr : (rvCopyGrant input s).canWrite (s.reg Reg.a0) 8 :=
    Shared.Perm.canWrite_of_covers (r := ⟨s.reg Reg.a0,8⟩) (by simp [rvCopyGrant]) (by simp [Shared.Region.covers])
  have atEntry : s.pc = (rvCopy extra).base := by cases extra <;> rfl
  have checked := rvCopyExec extra s (rvCopyGrant input s) atEntry rfl ha hb rd wr hra ret
  have codeLoaded := codeCheck_loaded (rvCopyBound extra) (Linux.initialBacking input choice.toLayout)
  have execPage : ∀ x, (rvCopy extra).mem x → (LinuxRV64.pages (rvCopyElf extra) choice).exec x := by
    intro x hx
    have good := codeCheck_exec (rvCopyBound extra) hx
    simp only [Elf.execByte, Bool.and_eq_true] at good
    simp [LinuxRV64.pages, Linux.pageExec, good.1]
  exact checked.hw_final codeLoaded
    (RV64.Pages.protect execPage ⟨fun _ rd => fits.pageReadable rd, fun _ wr => fits.pageWritable wr⟩)
    run final

/-- Copy one word between independent source and destination addresses in two
real ELF images. Page and alignment hypotheses are local to each execution. -/
theorem rvCopyIndependent (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (legalL : (LinuxRV64.target testPolicy (rvCopyElf false)).legal inputL left)
    (legalR : (LinuxRV64.target testPolicy (rvCopyElf true)).legal inputR right) :
    let sL := LinuxRV64.initial (rvCopyElf false) inputL left
    let sR := LinuxRV64.initial (rvCopyElf true) inputR right
    Linux.GrantFits (rvCopyElf false) left.toLayout (rvCopyGrant inputL sL) →
    Linux.GrantFits (rvCopyElf true) right.toLayout (rvCopyGrant inputR sR) →
    aligned (sL.reg Reg.a1) 8 → aligned (sL.reg Reg.a0) 8 →
    aligned (sR.reg Reg.a1) 8 → aligned (sR.reg Reg.a0) 8 →
    aligned (sL.reg Reg.ra) 4 → aligned (sR.reg Reg.ra) 4 →
    ¬ (body rvCopyL).mem (sL.reg Reg.ra) → ¬ (body rvCopyR).mem (sR.reg Reg.ra) →
    BytesAgree sL.mem sR.mem (sL.reg Reg.a1) (sR.reg Reg.a1) 8 →
    ∀ l r, HwRun (body rvCopyL) sL l → HwRun (body rvCopyR) sR r →
      Final (body rvCopyL) l → Final (body rvCopyR) r →
      read64 l.mem (sL.reg Reg.a0) = read64 r.mem (sR.reg Reg.a0) ∧
      (∀ x, ¬ (Shared.Region.mk (sL.reg Reg.a0) 8).mem x → l.mem x = sL.mem x) ∧
      (∀ x, ¬ (Shared.Region.mk (sR.reg Reg.a0) 8).mem x → r.mem x = sR.mem x) := by
  intro sL sR fitsL fitsR rdL wrL rdR wrR linkL linkR retL retR same l r runL runR finalL finalR
  rw [rvCopyEffect false inputL left legalL fitsL rdL wrL linkL retL l runL finalL,
      rvCopyEffect true inputR right legalR fitsR rdR wrR linkR retR r runR finalR]
  exact same.copy64

end

end NoCompiler.Deployment.Fixtures.Memory
