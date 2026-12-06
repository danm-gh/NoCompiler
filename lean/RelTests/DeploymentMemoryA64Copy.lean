import RelTests.DeploymentMemoryChecks

namespace NoCompiler.Deployment.Fixtures.Memory

open Arm64 NoCompiler.A64

set_option maxRecDepth 32000

private def armCopy (extra : Bool) : Code := if extra then armCopyR else armCopyL
private def armTmp (extra : Bool) : Arm64.Reg := .gpr (if extra then 3 else 2)
private def armSrc : AddrMode := .Offset (.gpr 1) 0
private def armDst : AddrMode := .Offset (.gpr 0) 0

private theorem armAdvance {c : Code} {D : Dom} {P : NoCompiler.Perm}
    {s t : Arm64.State} {i : Arm64.Instr}
    (inside : InD D s) (fetch : instrAt c s.pc = some i) (allowed : A64.InstrOk P i s)
    (effect : A64.exec i s = t) (live : t.status = .Running) :
    A64.Reach c P D (· = t) s := by
  rw [← effect] at live ⊢
  exact Core.Reach.one inside ⟨_,.exec inside.2 fetch allowed live⟩
    (fun _ h => step_det fetch allowed h)

private theorem armCopyExec (extra : Bool) (s : Arm64.State) (P : NoCompiler.Perm)
    (pc : s.pc = (armCopy extra).base) (live : s.status = .Running)
    (rd : P.canRead (xr s 1) 8) (wr : P.canWrite (xr s 0) 8)
    (mr : s.mem.canRead (xr s 1) 8 = true) (mw : s.mem.canWrite (xr s 0) 8 = true)
    (returns : ¬ (body (armCopy extra)).mem (xr s 30)) :
    A64.Exec (armCopy extra) P (body (armCopy extra))
      (fun t => A64.Rel.view t.mem =
        writeLE (A64.Rel.view s.mem) (xr s 0) (s.mem.read64 (xr s 1)).toNat 8) s := by
  let v := s.mem.read64 (xr s 1)
  let u := (s.writeReg64 (armTmp extra) v).advancePC
  let t := (u.setMem (s.mem.write64 (xr s 0) v)).advancePC
  have src : evalAddrMode s armSrc = (xr s 1,none) := by
    simp [armSrc, evalAddrMode, Arm64.State.readReg64, xr]
  have dst : evalAddrMode u armDst = (xr s 0,none) := by
    cases extra <;> simp [u, armDst, armTmp, evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.advancePC, xr, RegFile.read, RegFile.write]
  have value : u.readReg64 (armTmp extra) = v := by
    cases extra <;> simp [u, armTmp, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, RegFile.read, RegFile.write]
  have link : t.readReg64 (.gpr 30) = xr s 30 := by
    cases extra <;> simp [t, u, armTmp, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setMem, xr, RegFile.read, RegFile.write]
  have uPC : u.pc = (armCopy extra).base + 4 := congrArg (· + 4) pc
  have tPC : t.pc = (armCopy extra).base + 8 := by
    change u.pc + 4 = _
    rw [uPC, BitVec.add_assoc]
    rfl
  have lFetch : instrAt (armCopy extra) s.pc = some (.ldr .W64 .X64 false (armTmp extra) armSrc) := by
    rw [pc]
    cases extra <;> decide
  have sFetch : instrAt (armCopy extra) u.pc = some (.str .X64 (armTmp extra) armDst) := by
    rw [uPC]
    cases extra <;> decide
  have rFetch : instrAt (armCopy extra) t.pc = some (.ret (.gpr 30)) := by
    rw [tPC]
    cases extra <;> decide
  have d0 : (body (armCopy extra)).mem s.pc := by rw [pc]; cases extra <;> decide
  have d1 : (body (armCopy extra)).mem u.pc := by rw [uPC]; cases extra <;> decide
  have d2 : (body (armCopy extra)).mem t.pc := by rw [tPC]; cases extra <;> decide
  have r0 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = u) s := by
    apply armAdvance ⟨d0,live⟩ lFetch
    · change P.canRead (evalAddrMode s armSrc).1 8
      rwa [src]
    · rw [exec_ldr]
      simp only [execLdr, src]
      have h : checkAddrSPAligned s armSrc = true := rfl
      simp [h, mr, u, v, Arm64.State.writeReg, Memory.readSized]
    · exact live
  have r1 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = t) u := by
    apply armAdvance ⟨d1,live⟩ sFetch
    · change P.canWrite (evalAddrMode u armDst).1 8
      rwa [dst]
    · have ok : u.mem.canWrite (evalAddrMode u armDst).1 (MemWidth.X64.bytes) = true := by
        rw [dst]
        exact mw
      rw [exec_str_eq (by rfl) ok, dst, value]
      rfl
    · exact live
  have r2 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = t.setPC (xr s 30)) t :=
    armAdvance ⟨d2,live⟩ rFetch trivial (by rw [exec_ret, link]) live
  exact r0.trans fun _ e => e ▸ r1.trans fun _ e' => e' ▸ r2.trans fun _ e'' => e'' ▸
    .done ⟨fun inside => returns inside.1, A64.Rel.view_writeSized s.mem .X64 _ _⟩

private def armCopyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-copy-right.elf"
    else deployment_elf "aarch64-copy-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armCopyBound (extra : Bool) : codeCheck (armCopyElf extra) (armCopy extra) = true := by
  cases extra <;> decide +kernel

private def armCopyEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src dst link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armCopyElf extra) input choice
  let s := s.writeReg64 (.gpr 1) src
  let s := s.writeReg64 (.gpr 0) dst
  s.writeReg64 (.gpr 30) link

private def armCopyGrant (src dst : Word) : NoCompiler.Perm := ⟨[⟨src,8⟩], [⟨dst,8⟩]⟩

private theorem armCopyEffect (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (_legal : (LinuxA64.target testPolicy (armCopyElf extra)).legal input choice)
    (src dst link : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let s := armCopyEntry extra input choice src dst link
    Linux.GrantFits (armCopyElf extra) choice.toLayout (armCopyGrant src dst) →
    ¬ (body (armCopy extra)).mem link →
    ∀ t, A64.HwRun svc (body (armCopy extra)) s t → ¬ InD (body (armCopy extra)) t →
      A64.Rel.view t.mem =
        writeLE (A64.Rel.view s.mem) dst (read64 (A64.Rel.view s.mem) src).toNat 8 := by
  intro s fits ret t run final
  let P := armCopyGrant src dst
  have rd : P.canRead src 8 :=
    Shared.Perm.canRead_of_covers (r := ⟨src,8⟩) (by simp [P, armCopyGrant]) (by simp [Shared.Region.covers])
  have wr : P.canWrite dst 8 :=
    Shared.Perm.canWrite_of_covers (r := ⟨dst,8⟩) (by simp [P, armCopyGrant]) (by simp [Shared.Region.covers])
  have mapped : Mapped P s.mem :=
    LinuxA64.mapped (fun _ h => fits.pageReadable h) (fun _ h => fits.pageWritable h)
  have mr : s.mem.canRead src 8 = true :=
    canRead_of_bytes _ _ _ (fun i hi => mapped.1 _ (rd i hi))
  have mw : s.mem.canWrite dst 8 = true :=
    canWrite_of_bytes _ _ _ (fun i hi => mapped.2 _ (wr i hi))
  have atEntry : s.pc = (armCopy extra).base := by cases extra <;> rfl
  have hs : xr s 1 = src := rfl
  have hd : xr s 0 = dst := rfl
  have hl : xr s 30 = link := rfl
  have checked := armCopyExec extra s P atEntry rfl (hs ▸ rd) (hd ▸ wr)
      (hs ▸ mr) (hd ▸ mw) (hl ▸ ret)
  have codeProtected : Protected (armCopy extra) P := by
    intro x written inCode
    have good := codeCheck_exec (armCopyBound extra) inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fits.pageWritable written
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have result := A64.Exec.hw_final handler checked
    (LinuxA64.loaded (armCopyBound extra) input choice.toLayout) codeProtected run final
  have inputWord : read64 (A64.Rel.view s.mem) src = s.mem.read64 src := by
    unfold read64
    rw [A64.Rel.readLE_view8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simpa only [hs, hd, inputWord] using result

/-- Each AArch64 image uses its own mappings and addresses. If source bytes
match, all finished hardware runs write the same destination word and
preserve memory outside their respective destination windows. -/
theorem armCopyIndependent (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (legalL : (LinuxA64.target testPolicy (armCopyElf false)).legal inputL left)
    (legalR : (LinuxA64.target testPolicy (armCopyElf true)).legal inputR right)
    (srcL srcR dstL dstR linkL linkR : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let sL := armCopyEntry false inputL left srcL dstL linkL
    let sR := armCopyEntry true inputR right srcR dstR linkR
    Linux.GrantFits (armCopyElf false) left.toLayout (armCopyGrant srcL dstL) →
    Linux.GrantFits (armCopyElf true) right.toLayout (armCopyGrant srcR dstR) →
    ¬ (body armCopyL).mem linkL → ¬ (body armCopyR).mem linkR →
    BytesAgree (A64.Rel.view sL.mem) (A64.Rel.view sR.mem) srcL srcR 8 →
    ∀ l r, A64.HwRun svc (body armCopyL) sL l → A64.HwRun svc (body armCopyR) sR r →
      ¬ InD (body armCopyL) l → ¬ InD (body armCopyR) r →
      read64 (A64.Rel.view l.mem) dstL = read64 (A64.Rel.view r.mem) dstR ∧
      (∀ x, ¬ (Shared.Region.mk dstL 8).mem x → l.mem.read8 x = sL.mem.read8 x) ∧
      (∀ x, ¬ (Shared.Region.mk dstR 8).mem x → r.mem.read8 x = sR.mem.read8 x) := by
  intro sL sR fitsL fitsR retL retR same l r runL runR stopL stopR
  change read64 (A64.Rel.view l.mem) dstL = read64 (A64.Rel.view r.mem) dstR ∧
    (∀ x, ¬ (Shared.Region.mk dstL 8).mem x → A64.Rel.view l.mem x = A64.Rel.view sL.mem x) ∧
    (∀ x, ¬ (Shared.Region.mk dstR 8).mem x → A64.Rel.view r.mem x = A64.Rel.view sR.mem x)
  rw [armCopyEffect false inputL left legalL srcL dstL linkL handler fitsL retL l runL stopL,
    armCopyEffect true inputR right legalR srcR dstR linkR handler fitsR retR r runR stopR]
  exact same.copy64

end NoCompiler.Deployment.Fixtures.Memory
