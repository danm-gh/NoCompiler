import NoCompiler.A64.Lower.AccessFlow

namespace NoCompiler.A64.Lower

open Shared Generic

inductive PairPhase
  | first
  | second
  | commit

private def pairTransfer (wr signed : Bool) (sz : Arm64.MemWidth) (addr : Arm64.AddrMode) :
    Transfer 64 Slot Opaque PairPhase where
  step q op :=
    let next x d p :=
      match op with
      | .load dst acc a =>
        if wr = false ∧ acc = accessSize sz signed ∧ a = x ∧ dst = d then some p else none
      | .store acc a _ =>
        if wr = true ∧ acc = accessSize sz ∧ a = x then some p else none
      | _ => none
    match q with
    | .first => next (address addr).1 .scratch .second
    | .second => next (pairNext sz addr) .pairSecond .commit
    | .commit =>
      match op with | .setReg .. | .setPc .. => some .commit | _ => none
  assume q _ _ := some q

private def pairHolds (s : Arm64.State) (wr : Bool) (sz : Arm64.MemWidth) (addr : Arm64.AddrMode)
    (q : PairPhase) (m : MState 64 Slot Arm64.State) : Prop :=
  match q with
  | .first => m = view s
  | .second =>
    if wr then ∃ v, m = view (s.setMem (s.mem.writeSized sz (A64.ea s addr) v))
    else ∃ v, m = (view s).setReg .scratch v
  | .commit => True

private theorem checkedPairSteps (s : Arm64.State) (P : Perm)
    (wr signed : Bool) (sz : Arm64.MemWidth) (addr : Arm64.AddrMode)
    (h1 : physicalPerm s.mem wr (A64.ea s addr) sz.bytes = true)
    (h2 : physicalPerm s.mem wr (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes = true)
    (hP1 : if wr then P.canWrite (A64.ea s addr) sz.bytes else P.canRead (A64.ea s addr) sz.bytes)
    (hP2 : if wr then P.canWrite (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes
           else P.canRead (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes) :
    Transfer.Sound (pairTransfer wr signed sz addr) sem P (pairHolds s wr sz addr) := by
  constructor
  · intro q q' op m hstep hm
    have ha : (address addr).1.eval (view s) = A64.ea s addr :=
      congrArg Prod.fst (eval_address s addr)
    cases q
    case first =>
      change m = view s at hm
      subst m
      cases op <;> simp only [pairTransfer] at hstep <;> try contradiction
      case load d a e =>
        split at hstep
        · rename_i hc
          obtain ⟨hwr, hacc, hea, hd⟩ := hc
          subst wr a e d
          cases hstep
          have hx := run_load_one s .scratch sz signed (address addr).1
          simp only [ha, show s.mem.canRead (A64.ea s addr) sz.bytes = true from h1, ↓reduceIte] at hx
          refine ⟨_, _, hx, ⟨_, rfl⟩, ?_⟩
          simpa [accessSize, Ev.allowedBy] using hP1
        · contradiction
      case store a e v =>
        split at hstep
        · rename_i hc
          obtain ⟨hwr, hacc, hea⟩ := hc
          subst wr a e
          cases hstep
          have hx := run_store_one s sz (address addr).1 v
          simp only [ha, show s.mem.canWrite (A64.ea s addr) sz.bytes = true from h1, ↓reduceIte] at hx
          refine ⟨_, _, hx, ⟨v.eval (view s), rfl⟩, ?_⟩
          simpa [accessSize, Ev.allowedBy] using hP1
        · contradiction
    case second =>
      cases op <;> simp only [pairTransfer] at hstep <;> try contradiction
      case load d a e =>
        split at hstep
        · rename_i hc
          obtain ⟨hwr, hacc, hea, hd⟩ := hc
          subst wr a e d
          cases hstep
          obtain ⟨x, rfl⟩ := hm
          have hx := run_load_second s sz signed addr x
          simp only [show s.mem.canRead (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes = true from h2,
            ↓reduceIte] at hx
          refine ⟨_, _, hx, trivial, ?_⟩
          simpa [accessSize, Ev.allowedBy] using hP2
        · contradiction
      case store a e v =>
        split at hstep
        · rename_i hc
          obtain ⟨hwr, hacc, hea⟩ := hc
          subst wr a e
          cases hstep
          obtain ⟨x, rfl⟩ := hm
          let t := s.setMem (s.mem.writeSized sz (A64.ea s addr) x)
          have hae : A64.ea t addr = A64.ea s addr :=
            congrArg Prod.fst (evalAddrMode_setMem s _ addr)
          have hphys : t.mem.canWrite (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
            change (s.mem.writeSized sz (A64.ea s addr) x).canWrite _ _ = true
            rw [canWrite_after_store]
            exact h2
          have hx := run_store_one t sz (pairNext sz addr) v
          simp only [eval_pairNext, hae, hphys, ↓reduceIte] at hx
          refine ⟨_, _, hx, trivial, ?_⟩
          simpa [accessSize, Ev.allowedBy] using hP2
        · contradiction
    case commit =>
      cases op <;> simp only [pairTransfer, Option.some.injEq] at hstep <;> try contradiction
      all_goals subst q'
      all_goals exact ⟨_, [], rfl, trivial, by simp⟩
  · intro q c m hm
    exact ⟨q, rfl, hm⟩

private def pairPrefix (wr : Bool) (sz : Arm64.MemWidth) (addr : Arm64.AddrMode) : List Op :=
  running ++ pairGuard wr sz addr

def checkPairAccess (i : Arm64.Instr) (wr signed : Bool) (sz : Arm64.MemWidth)
    (addr : Arm64.AddrMode) : Bool :=
  isa.checkTransfer i fun ops =>
    (pairTransfer wr signed sz addr).check (ops.drop (pairPrefix wr sz addr).length) .first
      (fun phase => match phase with | .commit => true | _ => false)

theorem checkPairAccess_sound {i : Arm64.Instr} {s : Arm64.State} {wr signed : Bool}
    {sz : Arm64.MemWidth} {addr : Arm64.AddrMode} {suffix : List Op}
    (hs : s.status = .Running) (P : Perm)
    (hl : lower i = some (running ++ pairGuard wr sz addr ++ suffix))
    (hc : checkPairAccess i wr signed sz addr = true)
    (hsp : Arm64.checkAddrSPAligned s addr = true)
    (h1 : physicalPerm s.mem wr (A64.ea s addr) sz.bytes = true)
    (h2 : physicalPerm s.mem wr (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes = true)
    (hP1 : if wr then P.canWrite (A64.ea s addr) sz.bytes else P.canRead (A64.ea s addr) sz.bytes)
    (hP2 : if wr then P.canWrite (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes
           else P.canRead (A64.ea s addr + BitVec.ofNat 64 sz.bytes) sz.bytes) :
    InstrOk P i s ∧ (A64.exec i s).status = .Running := by
  unfold checkPairAccess IsaLowering.checkTransfer at hc
  change (lower i).any _ = true at hc
  change lower i = some (pairPrefix wr sz addr ++ suffix) at hl
  rw [hl] at hc
  change (pairTransfer wr signed sz addr).check
    ((pairPrefix wr sz addr ++ suffix).drop (pairPrefix wr sz addr).length) .first
    (fun phase => match phase with | .commit => true | _ => false) = true at hc
  rw [List.drop_left] at hc
  obtain ⟨t, es, q, hr, _, _, hp⟩ :=
    Transfer.check_sound (checkedPairSteps s P wr signed sz addr h1 h2 hP1 hP2)
      (show pairHolds s wr sz addr .first (view s) from rfl) hc
  have hguard : pairOk s wr sz addr = true := by simp [pairOk, hsp, h1, h2]
  have hrun : MOp.run sem (pairPrefix wr sz addr ++ suffix) (view s) = (.ok t, es) := by
    simp only [pairPrefix, List.append_assoc, running_run, hs, ↓reduceIte,
      MOp.run_append sem (pairGuard wr sz addr), run_pairGuard, hguard, seqR, List.nil_append]
    exact hr
  have hExec := isa.exec_of_run_ok hl (congrArg Prod.fst hrun)
  have hOk := (isa.lower_access_ok P hl (congrArg Prod.fst hrun)).mpr (by
    change ∀ e ∈ (MOp.run sem (pairPrefix wr sz addr ++ suffix) (view s)).2, e.allowedBy P
    rw [hrun]
    exact hp)
  change execute i s = some (unview t) at hExec
  unfold execute at hExec
  split at hExec
  · rename_i hRun
    exact ⟨hOk, hRun.2⟩
  · contradiction

def checkLoadPair (w : Arm64.RegWidth) (signed : Bool) (r1 r2 : Arm64.Reg)
    (addr : Arm64.AddrMode) : Bool :=
  checkPairAccess (.ldp w signed r1 r2 addr) false signed (loadPairSize w signed) addr

def checkStorePair (w : Arm64.RegWidth) (r1 r2 : Arm64.Reg) (addr : Arm64.AddrMode) : Bool :=
  checkPairAccess (.stp w r1 r2 addr) true false (intPairSize w) addr

theorem checkLoadPair_sound (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    {w : Arm64.RegWidth} {signed : Bool} {r1 r2 : Arm64.Reg} {addr : Arm64.AddrMode}
    (hc : checkLoadPair w signed r1 r2 addr = true)
    (hsp : Arm64.checkAddrSPAligned s addr = true)
    (h1 : s.mem.canRead (A64.ea s addr) (loadPairSize w signed).bytes = true)
    (h2 : s.mem.canRead (A64.ea s addr + BitVec.ofNat 64 (loadPairSize w signed).bytes)
      (loadPairSize w signed).bytes = true)
    (hP1 : P.canRead (A64.ea s addr) (loadPairSize w signed).bytes)
    (hP2 : P.canRead (A64.ea s addr + BitVec.ofNat 64 (loadPairSize w signed).bytes)
      (loadPairSize w signed).bytes) :
    InstrOk P (.ldp w signed r1 r2 addr) s ∧ (exec (.ldp w signed r1 r2 addr) s).status = .Running :=
  checkPairAccess_sound (suffix := (loadPair w signed r1 r2 addr).drop
    (pairGuard false (loadPairSize w signed) addr).length) hs P rfl hc hsp h1 h2 hP1 hP2

theorem checkStorePair_sound (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    {w : Arm64.RegWidth} {r1 r2 : Arm64.Reg} {addr : Arm64.AddrMode}
    (hc : checkStorePair w r1 r2 addr = true)
    (hsp : Arm64.checkAddrSPAligned s addr = true)
    (h1 : s.mem.canWrite (A64.ea s addr) (intPairSize w).bytes = true)
    (h2 : s.mem.canWrite (A64.ea s addr + BitVec.ofNat 64 (intPairSize w).bytes) (intPairSize w).bytes = true)
    (hP1 : P.canWrite (A64.ea s addr) (intPairSize w).bytes)
    (hP2 : P.canWrite (A64.ea s addr + BitVec.ofNat 64 (intPairSize w).bytes) (intPairSize w).bytes) :
    InstrOk P (.stp w r1 r2 addr) s ∧ (exec (.stp w r1 r2 addr) s).status = .Running :=
  checkPairAccess_sound (suffix := (storePair w r1 r2 addr).drop
    (pairGuard true (intPairSize w) addr).length) hs P rfl hc hsp h1 h2 hP1 hP2

end NoCompiler.A64.Lower
