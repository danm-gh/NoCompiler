import NoCompiler.Core.Abi
import NoCompiler.Lemmas

/-!
Shared 64-bit ABI/permission checkers and the RV64 `Core.CallTarget` adapter.

`RV64`, `RV64Mixed`, and `AArch64` all share the 64-bit `Word`/`Region`/`Perm`/`Dom` model and
check stack alignment, return-link alignment/exclusion, writable stack frames, and delegated
read/write loans using the same decidable checkers and soundness theorems below.
-/
namespace NoCompiler.Rel

/-- Decidable check that one region in `available` covers `need`. -/
def coversRegion (available : List Region) (need : Region) : Bool :=
  Core.Abi.covers available need

/-- Decidable check that `stackBytes` below `sp` are writable under `parent`. -/
def checkStack (parent : Perm) (sp : Word) (stackBytes : Nat) : Bool :=
  Core.Abi.checkStack parent sp stackBytes

/-- Decidable check that every read/write loan in `loans` is covered by `parent`. -/
def checkLoans (loans parent : Perm) : Bool :=
  Core.Abi.checkLoans loans parent

theorem coversRegion_wr_sound {parent : Perm} {q : Region}
    (h : coversRegion parent.wr q = true) : ∃ r ∈ parent.wr, r.covers q.base q.size :=
  Core.Abi.covers_sound h

theorem checkStack_sound {parent : Perm} {sp : Word} {stackBytes : Nat}
    (h : checkStack parent sp stackBytes = true) :
    parent.canWrite (sp - BitVec.ofNat 64 stackBytes) stackBytes :=
  Core.Abi.checkStack_sound h

theorem checkLoans_sound {loans parent : Perm}
    (h : checkLoans loans parent = true) : loans.le parent :=
  Core.Abi.checkLoans_sound h

/-- RV64 register convention with a link alignment chosen for the instruction encoding. -/
def rv64Abi (spAlign linkAlign : Nat) : Core.Abi 64 Reg where
  sp := Reg.sp
  link := Reg.ra
  preserved := NoCompiler.preservedRegs
  stackAlignment := spAlign
  linkTarget := id
  linkOk := fun link => decide (aligned link linkAlign)

theorem rv64Abi_preserves (spAlign linkAlign : Nat) (s t : State) :
    (rv64Abi spAlign linkAlign).preserves State.reg s t ↔ NoCompiler.Preserved s t :=
  Iff.rfl

/-- Decidable 64-bit call-entry ABI check parameterized by stack and link alignment. -/
def abi64Ok (spAlign linkAlign : Nat) (callee : Dom) (parent : Perm) (stackBytes : Nat)
    (sp link : Word) : Bool :=
  (rv64Abi spAlign linkAlign).checkEntry callee parent stackBytes sp link

theorem abi64Ok_eq (spAlign linkAlign : Nat) (callee : Dom) (parent : Perm)
    (stackBytes : Nat) (sp link : Word) :
    abi64Ok spAlign linkAlign callee parent stackBytes sp link =
      (decide (aligned sp spAlign) && decide (aligned link linkAlign) &&
        !decide (callee.mem link) && checkStack parent sp stackBytes) :=
  rfl

/-- Propositional 64-bit call-entry ABI obligations guaranteed by `abi64Ok`. -/
structure Abi64Holds (spAlign linkAlign : Nat) (callee : Dom) (parent : Perm) (stackBytes : Nat)
    (sp link : Word) : Prop where
  stackAligned : aligned sp spAlign
  linkAligned : aligned link linkAlign
  linkOutside : ¬ callee.mem link
  stack : parent.canWrite (sp - BitVec.ofNat 64 stackBytes) stackBytes

theorem abi64_sound {spAlign linkAlign : Nat} {callee : Dom} {parent : Perm}
    {stackBytes : Nat} {sp link : Word}
    (h : abi64Ok spAlign linkAlign callee parent stackBytes sp link = true) :
    Abi64Holds spAlign linkAlign callee parent stackBytes sp link := by
  have entry := Core.Abi.checkEntry_sound (abi := rv64Abi spAlign linkAlign) h
  exact ⟨entry.stackAligned, of_decide_eq_true entry.linkValid, entry.linkOutside, entry.writable⟩

/-- A typed callee's frame is writable under the parent permission whenever its loans fit. -/
theorem abi64_of_frame {spAlign linkAlign : Nat} {callee : Dom} {loans parent : Perm}
    {stackBytes : Nat} {sp link : Word}
    (hsp : aligned sp spAlign) (hlink : aligned link linkAlign) (hout : ¬ callee.mem link)
    (frame : (⟨sp - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region) ∈ loans.wr)
    (permissions : loans.le parent) :
    Abi64Holds spAlign linkAlign callee parent stackBytes sp link :=
  ⟨hsp, hlink, hout, Shared.Perm.canWrite_mono permissions
    (Shared.Perm.canWrite_of_covers frame (by simp [Shared.Region.covers]))⟩

/-! ### RV64 fixed-width adapter -/

/-- RV64 `Step` equivalence when two images agree on instruction fetch at `s.pc`. -/
theorem step_iff_of_same_fetch {L R : Code} {P : Perm} {s t : State}
    (same : L.fetch s.pc = R.fetch s.pc) : Step L P s t ↔ Step R P s t := by
  have hi : L.instr s.pc = R.instr s.pc := by unfold Code.instr; rw [same]
  have go (a b : Code) (eq : a.instr s.pc = b.instr s.pc) (h : Step a P s t) : Step b P s t := by
    cases h with
    | exec live h' allowed hx => exact .exec live (eq ▸ h') allowed hx
    | sys live h' allowed hx => exact .sys live (eq ▸ h') allowed hx
  exact ⟨go L R hi, go R L hi.symm⟩

/-- Translate RV64's native `Reach` judgment to `Core.Reach` with liveness included in the domain
    predicate so `¬ inD` coincides with `Final`. -/
theorem reach_iff_core_live {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State} :
    Reach c P D Q s ↔ Core.Reach (Step c P) (fun t => D.mem t.pc ∧ t.exit = none) Q s := by
  constructor
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih =>
      obtain ⟨t, ht⟩ := hex
      obtain ⟨_, _, _, hlive⟩ := ht.instrOk
      exact .step ⟨hd, hlive⟩ ⟨t, ht⟩ ih
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih => exact .step hd.1 hex ih

theorem not_inD_iff_final {D : Dom} {s : State} :
    ¬ (D.mem s.pc ∧ s.exit = none) ↔ Final D s := by
  unfold Final
  by_cases hm : D.mem s.pc
  · by_cases he : s.exit = none
    · simp [hm, he]
    · simp [hm, he]
  · simp [hm]

theorem exec_iff_core_live {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State} :
    Exec c P D Q s ↔ Core.Exec (Step c P) (fun t => D.mem t.pc ∧ t.exit = none) Q s := by
  unfold Exec Core.Exec
  rw [reach_iff_core_live]
  constructor
  · intro h; exact h.mono (fun _ ⟨hf, hq⟩ => ⟨not_inD_iff_final.mpr hf, hq⟩)
  · intro h; exact h.mono (fun _ ⟨hn, hq⟩ => ⟨not_inD_iff_final.mp hn, hq⟩)

/-- Thin `Core.CallTarget` adapter for fixed-width RV64 (`sp` 16-byte aligned, `ra` 4-byte aligned). -/
@[reducible] def rv64Target : Core.CallTarget where
  State := State
  Image := Code
  Perm := Perm
  Dom := Dom
  Word := Word
  Reg := Reg
  decWord := inferInstance
  step := Step
  inD := fun D s => D.mem s.pc ∧ s.exit = none
  domSub := Shared.Dom.sub
  permLe := Shared.Perm.le
  pc := State.pc
  live := fun s => s.exit = none
  liveOk := fun s => s.exit.isNone
  live_sound := Option.isNone_iff_eq_none.mp
  sp := fun s => s.reg Reg.sp
  link := fun s => s.reg Reg.ra
  reg := State.reg
  abiOk := fun callee P stackBytes s =>
    abi64Ok 16 4 callee P stackBytes (s.reg Reg.sp) (s.reg Reg.ra)
  AbiHolds := fun callee P stackBytes s =>
    Abi64Holds 16 4 callee P stackBytes (s.reg Reg.sp) (s.reg Reg.ra)
  abi_sound := abi64_sound
  loansOk := checkLoans
  loans_sound := checkLoans_sound
  inD_mono := fun sub h => ⟨sub _ h.1, h.2⟩
  step_mono := fun le h => h.mono le
  step_restrict := fun _ h h' => h.restrict h'

/-- Checked RV64 call composition carrying caller-side facts `extra` across the boundary. -/
theorem checkedCallWith {c : Code} {P : Perm} {caller : Dom}
    {contract : Core.CallContract rv64Target} {extra returned post : State → Prop} {s : State}
    (transfer : Reach c P caller (fun u => contract.check P u = true ∧ extra u) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → extra u → Exec c contract.loans contract.callee returned u)
    (resume : ∀ u, Final contract.callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  reach_iff_core_live.mpr <|
    rv64Target.checkedCallWith
      (reach_iff_core_live.mp transfer)
      inside
      (fun u hc hex => exec_iff_core_live.mp (body u hc hex))
      (fun u hout hret => reach_iff_core_live.mp (resume u (not_inD_iff_final.mp hout) hret))

/-- Checked RV64 call composition through the shared `Core.CallContract` interface. -/
theorem checkedCall {c : Code} {P : Perm} {caller : Dom}
    {contract : Core.CallContract rv64Target} {returned post : State → Prop} {s : State}
    (transfer : Reach c P caller (fun u => contract.check P u = true) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → Exec c contract.loans contract.callee returned u)
    (resume : ∀ u, Final contract.callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  checkedCallWith (extra := fun _ => True)
    (transfer.mono fun _ h => ⟨h, trivial⟩) inside (fun u hc _ => body u hc) resume


/-- Checked RV64 call with a return contract: the callee exits at the checked link `ra`, and the
    continuation receives the checked entry state with the callee's entry/exit relation. -/
theorem checkedCallReturn {c : Code} {P : Perm} {caller : Dom}
    {contract : Core.CallContract rv64Target} {ra : Word}
    {extra : State → Prop} {returned : State → State → Prop} {post : State → Prop} {s : State}
    (ret : contract.returnAddr = some ra)
    (transfer : Reach c P caller (fun u => contract.check P u = true ∧ extra u) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → extra u →
      Exec c contract.loans contract.callee (fun v => v.pc = ra ∧ returned u v) u)
    (resume : ∀ u v, contract.Holds P u → extra u → u.reg Reg.ra = ra → v.pc = ra →
      returned u v → Reach c P caller post v) :
    Reach c P caller post s :=
  reach_iff_core_live.mpr <|
    rv64Target.checkedCallReturn ret (reach_iff_core_live.mp transfer) inside
      (fun u hc hex => exec_iff_core_live.mp (body u hc hex))
      (fun u v hc hex hl hpc hret => reach_iff_core_live.mp (resume u v hc hex hl hpc hret))

/-- A call of a verified function as one step of the caller (`VerifiedImg`'s call rule), through
    the shared interface: the boundary is a `Core.CallContract.Holds` (target, liveness, return
    link, ABI frame, delegated permission) and the callee's run is composed by
    `Core.CallTarget.call`. The callee may also end the process (`Spec.onExit`), so the exit is
    not required to be at the return link. -/
theorem verifiedCall {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α} {P : Perm}
    {Q : State → Prop} {s : State} (hg : VerifiedImg c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hD : Dg.sub D) (hP : (sp.perm a s).le P)
    (k : ∀ s', sp.Done a s s' → (∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) →
      Reach c P D Q s') : Reach c P D Q s := by
  let contract : Core.CallContract rv64Target :=
    { target := entry, returnAddr := some (s.reg Reg.ra), callee := Dg, arguments := [],
      stackBytes := sp.stack, loans := sp.perm a s }
  have hstack : (sp.perm a s).canWrite (s.reg Reg.sp - BitVec.ofNat 64 sp.stack) sp.stack :=
    Shared.Perm.canWrite_of_covers (r := Spec.stackRegion s sp.stack)
      (List.mem_append_right _ (List.mem_singleton_self _)) (Shared.Region.within_refl _)
  have habi : Abi64Holds 16 4 Dg P sp.stack (s.reg Reg.sp) (s.reg Reg.ra) :=
    { stackAligned := he.sp, linkAligned := he.retAligned, linkOutside := he.ret
      stack := Shared.Perm.canWrite_mono hP hstack }
  have holds : contract.Holds P s :=
    { target := he.pc, live := he.live
      link := fun _ h => Option.some.inj h
      arguments := fun _ _ h => by cases h
      abi := habi, loans := hP }
  have body : ∀ u, u = s → Core.Exec (rv64Target.step c contract.loans) (rv64Target.inD Dg)
      (fun s' => sp.Done a s s' ∧ ∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) u := by
    intro u hu; subst hu; exact exec_iff_core_live.mp (hg.frame a u he hpre)
  exact reach_iff_core_live.mpr <|
    rv64Target.call (entry := fun u => u = s) (.done rfl) hD holds.loans body
      (fun u _ hret => reach_iff_core_live.mp (k u hret.1 hret.2))

/-- Lift an RV64 `Reach` proof from a slice image into a linked image matching fetch on `subDom`. -/
theorem liftImage {subImg fullImg : Code} {P : Perm} {subDom fullDom : Dom}
    {Q : State → Prop} {s : State}
    (incl : subDom.sub fullDom)
    (sameFetch : ∀ pc, subDom.mem pc → subImg.fetch pc = fullImg.fetch pc)
    (run : Reach subImg P subDom Q s) :
    Reach fullImg P fullDom Q s :=
  reach_iff_core_live.mpr <|
    rv64Target.liftImage incl
      (fun u _ hd => step_iff_of_same_fetch (sameFetch u.pc hd.1))
      (reach_iff_core_live.mp run)

/-- Lift an RV64 callee `Exec` proof from a slice image into a linked image matching fetch on `dom`. -/
theorem liftExec {subImg fullImg : Code} {P : Perm} {dom : Dom}
    {Q : State → Prop} {s : State}
    (sameFetch : ∀ pc, dom.mem pc → subImg.fetch pc = fullImg.fetch pc)
    (run : Exec subImg P dom Q s) :
    Exec fullImg P dom Q s :=
  exec_iff_core_live.mpr <|
    rv64Target.liftExec
      (fun u _ hd => step_iff_of_same_fetch (sameFetch u.pc hd.1))
      (exec_iff_core_live.mp run)

end NoCompiler.Rel
