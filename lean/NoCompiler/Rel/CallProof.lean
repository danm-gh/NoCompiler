import NoCompiler.Core.CallProof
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
  available.any fun r => decide ((need.base - r.base).toNat + need.size ≤ r.size)

/-- Decidable check that `stackBytes` below `sp` are writable under `parent`. -/
def checkStack (parent : Perm) (sp : Word) (stackBytes : Nat) : Bool :=
  stackBytes == 0 || coversRegion parent.wr ⟨sp - BitVec.ofNat 64 stackBytes, stackBytes⟩

/-- Decidable check that every read/write loan in `loans` is covered by `parent`. -/
def checkLoans (loans parent : Perm) : Bool :=
  loans.rd.all (coversRegion (parent.rd ++ parent.wr)) &&
  loans.wr.all (coversRegion parent.wr)

theorem coversRegion_wr_sound {parent : Perm} {q : Region}
    (h : coversRegion parent.wr q = true) : ∃ r ∈ parent.wr, r.covers q.base q.size := by
  simpa only [coversRegion, Shared.Region.covers, List.any_eq_true, decide_eq_true_eq] using h

theorem checkStack_sound {parent : Perm} {sp : Word} {stackBytes : Nat}
    (h : checkStack parent sp stackBytes = true) :
    parent.canWrite (sp - BitVec.ofNat 64 stackBytes) stackBytes := by
  rcases Bool.or_eq_true _ _ ▸ h with empty | covered
  · rw [eq_of_beq empty]
    exact Shared.Perm.canWrite_zero _ _
  · obtain ⟨r, hr, hc⟩ := coversRegion_wr_sound covered
    exact Shared.Perm.canWrite_of_covers hr hc

theorem checkLoans_sound {loans parent : Perm}
    (h : checkLoans loans parent = true) : loans.le parent := by
  simp only [checkLoans, Bool.and_eq_true] at h
  obtain ⟨hrd, hwr⟩ := h
  have readLoan {x : Word} {q : Region} (m : q.mem x)
      (covered : coversRegion (parent.rd ++ parent.wr) q = true) : parent.readable x := by
    obtain ⟨r, hr, hq⟩ := List.any_eq_true.1 covered
    have inside : (q.base - r.base).toNat + q.size ≤ r.size := of_decide_eq_true hq
    exact ⟨r, hr, Shared.Region.covers_mem inside m⟩
  have writeLoan {x : Word} {q : Region} (m : q.mem x)
      (covered : coversRegion parent.wr q = true) : parent.writable x := by
    obtain ⟨r, hr, hq⟩ := coversRegion_wr_sound covered
    exact ⟨r, hr, Shared.Region.covers_mem hq m⟩
  refine ⟨?_, ?_⟩
  · rintro x ⟨r, hr, hm⟩
    rcases List.mem_append.1 hr with fromRead | fromWrite
    · exact readLoan hm (List.all_eq_true.1 hrd r fromRead)
    · exact Shared.Perm.readable_of_writable (writeLoan hm (List.all_eq_true.1 hwr r fromWrite))
  · rintro x ⟨r, hr, hm⟩
    exact writeLoan hm (List.all_eq_true.1 hwr r hr)

/-- Decidable 64-bit call-entry ABI check parameterized by stack and link alignment. -/
def abi64Ok (spAlign linkAlign : Nat) (callee : Dom) (parent : Perm) (stackBytes : Nat)
    (sp link : Word) : Bool :=
  decide (aligned sp spAlign) &&
  decide (aligned link linkAlign) &&
  !decide (callee.mem link) &&
  checkStack parent sp stackBytes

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
  simp only [abi64Ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hsp, hlink⟩, hout⟩, hstk⟩ := h
  exact ⟨hsp, hlink, hout, checkStack_sound hstk⟩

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
  abiOk := fun callee P stackBytes s => abi64Ok 16 4 callee P stackBytes (s.reg Reg.sp) (s.reg Reg.ra)
  AbiHolds := fun callee P stackBytes s => Abi64Holds 16 4 callee P stackBytes (s.reg Reg.sp) (s.reg Reg.ra)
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
