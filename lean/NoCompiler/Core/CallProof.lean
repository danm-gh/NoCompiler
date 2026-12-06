import NoCompiler.Core.Composition

/-!
Shared internal call-proof interface across ISAs (`RV64`, `RV64Mixed`, `AArch64`, and `ARMv7E-M`).

An ISA provides a thin `CallTarget` adapter supplying its state/image/permission/domain/word/reg
types, its step relation (`mono`, `restrict`), and its decidable ABI + loan checkers with soundness
lemmas. Everything else — checked entry transfer, ABI/permission contract soundness, delegated
callee composition, image-slice lifting, and return/resume — is proved once here over `Core.Reach`.
-/
namespace NoCompiler.Core

/-- ISA adapter for permission-checked call composition. Decoders, word widths, register files,
    calling-convention alignment/mode rules, and step relations stay behind this record. -/
structure CallTarget where
  State : Type
  Image : Type
  Perm : Type
  Dom : Type
  Word : Type
  Reg : Type
  decWord : DecidableEq Word
  step : Image → Perm → State → State → Prop
  inD : Dom → State → Prop
  domSub : Dom → Dom → Prop
  permLe : Perm → Perm → Prop
  pc : State → Word
  live : State → Prop
  liveOk : State → Bool
  live_sound : ∀ {s}, liveOk s = true → live s
  sp : State → Word
  link : State → Word
  reg : State → Reg → Word
  abiOk : Dom → Perm → Nat → State → Bool
  AbiHolds : Dom → Perm → Nat → State → Prop
  abi_sound : ∀ {callee P stackBytes s},
    abiOk callee P stackBytes s = true → AbiHolds callee P stackBytes s
  loansOk : Perm → Perm → Bool
  loans_sound : ∀ {loans P}, loansOk loans P = true → permLe loans P
  inD_mono : ∀ {d₁ d₂ s}, domSub d₁ d₂ → inD d₁ s → inD d₂ s
  step_mono : ∀ {img P Q s t}, permLe P Q → step img P s t → step img Q s t
  step_restrict : ∀ {img P Q s t₁ t₂}, permLe P Q →
    step img P s t₁ → step img Q s t₂ → step img P s t₂

attribute [instance] CallTarget.decWord

/-- Concrete call-boundary contract shared across ISAs: entry target, optional expected return
    link, callee code domain, required argument register values, callee stack frame bytes, and
    delegated memory permissions (`loans`). -/
structure CallContract (T : CallTarget) where
  target : T.Word
  returnAddr : Option T.Word
  callee : T.Dom
  arguments : List (T.Reg × T.Word)
  stackBytes : Nat
  loans : T.Perm

namespace CallContract

/-- Executable contract check evaluated at the call-entry state `s` under parent permission `P`. -/
def check {T : CallTarget} (c : CallContract T) (parent : T.Perm) (s : T.State) : Bool :=
  letI := T.decWord
  decide (T.pc s = c.target) &&
  T.liveOk s &&
  (match c.returnAddr with
   | none => true
   | some ra => decide (T.link s = ra)) &&
  c.arguments.all (fun (r, v) => decide (T.reg s r = v)) &&
  T.abiOk c.callee parent c.stackBytes s &&
  T.loansOk c.loans parent

/-- Propositional boundary contract guaranteed when `c.check parent s = true`. -/
structure Holds {T : CallTarget} (c : CallContract T) (parent : T.Perm) (s : T.State) : Prop where
  target : T.pc s = c.target
  live : T.live s
  link : ∀ ra, c.returnAddr = some ra → T.link s = ra
  arguments : ∀ r v, (r, v) ∈ c.arguments → T.reg s r = v
  abi : T.AbiHolds c.callee parent c.stackBytes s
  loans : T.permLe c.loans parent

theorem sound {T : CallTarget} {c : CallContract T} {parent : T.Perm} {s : T.State}
    (h : c.check parent s = true) : c.Holds parent s := by
  letI := T.decWord
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨htgt, hlive⟩, hret⟩, hargs⟩, habi⟩, hloans⟩ := h
  refine ⟨htgt, T.live_sound hlive, ?_, ?_, T.abi_sound habi, T.loans_sound hloans⟩
  · intro ra hra
    rw [hra] at hret
    exact of_decide_eq_true hret
  · intro r v hmem
    exact of_decide_eq_true (List.all_eq_true.1 hargs (r, v) hmem)

end CallContract

namespace CallTarget

/-- Lift a finite callee prefix under its delegated permission and code domain. -/
theorem liftPrefix (T : CallTarget) {img : T.Image} {P PC : T.Perm}
    {caller callee : T.Dom} {Q : T.State → Prop} {u : T.State} {n : Nat}
    (inside : T.domSub callee caller) (permissions : T.permLe PC P)
    (run : ReachP (T.step img PC) (T.inD callee) Q n u) :
    ReachP (T.step img P) (T.inD caller) Q n u :=
  run.lift (fun _ hv => T.inD_mono inside hv) (fun _ _ h => T.step_mono permissions h)
    (fun _ _ _ ⟨_, h⟩ h' => T.step_restrict permissions h h')

/-- The one lifting step every composition below uses: a callee run under delegated permission
    `PC ≤ P` in `callee ⊆ caller` is a caller run that stops where the callee's `Exec` stops. -/
theorem enter (T : CallTarget) {img : T.Image} {P PC : T.Perm} {caller callee : T.Dom}
    {Q : T.State → Prop} {u : T.State}
    (inside : T.domSub callee caller) (permissions : T.permLe PC P)
    (run : Exec (T.step img PC) (T.inD callee) Q u) :
    Reach (T.step img P) (T.inD caller) (fun v => ¬ T.inD callee v ∧ Q v) u :=
  run.lift (fun _ hv => T.inD_mono inside hv) (fun _ _ h => T.step_mono permissions h)
    (fun _ _ _ ⟨_, h⟩ h' => T.step_restrict permissions h h')

/-- Enter a verified callee at a statically proved call boundary. -/
theorem enterContract (T : CallTarget) {img : T.Image} {P : T.Perm}
    {caller : T.Dom} {c : CallContract T} {Q : T.State → Prop} {u : T.State}
    (inside : T.domSub c.callee caller) (entry : c.Holds P u)
    (run : Exec (T.step img c.loans) (T.inD c.callee) Q u) :
    Reach (T.step img P) (T.inD caller) (fun v => ¬ T.inD c.callee v ∧ Q v) u :=
  T.enter inside entry.loans run

/-- Shared permission-delegating call composition: run `transfer` in the caller domain under `P`,
    execute `body` in `callee ⊆ caller` under delegated permission `PC ≤ P`, and resume the caller
    under `P` once control leaves `callee`. -/
theorem call (T : CallTarget) {img : T.Image} {P PC : T.Perm}
    {caller callee : T.Dom} {entry returned post : T.State → Prop} {s : T.State}
    (transfer : Reach (T.step img P) (T.inD caller) entry s)
    (inside : T.domSub callee caller)
    (permissions : T.permLe PC P)
    (body : ∀ u, entry u → Exec (T.step img PC) (T.inD callee) returned u)
    (resume : ∀ u, ¬ T.inD callee u → returned u → Reach (T.step img P) (T.inD caller) post u) :
    Reach (T.step img P) (T.inD caller) post s :=
  transfer.trans fun u hu => (T.enter inside permissions (body u hu)).trans
    fun v ⟨outside, result⟩ => resume v outside result

/-- Compose a statically checked call with the exit relation supplied by the callee. -/
theorem callOfHolds (T : CallTarget) {img : T.Image} {P : T.Perm}
    {caller : T.Dom} {c : CallContract T} {extra post : T.State → Prop}
    {returned : T.State → T.State → Prop} {s : T.State}
    (transfer : Reach (T.step img P) (T.inD caller) (fun u => c.Holds P u ∧ extra u) s)
    (inside : T.domSub c.callee caller)
    (body : ∀ u, c.Holds P u → extra u →
      Exec (T.step img c.loans) (T.inD c.callee) (returned u) u)
    (resume : ∀ u v, c.Holds P u → extra u → ¬ T.inD c.callee v → returned u v →
      Reach (T.step img P) (T.inD caller) post v) :
    Reach (T.step img P) (T.inD caller) post s :=
  transfer.trans fun u ⟨holds, hex⟩ =>
    (T.enterContract inside holds (body u holds hex)).trans
      fun v ⟨outside, result⟩ => resume u v holds hex outside result

/-- Compose a call whose boundary contract is established by static reasoning. -/
theorem callReturnOfHolds (T : CallTarget) {img : T.Image} {P : T.Perm}
    {caller : T.Dom} {c : CallContract T} {ra : T.Word}
    {extra : T.State → Prop} {returned : T.State → T.State → Prop} {post : T.State → Prop}
    {s : T.State}
    (ret : c.returnAddr = some ra)
    (transfer : Reach (T.step img P) (T.inD caller) (fun u => c.Holds P u ∧ extra u) s)
    (inside : T.domSub c.callee caller)
    (body : ∀ u, c.Holds P u → extra u →
      Exec (T.step img c.loans) (T.inD c.callee) (fun v => T.pc v = ra ∧ returned u v) u)
    (resume : ∀ u v, c.Holds P u → extra u → T.link u = ra → T.pc v = ra → returned u v →
      Reach (T.step img P) (T.inD caller) post v) :
    Reach (T.step img P) (T.inD caller) post s :=
  T.callOfHolds transfer inside body
    (fun u v holds hex _ ⟨hpc, hret⟩ => resume u v holds hex (holds.link ra ret) hpc hret)

/-- Checked call with an explicit return contract. The actual transfer must reach a state that
    passes `c.check` (target, liveness, link, arguments, target-side ABI, delegated loans). The
    callee runs under `c.loans` only and must leave its domain exactly at the contracted return
    address `ra`; `returned u v` relates each exit `v` to its own entry `u` (frames, results).
    The caller continuation receives the entry state, its checked contract and that relation. -/
theorem checkedCallReturn (T : CallTarget) {img : T.Image} {P : T.Perm}
    {caller : T.Dom} {c : CallContract T} {ra : T.Word}
    {extra : T.State → Prop} {returned : T.State → T.State → Prop} {post : T.State → Prop}
    {s : T.State}
    (ret : c.returnAddr = some ra)
    (transfer : Reach (T.step img P) (T.inD caller) (fun u => c.check P u = true ∧ extra u) s)
    (inside : T.domSub c.callee caller)
    (body : ∀ u, c.Holds P u → extra u →
      Exec (T.step img c.loans) (T.inD c.callee) (fun v => T.pc v = ra ∧ returned u v) u)
    (resume : ∀ u v, c.Holds P u → extra u → T.link u = ra → T.pc v = ra → returned u v →
      Reach (T.step img P) (T.inD caller) post v) :
    Reach (T.step img P) (T.inD caller) post s :=
  T.callReturnOfHolds ret
    (transfer.mono fun _ ⟨hck, hex⟩ => ⟨CallContract.sound hck, hex⟩) inside body resume

/-- Checked call-boundary composition carrying caller-side state/frame facts `extra` across the
    transfer into the delegated callee proof. The exit point is left to `returned`. -/
theorem checkedCallWith (T : CallTarget) {img : T.Image} {P : T.Perm}
    {caller : T.Dom} {c : CallContract T} {extra returned post : T.State → Prop} {s : T.State}
    (transfer : Reach (T.step img P) (T.inD caller) (fun u => c.check P u = true ∧ extra u) s)
    (inside : T.domSub c.callee caller)
    (body : ∀ u, c.Holds P u → extra u → Exec (T.step img c.loans) (T.inD c.callee) returned u)
    (resume : ∀ u, ¬ T.inD c.callee u → returned u → Reach (T.step img P) (T.inD caller) post u) :
    Reach (T.step img P) (T.inD caller) post s :=
  T.callOfHolds
    (transfer.mono fun _ ⟨hck, hex⟩ => ⟨CallContract.sound hck, hex⟩) inside body
    (fun _ v _ _ => resume v)

/-- Checked call-boundary composition when `c.Holds P` alone suffices for the callee proof. -/
theorem checkedCall (T : CallTarget) {img : T.Image} {P : T.Perm}
    {caller : T.Dom} {c : CallContract T} {returned post : T.State → Prop} {s : T.State}
    (transfer : Reach (T.step img P) (T.inD caller) (fun u => c.check P u = true) s)
    (inside : T.domSub c.callee caller)
    (body : ∀ u, c.Holds P u → Exec (T.step img c.loans) (T.inD c.callee) returned u)
    (resume : ∀ u, ¬ T.inD c.callee u → returned u → Reach (T.step img P) (T.inD caller) post u) :
    Reach (T.step img P) (T.inD caller) post s :=
  T.checkedCallWith (extra := fun _ => True)
    (transfer.mono fun _ h => ⟨h, trivial⟩) inside (fun u hc _ => body u hc) resume

/-- Lift a reachability proof from a code slice (`subImg`, `subDom`) into a larger linked image
    (`fullImg`, `fullDom`) whenever the slice's steps agree inside `subDom`. -/
theorem liftImage (T : CallTarget) {subImg fullImg : T.Image} {P : T.Perm}
    {subDom fullDom : T.Dom} {Q : T.State → Prop} {s : T.State}
    (incl : T.domSub subDom fullDom)
    (sameStep : ∀ u v, T.inD subDom u → (T.step subImg P u v ↔ T.step fullImg P u v))
    (run : Reach (T.step subImg P) (T.inD subDom) Q s) :
    Reach (T.step fullImg P) (T.inD fullDom) Q s := by
  induction run with
  | done hq => exact .done hq
  | step hd hex _ ih =>
    obtain ⟨u, hu⟩ := hex
    exact .step (T.inD_mono incl hd) ⟨u, (sameStep _ _ hd).mp hu⟩
      (fun v hv => ih v ((sameStep _ _ hd).mpr hv))

/-- Lift a callee `Exec` proof from a code slice (`subImg`) into a larger linked image (`fullImg`)
    while preserving the callee domain `dom`. -/
theorem liftExec (T : CallTarget) {subImg fullImg : T.Image} {P : T.Perm}
    {dom : T.Dom} {Q : T.State → Prop} {s : T.State}
    (sameStep : ∀ u v, T.inD dom u → (T.step subImg P u v ↔ T.step fullImg P u v))
    (run : Exec (T.step subImg P) (T.inD dom) Q s) :
    Exec (T.step fullImg P) (T.inD dom) Q s := by
  induction run with
  | done hq => exact .done hq
  | step hd hex _ ih =>
    obtain ⟨u, hu⟩ := hex
    exact .step hd ⟨u, (sameStep _ _ hd).mp hu⟩
      (fun v hv => ih v ((sameStep _ _ hd).mpr hv))

end CallTarget

end NoCompiler.Core
