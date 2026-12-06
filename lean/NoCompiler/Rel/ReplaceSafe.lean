import NoCompiler.Rel.ReplaceCtx

/-!
Safety beside equivalence, with shared definitions (P1-E 1; v4/review-priorities.md decision 4;
docs/rel/replacement.md §6). One machine state, one fault notion, one permission notion: the
shared `IsaLowering` (its `exec`, `handoff`, `InstrOk`) and the shared `Core` runs.

- `stepU code`: the **unrestricted** machine, the ISA's own step with no permission check. This
  is what the hardware runs; the final statements are about it.
- `Ctx.step code P` (Rel/ReplaceCtx): the permission-checked machine the checkers reason about.
- `MemSafe code P inD s0`: every instruction the unrestricted machine completes (or hands to the
  environment) from a state it reaches from `s0` inside `inD` is allowed by `P`.
- `FaultFree code inD s0`: every state the unrestricted machine reaches inside `inD` has an
  instruction that completes or hands off (a fault is neither). An illegal access followed by a
  fault is excluded by `FaultFree`, not by `MemSafe` (P0 §6).
- `MemSafeEv`: the same, read on the shared access events (`MOp.Ev`, `allowedBy`) of every
  lowered instruction, including the events before a fault. With every reached instruction
  lowered, `MemSafeEv` gives `MemSafe` (`memSafe_of_ev`, through `lower_access`).
- `Run`/`Exec` of the two machines agree from a `MemSafe` state (`run_of_safe`, `exec_iff`).
- `totalRefine_of_safe`: a total refinement of the permission-checked machines (what
  `Ctx.relSim` and the region checkers give) is one of the unrestricted machines, given both
  sides `MemSafe`.
- `Replaces`: the joint statement of a replacement at L3: total refinement of the unrestricted
  machines and the candidate memory safe and fault free.
-/
namespace NoCompiler.Rel.Replace.Safe
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.Rel.Replace.Ctx (pcOf)

variable {w : Nat} (L : IsaLowering w)

/-- The unrestricted machine: the ISA's own step at the pc, no permission check. -/
def stepU (code : BitVec w → Option L.Instr) (s t : L.State) : Prop :=
  ∃ i, code (pcOf L s) = some i ∧ L.exec i s = some t

/-- **Memory safety** from `s0` inside `inD`: every completing (or handing-off) instruction at a
    reached state is allowed by `P`. -/
def MemSafe (code : BitVec w → Option L.Instr) (P : Perm w) (inD : L.State → Prop)
    (s0 : L.State) : Prop :=
  ∀ s, Steps (stepU L code) inD s0 s → inD s → ∀ i, code (pcOf L s) = some i →
    ((L.exec i s).isSome ∨ (L.handoff i s).isSome) → L.InstrOk P i s

/-- **Fault freedom** from `s0` inside `inD`: every reached state has an instruction that
    completes or hands off to the environment. -/
def FaultFree (code : BitVec w → Option L.Instr) (inD : L.State → Prop) (s0 : L.State) : Prop :=
  ∀ s, Steps (stepU L code) inD s0 s → inD s → ∃ i, code (pcOf L s) = some i ∧
    ((L.exec i s).isSome ∨ (L.handoff i s).isSome)

/-- **Memory safety on the shared events**: at every reached state, the instruction has a
    lowering, every access event of its lowered run (up to a fault, if any) is allowed, and a
    state it hands to the environment is allowed by the environment permission. -/
def MemSafeEv (code : BitVec w → Option L.Instr) (P : Perm w) (inD : L.State → Prop)
    (s0 : L.State) : Prop :=
  ∀ s, Steps (stepU L code) inD s0 s → inD s → ∀ i, code (pcOf L s) = some i →
    ∃ ops, L.lower i = some ops ∧ (∀ e ∈ (L.runAt i ops s).2, e.allowedBy P) ∧
      ∀ t, L.handoff i s = some t → L.handoffOk P t

/-- **The joint statement of a replacement** (L3): the candidate `codeR` from `r0` totally
    refines the original `codeL` from `l0` (unrestricted machines, observation `obs`), and is
    memory safe under `P` and fault free. -/
def Replaces (codeL codeR : BitVec w → Option L.Instr) (P : Perm w) (inL inR : L.State → Prop)
    (obs : L.State → L.State → Prop) (l0 r0 : L.State) : Prop :=
  TotalRefine (stepU L codeL) (stepU L codeR) inL inR obs l0 r0 ∧
    MemSafe L codeR P inR r0 ∧ FaultFree L codeR inR r0

variable {L} {code : BitVec w → Option L.Instr} {P : Perm w} {inD : L.State → Prop}

/-- The event form gives the ISA's permission judgement (`lower_access`: on a run that does not
    fault, `InstrOk` is exactly "every event allowed and every handoff allowed"). -/
theorem memSafe_of_ev {s0 : L.State} (h : MemSafeEv L code P inD s0) : MemSafe L code P inD s0 := by
  intro s hr hin i hc hdone
  obtain ⟨ops, hl, hev⟩ := h s hr hin i hc
  have hnf : (L.runAt i ops s).1 ≠ .fault := by
    intro hf
    rcases hdone with hx | hx
    · have := L.lower_exact i ops s hl
      unfold IsaLowering.runAt at hf
      rw [hf] at this
      simp only [Out.toOption] at this
      cases e : L.exec i s with
      | none => rw [e] at hx; cases hx
      | some t => rw [e] at this; cases this
    · have := L.lower_sys i ops s hl
      unfold IsaLowering.runAt at hf
      rw [hf] at this
      simp only [Out.handoff] at this
      cases e : L.handoff i s with
      | none => rw [e] at hx; cases hx
      | some t => rw [e] at this; cases this
  exact (L.lower_access i ops s P hl hnf).mpr hev

theorem stepU_of_step {s t : L.State} (h : Ctx.step L code P s t) : stepU L code s t :=
  let ⟨i, hc, _, he⟩ := h; ⟨i, hc, he⟩

/-- At a memory-safe reached state, an unrestricted step is a permission-checked one. -/
theorem step_of_safe {s0 s t : L.State} (hs : MemSafe L code P inD s0)
    (hr : Steps (stepU L code) inD s0 s) (hin : inD s) (h : stepU L code s t) :
    Ctx.step L code P s t := by
  obtain ⟨i, hc, he⟩ := h
  exact ⟨i, hc, hs s hr hin i hc (.inl (by rw [he]; rfl)), he⟩

theorem MemSafe.next {s0 t : L.State} (hs : MemSafe L code P inD s0) (hin : inD s0)
    (h : stepU L code s0 t) : MemSafe L code P inD t := by
  intro u hr hu
  exact hs u (.step hin h hr) hu

theorem run_U_of_P {s f : L.State} (h : Run (Ctx.step L code P) inD s f) :
    Run (stepU L code) inD s f := by
  induction h with
  | done hn => exact .done hn
  | step hin hst _ ih => exact .step hin (stepU_of_step hst) ih

/-- From a memory-safe state, an unrestricted run is a permission-checked run. -/
theorem run_of_safe {s f : L.State} (h : Run (stepU L code) inD s f) :
    MemSafe L code P inD s → Run (Ctx.step L code P) inD s f := by
  induction h with
  | done hn => exact fun _ => .done hn
  | step hin hst _ ih =>
    intro hs
    exact .step hin (step_of_safe hs (.refl _) hin hst) (ih (hs.next hin hst))

/-- From a memory-safe state, the two machines are total together. -/
theorem exec_U_of_P {Q : L.State → Prop} {s : L.State} (h : Exec (Ctx.step L code P) inD Q s) :
    MemSafe L code P inD s → Exec (stepU L code) inD Q s := by
  induction h with
  | done hq => exact fun _ => .done hq
  | step hin hex _ ih =>
    intro hs
    obtain ⟨s', hs'⟩ := hex
    refine .step hin ⟨s', stepU_of_step hs'⟩ fun t ht => ?_
    exact ih t (step_of_safe hs (.refl _) hin ht) (hs.next hin ht)

theorem exec_P_of_U {Q : L.State → Prop} {s : L.State} (h : Exec (stepU L code) inD Q s) :
    MemSafe L code P inD s → Exec (Ctx.step L code P) inD Q s := by
  induction h with
  | done hq => exact fun _ => .done hq
  | step hin hex _ ih =>
    intro hs
    obtain ⟨s', hs'⟩ := hex
    refine .step hin ⟨s', step_of_safe hs (.refl _) hin hs'⟩ fun t ht => ?_
    exact ih t (stepU_of_step ht) (hs.next hin (stepU_of_step ht))

/-- **Safety lifts refinement to the hardware.** A total refinement of the permission-checked
    machines, both sides memory safe, is a total refinement of the unrestricted machines. -/
theorem totalRefine_of_safe {codeL codeR : BitVec w → Option L.Instr} {inL inR : L.State → Prop}
    {obs : L.State → L.State → Prop} {l0 r0 : L.State}
    (hL : MemSafe L codeL P inL l0) (hR : MemSafe L codeR P inR r0)
    (h : TotalRefine (Ctx.step L codeL P) (Ctx.step L codeR P) inL inR obs l0 r0) :
    TotalRefine (stepU L codeL) (stepU L codeR) inL inR obs l0 r0 := by
  refine ⟨fun r hr => ?_, fun he => ?_⟩
  · obtain ⟨l, hl, ho⟩ := h.1 r (run_of_safe hr hR)
    exact ⟨l, run_U_of_P hl, ho⟩
  · exact exec_U_of_P (h.2 (exec_P_of_U he hL)) hR

/-- A candidate total from `r0` (e.g. by `TermPres` from a total original) is fault free. -/
theorem faultFree_of_exec {Q : L.State → Prop} {s0 : L.State}
    (h : Exec (stepU L code) inD Q s0) : FaultFree L code inD s0 := by
  intro s hr hin
  have reach : ∀ {u}, Exec (stepU L code) inD Q u → ∀ {v}, Steps (stepU L code) inD u v →
      Exec (stepU L code) inD Q v := by
    intro u hu v huv
    induction huv with
    | refl => exact hu
    | step hin' hst _ ih =>
      cases hu with
      | done hq => exact absurd hin' hq.1
      | step _ _ hall => exact ih (hall _ hst)
  cases reach h hr with
  | done hq => exact absurd hin hq.1
  | step _ hex _ =>
    obtain ⟨t, i, hc, he⟩ := hex
    exact ⟨i, hc, .inl (by rw [he]; rfl)⟩

end NoCompiler.Rel.Replace.Safe
