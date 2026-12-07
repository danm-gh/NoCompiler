import NoCompiler.Rel.Replacement.Mixed.Generic
import NoCompiler.ISA.Armv7EM.Lower

/-!
# ARMv7E-M (Thumb-2) instance of ISA-generic multi-region whole-program replacement

Instantiates `ReplaceMixedGeneric.MixedMach 32` for ARMv7E-M / Thumb-2 using
`Armv7em.Lower.isa prof` (bare-metal: no syscalls, `isHandoff := False`).

- `thumbMach prof`: bare-metal `MixedMach 32` over `Armv7em.Code`.
- `step_iff_thumbStep`: pointwise equivalence with `Armv7em.Step prof c (Shared.Perm.top 32)` on any
  domain `P` whose instructions lower under `Armv7em.Lower.isa prof`.
- `refineMM_step`: lifts `ReplaceMixedGeneric.refineMM (thumbMach prof)` directly to
  `Core.TotalRefine (Armv7em.Step prof codeL (Shared.Perm.top 32)) (Armv7em.Step prof codeR (Shared.Perm.top 32)) (Armv7em.InD P) (Armv7em.InD P)`.
-/
namespace NoCompiler.Rel.ReplaceMixedThumb
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceMixedGeneric
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)

/-- ARMv7E-M running predicate: `s.halted = false`. -/
def live (s : Armv7em.State) : Prop := s.halted = false

theorem live_ag (prof : Armv7em.Profile) {Z : BitVec 32 → Prop} {s t : Armv7em.State}
    (ag : AgM (Armv7em.Lower.isa prof) Z s t) : live s ↔ live t := by
  have h : s.halted = t.halted := congrArg Prod.snd (agm_aux ag)
  simp [live, h]

/-- **Bare-metal ARMv7E-M / Thumb-2 `MixedMach 32`** over `Armv7em.Code`. -/
def thumbMach (prof : Armv7em.Profile) : MixedMach 32 :=
  MixedMach.ofBareLowering (Armv7em.Lower.isa prof) Armv7em.Code (fun c pc => c.instr pc)
    live (live_ag prof)

theorem inP_iff (prof : Armv7em.Profile) (P : Shared.Dom 32) (s : Armv7em.State) :
    inP (thumbMach prof) P s ↔ Armv7em.InD P s := Iff.rfl

/-- Every instruction in `c` at pcs of `P` lowers to a `sys`-free micro-op list under `prof`. -/
def CodeLowered (prof : Armv7em.Profile) (c : Armv7em.Code) (P : Shared.Dom 32) : Prop :=
  ∀ pc, P.mem pc → ∀ i, c.instr pc = some i → lowerOk (Armv7em.Lower.isa prof) i = true

/-- Pointwise equivalence between `(thumbMach prof).step () c` and `Armv7em.Step prof c (Shared.Perm.top 32)`
    on `P`. -/
theorem step_iff_thumbStep {prof : Armv7em.Profile} {c : Armv7em.Code} {P : Shared.Dom 32}
    (hlow : CodeLowered prof c P) {s t : Armv7em.State} (hs : Armv7em.InD P s) :
    (thumbMach prof).step () c s t ↔ Armv7em.Step prof c (Shared.Perm.top 32) s t := by
  constructor
  · intro h
    obtain ⟨i, _, hci, _, _, hiok, hex⟩ := h
    exact .exec hs.2 hci hiok hex
  · intro h
    cases h with
    | exec _ hi hiok hex =>
      obtain ⟨ops, hl, hsf⟩ := lowerOk_spec (hlow s.pc hs.1 _ hi)
      exact ⟨_, ops, hi, hl, hsf, hiok, hex⟩

/-- A segment certificate on `Armv7em.Step` gives a `Seg (thumbMach prof)`. -/
def segOfThumbStep {prof : Armv7em.Profile} {codeL codeR : Armv7em.Code} {P : Shared.Dom 32}
    {Z : BitVec 32 → Prop} (hL : CodeLowered prof codeL P) (hR : CodeLowered prof codeR P)
    (D : Shared.Dom 32) (e : BitVec 32) (Pre : Armv7em.State → Prop)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hmatch : ∀ l r, live l → l.pc = e → Pre l → AgM (Armv7em.Lower.isa prof) Z l r →
      ∀ l', Core.Run (Armv7em.Step prof codeL (Shared.Perm.top 32)) (Armv7em.InD D) l l' →
        ∃ r', Core.Run (Armv7em.Step prof codeR (Shared.Perm.top 32)) (Armv7em.InD D) r r' ∧
          AgM (Armv7em.Lower.isa prof) Z l' r') :
    Seg (thumbMach prof) () codeL codeR Z where
  D := D
  e := e
  Pre := Pre
  matchR l r hl hpc hpre ag l' run := by
    have runT := run_of_step_iff (inP_iff prof D)
      (fun u _ hu => step_iff_thumbStep hL ⟨hsub _ hu.1, hu.2⟩) run
    obtain ⟨r', hr', ag'⟩ := hmatch l r hl hpc hpre ag l' runT
    refine ⟨r', run_of_step_iff (fun u => (inP_iff prof D u).symm)
      (fun u _ hu => (step_iff_thumbStep hR ⟨hsub _ hu.1, hu.2⟩).symm) hr', ag'⟩

/-- **Multi-region whole-program refinement directly on `Armv7em.Step`**: instantiates
    `ReplaceMixedGeneric.refineMM (thumbMach prof)` and transports across `step_iff_thumbStep`. -/
theorem refineMM_step {prof : Armv7em.Profile} {codeL codeR : Armv7em.Code} {P : Shared.Dom 32}
    {s0 r0 : Armv7em.State} {Z : BitVec 32 → Prop}
    {gs : List (Seg (thumbMach prof) () codeL codeR Z)}
    (hL : CodeLowered prof codeL P) (hR : CodeLowered prof codeR P)
    (hdisj : Disjoint (thumbMach prof) gs)
    (hfetch : ∀ pc, ¬ (unionD (thumbMach prof) gs).mem pc → codeL.instr pc = codeR.instr pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (ag0 : AgM (Armv7em.Lower.isa prof) Z s0 r0)
    (hsafe : FaultFreeS ((thumbMach prof).step () codeL) (inP (thumbMach prof) P) s0)
    (hterm : TermS ((thumbMach prof).step () codeL) (inP (thumbMach prof) P) s0)
    (hcfi : CfiHyps (thumbMach prof) () codeL codeR P s0 Z gs)
    (hentry : EntryHyps (thumbMach prof) () codeL codeR P s0 Z gs)
    (hmiss : MissHyp (thumbMach prof) () codeL P s0 (unionD (thumbMach prof) gs) Z) :
    Core.TotalRefine (Armv7em.Step prof codeL (Shared.Perm.top 32))
      (Armv7em.Step prof codeR (Shared.Perm.top 32))
      (Armv7em.InD P) (Armv7em.InD P) (InvMM (thumbMach prof) () codeL codeR P s0 Z gs) s0 r0 :=
  totalRefine_of_step_iff (inP_iff prof P) (inP_iff prof P)
    (fun _ _ hu => step_iff_thumbStep hL hu)
    (fun _ _ hu => step_iff_thumbStep hR hu)
    (refineMM (thumbMach prof) hdisj hfetch hsub ag0 hsafe hterm hcfi hentry hmiss
      (sysHyp_of_noHandoff (thumbMach prof) (fun _ h => h)))

/-- H-safe and H-term on `thumbMach prof` from an `Armv7em.Exec` proof on `P`. -/
theorem safe_term_of_exec {prof : Armv7em.Profile} {c : Armv7em.Code} {P : Shared.Dom 32}
    {Q : Armv7em.State → Prop} {s0 : Armv7em.State} (hlow : CodeLowered prof c P)
    (h : Armv7em.Exec prof c (Shared.Perm.top 32) P Q s0) :
    FaultFreeS ((thumbMach prof).step () c) (inP (thumbMach prof) P) s0 ∧
      TermS ((thumbMach prof).step () c) (inP (thumbMach prof) P) s0 :=
  ReplaceMixedGeneric.safe_term_of_exec (thumbMach prof)
    (exec_of_step_iff (fun u => (inP_iff prof P u).symm)
      (fun _ _ hu => (step_iff_thumbStep hlow hu).symm) h)

end NoCompiler.Rel.ReplaceMixedThumb
