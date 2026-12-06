import NoCompiler.Rel.ReplaceMixedDead

/-!
# Dead registers after the region: the per-step fact, its scan, and an input contract

`ReplaceMixedDead.simV` keeps two processes related after the replaced region while the
caller-saved registers that the region's certificate does not observe are *dead*: at each pc of
the dead map `K` the original reads none of the registers that may differ before writing them.
What the simulation uses is one fact per step, `DeadStepHyp`: at a reached running state whose pc
is in `K` (not an `ecall`), a state agreeing with it on the registers that agree there steps, in
the original, to a state agreeing on the registers that agree at the new pc.

- `deadStepHyp_of_deadOk`: the return-site scan (`deadOk`, a kernel `decide` over the original's
  image) gives it.
- When the scan cannot follow the continuation, which happens at a dynamic jump reached with dead
  registers left (the `ret` of a function the continuation calls, an indirect call), those pcs are
  exceptions `Xs` (`deadOkX`). Each is checked statically for what it reads (`deadJumpOk`).
  Where it lands is an **input contract** on the original (`DeadJumpHyp`): it lands at a pc whose
  agreeing registers are among those agreeing after the jump. In other words, the continuation's
  dynamic targets are in `K` with no more dead registers. `deadStepHyp_of_scanX` gives
  `DeadStepHyp` from the scan with exceptions and that contract.
-/

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.RV64MixedLower (isa)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv)

/-! ## The per-step fact -/

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **The dead-register step fact**: at a reached running state whose pc is in the dead map `K`
    and is not an `ecall`, every state agreeing with it as `K` allows there (memory but `Z`)
    steps in the original to a state agreeing with the successor as `K` allows at the successor's
    pc. (`simV` uses this, from `deadOk`.) -/
def DeadStepHyp (Z : Word → Prop) (K : DeadMap) : Prop :=
  ∀ l t l', ReachedM E imgL P s0 l → inP P l → (K.lookup l.integer.pc).isSome = true →
    imgL.fetch l.integer.pc ≠ some (.ordinary, 0x00000073) →
    AgV (vAt K l.integer.pc) Z l t → RV64Mixed.Step imgL Perm.top l l' →
    ∃ t', RV64Mixed.Step imgL Perm.top t t' ∧ AgV (vAt K l'.integer.pc) Z l' t'

end

/-- A step depends on the image only through the fetch at the pc. -/
theorem step_transfer {imgL imgR : Image} {t t' : RV64Mixed.State}
    (st : RV64Mixed.Step imgL Perm.top t t')
    (hf : imgL.fetch t.integer.pc = imgR.fetch t.integer.pc) :
    RV64Mixed.Step imgR Perm.top t t' := by
  cases st with
  | exec f d live allowed run => exact .exec (hf ▸ f) d live allowed run

/-! ## Step congruence from a computed agreeing set -/

/-- The agreeing set after the instruction at `pc` from the one `K` gives there (`postList`, as
    `Lowered.exec_congr` uses it); `none` for an `ecall`, an unfetched or undecoded word. -/
def postAt (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap) (pc : Word) :
    Option (Ab RV64MixedLower.Reg) :=
  match fetch pc with
  | some raw =>
    match decodeFetched raw with
    | some op =>
      if op = .integer .ecall then none else
      match RV64MixedLower.lower (raw.1, op) with
      | some ops => postList (fun _ => 0) true (vAt K pc) (fun _ => true) ops
      | none => none
    | none => none
  | none => none

theorem postAt_spec {fetch : Word → Option (Width × BitVec 32)} {K : DeadMap} {pc : Word}
    {a : Ab RV64MixedLower.Reg} (h : postAt fetch K pc = some a)
    {raw : Width × BitVec 32} {op : Operation} (hf : fetch pc = some raw)
    (hd : decodeFetched raw = some op) :
    op ≠ .integer .ecall ∧ ∃ ops, RV64MixedLower.lower (raw.1, op) = some ops ∧
      postList (fun _ => 0) true (vAt K pc) (fun _ => true) ops = some a := by
  unfold postAt at h
  rw [hf] at h; simp only at h; rw [hd] at h; simp only at h
  by_cases he : op = .integer .ecall
  · rw [if_pos he] at h; cases h
  rw [if_neg he] at h
  refine ⟨he, ?_⟩
  cases hl : RV64MixedLower.lower (raw.1, op) with
  | none => rw [hl] at h; cases h
  | some ops => rw [hl] at h; exact ⟨ops, rfl, h⟩

/-- **Step congruence from the computed agreeing set**: as `step_congrV`, the successor's
    agreeing set covered by the computed one for the step actually taken. -/
theorem step_congr_post {img : Image} {Z : Word → Prop} {K : DeadMap}
    {s s' t : RV64Mixed.State} (st : RV64Mixed.Step img Perm.top s s')
    {a : Ab RV64MixedLower.Reg} (hp : postAt img.fetch K s.integer.pc = some a)
    (hF : ∀ f, a.2 f = true) (hcov : ∀ r, vAt K s'.integer.pc r = true → a.1 r = true)
    (miss : ∀ raw op, img.fetch s.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ RV64MixedLower.evs (raw.1, op) s, MissesRd Z e)
    (ag : AgV (vAt K s.integer.pc) Z s t) :
    ∃ t', RV64Mixed.Step img Perm.top t t' ∧ AgV (vAt K s'.integer.pc) Z s' t' := by
  cases st with
  | @exec raw op f d live allowed run =>
    obtain ⟨_, ops, hl, hpl⟩ := postAt_spec hp f d
    have hrun : ∀ u : RV64Mixed.State, isa.runAt (raw.1, op) ops u =
        (RV64MixedLower.outcome (raw.1, op) u, RV64MixedLower.evs (raw.1, op) u) :=
      fun u => RV64MixedLower.lower_run (raw.1, op) ops u hl
    have miss' : ∀ e ∈ (isa.runAt (raw.1, op) ops s).2, MissesRd Z e := by
      rw [hrun]; exact miss raw op f d
    obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
      Lowered.exec_congr isa (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _) hl hpl ag miss'
    · have h1 : RV64Mixed.exec raw.1 op s = none := h.1
      rw [h1] at run; cases run
    · have e1 : s1 = s' := by
        have : isa.exec (raw.1, op) s = RV64Mixed.exec raw.1 op s := rfl
        rw [this, run] at hs1; cases hs1; rfl
      subst e1
      have hpc : t.integer.pc = s.integer.pc := (MAgree.pc ag).symm
      have hxt : t.integer.exit = none := (agV_parts ag).2.2.1 ▸ live
      have hrs : (isa.runAt (raw.1, op) ops s).1 = .ok (RV64MixedLower.view s1) := by
        rw [hrun]; exact outcome_ok run
      have hrt : (isa.runAt (raw.1, op) ops t).1 = .ok (RV64MixedLower.view t1) := by
        rw [hrun]; exact outcome_ok (show RV64Mixed.exec raw.1 op t = some t1 from ht1)
      have hok : RV64Mixed.Allowed Perm.top op t :=
        (Lowered.instrOk_congr isa Perm.top hl ev hrs hrt).mp allowed
      refine ⟨t1, .exec (hpc ▸ f) d hxt hok ht1, ?_⟩
      exact ⟨fun r hr => ag1.reg r (hcov r hr), fun g _ => ag1.flag g (hF g), ag1.mem,
        ag1.pc, ag1.aux⟩

/-! ## From the scan -/

/-- **The scan gives the step fact** (`deadOk`, with H-miss for the reads). -/
theorem deadStepHyp_of_deadOk {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {D : Dom} {Z : Word → Prop} {K : DeadMap} (hdead : deadOk imgL.fetch D K = true)
    (hmiss : MissHypM E imgL P s0 D Z) : DeadStepHyp E imgL P s0 Z K := by
  intro l t l' reach hl hk hs ag st
  cases hks : K.lookup l.integer.pc with
  | none => rw [hks] at hk; cases hk
  | some ks =>
    have ⟨hD, _, hstep⟩ := deadOk_mem hdead hks
    exact step_congrV (imgR := imgL) st (hstep hs) rfl (hmiss l reach hl hD) ag

/-! ## The scan with exceptions and the jump contract -/

/-- At an exception pc: the instruction reads no register that may differ there and leaves the
    flags agreeing (its successor is dynamic, covered by `DeadJumpHyp`). -/
def deadJumpOk (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap) (pc : Word) : Bool :=
  match postAt fetch K pc with
  | some a => fAll a.2
  | none => false

/-- The registers agreeing after the instruction at `pc` (none if it is not computed). -/
def postV (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap) (pc : Word) :
    RV64MixedLower.Reg → Bool :=
  match postAt fetch K pc with
  | some a => a.1
  | none => fun _ => false

/-- **The dead map with exceptions**: as `deadOk`, but at a pc of `Xs` the static check is
    `deadJumpOk` (its successors are left to `DeadJumpHyp`). -/
def deadOkX (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap) (Xs : List Word) :
    Bool :=
  K.all fun p => !decide (D.mem p.1) &&
    if fetch p.1 = some (.ordinary, 0x00000073) then deadSysOk K p.1
    else if Xs.contains p.1 then deadJumpOk fetch K p.1 else deadStepOk fetch K p.1

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **Input contract H-deadjump**: a reached step from an exception pc of the dead map that
    keeps the process running lands at a pc whose agreeing registers are among those agreeing
    after the instruction (`postV`). For a `ret` of a function the continuation calls: it returns
    to a return site the dead map lists with no more dead registers. -/
def DeadJumpHyp (K : DeadMap) (Xs : List Word) : Prop :=
  ∀ l l', ReachedM E imgL P s0 l → inP P l → Xs.contains l.integer.pc = true →
    RV64Mixed.Step imgL Perm.top l l' → vLe (vAt K l'.integer.pc) (postV imgL.fetch K l.integer.pc) = true

end

theorem deadOkX_mem {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    {Xs : List Word} (h : deadOkX fetch D K Xs = true) {pc : Word} {ks : List NoCompiler.Reg}
    (hk : K.lookup pc = some ks) :
    ¬ D.mem pc ∧ (fetch pc = some (.ordinary, 0x00000073) → deadSysOk K pc = true) ∧
      (fetch pc ≠ some (.ordinary, 0x00000073) → Xs.contains pc = true → deadJumpOk fetch K pc = true) ∧
      (fetch pc ≠ some (.ordinary, 0x00000073) → Xs.contains pc = false → deadStepOk fetch K pc = true) := by
  have := List.all_eq_true.mp h _ (lookup_mem hk)
  rw [Bool.and_eq_true] at this
  obtain ⟨hD, hc⟩ := this
  refine ⟨by simpa using hD, fun he => ?_, fun he hx => ?_, fun he hx => ?_⟩
  · rw [if_pos he] at hc; exact hc
  · rw [if_neg he, if_pos hx] at hc; exact hc
  · rw [if_neg he, if_neg (by rw [hx]; decide)] at hc; exact hc

/-- `deadOk` is `deadOkX` without exceptions. -/
theorem deadOkX_nil {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    (h : deadOk fetch D K = true) : deadOkX fetch D K [] = true := by
  unfold deadOk at h; unfold deadOkX
  simpa using h

/-- In the region every register agrees (`deadOkX`). -/
theorem vAt_inX {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    {Xs : List Word} (h : deadOkX fetch D K Xs = true) {pc : Word} (hD : D.mem pc) :
    K.lookup pc = none := by
  cases hk : K.lookup pc with
  | none => rfl
  | some ks => exact absurd hD (deadOkX_mem h hk).1

/-- **The scan with exceptions and H-deadjump give the step fact.** -/
theorem deadStepHyp_of_scanX {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {D : Dom} {Z : Word → Prop} {K : DeadMap} {Xs : List Word}
    (hdead : deadOkX imgL.fetch D K Xs = true) (hmiss : MissHypM E imgL P s0 D Z)
    (hjump : DeadJumpHyp E imgL P s0 K Xs) : DeadStepHyp E imgL P s0 Z K := by
  intro l t l' reach hl hk hs ag st
  cases hks : K.lookup l.integer.pc with
  | none => rw [hks] at hk; cases hk
  | some ks =>
    have ⟨hD, _, hj, hstep⟩ := deadOkX_mem hdead hks
    cases hx : Xs.contains l.integer.pc with
    | false => exact step_congrV (imgR := imgL) st (hstep hs hx) rfl (hmiss l reach hl hD) ag
    | true =>
      have hjo := hj hs hx
      unfold deadJumpOk at hjo
      cases hp : postAt imgL.fetch K l.integer.pc with
      | none => rw [hp] at hjo; cases hjo
      | some a =>
        rw [hp] at hjo
        have hcov := hjump l l' reach hl hx st
        unfold postV at hcov; rw [hp] at hcov
        exact step_congr_post st hp (flagBit_all _ hjo) (fun r hr => vLe_sound hcov r hr)
          (hmiss l reach hl hD) ag

end NoCompiler.Rel.ReplaceMixed
