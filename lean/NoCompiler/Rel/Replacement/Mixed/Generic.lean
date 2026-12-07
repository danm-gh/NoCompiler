import NoCompiler.Rel.Replacement.Context
import NoCompiler.Rel.Replacement.Composition.Safe

/-!
# ISA-generic whole-program multi-region replacement

Abstracts the simulation core of `Rel/Replacement/Mixed` and `Rel/Replacement/Mixed/Multi`
over any ISA with a `Shared.IsaLowering w` (the same interface `Rel/Replacement/Context`
already uses for RV64, AArch64, and ARMv7E-M / Thumb-2).

- `MixedMach w`: an abstract machine over `L : IsaLowering w` with `Image`, `Env`, `fetch`,
  deterministic `step`, running predicate `live` (preserved by `MAgree`), optional syscall/handoff
  predicate `isHandoff`, and non-handoff step congruence modulo a memory zone `Z`.
- `MixedMach.ofLowering` / `MixedMach.ofBareLowering`: constructs a `MixedMach w` directly from
  any `L : IsaLowering w` whose lowered instructions are `sys`-free (using `Lowered.exec_congr`,
  `Lowered.instrOk_congr`, and `postList_all`).
- `Seg`, `Seg.Total`, `unionD`, `Disjoint`, `EntryHyps`, `CfiHyps`, `InvMM`, `atEntry_end`,
  `simMM`, `segMM`, `prefixMM`, `refineMM`: multi-region whole-program refinement and prefix
  refinement, completely independent of ISA encodings, register names, or word width `w`.
- `sysHyp_of_noHandoff`, `sysHyp_of_local`: generic H-sys discharge (vacuous on bare-metal ISAs
  and from environment locality on syscall ISAs).
- `totalRefine_of_step_iff`: transports `Core.TotalRefine` across pointwise-equivalent step
  relations (used to present AArch64 and Thumb-2 theorems directly on `A64.Step` / `Armv7em.Step`).
-/
namespace NoCompiler.Rel.Replace
open NoCompiler.Shared

section
variable {w : Nat} {R X : Type}

/-- Every expression evaluates only agreeing locations when all registers and flags agree. -/
theorem vok_all : ∀ (e : VExp w R), vok (fun _ : R => true) (fun _ => true) e = true
  | .lit _ | .reg _ | .pc | .flag _ => rfl
  | .not a | .zext _ a | .sext _ a => vok_all a
  | .bin _ a b => by simp [vok, vok_all a, vok_all b]

/-- Every condition evaluates only agreeing locations when all registers and flags agree. -/
theorem cok_all : ∀ (c : CExp w R), cok (fun _ : R => true) (fun _ => true) c = true
  | .tt | .flag _ => rfl
  | .eq a b | .ult a b | .slt a b => by simp [cok, vok_all a, vok_all b]
  | .not c => cok_all c
  | .and c d | .or c d => by simp [cok, cok_all c, cok_all d]

mutual
/-- No `sys` anywhere in the micro-operation (also inside `ite`). -/
def sysFreeOp : MOp w R X → Bool
  | .sys => false
  | .ite _ t e => sysFree t && sysFree e
  | _ => true

def sysFree : List (MOp w R X) → Bool
  | [] => true
  | op :: ops => sysFreeOp op && sysFree ops
end

@[simp] theorem sysFree_nil : sysFree ([] : List (MOp w R X)) = true := by
  simp [sysFree]

@[simp] theorem sysFree_cons (op : MOp w R X) (ops : List (MOp w R X)) :
    sysFree (op :: ops) = (sysFreeOp op && sysFree ops) := by
  simp [sysFree]

@[simp] theorem sysFree_append (a b : List (MOp w R X)) :
    sysFree (a ++ b) = (sysFree a && sysFree b) := by
  induction a with
  | nil => simp
  | cons op a ih => simp [ih, Bool.and_assoc]

variable [DecidableEq R]

theorem addR_all (d : R) : addR (fun _ : R => true) d = fun _ => true := by
  funext r; simp [addR]

theorem addRs_all (ds : List R) : addRs (fun _ : R => true) ds = fun _ => true := by
  funext r; simp [addRs]

omit [DecidableEq R] in
theorem fpost_all (f : FlagExp w R) :
    fpost (fun _ : R => true) (fun _ => true) f = fun _ => true := by
  funext b
  cases f <;> cases b <;>
    simp [fpost, vok_all, cok_all]

mutual
/-- With every register and flag agreeing, a `sys`-free micro-operation keeps them all. -/
theorem postOp_all (ar : X → Nat) : ∀ (op : MOp w R X), sysFreeOp op = true →
    postOp ar (fun _ : R => true) (fun _ => true) op = some (fun _ => true, fun _ => true)
  | .setReg d e, _ => by simp [postOp, vok_all, addR_all]
  | .load d _ a, _ => by simp [postOp, vok_all, addR_all]
  | .store _ a v, _ => by simp [postOp, vok_all]
  | .setFlags f, _ => by simp [postOp, fpost_all]
  | .setPc t, _ => by simp [postOp, vok_all]
  | .branch c t, _ => by simp [postOp, vok_all, cok_all]
  | .guard c, _ => by simp [postOp, cok_all]
  | .opaque x ds srcs, _ => by simp [postOp, allFlags, addRs_all]
  | .sys, h => by simp [sysFreeOp] at h
  | .ite c t e, h => by
    simp only [sysFreeOp, Bool.and_eq_true] at h
    simp only [postOp, cok_all, ite_true, postList_all ar false t h.1,
      postList_all ar false e h.2]
    rfl

/-- With every register and flag agreeing, a `sys`-free list keeps them all. -/
theorem postList_all (ar : X → Nat) (top : Bool) : ∀ (ops : List (MOp w R X)), sysFree ops = true →
    postList ar top (fun _ : R => true) (fun _ => true) ops = some (fun _ => true, fun _ => true)
  | [], _ => by simp [postList]
  | op :: ops, h => by
    simp only [sysFree_cons, Bool.and_eq_true] at h
    have hs : isSys op = false := by
      cases op <;> simp_all [isSys, sysFreeOp]
    simp only [postList, hs, Bool.false_and, postOp_all ar op h.1]
    exact postList_all ar top ops h.2
end

end

end NoCompiler.Rel.Replace

namespace NoCompiler.Rel.ReplaceMixedGeneric
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)

attribute [local instance] IsaLowering.decR

/-! ## Generic run and agreement lemmas -/

/-- Two states of `L : IsaLowering w` equal everywhere except memory in `Z`. -/
abbrev AgM {w : Nat} (L : IsaLowering w) (Z : BitVec w → Prop) (s t : L.State) : Prop :=
  MAgree (fun _ => true) (fun _ => true) Z (L.view s) (L.view t)

theorem agm_pc {w : Nat} {L : IsaLowering w} {Z : BitVec w → Prop} {s t : L.State}
    (ag : AgM L Z s t) : Ctx.pcOf L s = Ctx.pcOf L t := MAgree.pc ag

theorem agm_reg {w : Nat} {L : IsaLowering w} {Z : BitVec w → Prop} {s t : L.State}
    (ag : AgM L Z s t) (r : L.R) : (L.view s).reg r = (L.view t).reg r := MAgree.reg ag r rfl

theorem agm_flag {w : Nat} {L : IsaLowering w} {Z : BitVec w → Prop} {s t : L.State}
    (ag : AgM L Z s t) (f : FlagBit) : (L.view s).flags.get f = (L.view t).flags.get f :=
  MAgree.flag ag f rfl

theorem agm_mem {w : Nat} {L : IsaLowering w} {Z : BitVec w → Prop} {s t : L.State}
    (ag : AgM L Z s t) (x : BitVec w) (hx : ¬ Z x) : (L.view s).mem x = (L.view t).mem x :=
  MAgree.mem ag x hx

theorem agm_aux {w : Nat} {L : IsaLowering w} {Z : BitVec w → Prop} {s t : L.State}
    (ag : AgM L Z s t) : (L.view s).aux = (L.view t).aux := MAgree.aux ag

theorem agm_refl {w : Nat} (L : IsaLowering w) (Z : BitVec w → Prop) (s : L.State) :
    AgM L Z s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem agm_symm {w : Nat} {L : IsaLowering w} {Z : BitVec w → Prop} {s t : L.State}
    (ag : AgM L Z s t) : AgM L Z t s :=
  ⟨fun r h => (ag.reg r h).symm, fun f h => (ag.flag f h).symm,
    fun x hx => (ag.mem x hx).symm, ag.pc.symm, ag.aux.symm⟩

theorem agm_trans {w : Nat} {L : IsaLowering w} {Z : BitVec w → Prop} {a b c : L.State}
    (h1 : AgM L Z a b) (h2 : AgM L Z b c) : AgM L Z a c :=
  ⟨fun r h => (h1.reg r h).trans (h2.reg r h), fun f h => (h1.flag f h).trans (h2.flag f h),
    fun x hx => (h1.mem x hx).trans (h2.mem x hx), h1.pc.trans h2.pc, h1.aux.trans h2.aux⟩

/-- A run ends outside its domain. -/
theorem run_last {σ : Type} {R : σ → σ → Prop} {D : σ → Prop} {a b : σ} (run : Core.Run R D a b) :
    ¬ D b := by
  induction run with
  | done h => exact h
  | step _ _ _ ih => exact ih

/-- A run inside a running domain is a sequence of steps of the running process. -/
theorem run_steps {σ : Type} {step : σ → σ → Prop} {D L : σ → Prop} (hD : ∀ u, D u → L u)
    {a b : σ} (run : Core.Run step D a b) : Core.Steps step L a b := by
  induction run with
  | done => exact .refl _
  | step hin st _ ih => exact .step (hD _ hin) st ih

/-- A run whose domain is the singleton `(· = l)` consists of a single step (unless `l` steps to
    itself). -/
theorem run_eq_single {σ : Type} {R : σ → σ → Prop} {l l' : σ}
    (run : Core.Run R (· = l) l l') : R l l' ∧ l' ≠ l := by
  have h := Core.Run.single run
  exact ⟨h.1, h.2⟩

/-- A one-step segment on the right: the step, or none when the right state steps to itself. -/
theorem single_right {σ : Type} {R : σ → σ → Prop} (hdet : Core.Det R (fun _ => True)) {r r1 : σ}
    (st : R r r1) : Core.Run R (fun u => u = r ∧ ¬ R r r) r r1 := by
  by_cases hrr : R r r
  · have e : r1 = r := hdet r r1 r trivial st hrr
    subst e
    exact .done fun h => h.2 hrr
  · exact .step ⟨rfl, hrr⟩ st (.done fun h => hrr (h.1 ▸ st))

/-- The whole `w`-bit address space. -/
def fullDom (w : Nat) : Shared.Dom w := [(0, 2 ^ w)]

theorem fullDom_mem {w : Nat} (x : BitVec w) : (fullDom w).mem x := by
  simp only [fullDom, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq]
  simpa using BitVec.isLt x

/-- Step congruence for any `IsaLowering w` via `Ctx.step` when the fetched instruction lowers to
    a `sys`-free micro-op list and its reads miss `Z`. -/
theorem step_congr_of_lowering {w : Nat} (L : IsaLowering w) {codeL codeR : BitVec w → Option L.Instr}
    {P : Perm w} {Z : BitVec w → Prop} {s s' t : L.State}
    (st : Ctx.step L codeL P s s')
    (hf : codeL (Ctx.pcOf L s) = codeR (Ctx.pcOf L s))
    (hlow : ∀ i, codeL (Ctx.pcOf L s) = some i →
      ∃ ops, L.lower i = some ops ∧ sysFree ops = true)
    (miss : ∀ i ops, codeL (Ctx.pcOf L s) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view s)).2, MissesRd Z e)
    (ag : AgM L Z s t) :
    ∃ t', Ctx.step L codeR P t t' ∧ AgM L Z s' t' := by
  letI := L.decR
  obtain ⟨i, hci, hok, hex⟩ := st
  obtain ⟨ops, hl, hsf⟩ := hlow i hci
  have hp := postList_all (fun _ : L.X => 0) true ops hsf
  have hmiss' : ∀ e ∈ (L.runAt i ops s).2, MissesRd Z e := miss i ops hci hl
  obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
    Lowered.exec_congr L (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _) hl hp ag hmiss'
  · rw [hex] at h; cases h.1
  · rw [hex] at hs1; cases hs1
    have hrs : (L.runAt i ops s).1 = .ok (L.view s') := Ctx.run_ok_of_exec hl hex
    have hrt : (L.runAt i ops t).1 = .ok (L.view t1) := Ctx.run_ok_of_exec hl ht1
    have hokR : L.InstrOk P i t := (Lowered.instrOk_congr L P hl ev hrs hrt).mp hok
    have hpc : Ctx.pcOf L t = Ctx.pcOf L s := (agm_pc ag).symm
    exact ⟨t1, ⟨i, hpc ▸ hf ▸ hci, hokR, ht1⟩, ag1⟩

/-! ## Lowered-instruction step relation -/

/-- Decidable check that an instruction lowers to a `sys`-free micro-op list under `L`. -/
def lowerOk {w : Nat} (L : IsaLowering w) (i : L.Instr) : Bool :=
  (L.lower i).any sysFree

theorem lowerOk_spec {w : Nat} {L : IsaLowering w} {i : L.Instr} (h : lowerOk L i = true) :
    ∃ ops, L.lower i = some ops ∧ sysFree ops = true := by
  unfold lowerOk at h
  cases hl : L.lower i with
  | none => simp [hl] at h
  | some ops =>
    simp only [hl, Option.any_some] at h
    exact ⟨ops, rfl, h⟩

/-- A step of `Ctx.step L code P` whose fetched instruction lowers to a `sys`-free micro-op list.
    Matches `Ctx.step` wherever every fetched instruction lowers (and `sysFree` holds). -/
def LoweredStep {w : Nat} (L : IsaLowering w) (code : BitVec w → Option L.Instr) (P : Perm w)
    (s t : L.State) : Prop :=
  ∃ i ops, code (Ctx.pcOf L s) = some i ∧ L.lower i = some ops ∧ sysFree ops = true ∧
    L.InstrOk P i s ∧ L.exec i s = some t

theorem LoweredStep.to_ctx {w : Nat} {L : IsaLowering w} {code : BitVec w → Option L.Instr}
    {P : Perm w} {s t : L.State} (h : LoweredStep L code P s t) : Ctx.step L code P s t := by
  obtain ⟨i, _, hc, _, _, hok, hex⟩ := h
  exact ⟨i, hc, hok, hex⟩

theorem LoweredStep.of_ctx {w : Nat} {L : IsaLowering w} {code : BitVec w → Option L.Instr}
    {P : Perm w} {s t : L.State} (h : Ctx.step L code P s t)
    (hlow : ∀ i, code (Ctx.pcOf L s) = some i →
      ∃ ops, L.lower i = some ops ∧ sysFree ops = true) :
    LoweredStep L code P s t := by
  obtain ⟨i, hc, hok, hex⟩ := h
  obtain ⟨ops, hl, hsf⟩ := hlow i hc
  exact ⟨i, ops, hc, hl, hsf, hok, hex⟩

theorem LoweredStep.det {w : Nat} {L : IsaLowering w} {code : BitVec w → Option L.Instr}
    {P : Perm w} (D : L.State → Prop) : Core.Det (LoweredStep L code P) D :=
  fun _ _ _ _ h1 h2 => Ctx.step_det h1.to_ctx h2.to_ctx

theorem LoweredStep.congr {w : Nat} {L : IsaLowering w} {codeL codeR : BitVec w → Option L.Instr}
    {P : Perm w} {Z : BitVec w → Prop} {s s' t : L.State}
    (st : LoweredStep L codeL P s s')
    (hf : codeL (Ctx.pcOf L s) = codeR (Ctx.pcOf L s))
    (miss : ∀ i ops, codeL (Ctx.pcOf L s) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view s)).2, MissesRd Z e)
    (ag : AgM L Z s t) :
    ∃ t', LoweredStep L codeR P t t' ∧ AgM L Z s' t' := by
  obtain ⟨i, ops, hci, hl, hsf, hok, hex⟩ := st
  obtain ⟨t', ht', ag'⟩ := step_congr_of_lowering L ⟨i, hci, hok, hex⟩ hf
    (fun j hcj => by rw [hci] at hcj; cases hcj; exact ⟨ops, hl, hsf⟩) miss ag
  have hpc : Ctx.pcOf L t = Ctx.pcOf L s := (agm_pc ag).symm
  exact ⟨t', LoweredStep.of_ctx ht' (fun j hcj => by
    rw [hpc, ← hf, hci] at hcj; cases hcj; exact ⟨ops, hl, hsf⟩), ag'⟩

/-! ## Abstract machine for whole-program replacement -/

/-- **An abstract machine** for table-free multi-region whole-program replacement over an
    `IsaLowering w`. Reuses `L.view`, `Ctx.pcOf L`, `MAgree`, and `MissesRd` directly from
    `Rel/Replacement/Context`. -/
structure MixedMach (w : Nat) where
  L : IsaLowering w
  Image : Type
  Env : Type
  /-- Instruction fetched at `pc` in `img`. -/
  fetch : Image → BitVec w → Option L.Instr
  /-- One deterministic process step (hardware step or environment handoff). -/
  step : Env → Image → L.State → L.State → Prop
  step_det : ∀ E img D, Core.Det (step E img) D
  /-- Process-running predicate (preserved by `AgM`, typically a predicate on `(L.view s).aux`). -/
  live : L.State → Prop
  live_ag : ∀ {Z s t}, AgM L Z s t → (live s ↔ live t)
  /-- Whether `pc` in `img` is a syscall / environment handoff (`False` on bare-metal ISAs). -/
  isHandoff : Image → BitVec w → Prop
  /-- Non-handoff step congruence modulo `Z`. -/
  step_congr : ∀ {E imgL imgR Z s s' t},
    step E imgL s s' →
    ¬ isHandoff imgL (Ctx.pcOf L s) →
    fetch imgL (Ctx.pcOf L s) = fetch imgR (Ctx.pcOf L s) →
    (∀ i ops, fetch imgL (Ctx.pcOf L s) = some i → L.lower i = some ops →
      ∀ e ∈ (MOp.run L.I ops (L.view s)).2, MissesRd Z e) →
    AgM L Z s t →
    ∃ t', step E imgR t t' ∧ AgM L Z s' t'

/-- Construct a bare-metal `MixedMach w` (no syscalls / handoffs) directly from any
    `L : IsaLowering w`, using `LoweredStep L (fetch img) (Perm.top w)`. -/
def MixedMach.ofBareLowering {w : Nat} (L : IsaLowering w) (Image : Type)
    (fetch : Image → BitVec w → Option L.Instr)
    (live : L.State → Prop)
    (live_ag : ∀ {Z s t}, AgM L Z s t → (live s ↔ live t)) : MixedMach w where
  L := L
  Image := Image
  Env := Unit
  fetch := fetch
  step _ img := LoweredStep L (fetch img) (Perm.top w)
  step_det _ _ D := LoweredStep.det D
  live := live
  live_ag := live_ag
  isHandoff _ _ := False
  step_congr st _ hf miss ag := LoweredStep.congr st hf miss ag

/-- Construct a `MixedMach w` with syscalls / handoffs directly from `L : IsaLowering w` and an
    environment `Env`: non-handoff steps use `LoweredStep L (fetch img) (Perm.top w)`, while
    handoff pcs (`isHandoff img pc`) step via `envStep E s`. -/
def MixedMach.ofLowering {w : Nat} (L : IsaLowering w) (Image Env : Type)
    (fetch : Image → BitVec w → Option L.Instr)
    (live : L.State → Prop)
    (live_ag : ∀ {Z s t}, AgM L Z s t → (live s ↔ live t))
    (isHandoff : Image → BitVec w → Prop)
    (envStep : Env → L.State → L.State)
    (hdisj : ∀ img s t, LoweredStep L (fetch img) (Perm.top w) s t →
      ¬ isHandoff img (Ctx.pcOf L s)) : MixedMach w where
  L := L
  Image := Image
  Env := Env
  fetch := fetch
  step E img s t :=
    LoweredStep L (fetch img) (Perm.top w) s t ∨
      (isHandoff img (Ctx.pcOf L s) ∧ live s ∧ t = envStep E s)
  step_det E img D := by
    intro s a b hD ha hb
    rcases ha with sa | ⟨ha, _, rfl⟩ <;> rcases hb with sb | ⟨hb, _, rfl⟩
    · exact LoweredStep.det D s a b hD sa sb
    · exact absurd hb (hdisj img s a sa)
    · exact absurd ha (hdisj img s b sb)
    · rfl
  live := live
  live_ag := live_ag
  isHandoff := isHandoff
  step_congr st hnh hf miss ag := by
    rcases st with sl | ⟨hh, _, _⟩
    · obtain ⟨t', ht', ag'⟩ := LoweredStep.congr sl hf miss ag
      exact ⟨t', .inl ht', ag'⟩
    · exact absurd hh hnh

/-! ## Multi-region simulation, prefix refinement, and total refinement -/

section
variable {w : Nat} (M : MixedMach w)

/-- The process runs in domain `P`: pc in `P` and `live`. -/
def inP (P : Shared.Dom w) (s : M.L.State) : Prop :=
  P.mem (Ctx.pcOf M.L s) ∧ M.live s

theorem inP_full (s : M.L.State) : inP M (fullDom w) s ↔ M.live s :=
  ⟨fun h => h.2, fun h => ⟨fullDom_mem _, h⟩⟩

theorem inP_ag {P : Shared.Dom w} {Z : BitVec w → Prop} {l r : M.L.State}
    (ag : AgM M.L Z l r) : inP M P l ↔ inP M P r := by
  unfold inP
  rw [agm_pc ag, M.live_ag ag]

/-- States reached from `s0` by the process running in `P`. -/
abbrev Reached (E : M.Env) (imgL : M.Image) (P : Shared.Dom w) (s0 l : M.L.State) : Prop :=
  Core.Steps (M.step E imgL) (inP M P) s0 l

/-- A running state in region `D` is at its entry `e`. -/
def AtEntry (D : Shared.Dom w) (e : BitVec w) (l : M.L.State) : Prop :=
  M.live l → D.mem (Ctx.pcOf M.L l) → Ctx.pcOf M.L l = e

/-- A state outside `D` satisfies `AtEntry D e`. -/
theorem atEntry_of_out {D : Shared.Dom w} {e : BitVec w} {s : M.L.State}
    (h : ¬ D.mem (Ctx.pcOf M.L s)) : AtEntry M D e s :=
  fun _ hD => absurd hD h

/-- **H-cfi**: `s0` is in `D` only at `e`, and any step from a reached running state outside `D`
    enters `D` only at `e`. -/
def CfiHyp (E : M.Env) (imgL : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (D : Shared.Dom w) (e : BitVec w) : Prop :=
  AtEntry M D e s0 ∧
    ∀ l l', Reached M E imgL P s0 l → inP M P l → ¬ D.mem (Ctx.pcOf M.L l) →
      M.step E imgL l l' → AtEntry M D e l'

/-- **H-miss**: every reached running state outside `D` reads no byte of `Z`. -/
def MissHyp (E : M.Env) (imgL : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (D : Shared.Dom w) (Z : BitVec w → Prop) : Prop :=
  ∀ l, Reached M E imgL P s0 l → inP M P l → ¬ D.mem (Ctx.pcOf M.L l) →
    ∀ i ops, M.fetch imgL (Ctx.pcOf M.L l) = some i → M.L.lower i = some ops →
      ∀ e ∈ (MOp.run M.L.I ops (M.L.view l)).2, MissesRd Z e

/-- **H-sys**: at a reached handoff, the environment matches states equal modulo `Z`. -/
def SysHyp (E : M.Env) (imgL imgR : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (Z : BitVec w → Prop) : Prop :=
  ∀ l r l', Reached M E imgL P s0 l → M.isHandoff imgL (Ctx.pcOf M.L l) →
    AgM M.L Z l r → M.step E imgL l l' → ∃ r', M.step E imgR r r' ∧ AgM M.L Z l' r'

/-- On a machine with no handoffs (e.g. bare-metal Thumb-2), H-sys holds vacuously. -/
theorem sysHyp_of_noHandoff {E : M.Env} {imgL imgR : M.Image} {P : Shared.Dom w} {s0 : M.L.State}
    {Z : BitVec w → Prop} (hno : ∀ pc, ¬ M.isHandoff imgL pc) :
    SysHyp M E imgL imgR P s0 Z :=
  fun _ _ _ _ hh _ _ => absurd hh (hno _)

/-- **H-safe and H-term** from a `Core.Exec` (e.g. derived from a closed typed program). -/
theorem safe_term_of_exec {E : M.Env} {img : M.Image} {P : Shared.Dom w} {Q : M.L.State → Prop}
    {s0 : M.L.State} (h : Core.Exec (M.step E img) (inP M P) Q s0) :
    FaultFreeS (M.step E img) (inP M P) s0 ∧ TermS (M.step E img) (inP M P) s0 :=
  exec_iff_safe_term.mp (Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) h)

/-- **A segment certificate** for one replaced region on machine `M`: domain `D` (shared by both
    images), entry `e`, entry condition `Pre`, and the segment match property modulo `Z`. -/
structure Seg (E : M.Env) (imgL imgR : M.Image) (Z : BitVec w → Prop) where
  D : Shared.Dom w
  e : BitVec w
  Pre : M.L.State → Prop
  matchR : ∀ l r, M.live l → Ctx.pcOf M.L l = e → Pre l → AgM M.L Z l r →
    ∀ l', Core.Run (M.step E imgL) (inP M D) l l' →
      ∃ r', Core.Run (M.step E imgR) (inP M D) r r' ∧ AgM M.L Z l' r'

/-- The original's run in the region exists from every entry state satisfying `Pre`. -/
def Seg.Total {E : M.Env} {imgL imgR : M.Image} {Z : BitVec w → Prop}
    (g : Seg M E imgL imgR Z) : Prop :=
  ∀ l, M.live l → Ctx.pcOf M.L l = g.e → g.Pre l →
    ∃ l', Core.Run (M.step E imgL) (inP M g.D) l l'

/-- The union of the regions' domains. -/
def unionD {E : M.Env} {imgL imgR : M.Image} {Z : BitVec w → Prop}
    (gs : List (Seg M E imgL imgR Z)) : Shared.Dom w :=
  gs.flatMap (·.D)

theorem mem_unionD {E : M.Env} {imgL imgR : M.Image} {Z : BitVec w → Prop}
    {gs : List (Seg M E imgL imgR Z)} {pc : BitVec w} :
    (unionD M gs).mem pc ↔ ∃ g ∈ gs, g.D.mem pc := by
  simp [unionD, Shared.Dom.mem, List.any_flatMap]

/-- Pairwise the regions' domains are disjoint (or equal). -/
def Disjoint {E : M.Env} {imgL imgR : M.Image} {Z : BitVec w → Prop}
    (gs : List (Seg M E imgL imgR Z)) : Prop :=
  ∀ g ∈ gs, ∀ h ∈ gs, h.D = g.D ∨ ∀ pc, g.D.mem pc → ¬ h.D.mem pc

/-- **H-entry** for every region. -/
def EntryHyps (E : M.Env) (imgL imgR : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (Z : BitVec w → Prop) (gs : List (Seg M E imgL imgR Z)) : Prop :=
  ∀ g ∈ gs, ∀ l, Reached M E imgL P s0 l → inP M P l → Ctx.pcOf M.L l = g.e → g.Pre l

/-- **H-cfi** for every region. -/
def CfiHyps (E : M.Env) (imgL imgR : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (Z : BitVec w → Prop) (gs : List (Seg M E imgL imgR Z)) : Prop :=
  ∀ g ∈ gs, CfiHyp M E imgL P s0 g.D g.e

/-- The relation at segment boundaries: the left state is reached, every region is entered only at
    its entry, and the two states agree modulo `Z`. -/
abbrev InvMM (E : M.Env) (imgL imgR : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (Z : BitVec w → Prop) (gs : List (Seg M E imgL imgR Z)) (l r : M.L.State) : Prop :=
  Reached M E imgL P s0 l ∧ AgM M.L Z l r ∧ ∀ g ∈ gs, AtEntry M g.D g.e l

variable {E : M.Env} {imgL imgR : M.Image} {P : Shared.Dom w} {s0 : M.L.State}
  {Z : BitVec w → Prop} {gs : List (Seg M E imgL imgR Z)}

/-- **The end of a region's run is at every other region's entry.** -/
theorem atEntry_end (g h : Seg M E imgL imgR Z)
    (hgh : h.D = g.D ∨ ∀ pc, g.D.mem pc → ¬ h.D.mem pc)
    (hcfi : CfiHyp M E imgL P s0 h.D h.e) (hsub : ∀ pc, g.D.mem pc → P.mem pc)
    {u v : M.L.State} (run : Core.Run (M.step E imgL) (inP M g.D) u v) :
    Reached M E imgL P s0 u → (inP M g.D u ∨ AtEntry M h.D h.e u) → AtEntry M h.D h.e v := by
  induction run with
  | done hn =>
    intro _ h0
    rcases h0 with h0 | h0
    · exact absurd h0 hn
    · exact h0
  | @step u u1 _ hin st _ ih =>
    intro reach _
    have hu : inP M P u := ⟨hsub _ hin.1, hin.2⟩
    refine ih (reach.trans (.step hu st (.refl _))) ?_
    by_cases h1 : inP M g.D u1
    · exact .inl h1
    · refine .inr ?_
      rcases hgh with he | hd
      · intro hl hD
        exact absurd ⟨he ▸ hD, hl⟩ h1
      · exact hcfi.2 u u1 reach hu (hd _ hin.1) st

/-- **Multi-region relational simulation** over any `MixedMach w`. -/
theorem simMM (hdisj : Disjoint M gs)
    (hfetch : ∀ pc, ¬ (unionD M gs).mem pc → M.fetch imgL pc = M.fetch imgR pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (hcfi : CfiHyps M E imgL imgR P s0 Z gs) (hentry : EntryHyps M E imgL imgR P s0 Z gs)
    (hmiss : MissHyp M E imgL P s0 (unionD M gs) Z) (hsys : SysHyp M E imgL imgR P s0 Z) :
    Core.RelSim (M.step E imgL) (M.step E imgR) (inP M P) (inP M P)
      (InvMM M E imgL imgR P s0 Z gs) (InvMM M E imgL imgR P s0 Z gs) where
  dom _ _ h := inP_ag M h.2.1
  final _ _ h _ := h
  seg l r h hl := by
    obtain ⟨reach, ag, hat⟩ := h
    by_cases hU : (unionD M gs).mem (Ctx.pcOf M.L l)
    · obtain ⟨g, hg, hD⟩ := (mem_unionD M).mp hU
      have hpc := hat g hg hl.2 hD
      have hpre := hentry g hg l reach hl hpc
      have hsubL : ∀ u, inP M g.D u → inP M P u := fun _ hu => ⟨hsub g hg _ hu.1, hu.2⟩
      refine ⟨inP M g.D, inP M g.D, ⟨hD, hl.2⟩, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := g.matchR l r hl.2 hpc hpre ag l' run
      exact ⟨r', hr', reach.trans (run_steps hsubL run), ag',
        fun h hh => atEntry_end M g h (hdisj g hg h hh) (hcfi h hh) (hsub g hg) run reach
          (.inl ⟨hD, hl.2⟩)⟩
    · have hD : ∀ h ∈ gs, ¬ h.D.mem (Ctx.pcOf M.L l) := fun h hh hm =>
        hU ((mem_unionD M).mpr ⟨h, hh, hm⟩)
      refine ⟨(· = l), fun u => u = r ∧ ¬ M.step E imgR r r, rfl, fun _ hu => hu ▸ hl,
        fun _ hu => hu.1 ▸ (inP_ag M ag).mp hl, fun l' run => ?_⟩
      obtain ⟨st, _⟩ := run_eq_single run
      have reach' : Reached M E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', M.step E imgR r r' ∧ AgM M.L Z l' r' := by
        by_cases hs : M.isHandoff imgL (Ctx.pcOf M.L l)
        · exact hsys l r l' reach hs ag st
        · exact M.step_congr st hs (hfetch _ hU) (hmiss l reach hl hU) ag
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (M.step_det E imgR _) sr, reach', ag',
        fun h hh => (hcfi h hh).2 l l' reach hl (hD h hh) st⟩

/-- **Multi-region non-empty candidate segment** (for prefix refinement without H-term). -/
theorem segMM (hdisj : Disjoint M gs)
    (hfetch : ∀ pc, ¬ (unionD M gs).mem pc → M.fetch imgL pc = M.fetch imgR pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (hsafe : FaultFreeS (M.step E imgL) (inP M P) s0) (htot : ∀ g ∈ gs, g.Total)
    (hcfi : CfiHyps M E imgL imgR P s0 Z gs) (hentry : EntryHyps M E imgL imgR P s0 Z gs)
    (hmiss : MissHyp M E imgL P s0 (unionD M gs) Z) (hsys : SysHyp M E imgL imgR P s0 Z)
    (l r : M.L.State) (inv : InvMM M E imgL imgR P s0 Z gs l r) (hr : inP M P r) :
    ∃ l' r' r1, M.step E imgR r r1 ∧ Core.Steps (M.step E imgR) (inP M P) r1 r' ∧
      InvMM M E imgL imgR P s0 Z gs l' r' := by
  obtain ⟨reach, ag, hat⟩ := inv
  have hl : inP M P l := (inP_ag M ag).mpr hr
  by_cases hU : (unionD M gs).mem (Ctx.pcOf M.L l)
  · obtain ⟨g, hg, hD⟩ := (mem_unionD M).mp hU
    have hpc := hat g hg hl.2 hD
    have hpre := hentry g hg l reach hl hpc
    have hsubL : ∀ u, inP M g.D u → inP M P u := fun _ hu => ⟨hsub g hg _ hu.1, hu.2⟩
    obtain ⟨l', run⟩ := htot g hg l hl.2 hpc hpre
    obtain ⟨r', hr', ag'⟩ := g.matchR l r hl.2 hpc hpre ag l' run
    have inv' : InvMM M E imgL imgR P s0 Z gs l' r' :=
      ⟨reach.trans (run_steps hsubL run), ag',
        fun h hh => atEntry_end M g h (hdisj g hg h hh) (hcfi h hh) (hsub g hg) run reach
          (.inl ⟨hD, hl.2⟩)⟩
    have hrD : inP M g.D r := (inP_ag M ag).mp ⟨hD, hl.2⟩
    cases hr' with
    | done h => exact absurd hrD h
    | step _ st rest => exact ⟨_, r', _, st, run_steps hsubL rest, inv'⟩
  · have hD : ∀ h ∈ gs, ¬ h.D.mem (Ctx.pcOf M.L l) := fun h hh hm =>
      hU ((mem_unionD M).mpr ⟨h, hh, hm⟩)
    obtain ⟨l1, st⟩ := hsafe l reach hl
    have reach' : Reached M E imgL P s0 l1 := reach.trans (.step hl st (.refl _))
    have hr1 : ∃ r1, M.step E imgR r r1 ∧ AgM M.L Z l1 r1 := by
      by_cases hs : M.isHandoff imgL (Ctx.pcOf M.L l)
      · exact hsys l r l1 reach hs ag st
      · exact M.step_congr st hs (hfetch _ hU) (hmiss l reach hl hU) ag
    obtain ⟨r1, sr, ag1⟩ := hr1
    exact ⟨l1, r1, r1, sr, .refl _, reach', ag1,
      fun h hh => (hcfi h hh).2 l l1 reach hl (hD h hh) st⟩

/-- The start relation: `s0` in no region strictly inside (H-cfi's start clause). -/
theorem inv_start (hcfi : CfiHyps M E imgL imgR P s0 Z gs) {r0 : M.L.State}
    (ag0 : AgM M.L Z s0 r0) : InvMM M E imgL imgR P s0 Z gs s0 r0 :=
  ⟨.refl _, ag0, fun g hg => (hcfi g hg).1⟩

/-- **Multi-region prefix refinement** (no termination needed; uses `Seg.Total` per region). -/
theorem prefixMM (hdisj : Disjoint M gs)
    (hfetch : ∀ pc, ¬ (unionD M gs).mem pc → M.fetch imgL pc = M.fetch imgR pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    {r0 : M.L.State} (ag0 : AgM M.L Z s0 r0)
    (hsafe : FaultFreeS (M.step E imgL) (inP M P) s0) (htot : ∀ g ∈ gs, g.Total)
    (hcfi : CfiHyps M E imgL imgR P s0 Z gs) (hentry : EntryHyps M E imgL imgR P s0 Z gs)
    (hmiss : MissHyp M E imgL P s0 (unionD M gs) Z) (hsys : SysHyp M E imgL imgR P s0 Z)
    {x : M.L.State} (hx : Core.Steps (M.step E imgR) (inP M P) r0 x) :
    ∃ l r, Reached M E imgL P s0 l ∧ Core.Steps (M.step E imgR) (inP M P) x r ∧ AgM M.L Z l r := by
  obtain ⟨l, r, ⟨reach, ag, _⟩, hxr⟩ := Core.prefix_of_segs' (M.step_det E imgR _)
    (segMM M hdisj hfetch hsub hsafe htot hcfi hentry hmiss hsys) (inv_start M hcfi ag0) hx
  exact ⟨l, r, reach, hxr, ag⟩

/-- **Multi-region whole-program total refinement** over any `MixedMach w`. -/
theorem refineMM (hdisj : Disjoint M gs)
    (hfetch : ∀ pc, ¬ (unionD M gs).mem pc → M.fetch imgL pc = M.fetch imgR pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    {r0 : M.L.State} (ag0 : AgM M.L Z s0 r0)
    (hsafe : FaultFreeS (M.step E imgL) (inP M P) s0)
    (hterm : TermS (M.step E imgL) (inP M P) s0)
    (hcfi : CfiHyps M E imgL imgR P s0 Z gs) (hentry : EntryHyps M E imgL imgR P s0 Z gs)
    (hmiss : MissHyp M E imgL P s0 (unionD M gs) Z) (hsys : SysHyp M E imgL imgR P s0 Z) :
    Core.TotalRefine (M.step E imgL) (M.step E imgR) (inP M P) (inP M P)
      (InvMM M E imgL imgR P s0 Z gs) s0 r0 :=
  (simMM M hdisj hfetch hsub hcfi hentry hmiss hsys).totalRefine
    (M.step_det E imgR _) (inv_start M hcfi ag0) (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

end

/-! ## Transporting `Core.Run`, `Core.Steps`, and `Core.TotalRefine` across equivalent steps -/

theorem run_of_step_iff {σ : Type} {S1 S2 : σ → σ → Prop} {D1 D2 : σ → Prop}
    (hD : ∀ s, D1 s ↔ D2 s) (hS : ∀ s t, D1 s → (S1 s t ↔ S2 s t))
    {a b : σ} (run : Core.Run S1 D1 a b) : Core.Run S2 D2 a b := by
  induction run with
  | done h => exact .done (fun h2 => h ((hD _).mpr h2))
  | step hin st _ ih => exact .step ((hD _).mp hin) ((hS _ _ hin).mp st) ih

theorem steps_of_step_iff {σ : Type} {S1 S2 : σ → σ → Prop} {D1 D2 : σ → Prop}
    (hD : ∀ s, D1 s ↔ D2 s) (hS : ∀ s t, D1 s → (S1 s t ↔ S2 s t))
    {a b : σ} (st : Core.Steps S1 D1 a b) : Core.Steps S2 D2 a b := by
  induction st with
  | refl => exact .refl _
  | step hin s _ ih => exact .step ((hD _).mp hin) ((hS _ _ hin).mp s) ih

theorem reach_of_step_iff {σ : Type} {S1 S2 : σ → σ → Prop} {D1 D2 Q : σ → Prop}
    (hD : ∀ s, D1 s ↔ D2 s) (hS : ∀ s t, D1 s → (S1 s t ↔ S2 s t))
    {a : σ} (h : Core.Reach S1 D1 Q a) : Core.Reach S2 D2 Q a := by
  induction h with
  | done hq => exact .done hq
  | step hin hex _ ih =>
    obtain ⟨t, st⟩ := hex
    exact .step ((hD _).mp hin) ⟨t, (hS _ _ hin).mp st⟩ (fun t' st' => ih t' ((hS _ _ hin).mpr st'))

theorem exec_of_step_iff {σ : Type} {S1 S2 : σ → σ → Prop} {D1 D2 Q : σ → Prop}
    (hD : ∀ s, D1 s ↔ D2 s) (hS : ∀ s t, D1 s → (S1 s t ↔ S2 s t))
    {a : σ} (h : Core.Exec S1 D1 Q a) : Core.Exec S2 D2 Q a :=
  Core.Reach.mono (fun _ ⟨hn, hq⟩ => ⟨fun hd => hn ((hD _).mpr hd), hq⟩)
    (reach_of_step_iff hD hS h)

theorem totalRefine_of_step_iff {σ : Type} {L1 L2 R1 R2 : σ → σ → Prop} {DL1 DL2 DR1 DR2 : σ → Prop}
    {Post : σ → σ → Prop} {l0 r0 : σ}
    (hDL : ∀ s, DL1 s ↔ DL2 s) (hDR : ∀ s, DR1 s ↔ DR2 s)
    (hL : ∀ s t, DL1 s → (L1 s t ↔ L2 s t)) (hR : ∀ s t, DR1 s → (R1 s t ↔ R2 s t))
    (h : Core.TotalRefine L1 R1 DL1 DR1 Post l0 r0) :
    Core.TotalRefine L2 R2 DL2 DR2 Post l0 r0 :=
  ⟨fun r hr2 => by
      have hr1 := run_of_step_iff (fun s => (hDR s).symm)
        (fun s t hs => (hR s t ((hDR s).mpr hs)).symm) hr2
      obtain ⟨l, hl1, hp⟩ := h.1 r hr1
      exact ⟨l, run_of_step_iff hDL hL hl1, hp⟩,
    fun hL2 => exec_of_step_iff hDR hR (h.2 (exec_of_step_iff (fun s => (hDL s).symm)
      (fun s t hs => (hL s t ((hDL s).mpr hs)).symm) hL2))⟩

end NoCompiler.Rel.ReplaceMixedGeneric
