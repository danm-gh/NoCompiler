import NoCompiler.Rel.Replacement.Mixed.Generic
import NoCompiler.Rel.Replacement.Mixed.Multi
import NoCompiler.Rel.Replacement.Mixed.AArch64Scan

/-!
# Out-of-place and hot-patch replacement on non-contiguous domains

Generalizes `Mixed/Generic.lean` (`Seg`, `refineMM`) from in-place replacement (candidate fits in
the original's slot) to **out-of-place** and **hot-patch** replacement inside the existing `.text`
segment (no ELF layout or `PT_LOAD` change):

1. **ISA-generic (`NoCompiler.Rel.ReplaceMixedOutOfPlace`)** over any `MixedMach w`:
   - `steps_trans_run`, `run_widen`, `run_narrow`: run-domain transport for non-contiguous domains
     `D = slot ++ placement`;
   - `run_congr_suffix`: identity-suffix simulation for untouched original instructions after a
     hot-patch fallback;
   - `Seg.ofOutOfPlace`: builds a `Generic.Seg` on non-contiguous `D` from an entry jump `e → T`
     and a region match at `(e, T)`;
   - `hotPatch_match` / `Seg.ofHotPatch`: hot-patch composition splitting on an arbitrary
     `Guard : M.L.State → Prop` (fast path on `Guard`, fallback + identity suffix on `¬ Guard`),
     parameterized by post-relation `Post` so both zone-0 (`AgM`) and zone-`N` (`DeadStack`)
     reuse the same lemma.
2. **RV64 (`NoCompiler.Rel.ReplaceMixedOutOfPlaceRV64`)**:
   - `bindJumpB` / `jal_step`: 4-byte `jal x0, off` entry jump `e → T` (zero scratch registers);
   - `typedSegOutOfPlace`: lifts RV64 `regionChecks` with `fnL.entry = e`, `fnR.entry = T`, and
     non-contiguous `D = regionDL fnL [] ++ regionDR fnR []` directly into `ReplaceMixedMulti.Seg`.
3. **AArch64 (`NoCompiler.Rel.ReplaceMixedOutOfPlaceA64`)**:
   - `bindJumpB` / `b_step`: 4-byte `b off` entry jump `e → T` (zero scratch registers);
   - `typedSegOutOfPlace`: lifts AArch64 `regionChecks` with `fnL.entry = e`, `fnR.entry = T`, and
     non-contiguous `D = regionDL fnL [] ++ regionDR fnR []` directly into `ReplaceMixedA64Elf.Seg`.
-/

/-! ## 1. ISA-generic out-of-place and hot-patch core -/

namespace NoCompiler.Rel.ReplaceMixedOutOfPlace
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceMixedGeneric

variable {w : Nat}

local instance {L : IsaLowering w} : DecidableEq L.R := L.decR

/-- The end state of any finished run lies outside `D`. -/
theorem run_done {σ : Type} {S : σ → σ → Prop} {D : σ → Prop} {a b : σ}
    (run : Core.Run S D a b) : ¬ D b := by
  induction run with
  | done h => exact h
  | step _ _ _ ih => exact ih

/-- Determinism of finished runs under a deterministic step relation. -/
theorem run_det {σ : Type} {S : σ → σ → Prop} {D : σ → Prop} (hdet : Core.Det S D)
    {a b c : σ} (r1 : Core.Run S D a b) (r2 : Core.Run S D a c) : b = c := by
  induction r1 with
  | done h =>
    cases r2 with
    | done _ => rfl
    | step hin _ _ => exact absurd hin h
  | step hin st1 _ ih =>
    cases r2 with
    | done h => exact absurd hin h
    | step _ st2 rest2 =>
      have hEq := hdet _ _ _ hin st1 st2
      subst hEq
      exact ih rest2

/-- Prepend a finite sequence of steps inside `D` to a finished run inside `D`. -/
theorem steps_trans_run {σ : Type} {S : σ → σ → Prop} {D : σ → Prop} {a b c : σ}
    (st : Core.Steps S D a b) (run : Core.Run S D b c) : Core.Run S D a c := by
  induction st with
  | refl => exact run
  | step hin s _ ih => exact .step hin s (ih run)

/-- Widen a run's domain from `D1` to `D2` when `D1 ⊆ D2` and the end state already exits `D2`. -/
theorem run_widen {σ : Type} {S : σ → σ → Prop} {D1 D2 : σ → Prop} {a b : σ}
    (hsub : ∀ u, D1 u → D2 u) (hout : ¬ D2 b) (run : Core.Run S D1 a b) : Core.Run S D2 a b := by
  induction run with
  | done _ => exact .done hout
  | step hin s _ ih => exact .step (hsub _ hin) s (ih hout)

/-- Narrow a run's domain from `D2` to `D1` when `D1 ⊆ D2`, `S` is deterministic, and `a` has a
    run inside `D1` whose exit state is outside `D2`. -/
theorem run_narrow {σ : Type} {S : σ → σ → Prop} {D1 D2 : σ → Prop} {a b : σ}
    (hdet : Core.Det S D2) (hsub : ∀ u, D1 u → D2 u)
    (h1 : ∃ b1, Core.Run S D1 a b1 ∧ ¬ D2 b1) (run : Core.Run S D2 a b) : Core.Run S D1 a b := by
  obtain ⟨b1, r1, hout⟩ := h1
  have r2 : Core.Run S D2 a b1 := run_widen hsub hout r1
  have heq : b = b1 := run_det hdet run r2
  exact heq ▸ r1

/-- Membership in a two-range non-contiguous domain `[(lo1, n1), (lo2, n2)]`. -/
theorem dom_mem_pair {lo1 lo2 x : BitVec w} {n1 n2 : Nat} :
    Shared.Dom.mem ([(lo1, n1), (lo2, n2)] : Shared.Dom w) x ↔
      (x - lo1).toNat < n1 ∨ (x - lo2).toNat < n2 := by
  simp [Shared.Dom.mem]

/-- Membership in an appended non-contiguous domain `D1 ++ D2`. -/
theorem dom_mem_append {D1 D2 : Shared.Dom w} {x : BitVec w} :
    (D1 ++ D2).mem x ↔ D1.mem x ∨ D2.mem x := by
  simp [Shared.Dom.mem, List.any_append]

/-- **Generic identity-suffix simulation**: if along a finished original run `l →* l'` inside `D`,
    every visited state `u ∈ inP M D` fetches the exact same instruction in `imgL` and `imgR`,
    is not a syscall/handoff, and all its memory reads miss `Z`, then starting from `r` agreeing
    with `l` modulo `Z`, `imgR` matches the run step-for-step inside `D` ending at `r'` with
    `AgM M.L Z l' r'`. -/
theorem run_congr_suffix (M : MixedMach w) {E : M.Env} {imgL imgR : M.Image}
    {D : Shared.Dom w} {Z : BitVec w → Prop} {l r l' : M.L.State}
    (runL : Core.Run (M.step E imgL) (inP M D) l l')
    (hfetch : ∀ u, Core.Steps (M.step E imgL) (inP M D) l u → inP M D u →
      M.fetch imgL (Ctx.pcOf M.L u) = M.fetch imgR (Ctx.pcOf M.L u))
    (hnh : ∀ u, Core.Steps (M.step E imgL) (inP M D) l u → inP M D u →
      ¬ M.isHandoff imgL (Ctx.pcOf M.L u))
    (hmiss : ∀ u, Core.Steps (M.step E imgL) (inP M D) l u → inP M D u →
      ∀ i ops, M.fetch imgL (Ctx.pcOf M.L u) = some i → M.L.lower i = some ops →
        ∀ e ∈ (MOp.run M.L.I ops (M.L.view u)).2, MissesRd Z e)
    (ag : AgM M.L Z l r) :
    ∃ r', Core.Run (M.step E imgR) (inP M D) r r' ∧ AgM M.L Z l' r' := by
  induction runL generalizing r with
  | @done s hdone =>
    exact ⟨r, .done (fun hr => hdone ((inP_ag M ag).mpr hr)), ag⟩
  | @step u v w' hu st rest ih =>
    have hf := hfetch u (.refl _) hu
    have hn := hnh u (.refl _) hu
    have hm := hmiss u (.refl _) hu
    obtain ⟨r1, stR, ag1⟩ := M.step_congr st hn hf hm ag
    have hrD : inP M D r := (inP_ag M ag).mp hu
    obtain ⟨r', runR, ag'⟩ := ih
      (fun x hx hxD => hfetch x (.step hu st hx) hxD)
      (fun x hx hxD => hnh x (.step hu st hx) hxD)
      (fun x hx hxD => hmiss x (.step hu st hx) hxD)
      ag1
    exact ⟨r', .step hrD stR runR, ag'⟩

/-- **Out-of-place segment certificate**: builds a `Generic.Seg` on a non-contiguous domain `D`
    (typically `slot ++ placement`) from a jump sequence `r →* rT` inside `D` and a region match
    from `(l, rT)` at `(e, T)`. -/
def Seg.ofOutOfPlace (M : MixedMach w) {E : M.Env} {imgL imgR : M.Image} {Z : BitVec w → Prop}
    (D : Shared.Dom w) (e T : BitVec w) (Pre : M.L.State → Prop)
    (hjump : ∀ l r, M.live l → Ctx.pcOf M.L l = e → Pre l → AgM M.L Z l r →
      ∃ rT, Core.Steps (M.step E imgR) (inP M D) r rT ∧ Ctx.pcOf M.L rT = T ∧
        ∀ l', Core.Run (M.step E imgL) (inP M D) l l' →
          ∃ r', Core.Run (M.step E imgR) (inP M D) rT r' ∧ AgM M.L Z l' r') :
    Seg M E imgL imgR Z where
  D := D
  e := e
  Pre := Pre
  matchR l r hl hpc hpre ag l' runL := by
    obtain ⟨rT, stJump, _, hmatch⟩ := hjump l r hl hpc hpre ag
    obtain ⟨r', runR, ag'⟩ := hmatch l' runL
    exact ⟨r', steps_trans_run stJump runR, ag'⟩

/-- **Hot-patch match theorem (ISA-generic, arbitrary `Prop` guard, arbitrary post-relation `Post`)**:
    splits on `Classical.em (Guard l)`:
    - `Guard l`: candidate jumps `r →* rT` and runs the fast path (`hfast`);
    - `¬ Guard l`: original advances across its displaced prologue, candidate jumps `r →* rT`,
      runs the guard false branch + displaced-prologue replay (`hfalse`) to reach `r_k` agreeing
      modulo `Z` with `l_k`, and the untouched original body matches step-for-step via
      `run_congr_suffix` (`hpost_ag` lifts `AgM` to `Post`, so zone-0 and zone-`N` share one
      proof). -/
theorem hotPatch_match (M : MixedMach w) {E : M.Env} {imgL imgR : M.Image}
    {D : Shared.Dom w} {Z : BitVec w → Prop}
    {Guard : M.L.State → Prop} {Post : M.L.State → M.L.State → Prop}
    {l r l' : M.L.State}
    (hpost_ag : ∀ u v, AgM M.L Z u v → Post u v)
    (hjump : ∃ rT, Core.Steps (M.step E imgR) (inP M D) r rT ∧
      (Guard l → ∀ l', Core.Run (M.step E imgL) (inP M D) l l' →
        ∃ r', Core.Run (M.step E imgR) (inP M D) rT r' ∧ Post l' r') ∧
      (¬ Guard l →
        ∃ l_k r_k, Core.Run (M.step E imgL) (inP M D) l_k l' ∧
          Core.Steps (M.step E imgR) (inP M D) rT r_k ∧
          AgM M.L Z l_k r_k ∧
          (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
            M.fetch imgL (Ctx.pcOf M.L u) = M.fetch imgR (Ctx.pcOf M.L u)) ∧
          (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
            ¬ M.isHandoff imgL (Ctx.pcOf M.L u)) ∧
          (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
            ∀ i ops, M.fetch imgL (Ctx.pcOf M.L u) = some i → M.L.lower i = some ops →
              ∀ e ∈ (MOp.run M.L.I ops (M.L.view u)).2, MissesRd Z e)))
    (runL : Core.Run (M.step E imgL) (inP M D) l l') :
    ∃ r', Core.Run (M.step E imgR) (inP M D) r r' ∧ Post l' r' := by
  obtain ⟨rT, stJump, hfast, hfalse⟩ := hjump
  by_cases hg : Guard l
  · obtain ⟨r', runR, hpost⟩ := hfast hg l' runL
    exact ⟨r', steps_trans_run stJump runR, hpost⟩
  · obtain ⟨l_k, r_k, runLk, stFalse, agk, hfetch, hnh, hmiss⟩ := hfalse hg
    obtain ⟨r', runR, ag'⟩ := run_congr_suffix M runLk hfetch hnh hmiss agk
    exact ⟨r', steps_trans_run stJump (steps_trans_run stFalse runR), hpost_ag l' r' ag'⟩

/-- **Hot-patch segment certificate (zone 0)**: instantiates `hotPatch_match` with
    `Post := AgM M.L Z` into a `Generic.Seg` for `refineMM`. -/
def Seg.ofHotPatch (M : MixedMach w) {E : M.Env} {imgL imgR : M.Image} {Z : BitVec w → Prop}
    (D : Shared.Dom w) (e : BitVec w) (Pre Guard : M.L.State → Prop)
    (hmatch : ∀ l r, M.live l → Ctx.pcOf M.L l = e → Pre l → AgM M.L Z l r →
      ∀ l', Core.Run (M.step E imgL) (inP M D) l l' →
      ∃ rT, Core.Steps (M.step E imgR) (inP M D) r rT ∧
        (Guard l → ∀ l'', Core.Run (M.step E imgL) (inP M D) l l'' →
          ∃ r', Core.Run (M.step E imgR) (inP M D) rT r' ∧ AgM M.L Z l'' r') ∧
        (¬ Guard l →
          ∃ l_k r_k, Core.Run (M.step E imgL) (inP M D) l_k l' ∧
            Core.Steps (M.step E imgR) (inP M D) rT r_k ∧
            AgM M.L Z l_k r_k ∧
            (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
              M.fetch imgL (Ctx.pcOf M.L u) = M.fetch imgR (Ctx.pcOf M.L u)) ∧
            (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
              ¬ M.isHandoff imgL (Ctx.pcOf M.L u)) ∧
            (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
              ∀ i ops, M.fetch imgL (Ctx.pcOf M.L u) = some i → M.L.lower i = some ops →
                ∀ e ∈ (MOp.run M.L.I ops (M.L.view u)).2, MissesRd Z e))) :
    Seg M E imgL imgR Z where
  D := D
  e := e
  Pre := Pre
  matchR l r hl hpc hpre ag l' runL :=
    hotPatch_match M (fun _ _ h => h) (hmatch l r hl hpc hpre ag l' runL) runL

end NoCompiler.Rel.ReplaceMixedOutOfPlace

/-! ## 2. RV64 out-of-place typed bridge -/

namespace NoCompiler.Rel.ReplaceMixedOutOfPlaceRV64
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv stepOf regionChecks regionChecks_sound regionDL regionDR
  outsAll agree_of_obs run_regs0)
open NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.ReplaceMixedMulti
open NoCompiler.Rel.ReplaceMixedOutOfPlace

/-- Check that `img` holds a 4-byte RV64 unconditional jump `jal x0, off` at `fromPc` targeting
    the 2-aligned address `toPc`. -/
def bindJumpF (fetch : Word → Option (RV64Mixed.Width × BitVec 32)) (fromPc toPc : Word) : Bool :=
  match fetch fromPc with
  | some (.ordinary, w) =>
    match RV64Mixed.decodeOrdinary w with
    | some (.integer (.jal 0 imm)) => (fromPc + imm.signExtend 64 == toPc) && decide (aligned toPc 2)
    | _ => false
  | _ => false

def bindJumpB (img : RV64Mixed.Image) (fromPc toPc : Word) : Bool :=
  bindJumpF img.fetch fromPc toPc

theorem bindJumpB_eq (img : RV64Mixed.Image) (fromPc toPc : Word) :
    bindJumpB img fromPc toPc = bindJumpF img.fetch fromPc toPc := rfl

/-- Executing a bound 4-byte `jal x0, off` at `r.integer.pc = fromPc` takes one `stepM` step to
    `{ r with integer := r.integer.setPc toPc }`. -/
theorem jal_step {E : SysEnv} {img : RV64Mixed.Image} {fromPc toPc : Word} {r : RV64Mixed.State}
    (hb : bindJumpB img fromPc toPc = true) (hl : live r) (hpc : r.integer.pc = fromPc) :
    stepM E img r { r with integer := r.integer.setPc toPc } := by
  unfold bindJumpB bindJumpF at hb
  cases hf : img.fetch fromPc with
  | none => simp [hf] at hb
  | some pair =>
    rcases pair with ⟨wid, w⟩
    cases wid with
    | compressed => simp [hf] at hb
    | ordinary =>
      simp only [hf] at hb
      cases hd : RV64Mixed.decodeOrdinary w with
      | none => simp [hd] at hb
      | some op =>
        cases op with
        | integer i =>
          cases i with
          | jal rd imm =>
            by_cases hrd : rd = 0
            · subst hrd
              simp only [hd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
              obtain ⟨htgt, hal⟩ := hb
              left
              refine RV64Mixed.Step.exec (op := .integer (.jal 0 imm)) (hpc ▸ hf) ?_ hl ?_ ?_
              · simp [RV64Mixed.decodeFetched, hd]
              · simp [RV64Mixed.Allowed, InstrOk]
              · simp [RV64Mixed.exec, RV64Mixed.execInteger, State.setReg, hpc, htgt, hal]
            · simp [hd, hrd] at hb
          | _ => simp [hd] at hb
        | _ => simp [hd] at hb

/-- **Out-of-place fixed-width RV64 region segment** where `fnL` lives at `fnL.entry` (`DL`) and
    `fnR` lives at `fnR.entry` (`DR`, possibly larger and disjoint from `DL`). -/
theorem regionSegOutOfPlace {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop}
    (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    {l rT : NoCompiler.State} (heL : Entry (regionDL fL []) fL.entry l)
    (heR : Entry (regionDR fR []) fR.entry (l.setPc fR.entry))
    (hpa : ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l)
    (agT : ReplaceCongrRV64.AgZ Z (l.setPc fR.entry) rT) :
    Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom (regionDL fL [])) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom (regionDR fR [])) rT r' ∧
          ReplaceCongrRV64.AgZ Z l' r' := by
  obtain ⟨hML, hRR⟩ := regionChecks_sound hc ht T
  obtain ⟨a, hpa⟩ := hpa
  have totL : Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l :=
    Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_top (hML a l heL hpa))
  refine ⟨totL, fun l' run => ?_⟩
  let lR := l.setPc fR.entry
  have zt : ZoneEntry X.entryZone fR.entry l lR :=
    ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨r1, hr1, hob⟩ := hRR.matchRun ⟨heL, ⟨a, hpa⟩, heR, zt⟩ totL l' run
  have hr1_0 : r1.regs 0 = l.regs 0 := by
    have h0 := run_regs0 hr1
    simpa [lR, State.setPc] using h0
  have h1 : MAgree (fun _ => true) (fun _ => true) (fun x => (Spec.stackRegion l X.zone).mem x)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    agree_of_obs (V := fun _ => true) (F := fun _ => true) ho rfl (fun _ => Iff.rfl)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      rfl (run_regs0 run) hr1_0 hob
  have h1' : MAgree (fun _ => true) (fun _ => true) (fun _ => False)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    ⟨h1.reg, h1.flag, fun x _ => h1.mem x (by simp [hz, Spec.stackRegion, Shared.Region.mem]),
      h1.pc, h1.aux⟩
  have hpR := ReplaceCongrRV64.regionChecks_preR hc hpa
  have hpR' : fR.sig.Pre T a.1 a.2 lR := hpR
  have hexR := exec_iff_core_live.mp (ReplaceCongrRV64.regionChecks_meetsR hc T a lR heR hpR')
  have hnoR : ∀ y, ((fR.sig.spec T).perm a lR).readable y → ¬ Z y := fun y hy =>
    absurd hy (readable_noFp hfp T a lR y)
  obtain ⟨r', hr', ag'⟩ := ReplaceCongrRV64.run_congrZ hnoR hne hr1 hexR agT
  exact ⟨r', hr', ReplaceCongrRV64.MAgree.trans_agz h1' ag'⟩

/-- **Out-of-place typed RV64 segment certificate** on non-contiguous domain
    `D = regionDL fL [] ++ regionDR fR []`: original runs in `regionDL fL []`, candidate jumps
    `fL.entry → fR.entry` via 4-byte `jal x0` (`hbJump`) and runs in `regionDR fR []`. -/
def typedSegOutOfPlace {E : SysEnv} {imgL imgR : RV64Mixed.Image} {Z : Word → Prop}
    {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hbJump : bindJumpB imgR fL.entry fR.entry = true)
    (hentL : (regionDL fL []).mem fL.entry) :
    ReplaceMixedMulti.Seg E imgL imgR Z :=
  let D : Dom := regionDL fL [] ++ regionDR fR []
  Seg.ofOutOfPlace ReplaceMixed.rv64Mach D fL.entry fR.entry
    (fun l => aligned (l.integer.reg Reg.sp) 16 ∧ aligned (l.integer.reg Reg.ra) 4 ∧
      ¬ D.mem (l.integer.reg Reg.ra) ∧
      ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l.integer)
    fun l r hl hpc hpre ag => by
      obtain ⟨hsp, hral, hrout, hpa⟩ := hpre
      obtain ⟨agz, hfr⟩ := agm_iff.mp ag
      have hroutL : ¬ (regionDL fL []).mem (l.integer.reg Reg.ra) := fun hm =>
        hrout (dom_mem_append.mpr (.inl hm))
      have hroutR : ¬ (regionDR fR []).mem (l.integer.reg Reg.ra) := fun hm =>
        hrout (dom_mem_append.mpr (.inr hm))
      have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl, hroutL, hral, hsp⟩
      have heR : Entry (regionDR fR []) fR.entry (l.integer.setPc fR.entry) :=
        ⟨rfl, hl, hroutR, hral, hsp⟩
      have agT : ReplaceCongrRV64.AgZ Z (l.integer.setPc fR.entry) (r.integer.setPc fR.entry) :=
        ⟨agz.reg, agz.flag, agz.mem, rfl, agz.aux⟩
      have hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall :=
        noEcall_of_bind hbR _
      obtain ⟨totL, hseg⟩ := regionSegOutOfPlace T hc ht ho hz hfp hne heL heR hpa agT
      have hExitEq : l.integer.exit = r.integer.exit := by
        have h : l.integer.regs 0 = r.integer.regs 0 ∧ l.integer.trace = r.integer.trace ∧
            l.integer.exit = r.integer.exit := by
          simpa [RV64.Lower.view] using agz.aux
        exact h.2.2
      have hrLive : live r := hExitEq.symm.trans hl
      have hrPc : r.integer.pc = fL.entry := agz.pc.symm.trans hpc
      have hrInD : inP D r := ⟨dom_mem_append.mpr (.inl (hrPc ▸ hentL)), hrLive⟩
      let rT : RV64Mixed.State := { r with integer := r.integer.setPc fR.entry }
      refine ⟨rT, .step hrInD (jal_step hbJump hrLive hrPc) (.refl _), rfl, fun l' runL => ?_⟩
      obtain ⟨hML, _⟩ := regionChecks_sound hc ht T
      obtain ⟨a, ha⟩ := hpa
      have hexL := exec_top (hML a l.integer heL ha)
      obtain ⟨l1, hrun1, hdone1⟩ := Core.Exec.run hexL
      have hmix1 : Core.Run (stepM E imgL) (inP (regionDL fL [])) l { l with integer := l1 } :=
        run_lift hbL l hrun1
      have hout1 : ¬ inP D { l with integer := l1 } := by
        intro h
        rcases hdone1 with ⟨_, hpc1, _, _⟩ | ⟨hne1, _⟩
        · exact hrout (hpc1 ▸ h.1)
        · exact hne1 h.2
      have runL_narrow : Core.Run (stepM E imgL) (inP (regionDL fL [])) l l' :=
        run_narrow (ReplaceMixed.rv64Mach.step_det E imgL _)
          (fun _ hu => ⟨dom_mem_append.mpr (.inl hu.1), hu.2⟩)
          ⟨{ l with integer := l1 }, hmix1, hout1⟩ runL
      obtain ⟨frun, hfl⟩ := run_lower hbL runL_narrow totL
      obtain ⟨r2, hr2, ag2⟩ := hseg _ frun
      have hmixR : Core.Run (stepM E imgR) (inP (regionDR fR [])) rT { r with integer := r2 } :=
        run_lift (E := E) hbR rT hr2
      have houtR : ¬ inP D { r with integer := r2 } := by
        intro h
        have hpc2 : l'.integer.pc = r2.pc := ag2.pc
        have hex2 : l'.integer.exit = r2.exit := by
          have h : l'.integer.regs 0 = r2.regs 0 ∧ l'.integer.trace = r2.trace ∧
              l'.integer.exit = r2.exit := by
            simpa [RV64.Lower.view] using ag2.aux
          exact h.2.2
        have hnotD : ¬ inP D l' := run_done runL
        exact hnotD ⟨hpc2 ▸ h.1, hex2.trans h.2⟩
      exact ⟨{ r with integer := r2 },
        run_widen (fun _ hu => ⟨dom_mem_append.mpr (.inr hu.1), hu.2⟩) houtR hmixR,
        agm_iff.mpr ⟨ag2, hfl.trans hfr⟩⟩

end NoCompiler.Rel.ReplaceMixedOutOfPlaceRV64

/-! ## 3. AArch64 out-of-place typed bridge -/

namespace NoCompiler.Rel.ReplaceMixedOutOfPlaceA64
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceMixedA64Elf
open NoCompiler.Rel.ReplaceMixedA64Scan
open NoCompiler.Rel.ReplaceMixedOutOfPlace

/-- Check that `img` holds a 4-byte AArch64 unconditional branch `b off` at `fromPc` targeting
    `toPc`. -/
def bindJumpF (fetch : Word → Option Arm64.Instr) (fromPc toPc : Word) : Bool :=
  match fetch fromPc with
  | some (.b off) => fromPc + off == toPc
  | _ => false

def bindJumpB (img : A64Image) (fromPc toPc : Word) : Bool :=
  bindJumpF img.fetch fromPc toPc

theorem bindJumpB_eq (img : A64Image) (fromPc toPc : Word) :
    bindJumpB img fromPc toPc = bindJumpF img.fetch fromPc toPc := rfl

/-- Executing a bound `b off` at `r.pc = fromPc` takes one `stepM` step to `r.setPC toPc`. -/
theorem b_step {E : SysEnv} {img : A64Image} {fromPc toPc : Word} {r : Arm64.State}
    (hb : bindJumpB img fromPc toPc = true) (hl : ReplaceMixedA64.live r) (hpc : r.pc = fromPc) :
    stepM E img r (r.setPC toPc) := by
  unfold bindJumpB bindJumpF at hb
  cases hf : img.fetch fromPc with
  | none => simp [hf] at hb
  | some i =>
    cases i with
    | b off =>
      simp only [hf, beq_iff_eq] at hb
      obtain ⟨ops, hlow, hsf⟩ :=
        ReplaceMixedGeneric.lowerOk_spec (L := A64.Lower.isa)
          (show ReplaceMixedGeneric.lowerOk A64.Lower.isa (.b off) = true from rfl)
      have ⟨hiok, hexec⟩ := A64.Lower.checkFlow_sound hl (Shared.Perm.top 64)
        (show A64.Lower.checkFlow (.b off) r.pc toPc = true by
          rw [A64.Lower.checkFlow_b, hpc, hb]; exact beq_self_eq_true _)
      left
      refine ⟨.b off, ops, ?_, hlow, hsf, hiok, ?_⟩
      · change img.fetch r.pc = some (.b off); exact hpc ▸ hf
      · change A64.Lower.execute (.b off) r = some (r.setPC toPc)
        have hr : r.status = .Running := hl
        have hl' : (r.setPC toPc).status = .Running := hr
        simp only [A64.Lower.execute, hexec, hr, hl', and_self, ↓reduceIte]
    | _ => simp [hf] at hb

private theorem run_top_of_perm {c : Code} {P : Perm} {D : Dom} {s t : Arm64.State}
    (run : Core.Run (A64.Step c P) (A64.InD D) s t) : A64.Rel.Run c D s t := by
  induction run with
  | done h => exact .done h
  | step hin st _ ih => exact .step hin (A64.Rel.step_top st) ih

/-- Lift an `A64.Step c Perm.top` run inside `c` to `stepM E img` when `c` is bound in `img` and
    keeps 4-byte PC alignment (`noFlagsAuxCode`). -/
theorem run_stepM_of_a64 {E : SysEnv} {img : A64Image} {c : Code} (hb : bindB img c = true)
    (hpure : noFlagsAuxCode c = true) {s t : Arm64.State}
    (hal : (s.pc - c.base).toNat % 4 = 0)
    (hret : ¬ Shared.Dom.mem [(c.base, 4 * c.words.size)] (s.regs.read 30#5))
    (run : A64.Rel.Run c [(c.base, 4 * c.words.size)] s t) :
    Core.Run (stepM E img) (inP [(c.base, 4 * c.words.size)]) s t := by
  induction run with
  | done h => exact .done h
  | @step u v _ hu st rest ih =>
    have stM : stepM E img u v := stepM_of_step_a64 hb hu.1 hal st
    have ⟨_, _, _, hlr1, halV⟩ := noFlagsAux_step hpure st hret
    by_cases hv : Shared.Dom.mem [(c.base, 4 * c.words.size)] v.pc
    · exact .step hu stM (ih (halV hv) (hlr1 ▸ hret))
    · cases rest with
      | done hdone => exact .step hu stM (.done hdone)
      | step hv' _ _ => exact absurd hv'.1 hv

/-- **Out-of-place typed AArch64 segment certificate** on non-contiguous domain
    `D = regionDL fnL [] ++ regionDR fnR []`: original runs in `regionDL fnL []`, candidate jumps
    `fnL.entry → fnR.entry` via 4-byte `b` (`hbJump`) and runs in `regionDR fnR []`. -/
def typedSegOutOfPlace {E : SysEnv} {imgL imgR : A64Image} {Z : Word → Prop}
    {codeL codeR : Code} {fnL fnR : A64.Fn} {X : Rel.Cert} (T : Typed.TokEnv)
    (hchk : regionChecks codeL codeR fnL fnR X = true)
    (htab : TableOk X.table)
    (houts : outsAll X = true)
    (hzone : X.zone = 0)
    (hnofp : noFpR fnR = true)
    (hbL : bindB imgL codeL = true)
    (hbR : bindB imgR codeR = true)
    (hbJump : bindJumpB imgR fnL.entry fnR.entry = true)
    (hentL : (regionDL fnL []).mem fnL.entry) :
    ReplaceMixedA64Elf.Seg E imgL imgR Z :=
  let D : Dom := regionDL fnL [] ++ regionDR fnR []
  Seg.ofOutOfPlace ReplaceMixedA64.a64Mach D fnL.entry fnR.entry
    (fun l => A64.Entry D fnL.entry l ∧
      ∃ a : Typed.Val × Typed.TokFp,
        (A64.Sig.spec fnL.sig T).pre a l ∧
        A64.Mapped ((A64.Sig.spec fnL.sig T).perm a l) l.mem ∧
        ∀ x, ((A64.Sig.spec fnL.sig T).perm a l).writable x → ¬ D.mem x)
    fun l r hl hpc hpre ag => by
      simp only [regionChecks, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htL, hcalL⟩, htR⟩, hcalR⟩, hrel⟩, huni⟩, hsigP⟩, hweak⟩, _⟩,
        hcLb⟩, hcLs⟩, hcRb⟩, hcRs⟩, hpureL⟩, hpureR⟩ := hchk
      have hDL : regionDL fnL [] = [(codeL.base, 4 * codeL.words.size)] := by
        simp [regionDL, hcLb, hcLs]
      have hDR : regionDR fnR [] = [(codeR.base, 4 * codeR.words.size)] := by
        simp [regionDR, hcRb, hcRs]
      obtain ⟨heD, a, hpL, hmL, hprotD⟩ := hpre
      have hretD : ¬ D.mem (l.regs.read 30#5) := heD.ret
      have hretL : ¬ (regionDL fnL []).mem (l.regs.read 30#5) := fun hm =>
        hretD (dom_mem_append.mpr (.inl hm))
      have hretR : ¬ (regionDR fnR []).mem (l.regs.read 30#5) := fun hm =>
        hretD (dom_mem_append.mpr (.inr hm))
      have heL : A64.Entry (regionDL fnL []) fnL.entry l :=
        ⟨heD.pc, heD.live, hretL, heD.retAligned, heD.sp⟩
      have heR : A64.Entry (regionDR fnR []) fnR.entry (l.setPC fnR.entry) :=
        ⟨rfl, heD.live, hretR, heD.retAligned, heD.sp⟩
      have hprotL' : A64.Protected codeL ((A64.Sig.spec fnL.sig T).perm a l) := by
        intro x hx hmem
        have hmemD : D.mem x := dom_mem_append.mpr (.inl (by
          rw [hDL]
          simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
          exact hmem))
        exact hprotD x hx hmemD
      have hprotR' : A64.Protected codeR ((A64.Sig.spec fnL.sig T).perm a l) := by
        intro x hx hmem
        have hmemD : D.mem x := dom_mem_append.mpr (.inr (by
          rw [hDR]
          simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
          exact hmem))
        exact hprotD x hx hmemD
      have hokL := htL
      have hokR := htR
      simp only [A64.Rel.typedLeafOk, Bool.and_eq_true, Bool.not_eq_true'] at hokL hokR
      have hmeetsL := A64.Fn.check_sound fnL codeL T hokL.1.1 hcalL hokL.2
      have hmeetsR := A64.Fn.check_sound fnR codeR T hokR.1.1 hcalR hokR.2
      have hpR := A64.Rel.sigWeaker_sound hweak hpL fnR.entry
      have hmR := A64.Rel.mapped_weaker hweak hpL fnR.entry hmL
      have hprotR := A64.Rel.protected_weaker hweak hpL fnR.entry hprotR'
      have hpe := A64.Rel.checkUV_sound hrel htab
      have hpreX : A64.Rel.PreU codeL (regionDL fnL []) codeR (regionDR fnR []) fnR.entry X l :=
        ⟨A64.Rel.sigPre2_sound hsigP hpL hpR,
          A64.Rel.uniFrom_of_typed htL htR huni heL hpL hmL heR hpR hmR⟩
      have hequiv := A64.Rel.equiv_of_meets hmeetsL hmeetsR hpe l a a heL hpL hmL heR hpR hmR
        hprotL' hprotR hpreX
      have hexL := hmeetsL a l heL hpL hmL hprotL'
      obtain ⟨l1, hrunL1, hpostL1⟩ := Core.Exec.run hexL
      have hrunL1_top : A64.Rel.Run codeL (regionDL fnL []) l l1 := run_top_of_perm hrunL1
      have hpcL : l.pc = fnL.entry := hpc
      have hmixL1 : Core.Run (stepM E imgL) (inP (regionDL fnL [])) l l1 := by
        rw [hDL]
        exact run_stepM_of_a64 hbL hpureL (by rw [hpcL, hcLb]; simp) (hDL ▸ hretL) (hDL ▸ hrunL1_top)
      have houtL1 : ¬ inP D l1 := by
        intro h
        rcases hpostL1 with ⟨_, hpc1, _, _⟩ | ⟨_, code, hst1⟩
        · have hm : D.mem l1.pc := h.1
          rw [hpc1] at hm
          exact hretD hm
        · have hl1 : l1.status = .Running := h.2
          rw [hst1] at hl1; cases hl1
      have hrLive : ReplaceMixedA64.live r := (ReplaceMixedA64.live_ag ag).mp hl
      have hrPc : r.pc = fnL.entry := ag.pc.symm.trans hpcL
      have hrInD : inP D r := ⟨dom_mem_append.mpr (.inl (by change (regionDL fnL []).mem r.pc; rw [hrPc]; exact hentL)), hrLive⟩
      let rT : Arm64.State := r.setPC fnR.entry
      refine ⟨rT, .step hrInD (b_step hbJump hrLive hrPc) (.refl _), rfl, fun l' runL => ?_⟩
      have runL_narrow : Core.Run (stepM E imgL) (inP (regionDL fnL [])) l l' :=
        run_narrow (ReplaceMixedA64.a64Mach.step_det E imgL.fetch _)
          (fun _ hu => ⟨dom_mem_append.mpr (.inl hu.1), hu.2⟩)
          ⟨l1, hmixL1, houtL1⟩ runL
      have runLA : A64.Rel.Run codeL (regionDL fnL []) l l' := by
        rw [hDL] at runL_narrow ⊢
        exact run_a64_of_stepM hbL hpureL (by rw [hpcL, hcLb]; simp) (hDL ▸ hretL) runL_narrow
      have hexR := hmeetsR a (l.setPC fnR.entry) heR hpR hmR hprotR
      obtain ⟨r0, hrunR_perm, _⟩ := Core.Exec.run hexR
      have hrunR_top : A64.Rel.Run codeR (regionDR fnR []) (l.setPC fnR.entry) r0 :=
        run_top_of_perm hrunR_perm
      have hobs : (A64.Rel.obsOf X).Eq l l' r0 :=
        hequiv.2.2.2 l' r0 runLA hrunR_top
      have hnoR : ∀ x, ¬ ((A64.Sig.spec fnR.sig T).perm a (l.setPC fnR.entry)).readable x := by
        simp only [noFpR, Bool.and_eq_true, beq_iff_eq] at hnofp
        exact (noFp_perm_false hnofp.1 hnofp.2 T a (l.setPC fnR.entry)).1
      have hrunR_perm' : Core.Run (A64.Step codeR ((A64.Sig.spec fnR.sig T).perm a (l.setPC fnR.entry)))
          (A64.InD [(codeR.base, 4 * codeR.words.size)]) (l.setPC fnR.entry) r0 := by
        rw [← hDR]; exact hrunR_perm
      have agT : ReplaceMixedGeneric.AgM A64.Lower.isa Z (l.setPC fnR.entry) rT :=
        ⟨ag.reg, ag.flag, ag.mem, rfl, ag.aux⟩
      obtain ⟨r', hrunR', agR'⟩ := sim_noFp_run hbR hpureR hnoR
        (by simp [Arm64.State.setPC, hcRb]) (hDR ▸ hretR) agT hrunR_perm'
      have ⟨hflL, hauxL, hg31L⟩ := noFlagsAux_run hpureL (hDL ▸ hretL) (hDL ▸ runLA)
      have ⟨hflR, hauxR, hg31R⟩ := noFlagsAux_run hpureR (hDR ▸ hretR) hrunR_perm'
      have ag0 : ReplaceMixedGeneric.AgM A64.Lower.isa Z l' r0 :=
        agm_of_obsEq houts hzone hobs (hflL.trans hflR.symm) (hauxL.trans hauxR.symm)
          (hg31L.trans hg31R.symm)
      have ag' : ReplaceMixedGeneric.AgM A64.Lower.isa Z l' r' :=
        ReplaceMixedGeneric.agm_trans ag0 agR'
      have houtR : ¬ inP D r' := by
        intro h
        have hnotD : ¬ inP D l' := run_done runL
        have hpc' : l'.pc = r'.pc := ag'.pc
        exact hnotD ⟨by change D.mem l'.pc; rw [hpc']; exact h.1, (ReplaceMixedA64.live_ag ag').mpr h.2⟩
      exact ⟨r', run_widen (fun _ hu => ⟨dom_mem_append.mpr (.inr (hDR ▸ hu.1)), hu.2⟩) houtR hrunR',
        ag'⟩

end NoCompiler.Rel.ReplaceMixedOutOfPlaceA64
