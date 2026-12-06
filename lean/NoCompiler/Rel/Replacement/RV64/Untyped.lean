import NoCompiler.Rel.Replacement.Composition.CongrRV64

/-!
Whole-program replacement on RV64 with **untyped shared code** (docs/implementation/replacement-notes.md §5): the
original's code outside the replaced regions has no typed certificate (a static binary: libc,
runtime, application code). The shared code is compared row by row by the shared context check
(`Ctx.ctxOk`), the regions by their typed and rel certificates (`regionChecks`, `regionFitsC`),
exactly as in `ReplaceCtxRV64`; what the typed `main` gave there is now a named hypothesis about
the original's reachable states:

* **H-total** (`htot`): the original's run from `s0` terminates (leaves its domain).
* **H-entry** (`hentry`): at each region entry reached, `sp` is 16-aligned and the region's
  signature precondition holds for some arguments (e.g. sign-extended arguments, a shift range).
* **H-jt** (`hjt`): each dynamic jump of the shared code at a pc with a declared target set
  (`CtxCertU.jt`) lands in it (returns, indirect calls and jumps of the shared code).

The left invariant is reachability from `s0` (`Core.Steps` of the original inside its domain),
so the hypotheses speak only of states the original reaches. There is no dead zone: the two
memories agree everywhere (`Z = ∅`), so every region runs with stack zone `0`.

`wholeRefineU`: `TotalRefine` of the two RV64 programs (any machine `Mach M`: the hardware step
or a fixed environment `stepE E`) from the Bool checks `ctxOkU`, `mainOkU` and the three
hypotheses.
-/
namespace NoCompiler.Rel.ReplaceUntypedRV64
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceCongrRV64

/-- The RV64 context table for untyped shared code: `CtxCert` with the declared targets of the
    shared code's dynamic jumps. -/
structure CtxCertU extends CtxCert where
  /-- The targets of a dynamic jump (`jalr`) at a covered pc. Empty: none declared. -/
  jt : Word → List Word := fun _ => []
  /-- Dynamic jumps taken one step at a time instead (`jalr` pcs, not covered, table entries,
      every register agreeing): where they land is H-dyn, no target set is declared. -/
  dyns : List Word := []

namespace CtxCertU
variable (C : CtxCertU)

/-- The shared certificate: no declared `ret` (the program ends by a system call or by leaving
    its domain), the dynamic jumps' targets `jt`. -/
def toCtxU : Replace.Ctx.Cert L := { C.toCtxCert.toCtx [] with jt := C.jt }

theorem cov_iff (s : State) : C.toCtxU.cov (Replace.Ctx.pcOf L s) = true ↔ s.pc ∈ C.pcs := by
  simp [toCtxU, CtxCert.toCtx]

end CtxCertU

/-- RV64 facts of the covered code: an `ecall` (handed to the environment) where every register
    agrees, before a valid point with no known `ra`. -/
def codeOkU (C : CtxCert) (cL : Code) : Bool :=
  C.pcs.all fun p => match cL.instr p with
    | some .ecall => allAgr (C.agr p) && C.okPt (p + 4) && C.noRa (p + 4)
    | _ => true

/-- **The context check** of untyped shared code: the shared rows (`Ctx.ctxOk`, dynamic jumps
    to their declared targets) and `codeOkU`. -/
def ctxOkU (C : CtxCertU) (cL cR : Code) : Bool :=
  Replace.Ctx.ctxOk C.toCtxU C.pcs cL.instr cR.instr regsAll && codeOkU C.toCtxCert cL

/-- The relation at compared points: the shared `Ctx.Inv` with left invariant `G` and no zone. -/
abbrev InvU (C : CtxCertU) (G : State → Prop) : State → State → Prop :=
  Replace.Ctx.Inv C.toCtxU live G (fun _ => False)

section Facts
variable {C : CtxCertU} {cL cR : Code}

structure CtxFactsU (C : CtxCertU) (cL cR : Code) : Prop where
  rows : Replace.Ctx.RowsOk C.toCtxU cL.instr cR.instr regsAll
  sys : ∀ p ∈ C.pcs, cL.instr p = some .ecall →
    allAgr (C.agr p) = true ∧ C.toCtxCert.okPt (p + 4) = true ∧ C.toCtxCert.noRa (p + 4) = true

theorem ctxFactsU (h : ctxOkU C cL cR = true) : CtxFactsU C cL cR := by
  simp only [ctxOkU, codeOkU, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hrows, hc⟩ := h
  refine ⟨Replace.Ctx.rowsOk_of_ctxOk _ hrows fun q hq => by
    simpa [CtxCertU.toCtxU, CtxCert.toCtx] using hq, fun p hp e => ?_⟩
  have := hc p hp
  rw [e] at this
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- The covered pcs are in both domains, with the same instruction. -/
theorem CtxFactsU.row (f : CtxFactsU C cL cR) {p : Word} (hp : p ∈ C.pcs) :
    C.domL.mem p ∧ C.domR.mem p ∧ cR.instr p = cL.instr p := by
  obtain ⟨h1, h2, i, hi, hj, _⟩ :=
    Replace.Ctx.rowOk_code _ (f.rows p (by simpa [CtxCertU.toCtxU, CtxCert.toCtx] using hp))
  refine ⟨by simpa [CtxCertU.toCtxU, CtxCert.toCtx, dom] using h1,
    by simpa [CtxCertU.toCtxU, CtxCert.toCtx, dom] using h2, ?_⟩
  rw [hi, hj]

end Facts

/-- A finished run inside a smaller domain is a sequence of steps inside the larger one. -/
theorem steps_of_run {σ : Type} {step : σ → σ → Prop} {D D' : σ → Prop}
    (hsub : ∀ u, D u → D' u) {s t : σ} (h : Core.Run step D s t) : Core.Steps step D' s t := by
  induction h with
  | done _ => exact .refl _
  | step hin st _ ih => exact .step (hsub _ hin) st ih

section Untyped
variable {C : CtxCertU} {cL cR : Code} {rs : List (Typed.Fn × Typed.Fn × Cert)}
  {sh add : List Typed.Fn}

/-- **The Bool check of the regions in untyped shared code**: no covered pc a region entry; each
    region's checks and fit with stack zone `0` (`regionChecks`, `regionFitsC`), no `ecall` in
    its right domain; the start pc `e0` a valid point with no known `ra`. -/
def isJalr : Option Instr → Bool
  | some (.jalr _ _ _) => true
  | _ => false

/-- The declared dynamic jumps: a `jalr`, the same on both sides, in both domains, every
    register agreeing. -/
def dynOkB (C : CtxCertU) (cL cR : Code) : Bool :=
  C.dyns.all fun p => isJalr (cL.instr p) && cR.instr p == cL.instr p && decide (C.domL.mem p) &&
    decide (C.domR.mem p) && allAgr (C.agr p)

def mainOkU (C : CtxCertU) (cL cR : Code) (rs : List (Typed.Fn × Typed.Fn × Cert))
    (sh add : List Typed.Fn) (e0 : Word) : Bool :=
  C.pcs.all (fun p => !C.entry p) && dynOkB C cL cR &&
  rs.all (fun x => regionChecks cL cR x.1 x.2.1 x.2.2 add sh &&
    regionFitsC C.toCtxCert 0 x.1 x.2.1 x.2.2 add sh && noEcallDomB cR (regionDR x.2.1 add)) &&
  C.toCtxCert.okPt e0 && C.toCtxCert.noRa e0

structure MainFactsU (C : CtxCertU) (cL cR : Code) (rs : List (Typed.Fn × Typed.Fn × Cert))
    (sh add : List Typed.Fn) (e0 : Word) : Prop where
  noEnt : ∀ p ∈ C.pcs, C.entry p = false
  dyn : ∀ p ∈ C.dyns, (∃ rd rs1 off, cL.instr p = some (.jalr rd rs1 off)) ∧
    cR.instr p = cL.instr p ∧ C.domL.mem p ∧ C.domR.mem p ∧ allAgr (C.agr p) = true
  regs : ∀ x ∈ rs, (regionChecks cL cR x.1 x.2.1 x.2.2 add sh = true ∧
    regionFitsC C.toCtxCert 0 x.1 x.2.1 x.2.2 add sh = true) ∧
    noEcallDomB cR (regionDR x.2.1 add) = true
  okE : C.toCtxCert.okPt e0 = true
  raE : C.toCtxCert.noRa e0 = true

theorem mainFactsU {e0 : Word} (h : mainOkU C cL cR rs sh add e0 = true) :
    MainFactsU C cL cR rs sh add e0 := by
  simp only [mainOkU, dynOkB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hne, hdyn⟩, hregs⟩, hok⟩, hra⟩ := h
  refine ⟨hne, fun p hp => ?_, hregs, hok, hra⟩
  obtain ⟨⟨⟨⟨hj, hR⟩, hdL⟩, hdR⟩, hall⟩ := hdyn p hp
  refine ⟨?_, hR, hdL, hdR, hall⟩
  revert hj
  cases cL.instr p with
  | none => intro h; cases h
  | some i => cases i <;> intro h <;> first | exact ⟨_, _, _, rfl⟩ | cases h

variable {M : Code → State → State → Prop}

theorem stepsLU (hM : Mach M) (_cf : CtxFactsU C cL cR) :
    ∀ s t, C.toCtxU.cov (Replace.Ctx.pcOf L s) = true →
      Replace.Ctx.inX C.toCtxU.domL live s → handPc cL (Replace.Ctx.pcOf L s) = false →
      (M cL s t ↔ Replace.Ctx.step L cL.instr Perm.top s t) := by
  intro s t _ hin hh
  have hne : cL.instr s.pc ≠ some .ecall := fun h => by simp [handPc] at hh; exact hh h
  rw [show C.toCtxU.domL = dom C.domL from rfl, inX_eq] at hin
  exact ⟨fun h => (step_iff hin.2 hne).mp (hM.sub h),
    fun h => hM.exact hne ((step_iff hin.2 hne).mpr h)⟩

theorem stepsRU (hM : Mach M) (cf : CtxFactsU C cL cR) :
    ∀ s t, C.toCtxU.cov (Replace.Ctx.pcOf L s) = true →
      Replace.Ctx.inX C.toCtxU.domR live s → handPc cL (Replace.Ctx.pcOf L s) = false →
      (M cR s t ↔ Replace.Ctx.step L cR.instr Perm.top s t) := by
  intro s t hc hin hh
  have hp : s.pc ∈ C.pcs := (C.cov_iff s).mp hc
  have hne : cR.instr s.pc ≠ some .ecall := by
    rw [(cf.row hp).2.2]; exact fun h => by simp [handPc] at hh; exact hh h
  rw [show C.toCtxU.domR = dom C.domR from rfl, inX_eq] at hin
  exact ⟨fun h => (step_iff hin.2 hne).mp (hM.sub h),
    fun h => hM.exact hne ((step_iff hin.2 hne).mpr h)⟩

/-- The left invariant: reached by the original from `s0` inside its domain. -/
abbrev Reached (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (s0 : State) :
    State → Prop :=
  Core.Steps (M cL) (inDom C.domL) s0

/-- The left invariant with the rows' known values: reached, and at a covered pc of the domain
    the known register values (`CtxCert.ra`) hold. The relation's point facts carry them too; here
    they are in the left invariant so that H-jt may assume them (`jtHyp_of_known`). -/
abbrev ReachedK (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (s0 : State)
    (l : State) : Prop :=
  Reached M C cL s0 l ∧
    (l.pc ∈ C.pcs → inDom C.domL l → Replace.KHolds (C.toCtxU.kv l.pc) (RV64.Lower.view l))

/-- **H-entry**: at each region entry the original reaches, `sp` is 16-aligned and the region's
    signature precondition holds. -/
def EntryHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code)
    (rs : List (Typed.Fn × Typed.Fn × Cert)) (T : Typed.TokEnv) (s0 : State) : Prop :=
  ∀ l, Reached M C cL s0 l → l.exit = none → ∀ x ∈ rs, l.pc = x.1.entry →
    aligned (l.reg 2) 16 ∧ ∃ a : Typed.Val × Typed.TokFp, x.1.sig.Pre T a.1 a.2 l

/-- **H-jt**: each step the original takes from a reached covered pc with declared targets, where
    the row's known register values hold, lands on one of them. -/
def JtHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (s0 : State) : Prop :=
  ∀ l l', Reached M C cL s0 l → l.pc ∈ C.pcs → inDom C.domL l →
    Replace.KHolds (C.toCtxU.kv l.pc) (RV64.Lower.view l) → C.jt l.pc ≠ [] →
    M cL l l' → l'.pc ∈ C.jt l.pc

/-- The target of `jalr rd, off(ra)` when `ra` has the known value `v`. -/
def knownTarget : Option Instr → Option Word → Option Word
  | some (.jalr _ rs1 off), some v => if rs1 = 1 then some ((v + off.signExtend 64) &&& ~~~1) else none
  | _, _ => none

theorem knownTarget_some {i : Option Instr} {v : Option Word} {t : Word}
    (h : knownTarget i v = some t) :
    ∃ rd off v', i = some (.jalr rd 1 off) ∧ v = some v' ∧ t = (v' + off.signExtend 64) &&& ~~~1 := by
  unfold knownTarget at h
  split at h
  · split at h
    · cases h; subst_vars; exact ⟨_, _, _, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- **H-jt discharged statically**: every covered pc with declared targets is `jalr rd, off(ra)`
    whose row knows `ra` (`CtxCert.ra`, e.g. after `auipc ra` of a call pair), its one target
    the computed one. -/
def jtKnownB (C : CtxCertU) (cL : Code) : Bool :=
  C.pcs.all fun p => (C.jt p).isEmpty ||
    match knownTarget (cL.instr p) (C.ra p) with
    | some t => C.jt p == [t]
    | none => false

theorem jtHyp_of_known {M : Code → State → State → Prop} (hM : Mach M) {s0 : State}
    (h : jtKnownB C cL = true) : JtHyp M C cL s0 := by
  intro l l' _ hp _ hk hne st
  have hc := List.all_eq_true.mp h _ hp
  simp only [Bool.or_eq_true] at hc
  rcases hc with he | hc
  · exact absurd (List.isEmpty_iff.mp he) hne
  generalize ht : knownTarget (cL.instr l.pc) (C.ra l.pc) = ot at hc
  cases ot with
  | none => cases hc
  | some t =>
    obtain ⟨rd, off, v, hi, hv, rfl⟩ := knownTarget_some ht
    have hjt : C.jt l.pc = [(v + off.signExtend 64) &&& ~~~1] := by simpa using hc
    have hr : l.reg 1 = v := hk (some 1, v)
      (by simp [CtxCertU.toCtxU, CtxCert.toCtx, hv] <;> exact List.mem_cons_self)
    have hx := exec_of_step hi (by simp) (hM.sub st)
    simp only [exec, jumpTo] at hx
    split at hx
    · cases hx
      rw [hjt, hr]
      exact List.mem_singleton.mpr rfl
    · cases hx

/-- **H-dyn**: a step of the original from a reached declared dynamic jump (`dyns`) that does not
    end the process lands on a valid point where no `ra` value is claimed (control-flow
    integrity of the shared code's indirect jumps and returns). -/
def DynHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (s0 : State) : Prop :=
  ∀ l l', Reached M C cL s0 l → l.pc ∈ C.dyns → inDom C.domL l → M cL l l' → l'.exit = none →
    C.toCtxCert.okPt l'.pc = true ∧ C.toCtxCert.noRa l'.pc = true

/-- No declared dynamic jumps: H-dyn holds. -/
theorem dynHyp_nil {M : Code → State → State → Prop} {s0 : State} (h : C.dyns = []) :
    DynHyp M C cL s0 := by
  intro _ _ _ hp; rw [h] at hp; cases hp

/-- A finished run inside `{s}` from `s` is one step out of it. -/
theorem run_eq_single {σ : Type} {R : σ → σ → Prop} {s : σ} :
    ∀ {a b : σ}, Core.Run R (· = s) a b → a = s → R s b ∧ b ≠ s := by
  intro a b h
  induction h with
  | done hn => intro e; exact absurd e hn
  | @step u u1 b' hu st rest ih =>
    intro _
    cases hu
    by_cases e : u1 = s
    · exact ih e
    · cases rest with
      | done _ => exact ⟨st, e⟩
      | step hd _ _ => exact absurd hd e

theorem exec_jalr_mem {rd rs1 : Reg} {off : BitVec 12} {l l' : State}
    (h : exec (.jalr rd rs1 off) l = some l') : l'.mem = l.mem := by
  simp only [exec, jumpTo] at h
  split at h
  · cases h; simp only [State.setPc, State.setReg]; split <;> rfl
  · cases h

/-- The relation at compared points with the zone `Z`: the shared `Ctx.Inv`, memories agreeing
    outside `Z`. -/
abbrev InvZ (C : CtxCertU) (Z : Word → Prop) (G : State → Prop) : State → State → Prop :=
  Replace.Ctx.Inv C.toCtxU live G Z

/-- **H-miss**: no load of the shared code at a reached state, where the row's known register
    values hold, reads a byte of `Z`. -/
def MissHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (Z : Word → Prop)
    (s0 : State) : Prop :=
  ∀ l, Reached M C cL s0 l → l.pc ∈ C.pcs → inDom C.domL l →
    Replace.KHolds (C.toCtxU.kv l.pc) (RV64.Lower.view l) → ∀ op rd rs1 off,
    cL.instr l.pc = some (.load op rd rs1 off) → ∀ j < op.width, ¬ Z (ea l rs1 off + BitVec.ofNat 64 j)

/-- **H-fp**: at each reached region entry, the candidate's permission reads no byte of `Z`. -/
def FpHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code)
    (rs : List (Typed.Fn × Typed.Fn × Cert)) (T : Typed.TokEnv) (Z : Word → Prop) (s0 : State) :
    Prop :=
  ∀ l, Reached M C cL s0 l → l.exit = none → ∀ x ∈ rs, l.pc = x.1.entry →
    ∀ a : Typed.Val × Typed.TokFp, x.2.1.sig.Pre T a.1 a.2 l →
      ∀ y, ((x.2.1.sig.spec T).perm a l).readable y → ¬ Z y

/-- **H-sys**: at a reached `ecall` of the shared code, the environment answers two states equal but
    for memory in `Z` with states equal but for memory in `Z`. -/
def SysHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL cR : Code) (Z : Word → Prop)
    (s0 : State) : Prop :=
  ∀ l r l', Reached M C cL s0 l → l.pc ∈ C.pcs → cL.instr l.pc = some .ecall → AgZ Z l r →
    M cL l l' → ∃ r', M cR r r' ∧ AgZ Z l' r'

/-- With no zone, H-miss holds. -/
theorem missHyp_empty {M : Code → State → State → Prop} {s0 : State} :
    MissHyp M C cL (fun _ => False) s0 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- The first listed value of register `r`. -/
def lookupK : List (Option Reg × Word) → Reg → Option Word
  | [], _ => none
  | (k, v) :: t, r => if k = some r then some v else lookupK t r

theorem lookupK_sound {K : List (Option Reg × Word)} {r : Reg} {v : Word} {l : State}
    (hk : Replace.KHolds K (RV64.Lower.view l)) (h : lookupK K r = some v) : l.reg r = v := by
  induction K with
  | nil => cases h
  | cons kv t ih =>
    obtain ⟨k, w⟩ := kv
    simp only [lookupK] at h
    split at h
    next hkr =>
      cases h
      have := hk _ List.mem_cons_self
      subst hkr
      exact this
    · exact ih (fun rv hm => hk rv (List.mem_cons_of_mem _ hm)) h

/-- The known left value of register `r` at pc `p` (`CtxCert.ra`, `kvx`). -/
def knownReg (C : CtxCertU) (p : Word) (r : Reg) : Option Word := lookupK (C.toCtxU.kv p) r

theorem knownReg_sound {p : Word} {r : Reg} {v : Word} {l : State}
    (hk : Replace.KHolds (C.toCtxU.kv p) (RV64.Lower.view l)) (h : knownReg C p r = some v) :
    l.reg r = v :=
  lookupK_sound hk h

/-- **H-miss discharged at a load whose base register is known**: every byte it reads, at the
    known base plus the offset, is outside the zone `zb`. Other instructions: nothing to show;
    a load with an unknown base: not discharged (`false`). -/
def loadMissB (zb : Word → Bool) (C : CtxCertU) (cL : Code) (p : Word) : Bool :=
  match cL.instr p with
  | some (.load op _ rs1 off) =>
    match knownReg C p rs1 with
    | some v => (List.range op.width).all fun j => !zb (v + off.signExtend 64 + BitVec.ofNat 64 j)
    | none => false
  | _ => true

/-- H-miss for the loads `loadMissB` does not discharge. -/
def MissHypRest (zb : Word → Bool) (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code)
    (s0 : State) : Prop :=
  ∀ l, Reached M C cL s0 l → l.pc ∈ C.pcs → inDom C.domL l →
    Replace.KHolds (C.toCtxU.kv l.pc) (RV64.Lower.view l) → loadMissB zb C cL l.pc = false →
    ∀ op rd rs1 off, cL.instr l.pc = some (.load op rd rs1 off) →
      ∀ j < op.width, zb (ea l rs1 off + BitVec.ofNat 64 j) = false

/-- H-miss from the loads with a known base (`loadMissB`) and the rest. -/
theorem missHyp_of_known {M : Code → State → State → Prop} {s0 : State} {zb : Word → Bool}
    (hres : MissHypRest zb M C cL s0) : MissHyp M C cL (fun x => zb x = true) s0 := by
  intro l j hp hin hk op rd rs1 off hi jj hjj
  by_cases hb : loadMissB zb C cL l.pc = true
  · unfold loadMissB at hb
    simp only [hi] at hb
    split at hb
    next v hkr =>
      have hr := knownReg_sound hk hkr
      have := List.all_eq_true.mp hb jj (List.mem_range.mpr hjj)
      simp only [Bool.not_eq_true'] at this
      simp [ea, hr, this]
    · cases hb
  · have := hres l j hp hin hk (by simpa using hb) op rd rs1 off hi jj hjj
    simp [this]

/-- H-miss when every covered load has a known base outside the zone. -/
theorem missHyp_of_all {M : Code → State → State → Prop} {s0 : State} {zb : Word → Bool}
    (h : C.pcs.all (loadMissB zb C cL) = true) : MissHyp M C cL (fun x => zb x = true) s0 :=
  missHyp_of_known fun l _ hp _ _ hb => by
    rw [List.all_eq_true.mp h _ hp] at hb; cases hb

/-! ### Frame loads: `sp`-relative loads under a stack-pointer range

Most loads of shared code are `sp`-relative (frames). They are discharged from one hypothesis,
H-sp (`SpHyp`): at the reached shared states `sp` lies in `[slo, shi)`. A Bool check per load
(`spLoadB`) then shows that the bytes read miss the zone `[zlo, zhi)` for every such `sp`. -/

/-- The zone `[zlo, zhi)` as a Bool (`Deployment.inRegion` on the address). -/
def zoneB (zlo zhi : Nat) (x : Word) : Bool := decide (zlo ≤ x.toNat ∧ x.toNat < zhi)

theorem addr_toNat {s : Word} {off : BitVec 12} {j : Nat}
    (h0 : 0 ≤ (s.toNat : Int) + off.toInt) (h1 : (s.toNat : Int) + off.toInt + j < 2 ^ 64) :
    ((s + off.signExtend 64 + BitVec.ofNat 64 j).toNat : Int) = s.toNat + off.toInt + j := by
  have hs := BitVec.toInt_signExtend_of_le (x := off) (by decide : 12 ≤ 64)
  have ht := BitVec.toInt_eq_toNat_cond (off.signExtend 64)
  have hlt := (off.signExtend 64).isLt
  have hslt := s.isLt
  have hj : j < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  split at ht <;> omega

/-- **H-sp**: at each reached covered state of the domain, `sp ∈ [slo, shi)`. -/
def SpHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (slo shi : Nat)
    (s0 : State) : Prop :=
  ∀ l, Reached M C cL s0 l → l.pc ∈ C.pcs → inDom C.domL l →
    slo ≤ (l.reg 2).toNat ∧ (l.reg 2).toNat < shi

/-- The `width` bytes at `sp + off` miss `[zlo, zhi)` for every `sp ∈ [slo, shi)` (no
    wrap-around). -/
def spLoadB (zlo zhi slo shi : Nat) (off : BitVec 12) (width : Nat) : Bool :=
  decide (0 ≤ (slo : Int) + off.toInt) && decide ((shi : Int) + off.toInt + width ≤ 2 ^ 64) &&
    (decide ((shi : Int) + off.toInt + width ≤ zlo) || decide ((zhi : Int) ≤ slo + off.toInt))

theorem spLoadB_sound {zlo zhi slo shi : Nat} {off : BitVec 12} {width j : Nat} {sp : Word}
    (h : spLoadB zlo zhi slo shi off width = true) (hsp : slo ≤ sp.toNat ∧ sp.toNat < shi)
    (hj : j < width) : zoneB zlo zhi (sp + off.signExtend 64 + BitVec.ofNat 64 j) = false := by
  simp only [spLoadB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have e := addr_toNat (s := sp) (off := off) (j := j) (by omega) (by omega)
  simp only [zoneB, decide_eq_false_iff_not, not_and, Nat.not_lt]
  intro hlo
  omega

/-- A load discharged by a known base (`loadMissB`) or as an `sp`-relative load (`spLoadB`). -/
def loadMissSB (zlo zhi slo shi : Nat) (C : CtxCertU) (cL : Code) (p : Word) : Bool :=
  loadMissB (zoneB zlo zhi) C cL p ||
    match cL.instr p with
    | some (.load op _ rs1 off) => rs1 == 2 && spLoadB zlo zhi slo shi off op.width
    | _ => false

/-- H-miss for the loads `loadMissSB` does not discharge. -/
def MissHypRestS (zlo zhi slo shi : Nat) (M : Code → State → State → Prop) (C : CtxCertU)
    (cL : Code) (s0 : State) : Prop :=
  ∀ l, Reached M C cL s0 l → l.pc ∈ C.pcs → inDom C.domL l →
    Replace.KHolds (C.toCtxU.kv l.pc) (RV64.Lower.view l) →
    loadMissSB zlo zhi slo shi C cL l.pc = false →
    ∀ op rd rs1 off, cL.instr l.pc = some (.load op rd rs1 off) →
      ∀ j < op.width, zoneB zlo zhi (ea l rs1 off + BitVec.ofNat 64 j) = false

/-- H-miss from H-sp, the known bases and the rest. -/
theorem missHyp_of_sp {M : Code → State → State → Prop} {s0 : State} {zlo zhi slo shi : Nat}
    (hsp : SpHyp M C cL slo shi s0) (hres : MissHypRestS zlo zhi slo shi M C cL s0) :
    MissHyp M C cL (fun x => zoneB zlo zhi x = true) s0 := by
  apply missHyp_of_known
  intro l j hp hin hk hb op rd rs1 off hi jj hjj
  by_cases hs : loadMissSB zlo zhi slo shi C cL l.pc = true
  · simp only [loadMissSB, hb, Bool.false_or, hi, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hsb⟩ := hs
    exact spLoadB_sound hsb (hsp l j hp hin) hjj
  · exact hres l j hp hin hk (by simpa using hs) op rd rs1 off hi jj hjj

/-- H-miss from H-sp when every covered load is discharged. -/
theorem missHyp_of_sp_all {M : Code → State → State → Prop} {s0 : State} {zlo zhi slo shi : Nat}
    (hsp : SpHyp M C cL slo shi s0) (h : C.pcs.all (loadMissSB zlo zhi slo shi C cL) = true) :
    MissHyp M C cL (fun x => zoneB zlo zhi x = true) s0 :=
  missHyp_of_sp hsp fun l _ hp _ _ hb => by
    rw [List.all_eq_true.mp h _ hp] at hb; cases hb

/-- With no zone, H-fp holds. -/
theorem fpHyp_empty {M : Code → State → State → Prop} {T : Typed.TokEnv} {s0 : State} :
    FpHyp M C cL rs T (fun _ => False) s0 :=
  fun _ _ _ _ _ _ _ _ _ _ h => h

/-- No region of the candidate reads memory: no entry capability and no stack frame. -/
def noFpB (rs : List (Typed.Fn × Typed.Fn × Cert)) : Bool :=
  rs.all fun x => x.2.1.sig.entryCaps.isEmpty && x.2.1.sig.stack == 0

/-- Candidate regions that read no memory satisfy H-fp for every zone. -/
theorem fpHyp_of_noFp {M : Code → State → State → Prop} {T : Typed.TokEnv} {Z : Word → Prop}
    {s0 : State} (h : noFpB rs = true) : FpHyp M C cL rs T Z s0 := by
  intro l _ _ x hx _ a _ y ⟨rg, hrg, hm⟩
  have hx' := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hx'
  simp [Spec.perm, Typed.Sig.spec, Typed.Sig.readRegions, Typed.Sig.writeRegions, hx'.1,
    hx'.2] at hrg
  subst hrg
  simp [Spec.stackRegion, Shared.Region.mem] at hm

/-- With no zone, H-sys holds: the two states are equal, the candidate's `ecall` the same. -/
theorem sysHyp_empty (hM : Mach M) (hok : ctxOkU C cL cR = true) {s0 : State} :
    SysHyp M C cL cR (fun _ => False) s0 := by
  intro l r l' _ hp hi ag st
  have cf := ctxFactsU hok
  have hlr : l = r := eq_of_agree (V := fun _ => true) (fun _ => rfl) ag
  subst hlr
  have hiR : cR.instr l.pc = some .ecall := by rw [(cf.row hp).2.2]; exact hi
  exact ⟨l', hM.sysc hi hiR st, MAgree.rfl'⟩

/-- Shared code without `ecall` satisfies H-sys for every zone. -/
theorem sysHyp_of_noEcall {M : Code → State → State → Prop} {Z : Word → Prop} {s0 : State}
    (h : C.pcs.all (fun p => cL.instr p != some .ecall) = true) : SysHyp M C cL cR Z s0 := by
  intro l _ _ _ hp hi
  have := List.all_eq_true.mp h _ hp
  rw [hi] at this
  simp at this

/-- At a pc where every register agrees, `Ctx.Inv`'s agreement is equality but for memory in
    `Z`. -/
theorem agz_of_all {Z : Word → Prop} {l r : State} (hall : allAgr (C.agr l.pc) = true)
    (ag : Replace.MAgree (C.toCtxU.agr l.pc).1 (C.toCtxU.agr l.pc).2 Z (RV64.Lower.view l)
      (RV64.Lower.view r)) : AgZ Z l r :=
  ag.mono (fun q _ => by
    cases q with
    | none => rfl
    | some x =>
      simp only [CtxCertU.toCtxU, CtxCert.toCtx, Option.elim]; exact allAgr_sound hall x)
    (fun _ _ => rfl)

/-- No `ra` claimed at a pc: no known register value there. -/
theorem kv_of_noRa {p : Word} (h : C.toCtxCert.noRa p = true) (v : Shared.MState 64 L.R L.A) :
    Replace.KHolds (C.toCtxU.kv p) v := by
  simp only [CtxCert.noRa, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  intro rv hrv
  simp [CtxCertU.toCtxU, CtxCert.toCtx, h.1.1, h.2] at hrv <;> cases hrv

/-- The point facts give the known values at a pc of the left domain. -/
theorem kv_of_pt {l : State} (pt : Replace.Ctx.Pt C.toCtxU live l) (hin : inDom C.domL l) :
    Replace.KHolds (C.toCtxU.kv l.pc) (RV64.Lower.view l) :=
  ((pt ((live_iff l).mpr hin.2)).2
    (by simpa [CtxCertU.toCtxU, CtxCert.toCtx, dom, pcOf_eq] using hin.1)).1

/-- **Untyped shared code and replaced regions with a zone `Z`, as a `Core.RelSim`**: memories
    agree outside `Z` (for in-place replacement: the replaced code bytes). -/
theorem wholeSimZ (hM : Mach M) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns)
    (T : Typed.TokEnv) {Z : Word → Prop} {s0 : State} (hentry : EntryHyp M C cL rs T s0)
    (hjt : JtHyp M C cL s0) (hmiss : MissHyp M C cL Z s0) (hfp : FpHyp M C cL rs T Z s0)
    (hsys : SysHyp M C cL cR Z s0) (hdyn : DynHyp M C cL s0) :
    Core.RelSim (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvZ C Z (ReachedK M C cL s0)) (InvZ C Z (ReachedK M C cL s0)) := by
  have cf := ctxFactsU hok
  have mf := mainFactsU hm
  have sim := Replace.Ctx.relSimOn C.toCtxU (live := live) (G := ReachedK M C cL s0)
    (Z := Z) (stepL := M cL) (stepR := M cR) (hand := handPc cL) cf.rows regsAll_mem
    (stepsLU hM cf) (stepsRU hM cf) ?miss ?hG ?hret ?hjt ?hreg ?hsys
  · rw [show C.toCtxU.domL = dom C.domL from rfl,
      show C.toCtxU.domR = dom C.domR from rfl, inX_eq, inX_eq] at sim
    exact sim
  case miss =>
    -- loads of the shared code miss `Z` (H-miss)
    intro (l : State) i ops j hc hin hi hl e hev
    have hp : l.pc ∈ C.pcs := (C.cov_iff l).mp hc
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    change e ∈ (Shared.MOp.run RV64.Lower.sem ops (RV64.Lower.view l)).2 at hev
    rw [RV64.Lower.lower_run i ops l hl] at hev
    change cL.instr l.pc = some i at hi
    cases i with
    | load op rd rs1 off =>
      simp only [RV64.Lower.evs, List.mem_singleton] at hev
      subst hev
      intro jj hjj
      exact hmiss l j.1 hp hin (j.2 hp hin) op rd rs1 off hi jj hjj
    | store op rs1 rs2 off =>
      simp only [RV64.Lower.evs, List.mem_singleton] at hev
      subst hev
      trivial
    | _ => simp [RV64.Lower.evs] at hev
  case hG =>
    -- reached; the known values at the next covered pc from the row (`Ctx.kv_step`), or none
    -- after a system call (`ecall`'s successor has no claimed `ra`)
    intro (l : State) (l' : State) j hc hin st
    have hp : l.pc ∈ C.pcs := (C.cov_iff l).mp hc
    have hinD : inDom C.domL l := (inX_iff C.domL l).mp hin
    refine ⟨j.1.trans (.step hinD st (.refl _)), fun _ hin' => ?_⟩
    by_cases hi : cL.instr l.pc = some .ecall
    · obtain ⟨_, _, hra4⟩ := cf.sys _ hp hi
      have e : (l'.pc : Word) = l.pc + 4 := sys_pc (step_sys hi (hM.sub st)).2 hin'.2
      rw [e]
      exact kv_of_noRa hra4 _
    · have hh : handPc cL (Replace.Ctx.pcOf L l) = false := by simpa [handPc] using hi
      have stS := (stepsLU hM cf l l' hc hin hh).mp st
      have hk := j.2 hp hinD
      refine (Replace.Ctx.kv_step C.toCtxU cf.rows hc hk stS
        (by simp [CtxCertU.toCtxU, CtxCert.toCtx]) fun hne => ?_).1
      have hne' : C.jt l.pc ≠ [] := by simpa [CtxCertU.toCtxU, List.isEmpty_iff] using hne
      simpa [CtxCertU.toCtxU] using hjt l l' j.1 hp hinD hk hne' st
  case hret =>
    intro _ _ _ _ _ h _
    simp [CtxCertU.toCtxU, CtxCert.toCtx] at h
  case hjt =>
    intro (l : State) (l' : State) j hc hin hne st
    have hp : l.pc ∈ C.pcs := (C.cov_iff l).mp hc
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    have hne' : C.jt l.pc ≠ [] := by
      simpa [CtxCertU.toCtxU, List.isEmpty_iff] using hne
    simpa [CtxCertU.toCtxU] using hjt l l' j.1 hp hin (j.2 hp hin) hne' st
  case hreg =>
    -- a region entry: the region's segment from the left state itself (`regionSegC`, its
    -- precondition from H-entry), then the candidate's run moved to the right state, which
    -- differs only in `Z`, a zone its permission does not read (`run_congrZ`, H-fp)
    rintro (l : State) (r : State) ⟨j, ag, ptl⟩ hc hen hin
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    have kv := (ptl ((live_iff l).mpr hin.2)).2
      (by simpa [CtxCertU.toCtxU, CtxCert.toCtx, dom, pcOf_eq] using hin.1)
    rcases hent l.pc (by simpa [CtxCertU.toCtxU, CtxCert.toCtx] using hen) with
      ⟨x, hx, hxe⟩ | hdp
    rotate_left
    · -- a declared dynamic jump: one step on each side, the same instruction on states equal but
      -- for memory in `Z`; it lands where H-dyn says
      obtain ⟨⟨rd, rs1, off, hiL⟩, hiR, _, hdR, hall⟩ := mf.dyn _ hdp
      have agZ : AgZ Z l r := agz_of_all hall ag
      have hrin : inDom C.domR r := ⟨(agz_pc agZ) ▸ hdR, (agz_exit agZ) ▸ hin.2⟩
      refine ⟨(· = l), (· = r), rfl, fun u hu => hu ▸ (inX_iff C.domL l).mpr hin,
        fun u hu => hu ▸ (inX_iff C.domR r).mpr hrin, fun l' run => ?_⟩
      obtain ⟨st, hne'⟩ := run_eq_single run rfl
      have hexe : exec (.jalr rd rs1 off) l = some l' :=
        exec_of_step hiL (by simp) (hM.sub st)
      have stN : Step cL ⟨[], []⟩ l l' := .exec hin.2 hiL trivial hexe
      obtain ⟨r', stR, ag'⟩ :=
        step_congrZ (fun _ h => by obtain ⟨_, h1, _⟩ := h; simp at h1) stN
          (by rw [hiL]; simp) agZ
      have hiR' : cR.instr r.pc = cL.instr r.pc := by rw [← agz_pc agZ]; exact hiR
      have stR' : stepOf cR r r' := by
        cases stR.mono (Shared.Perm.le_top _) with
        | exec hx hi hok he => exact .exec hx (hiR'.trans hi) hok he
        | sys hx hi hok hy => exact .sys hx (hiR'.trans hi) hok hy
      have hneR : cR.instr r.pc ≠ some .ecall := by
        rw [hiR', ← agz_pc agZ, hiL]; simp
      have hrr : r' ≠ r := by
        intro e
        rw [e] at ag'
        apply hne'
        have hm := exec_jalr_mem hexe
        exact eq_of_agree (V := fun _ => true) (F := fun _ => true) (fun _ => rfl)
          ⟨fun q _ => (ag'.reg q rfl).trans (agZ.reg q rfl).symm,
            fun f _ => (ag'.flag f rfl).trans (agZ.flag f rfl).symm,
            fun y _ => by show l'.mem y = l.mem y; rw [hm],
            ag'.pc.trans agZ.pc.symm, ag'.aux.trans agZ.aux.symm⟩
      have pt' : Replace.Ctx.Pt C.toCtxU live l' :=
        C.toCtxCert.pt_of_ra (rets := []) fun hx => hdyn l l' j.1 hdp hin st hx
      exact ⟨r', .step rfl (hM.exact hneR stR') (.done hrr),
        ⟨j.1.trans (.step hin st (.refl _)), fun _ h => kv_of_pt pt' h⟩,
        ag'.mono (fun _ _ => rfl) (fun _ _ => rfl), pt'⟩
    have hpc : l.pc = x.1.entry := hxe.symm
    obtain ⟨⟨hc', hf⟩, hne⟩ := mf.regs x hx
    obtain ⟨hsp, a, hpa⟩ := hentry l j.1 hin.2 x hx hpc
    have hall : allAgr (C.agr l.pc) = true := by
      rw [hpc]; simp only [regionFitsC, Bool.and_eq_true] at hf; exact hf.1.1.2
    have agZ : AgZ Z l r := agz_of_all hall ag
    have hW : ∀ y, (fun _ : Word => False) y ↔ (Spec.stackRegion l 0).mem y := by
      intro y
      simp [Spec.stackRegion, Shared.Region.mem]
    obtain ⟨hl, hsubL, hsubR, hrun⟩ :=
      regionSegC (C := C.toCtxCert) (rets := []) (W := fun _ => False) (r := l) T hc' (ht x hx) hf
        hW ⟨a, hpa⟩ hsp MAgree.rfl' kv hpc hin
    have heR := entryR_of_fits (rets := []) hf kv hpc hin.2 hsp
    have hpR := regionChecks_preR hc' hpa
    have hex := exec_iff_core_live.mp (regionChecks_meetsR hc' T a l heR hpR)
    refine ⟨_, _, hl, fun u hu => (inX_iff C.domL u).mpr (hsubL u hu),
      fun u hu => (inX_iff C.domR u).mpr (hsubR u hu), fun l' run => ?_⟩
    obtain ⟨r1, hr1, ag1, ok'⟩ := hrun l' (hM.run_sub run)
    obtain ⟨r', hr', ag'⟩ :=
      run_congrZ (hfp l j.1 hin.2 x hx hpc a hpR) (noEcallDom_sound hne) hr1 hex agZ
    have pt' : Replace.Ctx.Pt C.toCtxU live l' := C.toCtxCert.pt_of_ra (rets := []) ok'
    exact ⟨r', hM.run_of (noEcallDom_sound hne) hr',
      ⟨j.1.trans (steps_of_run hsubL run), fun _ h => kv_of_pt pt' h⟩,
      MAgree.trans_agz ag1 ag', pt'⟩
  case hsys =>
    -- a shared `ecall`: every register agrees, the environment answers alike (H-sys)
    rintro (l : State) (r : State) (l' : State) ⟨j, ag, _⟩ hc hh _ st
    have hp : l.pc ∈ C.pcs := (C.cov_iff l).mp hc
    have hi : cL.instr l.pc = some .ecall := by simpa [handPc, pcOf_eq] using hh
    obtain ⟨hall, hok4, hra4⟩ := cf.sys _ hp hi
    have agZ : AgZ Z l r := agz_of_all hall ag
    obtain ⟨r', st', ag'⟩ := hsys l r l' j.1 hp hi agZ st
    have hiR : cR.instr r.pc = some .ecall := by
      rw [← agz_pc agZ, (cf.row hp).2.2]; exact hi
    refine ⟨r', st', fun h => sys_ne (step_sys hiR (hM.sub h)).2 rfl,
      ag'.mono (fun _ _ => rfl) (fun _ _ => rfl), C.toCtxCert.pt_of_ra (rets := []) fun hx => ?_⟩
    have e : (l'.pc : Word) = l.pc + 4 := sys_pc (step_sys hi (hM.sub st)).2 hx
    show C.toCtxCert.okPt l'.pc = true ∧ C.toCtxCert.noRa l'.pc = true
    rw [e]
    exact ⟨hok4, hra4⟩

/-- **Untyped shared code and replaced regions, as a `Core.RelSim`**: memories agree everywhere. -/
theorem wholeSimU (hM : Mach M) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns)
    (T : Typed.TokEnv) {s0 : State} (hentry : EntryHyp M C cL rs T s0) (hjt : JtHyp M C cL s0)
    (hdyn : DynHyp M C cL s0) :
    Core.RelSim (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvU C (ReachedK M C cL s0)) (InvU C (ReachedK M C cL s0)) :=
  wholeSimZ hM hok hm ht hent T hentry hjt missHyp_empty fpHyp_empty (sysHyp_empty hM hok) hdyn

/-- **Whole-program total refinement with untyped shared code and a zone `Z`**: from two states
    equal but for memory in `Z` (in-place replacement: the replaced code bytes), from the Bool
    checks and the hypotheses H-total, H-entry, H-jt, H-miss, H-fp, H-sys about the original's
    reachable states, every run of the original is matched by the candidate's, the results
    equal but for memory in `Z`. -/
theorem wholeRefineZM (hM : Mach M) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns)
    (hdet : Core.Det (M cR) (inDom C.domR))
    (T : Typed.TokEnv) {Z : Word → Prop} {s0 r0 : State} (hs0 : s0.pc = e0) (ag0 : AgZ Z s0 r0)
    (htot : Core.Exec (M cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp M C cL rs T s0) (hjt : JtHyp M C cL s0) (hmiss : MissHyp M C cL Z s0)
    (hfp : FpHyp M C cL rs T Z s0) (hsys : SysHyp M C cL cR Z s0) (hdyn : DynHyp M C cL s0) :
    Core.TotalRefine (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvZ C Z (ReachedK M C cL s0)) s0 r0 := by
  have mf := mainFactsU hm
  exact (wholeSimZ hM hok hm ht hent T hentry hjt hmiss hfp hsys hdyn).totalRefine hdet
    ⟨⟨.refl _, fun _ _ => hs0 ▸ kv_of_noRa mf.raE _⟩, ag0.mono (fun _ _ => rfl) (fun _ _ => rfl),
      C.toCtxCert.pt_of_ra (rets := []) fun _ => hs0 ▸ ⟨mf.okE, mf.raE⟩⟩
    htot

/-- **Whole-program total refinement with untyped shared code and a zone `Z` in every fixed
    environment** `E` (H-sys: `E` answers alike two requests that differ only in `Z`). -/
theorem wholeRefineZE (E : SysEnv) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns)
    (T : Typed.TokEnv) {Z : Word → Prop} {s0 r0 : State} (hs0 : s0.pc = e0) (ag0 : AgZ Z s0 r0)
    (htot : Core.Exec (stepE E cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp (stepE E) C cL rs T s0) (hjt : JtHyp (stepE E) C cL s0)
    (hmiss : MissHyp (stepE E) C cL Z s0) (hfp : FpHyp (stepE E) C cL rs T Z s0)
    (hsys : SysHyp (stepE E) C cL cR Z s0) (hdyn : DynHyp (stepE E) C cL s0) :
    Core.TotalRefine (stepE E cL) (stepE E cR) (inDom C.domL) (inDom C.domR)
      (InvZ C Z (ReachedK (stepE E) C cL s0)) s0 r0 :=
  wholeRefineZM (machE E) hok hm ht hent (stepE_det E cR _) T hs0 ag0 htot hentry hjt hmiss hfp
    hsys hdyn

/-- **Whole-program total refinement with untyped shared code**: from the Bool checks
    (`ctxOkU`, `mainOkU`) and the hypotheses H-total, H-entry, H-jt about the original's
    reachable states, every run of the original from `s0` is matched by the candidate's run from
    `s0`, the results agreeing everywhere (registers, memory, pc). -/
theorem wholeRefineUM (hM : Mach M) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns)
    (hdet : Core.Det (M cR) (inDom C.domR))
    (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = e0)
    (htot : Core.Exec (M cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp M C cL rs T s0) (hjt : JtHyp M C cL s0) (hdyn : DynHyp M C cL s0) :
    Core.TotalRefine (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvU C (ReachedK M C cL s0)) s0 s0 :=
  wholeRefineZM hM hok hm ht hent hdet T hs0 MAgree.rfl' htot hentry hjt missHyp_empty fpHyp_empty
    (sysHyp_empty hM hok) hdyn

/-- **Whole-program total refinement with untyped shared code in every fixed environment**:
    both programs answered by the same kernel `E`; the hypotheses are about the original's runs
    in `E`. -/
theorem wholeRefineUE (E : SysEnv) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns)
    (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = e0)
    (htot : Core.Exec (stepE E cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp (stepE E) C cL rs T s0) (hjt : JtHyp (stepE E) C cL s0)
    (hdyn : DynHyp (stepE E) C cL s0) :
    Core.TotalRefine (stepE E cL) (stepE E cR) (inDom C.domL) (inDom C.domR)
      (InvU C (ReachedK (stepE E) C cL s0)) s0 s0 :=
  wholeRefineUM (machE E) hok hm ht hent (stepE_det E cR _) T hs0 htot hentry hjt hdyn

end Untyped

end NoCompiler.Rel.ReplaceUntypedRV64
