import NoCompiler.Rel.Replacement.RV64.Untyped
import NoCompiler.ISA.RV64.Mixed.Lower
import NoCompiler.ISA.RV64.Mixed.Process
import NoCompiler.Rel.Replacement.Mixed.Generic

/-!
Whole-program replacement **in place on the mixed-width RV64 machine** (compressed and ordinary
instructions, floating-point registers: `Rel/RV64Mixed`, C's lowering `Rel/RV64MixedLower`),
without a context table (docs/implementation/replacement-notes.md §5, "Table-free in place").

When the replaced region's rel certificate observes every register at the region's exit, the two
programs' states are equal but for memory in the replaced code bytes `Z` after the region, as at
its entry. Outside the region both programs run the same instruction bytes: one step at a time,
matched by congruence (`step_congrM`, from the shared `Lowered.exec_congr` on `RV64MixedLower.isa`
with every register agreeing: `post_allM`). No per-pc agreement table is needed.

This part: the congruence. Two mixed states equal but for memory in `Z` (`AgM`) take matching
steps from fetches that agree, when the step's reads miss `Z`.
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.RV64MixedLower (isa liftOp liftOps)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)

/-! ## Every register agrees after a mixed instruction -/

mutual
theorem sysFree_liftOp : ∀ op : RV64.Lower.Op, sysFreeOp (liftOp op) = sysFreeOp op
  | .setReg .. | .load .. | .store .. | .setFlags .. | .setPc .. | .branch .. | .guard ..
  | .opaque .. | .sys => by simp [liftOp, sysFreeOp]
  | .ite c t e => by
    simp only [liftOp, sysFreeOp, sysFree_liftOps t, sysFree_liftOps e]

theorem sysFree_liftOps : ∀ ops : List RV64.Lower.Op, sysFree (liftOps ops) = sysFree ops
  | [] => by simp [liftOps]
  | op :: ops => by simp only [liftOps, sysFree_cons, sysFree_liftOp op, sysFree_liftOps ops]
end

theorem sysFree_write (rd : NoCompiler.Reg) (e : VExp 64 RV64.Lower.Reg) :
    sysFree (RV64.Lower.write rd e) = true := by
  unfold RV64.Lower.write; split <;> simp [sysFreeOp]

theorem sysFree_writeOp (rd : NoCompiler.Reg) (x : RV64.Lower.Opaque) (srcs : List NoCompiler.Reg) :
    sysFree (RV64.Lower.writeOp rd x srcs) = true := by
  unfold RV64.Lower.writeOp; split <;> simp [sysFreeOp]

theorem sysFree_alu (rd : NoCompiler.Reg) (e : Option (VExp 64 RV64.Lower.Reg))
    (x : RV64.Lower.Opaque) (srcs : List NoCompiler.Reg) :
    sysFree (RV64.Lower.alu rd e x srcs) = true := by
  unfold RV64.Lower.alu; split <;> simp [sysFree_write, sysFree_writeOp, RV64.Lower.next, sysFreeOp]

theorem sysFree_lowerInt (w : Width) (i : Instr) (hne : i ≠ .ecall) :
    sysFree (RV64.Lower.Mixed.lowerInt w i) = true := by
  cases i <;>
    simp [RV64.Lower.Mixed.lowerInt, RV64.Lower.lower, sysFree_write, sysFree_alu, sysFreeOp,
      RV64.Lower.Mixed.fixPc, RV64.Lower.Mixed.nextW, RV64.Lower.next] at hne ⊢
  all_goals split <;> simp [sysFreeOp]

theorem sysFree_lower (i : Width × Operation) (ops : List RV64MixedLower.Op)
    (hl : RV64MixedLower.lower i = some ops) (hne : i.2 ≠ .integer .ecall) : sysFree ops = true := by
  obtain ⟨w, op⟩ := i
  cases op <;> simp only [RV64MixedLower.lower, Option.some.injEq] at hl <;> subst hl
  case integer i =>
    rw [sysFree_liftOps]
    exact sysFree_lowerInt w i (fun h => hne (h ▸ rfl))
  case amo op d rd rs1 rs2 =>
    cases op <;>
      simp [RV64MixedLower.amoOps, RV64MixedLower.amoStore, RV64MixedLower.writeM,
        RV64MixedLower.nextL, sysFreeOp] <;> split <;> simp [sysFreeOp]
  all_goals
    simp [RV64MixedLower.fpLoad, RV64MixedLower.fpStore, RV64MixedLower.nextL,
      RV64MixedLower.lrOps, RV64MixedLower.scOps, RV64MixedLower.unmodeledOps,
      RV64MixedLower.writeM, sysFreeOp]
  all_goals (try split) <;> simp [sysFreeOp]

/-- With every register and flag agreeing before, every one agrees after (no `ecall`). -/
theorem post_allM (i : Width × Operation) (ops : List RV64MixedLower.Op)
    (hl : RV64MixedLower.lower i = some ops) (hne : i.2 ≠ .integer .ecall) :
    postList (fun _ => 0) true (fun _ : RV64MixedLower.Reg => true) (fun _ => true) ops =
      some (fun _ => true, fun _ => true) :=
  postList_all _ true ops (sysFree_lower i ops hl hne)


/-! ## Step congruence modulo a memory zone -/

/-- Two mixed states equal but for memory in `Z` (integer and floating-point registers, pc,
    trace and exit all equal). -/
abbrev AgM (Z : Word → Prop) (s t : RV64Mixed.State) : Prop :=
  MAgree (fun _ => true) (fun _ => true) Z (RV64MixedLower.view s) (RV64MixedLower.view t)

theorem agm_pc {Z : Word → Prop} {s t : RV64Mixed.State} (ag : AgM Z s t) :
    s.integer.pc = t.integer.pc := MAgree.pc ag

theorem agm_parts {Z : Word → Prop} {s t : RV64Mixed.State} (ag : AgM Z s t) :
    s.integer.regs 0 = t.integer.regs 0 ∧ s.integer.trace = t.integer.trace ∧
      s.integer.exit = t.integer.exit ∧ RV64MixedLower.extOf s = RV64MixedLower.extOf t := by
  have := MAgree.aux ag
  simp only [RV64MixedLower.view, RV64MixedLower.liftM, RV64.Lower.view, Prod.mk.injEq] at this
  exact ⟨this.1.1, this.1.2.1, this.1.2.2, this.2⟩

theorem agm_exit {Z : Word → Prop} {s t : RV64Mixed.State} (ag : AgM Z s t) :
    s.integer.exit = t.integer.exit := (agm_parts ag).2.2.1

theorem agm_reg {Z : Word → Prop} {s t : RV64Mixed.State} (ag : AgM Z s t) (r : NoCompiler.Reg) :
    s.integer.reg r = t.integer.reg r := MAgree.reg ag (some r) rfl

theorem agm_mem {Z : Word → Prop} {s t : RV64Mixed.State} (ag : AgM Z s t) (x : Word) (hx : ¬ Z x) :
    s.integer.mem x = t.integer.mem x := MAgree.mem ag x hx

theorem agm_refl (Z : Word → Prop) (s : RV64Mixed.State) : AgM Z s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem lower_some (i : Width × Operation) : ∃ ops, RV64MixedLower.lower i = some ops := by
  obtain ⟨w, op⟩ := i
  cases op <;> exact ⟨_, rfl⟩

theorem exec_ecall (w : Width) (s : RV64Mixed.State) :
    RV64Mixed.exec w (.integer .ecall) s = none := by
  simp [RV64Mixed.exec, RV64Mixed.execInteger, NoCompiler.exec]

theorem outcome_ok {i : Width × Operation} {s s' : RV64Mixed.State}
    (he : RV64Mixed.exec i.1 i.2 s = some s') :
    RV64MixedLower.outcome i s = .ok (RV64MixedLower.view s') := by
  have h := RV64MixedLower.outcome_toOption i s
  rw [he] at h
  revert h
  cases RV64MixedLower.outcome i s <;> simp [Out.toOption]

/-- **Mixed step congruence modulo `Z`**: a step of the left image, from a state equal to another
    but for memory in `Z`, whose reads miss `Z`, is matched by a step of the right image when the
    two images fetch the same at the pc; the results are again equal but for memory in `Z`. -/
theorem step_congrM {imgL imgR : Image} {P : Perm} {Z : Word → Prop}
    {s s' t : RV64Mixed.State} (st : RV64Mixed.Step imgL P s s')
    (hf : imgL.fetch s.integer.pc = imgR.fetch s.integer.pc)
    (miss : ∀ raw op, imgL.fetch s.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ RV64MixedLower.evs (raw.1, op) s, MissesRd Z e)
    (ag : AgM Z s t) : ∃ t', RV64Mixed.Step imgR P t t' ∧ AgM Z s' t' := by
  cases st with
  | @exec raw op f d live allowed run =>
    have hne : op ≠ .integer .ecall := by
      rintro rfl; rw [exec_ecall] at run; cases run
    obtain ⟨ops, hl⟩ := lower_some (raw.1, op)
    have hp := post_allM (raw.1, op) ops hl hne
    have hrun : ∀ u : RV64Mixed.State, isa.runAt (raw.1, op) ops u =
        (RV64MixedLower.outcome (raw.1, op) u, RV64MixedLower.evs (raw.1, op) u) :=
      fun u => RV64MixedLower.lower_run (raw.1, op) ops u hl
    have miss' : ∀ e ∈ (isa.runAt (raw.1, op) ops s).2, MissesRd Z e := by
      rw [hrun]; exact miss raw op f d
    obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
      Lowered.exec_congr isa (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _) hl hp ag miss'
    · have h1 : RV64Mixed.exec raw.1 op s = none := h.1
      rw [h1] at run; cases run
    · have e1 : s1 = s' := by
        have : isa.exec (raw.1, op) s = RV64Mixed.exec raw.1 op s := rfl
        rw [this, run] at hs1; cases hs1; rfl
      subst e1
      have hpc : t.integer.pc = s.integer.pc := (agm_pc ag).symm
      have hxt : t.integer.exit = none := agm_exit ag ▸ live
      have hrs : (isa.runAt (raw.1, op) ops s).1 = .ok (RV64MixedLower.view s1) := by
        rw [hrun]; exact outcome_ok run
      have hrt : (isa.runAt (raw.1, op) ops t).1 = .ok (RV64MixedLower.view t1) := by
        rw [hrun]; exact outcome_ok (show RV64Mixed.exec raw.1 op t = some t1 from ht1)
      have hok : RV64Mixed.Allowed P op t :=
        (Lowered.instrOk_congr isa P hl ev hrs hrt).mp allowed
      exact ⟨t1, .exec (hpc ▸ hf ▸ f) d hxt hok ht1, ag1⟩


/-- Two mixed states equal but for memory in `Z` are two integer states equal but for memory in
    `Z` (`ReplaceCongrRV64.AgZ`) with the same floating-point registers. -/
theorem agm_iff {Z : Word → Prop} {s t : RV64Mixed.State} :
    AgM Z s t ↔ ReplaceCongrRV64.AgZ Z s.integer t.integer ∧
      RV64MixedLower.extOf s = RV64MixedLower.extOf t := by
  constructor
  · intro ag
    have ha := MAgree.aux ag
    have hp : s.integer.pc = t.integer.pc := agm_pc ag
    simp only [RV64MixedLower.view, RV64MixedLower.liftM, Prod.mk.injEq] at ha
    exact ⟨⟨fun r h => MAgree.reg ag r h, fun f h => MAgree.flag ag f h, fun x h => MAgree.mem ag x h,
      hp, ha.1⟩, ha.2⟩
  · rintro ⟨ag, hf⟩
    have hp : s.integer.pc = t.integer.pc := ReplaceCongrRV64.agz_pc ag
    refine ⟨fun r h => MAgree.reg ag r h, fun f h => MAgree.flag ag f h,
      fun x h => MAgree.mem ag x h, hp, ?_⟩
    show ((RV64.Lower.view s.integer).aux, RV64MixedLower.extOf s) =
      ((RV64.Lower.view t.integer).aux, RV64MixedLower.extOf t)
    rw [MAgree.aux ag, hf]

/-! ## The machine: a Linux process on a mixed image, system calls answered by a fixed environment

A hardware step of `RV64Mixed.Step`, or at an `ecall` the answer of a fixed environment `E`
(docs/implementation/replacement-notes.md §7), so that the machine is deterministic (`stepM_det`), as
`ReplaceCtxRV64.stepE` on the fixed-width machine. It contains C's `RV64Mixed.ProcessStep` with
`E`'s answers (`stepM_of_process`) and adds the system calls `Sys` does not model. -/

open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv stepOf)

/-- The person machine: a hardware step of the mixed image `img`, or at a running `ecall` the
    answer of the environment `E`. `E` agrees with the `Sys` relation where `Sys` has an answer
    (read, write, exit: `SysEnv.valid`); the other Linux system calls (`brk`, `mprotect`, …,
    which `Sys` does not model) are answered by `E` without constraint. A result for every `E`
    therefore covers the real kernel's answers too. -/
def stepM (E : SysEnv) (img : Image) (s t : RV64Mixed.State) : Prop :=
  RV64Mixed.Step img Perm.top s t ∨
    (img.fetch s.integer.pc = some (.ordinary, 0x00000073) ∧ s.integer.exit = none ∧
      t = {s with integer := E.next s.integer})

/-- The process is running. -/
def live (s : RV64Mixed.State) : Prop := s.integer.exit = none

/-- The process runs in the domain `P`: its pc in `P` and not exited (`P` the whole address space
    for a whole process, `fullDom`; a typed program's `main` domain otherwise). -/
def inP (P : Dom) (s : RV64Mixed.State) : Prop := inDom P s.integer

/-- The whole address space. -/
def fullDom : Dom := [(0, 2 ^ 64)]

theorem fullDom_mem (x : Word) : fullDom.mem x := by
  simp only [fullDom, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq]
  exact BitVec.isLt _

theorem inP_full (s : RV64Mixed.State) : inP fullDom s ↔ live s :=
  ⟨fun h => h.2, fun h => ⟨fullDom_mem _, h⟩⟩

theorem stepM_det (E : SysEnv) (img : Image) (D : RV64Mixed.State → Prop) :
    Core.Det (stepM E img) D := by
  intro s a b _ ha hb
  rcases ha with sa | ⟨fa, _, ea⟩ <;> rcases hb with sb | ⟨fb, _, eb⟩
  · exact sa.deterministic sb
  · exact absurd fb sa.notSyscall
  · exact absurd fa sb.notSyscall
  · exact ea.trans eb.symm

/-- A machine step is a step of `stepM`. -/
theorem stepM_of_step {E : SysEnv} {img : Image} {s t : RV64Mixed.State}
    (st : RV64Mixed.Step img Perm.top s t) : stepM E img s t :=
  .inl st

/-- Every step of C's process model whose system call is answered by `E` is a step of `stepM`
    (`stepM` only adds the system calls `Sys` does not model). -/
theorem stepM_of_process {E : SysEnv} {img : Image} {s t : RV64Mixed.State}
    (st : RV64Mixed.ProcessStep img Perm.top s t)
    (he : img.fetch s.integer.pc = some (.ordinary, 0x00000073) →
      t = {s with integer := E.next s.integer}) : stepM E img s t := by
  cases st with
  | machine sm => exact .inl sm
  | syscall f hl _ _ => exact .inr ⟨f, hl, he f⟩

/-! ## Fixed-width regions in the mixed image -/

/-- The words of the fixed-width code `c` bound in the image: each is fetched as an ordinary
    instruction at its address, decodes as in the fixed-width model, and is not `ecall`. -/
def bindB (img : Image) (c : Code) : Bool :=
  (List.range c.words.size).all fun k =>
    match c.words[k]? with
    | none => false
    | some w => img.fetch (c.base + BitVec.ofNat 64 (4 * k)) == some (.ordinary, w) &&
        RV64Mixed.decodeOrdinary w == (decode w).map .integer && decode w != some .ecall

theorem code_instr {c : Code} {pc : Word} {i : Instr} (h : c.instr pc = some i) :
    ∃ k w, k < c.words.size ∧ c.words[k]? = some w ∧ pc = c.base + BitVec.ofNat 64 (4 * k) ∧
      decode w = some i := by
  unfold Code.instr Code.fetch at h
  dsimp only at h
  split at h
  · next hm =>
    obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp h
    have hk : (pc - c.base).toNat / 4 < c.words.size := by
      rcases Nat.lt_or_ge ((pc - c.base).toNat / 4) c.words.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hw; cases hw
    refine ⟨_, w, hk, hw, ?_, hd⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  · cases h

theorem bind_sound {img : Image} {c : Code} (hb : bindB img c = true) {pc : Word} {i : Instr}
    (h : c.instr pc = some i) :
    ∃ w, img.fetch pc = some (.ordinary, w) ∧ decodeFetched (.ordinary, w) = some (.integer i) ∧
      i ≠ .ecall := by
  obtain ⟨k, w, hk, hw, hpc, hd⟩ := code_instr h
  have := List.all_eq_true.mp hb k (List.mem_range.mpr hk)
  rw [hw] at this
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨hf, hdo⟩, hne⟩ := this
  refine ⟨w, hpc ▸ hf, ?_, fun e => hne (e ▸ hd)⟩
  show RV64Mixed.decodeOrdinary w = _
  rw [hdo, hd]; rfl

/-- A fixed-width step of bound code is a mixed step, the floating-point registers unchanged. -/
theorem step_lift {img : Image} {c : Code} (hb : bindB img c = true) {u v : NoCompiler.State}
    (st : stepOf c u v) (w : RV64Mixed.State) :
    RV64Mixed.Step img Perm.top { w with integer := u } { w with integer := v } := by
  cases st with
  | exec he hi hok hx =>
    obtain ⟨wd, f, d, _⟩ := bind_sound hb hi
    refine .exec (raw := (.ordinary, wd)) f d he hok ?_
    simp [RV64Mixed.exec, RV64Mixed.ordinaryAgrees hx]
  | sys _ hi _ _ =>
    obtain ⟨_, _, _, hne⟩ := bind_sound hb hi
    exact absurd rfl hne

/-- The candidate's region run, lifted into the mixed image. -/
theorem run_lift {E : SysEnv} {img : Image} {c : Code} (hb : bindB img c = true) {D : Dom}
    (w : RV64Mixed.State) {a a' : NoCompiler.State}
    (run : Core.Run (stepOf c) (inDom D) a a') :
    Core.Run (stepM E img) (fun u => inDom D u.integer) { w with integer := a }
      { w with integer := a' } := by
  induction run with
  | done hn => exact .done hn
  | step hin st _ ih => exact .step hin (stepM_of_step (step_lift hb st w)) ih

/-- The original's region run in the mixed image is its fixed-width run, when the fixed-width
    run from its start is total (the typed region's `Exec`): each fixed-width step is a mixed step
    (`step_lift`), and the mixed machine is deterministic. -/
theorem run_lower {E : SysEnv} {img : Image} {c : Code} (hb : bindB img c = true) {D : Dom}
    {Q : NoCompiler.State → Prop} {l l' : RV64Mixed.State}
    (run : Core.Run (stepM E img) (fun u => inDom D u.integer) l l') :
    Core.Exec (stepOf c) (inDom D) Q l.integer →
      Core.Run (stepOf c) (inDom D) l.integer l'.integer ∧
        RV64MixedLower.extOf l' = RV64MixedLower.extOf l := by
  induction run with
  | done hn => exact fun _ => ⟨.done hn, rfl⟩
  | @step u u1 _ hin st _ ih =>
    intro h
    unfold Core.Exec at h
    cases h with
    | done hq => exact absurd hin hq.1
    | step _ hex hall =>
      obtain ⟨v, sv⟩ := hex
      have e : u1 = { u with integer := v } :=
        stepM_det E img (fun _ => True) u u1 _ trivial st (stepM_of_step (step_lift hb sv u))
      subst e
      obtain ⟨r, hf⟩ := ih (hall v sv)
      exact ⟨.step hin sv r, hf⟩

/-- A total fixed-width run of code bound in the image (every reached word bound by `bindB`, so
    no `ecall`) is a total run of the mixed process, floating-point registers unchanged. -/
theorem exec_lift {E : SysEnv} {img : Image} {c : Code} (hb : bindB img c = true) {D : Dom}
    {Q : NoCompiler.State → Prop} (w : RV64Mixed.State) {s : NoCompiler.State}
    (h : Core.Exec (stepOf c) (inDom D) Q s) :
    Core.Exec (stepM E img) (fun u => inDom D u.integer) (fun u => Q u.integer)
      { w with integer := s } := by
  unfold Core.Exec at *
  induction h with
  | done hq => exact .done hq
  | @step u hin hex _ ih =>
    obtain ⟨v, sv⟩ := hex
    refine .step hin ⟨{ w with integer := v }, stepM_of_step (step_lift hb sv w)⟩ fun t ht => ?_
    have e : t = { w with integer := v } :=
      stepM_det E img (fun _ => True) _ t _ trivial ht (stepM_of_step (step_lift hb sv w))
    subst e
    exact ih v sv

/-- The mixed image of a fixed-width code: its words, little-endian, at its base. -/
def codeImage (c : Code) : Image :=
  ⟨c.base, (c.words.toList.flatMap fun w =>
    [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).toArray⟩

/-- Decoded mixed-width RV64 instruction at `pc` in `img`. -/
def rv64Fetch (img : Image) (pc : Word) : Option (Width × Operation) :=
  (img.fetch pc).bind fun raw => (decodeFetched raw).map fun op => (raw.1, op)

private theorem rv64_step_congr {E : SysEnv} {imgL imgR : Image} {Z : Word → Prop}
    {s s' t : RV64Mixed.State} (st : stepM E imgL s s')
    (hnh : imgL.fetch s.integer.pc ≠ some (.ordinary, 0x00000073))
    (hf : rv64Fetch imgL s.integer.pc = rv64Fetch imgR s.integer.pc)
    (miss : ∀ i ops, rv64Fetch imgL s.integer.pc = some i → RV64MixedLower.lower i = some ops →
      ∀ e ∈ (MOp.run RV64MixedLower.sem ops (RV64MixedLower.view s)).2, MissesRd Z e)
    (ag : AgM Z s t) : ∃ t', stepM E imgR t t' ∧ AgM Z s' t' := by
  rcases st with sm | ⟨f, _, _⟩
  · cases sm with
    | @exec rawL op fL dL hlive allowed run =>
      have hne : op ≠ .integer .ecall := by
        rintro rfl; rw [exec_ecall] at run; cases run
      obtain ⟨ops, hl⟩ := lower_some (rawL.1, op)
      have hp := post_allM (rawL.1, op) ops hl hne
      have hrun : ∀ u : RV64Mixed.State, isa.runAt (rawL.1, op) ops u =
          (RV64MixedLower.outcome (rawL.1, op) u, RV64MixedLower.evs (rawL.1, op) u) :=
        fun u => RV64MixedLower.lower_run (rawL.1, op) ops u hl
      have hfL : rv64Fetch imgL s.integer.pc = some (rawL.1, op) := by
        simp [rv64Fetch, fL, dL]
      have hfR : rv64Fetch imgR s.integer.pc = some (rawL.1, op) := by
        rw [← hf]; exact hfL
      simp only [rv64Fetch, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hfR
      obtain ⟨rawR, fR, opR, dR, hpair⟩ := hfR
      obtain ⟨hw, hop⟩ := Prod.mk.inj hpair
      rw [hop] at dR
      have miss' : ∀ e ∈ (isa.runAt (rawL.1, op) ops s).2, MissesRd Z e :=
        miss (rawL.1, op) ops hfL hl
      obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
        Lowered.exec_congr isa (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _) hl hp ag miss'
      · have h1 : RV64Mixed.exec rawL.1 op s = none := h.1
        rw [h1] at run; cases run
      · have e1 : s1 = s' := by
          have : isa.exec (rawL.1, op) s = RV64Mixed.exec rawL.1 op s := rfl
          rw [this, run] at hs1; cases hs1; rfl
        subst e1
        have hpc : t.integer.pc = s.integer.pc := (agm_pc ag).symm
        have hxt : t.integer.exit = none := agm_exit ag ▸ hlive
        have hrs : (isa.runAt (rawL.1, op) ops s).1 = .ok (RV64MixedLower.view s1) := by
          rw [hrun]; exact outcome_ok run
        have hrt : (isa.runAt (rawL.1, op) ops t).1 = .ok (RV64MixedLower.view t1) := by
          rw [hrun]; exact outcome_ok (show RV64Mixed.exec rawL.1 op t = some t1 from ht1)
        have hok : RV64Mixed.Allowed Perm.top op t :=
          (Lowered.instrOk_congr isa Perm.top hl ev hrs hrt).mp allowed
        exact ⟨t1, .inl (.exec (raw := rawR) (hpc ▸ fR) dR hxt hok (hw ▸ ht1)), ag1⟩
  · exact absurd f hnh

/-- **The RV64 mixed-width instance of `MixedMach 64`**: `stepM` with `ecall` handoffs. -/
def rv64Mach : ReplaceMixedGeneric.MixedMach 64 where
  L := RV64MixedLower.isa
  Image := Image
  Env := SysEnv
  fetch := rv64Fetch
  step := stepM
  step_det := stepM_det
  live := live
  live_ag ag := by simp [live, agm_exit ag]
  isHandoff img pc := img.fetch pc = some (.ordinary, 0x00000073)
  step_congr st hnh hf miss ag := rv64_step_congr st hnh hf miss ag

/-- A run inside a running domain is a sequence of steps of the running process. -/
theorem run_steps {σ : Type} {step : σ → σ → Prop} {D L : σ → Prop} (hD : ∀ u, D u → L u)
    {a b : σ} (run : Core.Run step D a b) : Core.Steps step L a b :=
  ReplaceMixedGeneric.run_steps hD run


/-! ## The region segment -/

open NoCompiler.Rel.ReplaceCtxRV64 (regionChecks regionChecks_sound regionDL regionDR outsAll
  agree_of_obs run_regs0)

/-- The candidate's signature grants no memory (no entry capabilities, no stack): its typed
    permission reads no byte (`noFpB` of `ReplaceUntypedRV64`, for one region). -/
def noFpR (fR : Typed.Fn) : Bool := fR.sig.entryCaps.isEmpty && fR.sig.stack == 0

theorem readable_noFp {fR : Typed.Fn} (h : noFpR fR = true) (T : Typed.TokEnv)
    (a : Typed.Val × Typed.TokFp) (l : NoCompiler.State) (y : Word) :
    ¬ ((fR.sig.spec T).perm a l).readable y := by
  rintro ⟨rg, hrg, hm⟩
  simp only [noFpR, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  simp [Spec.perm, Typed.Sig.spec, Typed.Sig.readRegions, Typed.Sig.writeRegions, h.1,
    h.2] at hrg
  subst hrg
  simp [Spec.stackRegion, Shared.Region.mem] at hm

/-- **The region segment, fixed width**: a replaced region whose checks are accepted, whose
    certificate observes every register (`outsAll`) with no stack zone, and whose candidate reads
    no memory, from an entry state `l` of both functions (the left precondition holding) and a
    state `r` equal to `l` but for memory in `Z`: the original is total in the region, and each of
    its finished region runs is matched by the candidate's from `r`, the ends again equal but for
    memory in `Z`. The candidate runs from `l` itself (`RegionRefines`), then moves to `r` by
    congruence (`run_congrZ`, its permission reading no byte). -/
theorem regionSegR {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop}
    (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    {l r : NoCompiler.State} (heL : Entry (regionDL fL []) fL.entry l)
    (heR : Entry (regionDR fR []) fR.entry l) (hpa : ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l)
    (hrd : ∀ (a : Typed.Val × Typed.TokFp) y, fL.sig.Pre T a.1 a.2 l →
      ((fR.sig.spec T).perm a l).readable y → ¬ Z y)
    (ag : ReplaceCongrRV64.AgZ Z l r) :
    Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom (regionDL fL [])) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom (regionDR fR [])) r r' ∧ ReplaceCongrRV64.AgZ Z l' r' := by
  obtain ⟨hML, hRR⟩ := regionChecks_sound hc ht T
  obtain ⟨a, hpa⟩ := hpa
  have hrda := hrd a
  have totL : Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l :=
    Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_top (hML a l heL hpa))
  refine ⟨totL, fun l' run => ?_⟩
  have zt : ZoneEntry X.entryZone fR.entry l l := ⟨heR.pc, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨r1, hr1, hob⟩ := hRR.matchRun ⟨heL, ⟨a, hpa⟩, heR, zt⟩ totL l' run
  have h1 : MAgree (fun _ => true) (fun _ => true) (fun x => (Spec.stackRegion l X.zone).mem x)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    agree_of_obs (V := fun _ => true) (F := fun _ => true) ho rfl (fun _ => Iff.rfl) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      rfl (run_regs0 run) (run_regs0 hr1) hob
  have h1' : MAgree (fun _ => true) (fun _ => true) (fun _ => False)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    ⟨h1.reg, h1.flag, fun x _ => h1.mem x (by simp [hz, Spec.stackRegion, Shared.Region.mem]),
      h1.pc, h1.aux⟩
  have hpR := ReplaceCongrRV64.regionChecks_preR hc hpa
  have hexR := exec_iff_core_live.mp (ReplaceCongrRV64.regionChecks_meetsR hc T a l heR hpR)
  obtain ⟨r', hr', ag'⟩ := ReplaceCongrRV64.run_congrZ (fun y hy => hrda y hpa hy)
    hne hr1 hexR ag
  exact ⟨r', hr', ReplaceCongrRV64.MAgree.trans_agz h1' ag'⟩

/-- **The region segment in the mixed images**: the region words of both sides bound in their
    images (`bindB`); otherwise as `regionSeg`. The original's mixed region run is its fixed-width
    one (`run_lower`), the candidate's fixed-width run is a mixed one (`run_lift`), and the
    floating-point registers are untouched. -/
theorem regionSegMR {E : SysEnv} {imgL imgR : Image} {cL cR : Code} {fL fR : Typed.Fn} {X : Cert}
    {Z : Word → Prop} (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true)
    (ht : TableOk X.table) (ho : outsAll X = true) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    {l r : RV64Mixed.State} (heL : Entry (regionDL fL []) fL.entry l.integer)
    (heR : Entry (regionDR fR []) fR.entry l.integer)
    (hpa : ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l.integer)
    (hrd : ∀ (a : Typed.Val × Typed.TokFp) y, fL.sig.Pre T a.1 a.2 l.integer →
      ((fR.sig.spec T).perm a l.integer).readable y → ¬ Z y) (ag : AgM Z l r) :
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom (regionDL fL []) u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom (regionDR fR []) u.integer) r r' ∧
        AgM Z l' r' := by
  intro l' run
  obtain ⟨agz, hfr⟩ := agm_iff.mp ag
  have hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall := by
    intro u _ hi
    obtain ⟨_, _, _, h⟩ := bind_sound hbR hi
    exact h rfl
  obtain ⟨totL, seg⟩ := regionSegR T hc ht ho hz hne heL heR hpa hrd agz
  obtain ⟨frun, hfl⟩ := run_lower hbL run totL
  obtain ⟨r2, hr2, ag2⟩ := seg _ frun
  exact ⟨{ r with integer := r2 }, run_lift hbR r hr2, agm_iff.mpr ⟨ag2, hfl.trans hfr⟩⟩

/-- `regionSegR` for a candidate reading no memory (`noFpR`). -/
theorem regionSeg {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop}
    (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    {l r : NoCompiler.State} (heL : Entry (regionDL fL []) fL.entry l)
    (heR : Entry (regionDR fR []) fR.entry l) (hpa : ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l)
    (ag : ReplaceCongrRV64.AgZ Z l r) :
    Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom (regionDL fL [])) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom (regionDR fR [])) r r' ∧ ReplaceCongrRV64.AgZ Z l' r' :=
  regionSegR T hc ht ho hz hne heL heR hpa (fun a y _ hy => absurd hy (readable_noFp hfp T a l y)) ag

/-- `regionSegMR` for a candidate reading no memory (`noFpR`). -/
theorem regionSegM {E : SysEnv} {imgL imgR : Image} {cL cR : Code} {fL fR : Typed.Fn} {X : Cert}
    {Z : Word → Prop} (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true)
    (ht : TableOk X.table) (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    {l r : RV64Mixed.State} (heL : Entry (regionDL fL []) fL.entry l.integer)
    (heR : Entry (regionDR fR []) fR.entry l.integer)
    (hpa : ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l.integer) (ag : AgM Z l r) :
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom (regionDL fL []) u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom (regionDR fR []) u.integer) r r' ∧
        AgM Z l' r' :=
  regionSegMR T hc ht ho hz hbL hbR heL heR hpa
    (fun a y _ hy => absurd hy (readable_noFp hfp T a l.integer y)) ag

/-! ## Whole-program refinement in place, table-free -/

/-- A run ends outside its domain. -/
theorem run_last {σ : Type} {R : σ → σ → Prop} {D : σ → Prop} {a b : σ} (run : Core.Run R D a b) :
    ¬ D b :=
  ReplaceMixedGeneric.run_last run

/-- A one-step segment on the right: the step, or none when the right state steps to itself. -/
theorem single_right {σ : Type} {R : σ → σ → Prop} (hdet : Core.Det R (fun _ => True)) {r r1 : σ}
    (st : R r r1) : Core.Run R (fun u => u = r ∧ ¬ R r r) r r1 :=
  ReplaceMixedGeneric.single_right hdet st

section
variable (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- The original's states reached from `s0` by the process running in `P`. -/
abbrev ReachedM (l : RV64Mixed.State) : Prop := Core.Steps (stepM E imgL) (inP P) s0 l

/-- A running state in the region `D` is at its entry `e`. -/
def AtEntry (D : Dom) (e : Word) (l : RV64Mixed.State) : Prop :=
  live l → D.mem l.integer.pc → l.integer.pc = e

/-- The relation at segment boundaries: the left state reached and in the region only at its
    entry, the two equal but for memory in `Z`. -/
abbrev InvM (D : Dom) (e : Word) (Z : Word → Prop) (l r : RV64Mixed.State) : Prop :=
  ReachedM E imgL P s0 l ∧ AgM Z l r ∧ AtEntry D e l

/-- **H-cfi**: the start state is in the region `D` only at its entry `e`, and a step from a
    reached running state outside `D` enters `D` only at `e` (no jump lands strictly inside the
    replaced region). The original's states inside the region, during its run, are not
    constrained. -/
def CfiHyp (D : Dom) (e : Word) : Prop :=
  AtEntry D e s0 ∧ ∀ l l', ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.integer.pc →
    stepM E imgL l l' → AtEntry D e l'

/-- **H-entry**: at a reached region entry, `sp` is 16-aligned, `ra` is 4-aligned and outside the
    region, and the original's precondition holds. -/
def EntryHypM (fL : Typed.Fn) (T : Typed.TokEnv) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → l.integer.pc = fL.entry →
    aligned (l.integer.reg Reg.sp) 16 ∧ aligned (l.integer.reg Reg.ra) 4 ∧
      ¬ (regionDL fL []).mem (l.integer.reg Reg.ra) ∧
      ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l.integer

/-- **H-rdz**: at a reached running state at the entry, under the original's precondition, the
    bytes the candidate's signature lets it read (its entry capabilities and stack frame) miss `Z`:
    **the replaced function's arguments never point into its own code.** A candidate reading no
    memory has it for free (`rdHyp_of_noFp`). -/
def RdHyp (fL fR : Typed.Fn) (T : Typed.TokEnv) (Z : Word → Prop) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → l.integer.pc = fL.entry →
    ∀ (a : Typed.Val × Typed.TokFp) y, fL.sig.Pre T a.1 a.2 l.integer →
      ((fR.sig.spec T).perm a l.integer).readable y → ¬ Z y

theorem rdHyp_of_noFp {fL fR : Typed.Fn} {T : Typed.TokEnv} {Z : Word → Prop}
    (h : noFpR fR = true) : RdHyp E imgL P s0 fL fR T Z :=
  fun l _ _ _ a y _ hy => absurd hy (readable_noFp h T a l.integer y)

/-- **H-miss**: a reached running state outside the region `D` reads no byte of `Z`. -/
def MissHypM (D : Dom) (Z : Word → Prop) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.integer.pc → ∀ raw op,
    imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
    ∀ e ∈ RV64MixedLower.evs (raw.1, op) l, MissesRd Z e

/-- **H-sys**: at a reached `ecall`, the environment answers two states equal but for memory in
    `Z` with states equal but for memory in `Z`. -/
def SysHypM (Z : Word → Prop) : Prop :=
  ∀ l r l', ReachedM E imgL P s0 l → imgL.fetch l.integer.pc = some (.ordinary, 0x00000073) →
    AgM Z l r → stepM E imgL l l' → ∃ r', stepM E imgR r r' ∧ AgM Z l' r'

variable {E imgL imgR P s0}

/-- **The relational simulation, table-free**: outside the region one step at a time (step
    congruence modulo `Z`, or the environment at an `ecall`), the region as one segment
    (`regionSegM`). -/
theorem simM {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hrd : RdHyp E imgL P s0 fL fR T Z) (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z) (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvM E imgL P s0 (regionDL fL []) fL.entry Z) (InvM E imgL P s0 (regionDL fL []) fL.entry Z) where
  dom l r h := by unfold inP inDom; rw [agm_exit h.2.1, agm_pc h.2.1]
  final _ _ h _ := h
  seg l r h hl := by
    obtain ⟨reach, ag, hat⟩ := h
    by_cases hD : (regionDL fL []).mem l.integer.pc
    · have hpc := hat hl.2 hD
      obtain ⟨hsp, hral, hrout, hpa⟩ := hentry l reach hl hpc
      have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have heR : Entry (regionDR fR []) fR.entry l.integer :=
        ⟨hent ▸ hpc, hl.2, hdom ▸ hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom (regionDL fL []) u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
      refine ⟨fun u => inDom (regionDL fL []) u.integer, fun u => inDom (regionDR fR []) u.integer,
        ⟨hD, hl.2⟩, hsubL, fun u h => hsubL u (hdom ▸ h), fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := regionSegMR T hc ht ho hz hbL hbR heL heR hpa (hrd l reach hl hpc) ag l' run
      have hend := run_last run
      exact ⟨r', hr', reach.trans (run_steps hsubL run), ag',
        fun hl' hD' => absurd ⟨hD', hl'⟩ hend⟩
    · refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← agm_exit ag, ← agm_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgM Z l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hD)
              (hmiss l reach hl hD) ag
            exact ⟨r', stepM_of_step sr, ag'⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag', hcfi.2 l l' reach hl hD st⟩

/-- From a related pair whose candidate state runs, a non-empty candidate segment to a related
    pair: outside the region the original's step (H-safe) and the step congruence, in the region
    the original's typed region run and `regionSegM`. -/
theorem segM {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hrd : RdHyp E imgL P s0 fL fR T Z) (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z) (hsys : SysHypM E imgL imgR P s0 Z)
    (l r : RV64Mixed.State) (inv : InvM E imgL P s0 (regionDL fL []) fL.entry Z l r)
    (hr : inP P r) :
    ∃ l' r' r1, stepM E imgR r r1 ∧ Core.Steps (stepM E imgR) (inP P) r1 r' ∧
      InvM E imgL P s0 (regionDL fL []) fL.entry Z l' r' := by
  obtain ⟨reach, ag, hat⟩ := inv
  have hl : inP P l := by unfold inP inDom; rw [agm_exit ag, agm_pc ag]; exact hr
  by_cases hD : (regionDL fL []).mem l.integer.pc
  · have hpc := hat hl.2 hD
    obtain ⟨hsp, hral, hrout, hpa⟩ := hentry l reach hl hpc
    have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
    have heR : Entry (regionDR fR []) fR.entry l.integer :=
      ⟨hent ▸ hpc, hl.2, hdom ▸ hrout, hral, hsp⟩
    have hsubL : ∀ u, inDom (regionDL fL []) u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
    obtain ⟨agz, _⟩ := agm_iff.mp ag
    have hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall := by
      intro u _ hi
      obtain ⟨_, _, _, h⟩ := bind_sound hbR hi
      exact h rfl
    obtain ⟨totL, _⟩ := regionSegR T hc ht ho hz hne heL heR hpa (hrd l reach hl hpc) agz
    obtain ⟨a', runF, _⟩ := totL.run
    have run : Core.Run (stepM E imgL) (fun u => inDom (regionDL fL []) u.integer) l
        { l with integer := a' } :=
      run_lift (E := E) hbL l runF
    obtain ⟨r', hr', ag'⟩ := regionSegMR T hc ht ho hz hbL hbR heL heR hpa (hrd l reach hl hpc) ag _ run
    have hend := run_last run
    have inv' : InvM E imgL P s0 (regionDL fL []) fL.entry Z { l with integer := a' } r' :=
      ⟨reach.trans (run_steps hsubL run), ag', fun hl' hD' => absurd ⟨hD', hl'⟩ hend⟩
    have hrD : inDom (regionDR fR []) r.integer := by
      unfold inDom; rw [← agm_exit ag, ← agm_pc ag, hdom]; exact ⟨hD, hl.2⟩
    cases hr' with
    | done h => exact absurd hrD h
    | step _ st rest =>
      exact ⟨_, r', _, st, run_steps (fun u h => hsubL u (hdom ▸ h)) rest, inv'⟩
  · obtain ⟨l1, st⟩ := hsafe l reach hl
    have reach' : ReachedM E imgL P s0 l1 := reach.trans (.step hl st (.refl _))
    have hr1 : ∃ r1, stepM E imgR r r1 ∧ AgM Z l1 r1 := by
      by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
      · exact hsys l r l1 reach hs ag st
      · rcases st with sm | ⟨f, _, _⟩
        · obtain ⟨r1, sr, ag'⟩ := step_congrM sm (hfetch _ hD) (hmiss l reach hl hD) ag
          exact ⟨r1, stepM_of_step sr, ag'⟩
        · exact absurd f hs
    obtain ⟨r1, sr, ag1⟩ := hr1
    exact ⟨l1, r1, r1, sr, .refl _, reach', ag1, hcfi.2 l l1 reach hl hD st⟩

/-- **Prefix refinement in place on the mixed machine, no termination needed**: under H-safe
    (not H-term), every running prefix of the candidate's run from `r0` extends to a state equal
    but for memory in `Z` to a state the original reaches from `s0` (so its trace is a prefix of
    the original's trace there). Diverging runs are covered: each of their prefixes is. -/
theorem prefixMR {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hrd : RdHyp E imgL P s0 fL fR T Z) (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z) (hsys : SysHypM E imgL imgR P s0 Z)
    {x : RV64Mixed.State} (hx : Core.Steps (stepM E imgR) (inP P) r0 x) :
    ∃ l r, ReachedM E imgL P s0 l ∧ Core.Steps (stepM E imgR) (inP P) x r ∧ AgM Z l r := by
  obtain ⟨l, r, ⟨reach, ag, _⟩, hxr⟩ := Core.prefix_of_segs' (stepM_det E imgR _)
    (segM T hc ht ho hz hbL hbR hdom hent hfetch hsub hsafe hcfi hentry hrd hmiss hsys)
    (⟨.refl _, ag0, hcfi.1⟩ : InvM E imgL P s0 (regionDL fL []) fL.entry Z s0 r0) hx
  exact ⟨l, r, reach, hxr, ag⟩

/-- **Whole-program refinement in place on the mixed machine, table-free**: two mixed images
    fetching the same outside the replaced region, the region's checks (both sides typed, the rel
    certificate observing every register, the candidate reading no memory) and the region words
    bound in the images, from start states `s0`, `r0` equal but for memory in `Z`: every run of the
    original from `s0` is matched by the candidate's from `r0`, the results equal but for memory
    in `Z`, under the hypotheses about the original's run from `s0` in the process domain `P`:
    H-safe (fault freedom), H-term (termination), H-cfi, H-entry, H-miss and H-sys. -/
theorem refineMR {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hrd : RdHyp E imgL P s0 fL fR T Z) (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z) (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvM E imgL P s0 (regionDL fL []) fL.entry Z) s0 r0 :=
  (simM T hc ht ho hz hbL hbR hdom hent hfetch hsub hcfi hentry hrd hmiss hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, ag0, hcfi.1⟩ (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

/-- `refineMR` for a candidate reading no memory (`noFpR`). -/
theorem refineM {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z) (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvM E imgL P s0 (regionDL fL []) fL.entry Z) s0 r0 :=
  refineMR T hc ht ho hz hbL hbR hdom hent hfetch hsub ag0 hsafe hterm hcfi hentry
    (rdHyp_of_noFp E imgL P s0 hfp) hmiss hsys

/-- `prefixMR` for a candidate reading no memory (`noFpR`). -/
theorem prefixM {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z) (hsys : SysHypM E imgL imgR P s0 Z)
    {x : RV64Mixed.State} (hx : Core.Steps (stepM E imgR) (inP P) r0 x) :
    ∃ l r, ReachedM E imgL P s0 l ∧ Core.Steps (stepM E imgR) (inP P) x r ∧ AgM Z l r :=
  prefixMR T hc ht ho hz hbL hbR hdom hent hfetch hsub ag0 hsafe hcfi hentry
    (rdHyp_of_noFp E imgL P s0 hfp) hmiss hsys hx

end

/-! ### Descriptive names -/

/-- **Whole-program refinement (L4, RV64 mixed machine)** = `refineMR`: every run of the
    original program from `s0` is matched by the candidate's from `r0`. The generated ELF
    theorems (`l4`, `l4_contracts`) are its instances at the Linux handoff. -/
theorem wholeProgramRefinement : type_of% @refineMR := @refineMR

/-- `wholeProgramRefinement` for a candidate that reads no memory = `refineM`. -/
theorem wholeProgramRefinement_noFp : type_of% @refineM := @refineM

end NoCompiler.Rel.ReplaceMixed
