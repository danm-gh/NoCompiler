import NoCompiler.Rel.Replacement.Context
import NoCompiler.ISA.RV64.Lower
import NoCompiler.Rel.Replacement.Checker.Adapter
import NoCompiler.Typed.Checker.Soundness.PointStep
import NoCompiler.Typed.Checker.Soundness.Prog
import NoCompiler.Core.RelCall

/-!
The RV64 instance of the shared context checker (`Rel/ReplaceCtx`, docs/implementation/replacement-notes.md §5) on
`RV64.Lower.isa`: what is RV64-specific is the connection, not the check.

* **Machine.** RV64's `Step c Perm.top` (with `ecall` as the environment step `Sys`) is the
  lowered machine `Ctx.step` at every pc whose instruction is not `ecall` (`step_iff`); the
  covered code has none (`ctxOk`), so `Ctx.relSimOn` applies to `Step` directly. `inDom D` is
  `Ctx.inX (dom D) live` (`inX_eq`).
* **Table.** `CtxCert`: the covered pcs, the registers agreeing at each pc, the known `ra` at
  region entries (the shared `Cert.kv`, proved by the rows), entries and the two domains;
  `toCtx rets` is the shared certificate with `ret` at `rets`. `ctxOk` is the shared
  `Ctx.ctxOk` plus two RV64 facts of the covered code: no `ecall`, and every `jalr` a declared
  `ret` (`jalr x0, 0(ra)`).
* **Typed original.** The left invariant `JT` (`main` at a point of its typed certificate, or in a
  call of a region or unchanged callee) and the original's totality come from `main`'s typed
  certificate (`Fn.pt_sound`, `Fn.check_sound`); the region segments from the regions' typed and
  rel certificates (`regionRefines_of_typedZ`); unchanged callees run the same code on the same
  state. `mainOk` is the Bool check of all of that.

`wholeRefine`: `TotalRefine` of the two RV64 programs from these Bools, the result related by the
shared `Ctx.Inv`.
-/
namespace NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler NoCompiler.Rel
open NoCompiler.Rel.Replace (MAgree MissesRd KHolds Ab)

abbrev L : Shared.IsaLowering 64 := RV64.Lower.isa

instance : DecidableEq L.Instr := inferInstanceAs (DecidableEq Instr)
instance : DecidableEq L.R := inferInstanceAs (DecidableEq (Option Reg))

abbrev stepOf (c : Code) := Step c Perm.top

/-! ## The machine -/

/-- A code domain as a Bool. -/
def dom (D : Dom) (p : Word) : Bool := decide (D.mem p)

/-- Running: no exit yet. -/
def live (a : RV64.Lower.Aux) : Bool := a.2.2.isNone

@[simp] theorem pcOf_eq (s : State) : Replace.Ctx.pcOf L s = s.pc := rfl

theorem live_iff (s : State) : live (L.view s).aux = true ↔ s.exit = none := by
  show s.exit.isNone = true ↔ _
  simp

theorem inX_iff (D : Dom) (s : State) : Replace.Ctx.inX (L := L) (dom D) live s ↔ inDom D s := by
  show decide (D.mem s.pc) = true ∧ live (L.view s).aux = true ↔ D.mem s.pc ∧ s.exit = none
  rw [live_iff, decide_eq_true_iff]

theorem inX_eq (D : Dom) : Replace.Ctx.inX (L := L) (dom D) live = inDom D :=
  funext fun s => propext (inX_iff D s)

theorem MAgree.rfl' {V : RV64.Lower.Reg → Bool} {F : Shared.FlagBit → Bool} {Z : Word → Prop}
    {m : Shared.MState 64 RV64.Lower.Reg RV64.Lower.Aux} : MAgree V F Z m m :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- Away from `ecall`, RV64's step is the lowered machine's. -/
theorem step_iff {c : Code} {P : Perm} {s t : State} (hx : s.exit = none)
    (hne : c.instr s.pc ≠ some .ecall) : Step c P s t ↔ Replace.Ctx.step L c.instr P s t := by
  constructor
  · intro h
    cases h with
    | exec _ hi hok he => exact ⟨_, hi, hok, he⟩
    | sys _ hi _ _ => exact absurd hi hne
  · rintro ⟨i, hi, hok, he⟩
    exact .exec hx hi hok he

theorem lower_some (i : Instr) : ∃ ops, RV64.Lower.lower i = some ops := by
  cases i <;> exact ⟨_, rfl⟩

/-- An ordinary RV64 step keeps the `x0` slot, the trace and the exit status (its lowered run
    leaves the ISA-local state alone). -/
theorem exec_aux {i : Instr} {s t : State} (he : exec i s = some t) :
    t.regs 0 = s.regs 0 ∧ t.trace = s.trace ∧ t.exit = s.exit := by
  obtain ⟨ops, hl⟩ := lower_some i
  have h := Replace.run_aux (L.I) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ops
    (Replace.Ctx.run_ok_of_exec (L := L) hl he)
  simp only [L, RV64.Lower.isa, RV64.Lower.view, Prod.mk.injEq] at h
  exact h

theorem sysRet_regs0 (s : State) (v : Word) : (s.sysRet v).regs 0 = s.regs 0 := by
  simp [State.sysRet, State.setReg, State.setPc, State.upd, Reg.a0]

theorem step_regs0 {c : Code} {P : Perm} {s t : State} (h : Step c P s t) : t.regs 0 = s.regs 0 := by
  cases h with
  | exec _ _ _ he => exact (exec_aux he).1
  | sys _ _ _ hs =>
    cases hs <;> simp [State.emit, State.setMem, State.halt, sysRet_regs0]

theorem run_regs0 {c : Code} {D : State → Prop} {s t : State} (h : Core.Run (stepOf c) D s t) :
    t.regs 0 = s.regs 0 := by
  induction h with
  | done => rfl
  | step _ hs _ ih => rw [ih, step_regs0 hs]

/-- The same code on a domain runs the same from the same state. -/
theorem sameRun {cL cR : Code} {D : Dom} (hs : ∀ p, D.mem p → cL.instr p = cR.instr p) :
    ∀ {l l'}, Core.Run (stepOf cL) (inDom D) l l' → Core.Run (stepOf cR) (inDom D) l l' := by
  intro l l' run
  induction run with
  | done hn => exact .done hn
  | step hin st _ ih =>
    refine .step hin ?_ ih
    have e := hs _ hin.1
    cases st with
    | exec hx hi hok he => exact .exec hx (e ▸ hi) hok he
    | sys hx hi hok hy => exact .sys hx (e ▸ hi) hok hy

/-! ## Machines: the hardware step and a fixed environment

The whole-program theorems hold for every machine family `M` that is the hardware step
(`stepOf`) away from `ecall` and, at an `ecall`, a subset of it that depends only on the state
(`sysc`: the same request in two programs gets the same answer) and loses no progress. Two
instances: `stepOf` itself (any kernel answer; deterministic only without `ecall`), and `stepE E`
for a **fixed environment** `E` (docs/implementation/replacement-notes.md §7): the kernel's answer as a function of
the state, so the machine is deterministic. -/

/-- A machine family over code images. -/
structure Mach (M : Code → State → State → Prop) : Prop where
  sub : ∀ {c s t}, M c s t → stepOf c s t
  exact : ∀ {c s t}, c.instr s.pc ≠ some .ecall → stepOf c s t → M c s t
  sysc : ∀ {c c' s t}, c.instr s.pc = some .ecall → c'.instr s.pc = some .ecall → M c s t → M c' s t
  prog : ∀ {c s}, (∃ t, stepOf c s t) → ∃ t, M c s t

theorem step_sys {c : Code} {s t : State} (hi : c.instr s.pc = some .ecall) (h : stepOf c s t) :
    s.exit = none ∧ Sys s t := by
  cases h with
  | exec hx hi' _ he => rw [hi] at hi'; cases hi'; rw [exec_ecall] at he; cases he
  | sys hx _ _ hy => exact ⟨hx, hy⟩

theorem step_of_sys {c : Code} {s t : State} (hi : c.instr s.pc = some .ecall) (hx : s.exit = none)
    (hy : Sys s t) : stepOf c s t :=
  .sys hx hi ⟨fun _ => Shared.Perm.top_canRead _ _, fun _ => Shared.Perm.top_canWrite _ _⟩ hy

/-- A system call changes the state (pc, trace or exit). -/
theorem sys_ne {s t : State} (h : Sys s t) : t ≠ s := by
  intro e
  cases h with
  | writeOk => have := congrArg (·.trace.length) e; simp [State.emit] at this
  | writeErr => have := congrArg (·.pc) e; simp [State.sysRet, State.setPc, State.setReg] at this
  | readOk => have := congrArg (·.trace.length) e; simp [State.emit] at this
  | readErr => have := congrArg (·.pc) e; simp [State.sysRet, State.setPc, State.setReg] at this
  | exit => have := congrArg (·.trace.length) e; simp [State.emit] at this

/-- After a system call that does not end the process, the next instruction. -/
theorem sys_pc {s t : State} (h : Sys s t) (hx : t.exit = none) : t.pc = s.pc + 4 := by
  cases h <;> first
    | (simp [State.emit, State.setMem, State.sysRet, State.setPc, State.setReg]; done)
    | (simp [State.emit, State.halt] at hx)

theorem machOf : Mach stepOf where
  sub h := h
  exact _ h := h
  sysc hi hi' h := let ⟨hx, hy⟩ := step_sys hi h; step_of_sys hi' hx hy
  prog h := h

/-- A fixed environment: the kernel's answer to every state that makes a valid request. -/
structure SysEnv where
  next : State → State
  valid : ∀ s, (∃ t, Sys s t) → Sys s (next s)

/-- The machine in the environment `E`: the hardware step, a system call answered by `E`. -/
def stepE (E : SysEnv) (c : Code) (s t : State) : Prop :=
  stepOf c s t ∧ (c.instr s.pc = some .ecall → t = E.next s)

theorem machE (E : SysEnv) : Mach (stepE E) where
  sub h := h.1
  exact hne h := ⟨h, fun hi => absurd hi hne⟩
  sysc hi hi' h := ⟨let ⟨hx, hy⟩ := step_sys hi h.1; step_of_sys hi' hx hy, fun _ => h.2 hi⟩
  prog := by
    intro c s ⟨t, ht⟩
    by_cases hi : c.instr s.pc = some .ecall
    · obtain ⟨hx, hy⟩ := step_sys hi ht
      exact ⟨_, step_of_sys hi hx (E.valid s ⟨t, hy⟩), fun _ => rfl⟩
    · exact ⟨t, ht, fun h => absurd h hi⟩

/-- **The machine in a fixed environment is deterministic.** -/
theorem stepE_det (E : SysEnv) (c : Code) (D : State → Prop) : Core.Det (stepE E c) D := by
  intro s a b _ ⟨ha, ea⟩ ⟨hb, eb⟩
  cases ha with
  | exec _ hi _ he =>
    cases hb with
    | exec _ hi' _ he' => rw [hi] at hi'; cases hi'; rw [he] at he'; cases he'; rfl
    | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; rw [exec_ecall] at he; cases he
  | sys _ hi _ _ => rw [ea hi, eb hi]

variable {M : Code → State → State → Prop}

theorem Mach.run_sub (hM : Mach M) {c : Code} {D : State → Prop} {s t : State}
    (h : Core.Run (M c) D s t) : Core.Run (stepOf c) D s t := by
  induction h with
  | done hn => exact .done hn
  | step hin st _ ih => exact .step hin (hM.sub st) ih

/-- A hardware run through code without `ecall` is a run of every machine. -/
theorem Mach.run_of {c : Code} (hM : Mach M) {D : State → Prop}
    (hne : ∀ s, D s → c.instr s.pc ≠ some .ecall) {s t : State}
    (h : Core.Run (stepOf c) D s t) : Core.Run (M c) D s t := by
  induction h with
  | done hn => exact .done hn
  | step hin st _ ih => exact .step hin (hM.exact (hne _ hin) st) ih

/-- A total hardware run is a total run of every machine. -/
theorem Mach.reach_of (hM : Mach M) {c : Code} {D Q : State → Prop} {s : State}
    (h : Core.Reach (stepOf c) D Q s) : Core.Reach (M c) D Q s := by
  induction h with
  | done hq => exact .done hq
  | step hd hex _ ih => exact .step hd (hM.prog hex) fun t ht => ih t (hM.sub ht)

/-- `sameRun` for every machine. -/
theorem Mach.sameRun (hM : Mach M) {cL cR : Code} {D : Dom}
    (hs : ∀ p, D.mem p → cL.instr p = cR.instr p) :
    ∀ {l l'}, Core.Run (M cL) (inDom D) l l' → Core.Run (M cR) (inDom D) l l' := by
  intro l l' run
  induction run with
  | done hn => exact .done hn
  | @step u _ _ hin st _ ih =>
    refine .step hin ?_ ih
    have e := hs _ hin.1
    by_cases hi : cL.instr u.pc = some .ecall
    · exact hM.sysc hi (e ▸ hi) st
    · refine hM.exact (e ▸ hi) ?_
      have st' := hM.sub st
      cases st' with
      | exec hx hi' hok he => exact .exec hx (e ▸ hi') hok he
      | sys hx hi' hok hy => exact .sys hx (e ▸ hi') hok hy

/-- States whose views agree everywhere are equal. -/
theorem eq_of_agree {V : RV64.Lower.Reg → Bool} {F : Shared.FlagBit → Bool} {l r : State}
    (hV : ∀ x : Reg, V (some x) = true)
    (ag : MAgree V F (fun _ => False) (RV64.Lower.view l) (RV64.Lower.view r)) : l = r := by
  rw [← RV64.Lower.unview_view l, ← RV64.Lower.unview_view r]
  congr 1
  have hreg : ∀ x : RV64.Lower.Reg, (RV64.Lower.view l).reg x = (RV64.Lower.view r).reg x := by
    intro x
    cases x with
    | none => rfl
    | some x => exact ag.reg _ (hV x)
  have hm : (RV64.Lower.view l).mem = (RV64.Lower.view r).mem := funext fun a => ag.mem a id
  cases hl : RV64.Lower.view l
  cases hr : RV64.Lower.view r
  rw [hl, hr] at hreg hm
  have ha := ag.aux
  have hp := ag.pc
  rw [hl, hr] at ha hp
  simp only at ha hp hm
  have hf : (RV64.Lower.view l).flags = (RV64.Lower.view r).flags := rfl
  rw [hl, hr] at hf
  simp only at hf
  subst ha hp hm hf
  congr
  exact funext hreg

/-! ## The table -/

/-- All registers of the lowering: the temporary (`none`) and `x0`–`x31`. -/
def regsAll : List RV64.Lower.Reg := none :: (List.finRange 32).map some

theorem regsAll_mem : ∀ r, r ∈ regsAll := by
  intro r
  cases r with
  | none => exact List.mem_cons_self
  | some r => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

/-- The RV64 context table. -/
structure CtxCert where
  /-- The covered (shared) pcs. -/
  pcs : List Word
  /-- The registers agreeing at each pc (the lowering's temporary always agrees: 0 between
      instructions). -/
  agr : Word → Reg → Bool
  /-- The left value of `ra` at a pc, when known (at region entries: the return address). -/
  ra : Word → Option Word
  /-- The left values `ra` may hold at a pc (a region entry called from several sites: its
      return addresses), used where `ra` gives none. Default: none. -/
  ras : Word → List Word := fun _ => []
  /-- Further registers with a known left value at a pc (e.g. the base of a PC-relative load,
      after its `auipc`). Default: none. -/
  kvx : Word → List (Reg × Word) := fun _ => []
  entry : Word → Bool
  domL : Dom
  domR : Dom

namespace CtxCert
variable (C : CtxCert)

/-- The shared certificate: `ret` at the pcs `rets`, where every register must agree. -/
def toCtx (rets : List Word) : Replace.Ctx.Cert L where
  cov q := C.pcs.contains q
  agr p := (fun r => r.elim true (C.agr p), fun _ => true)
  entry := C.entry
  domL := dom C.domL
  domR := dom C.domR
  ret q := rets.contains q
  out := (fun _ => true, fun _ => true)
  kv p := ((match C.ra p with
    | some v => [(some 1, v)]
    | none => []) : List (Option Reg × Word)) ++ (C.kvx p).map fun rv => (some rv.1, rv.2)
  kvIn p := if (C.ras p).isEmpty then [] else [(some 1, C.ras p)]

/-- The return addresses known at a pc: the one of `ra`, else the set `ras`. -/
def raAt (q : Word) : List Word :=
  match C.ra q with
  | some v => [v]
  | none => C.ras q

/-- No `ra` value (nor any other register value) known at a pc. -/
def noRa (q : Word) : Bool := C.ra q == none && (C.ras q).isEmpty && (C.kvx q).isEmpty

/-- A valid point (as the shared `okPt`). -/
def okPt (q : Word) : Bool :=
  (C.pcs.contains q || C.entry q || !decide (C.domL.mem q)) &&
    (decide (C.domL.mem q) == decide (C.domR.mem q))

theorem okPt_eq (rets : List Word) (q : Word) : Replace.Ctx.okPt (C.toCtx rets) q = C.okPt q := rfl

theorem cov_iff (rets : List Word) (s : State) :
    (C.toCtx rets).cov (Replace.Ctx.pcOf L s) = true ↔ s.pc ∈ C.pcs := by
  simp [toCtx]

/-- The point facts of a state at a valid point with no known `ra` (or stopped). -/
theorem pt_of_ra {rets : List Word} {l : State}
    (h : l.exit = none → C.okPt l.pc = true ∧ C.noRa l.pc = true) :
    Replace.Ctx.Pt (C.toCtx rets) live l := by
  intro hl
  obtain ⟨ok, nr⟩ := h ((live_iff l).mp hl)
  simp only [noRa, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at nr
  refine ⟨ok, fun _ => ⟨fun rv hrv => ?_, fun rv hrv => ?_⟩⟩
  · simp [toCtx, nr.1.1, nr.2] at hrv <;> cases hrv
  · simp [toCtx, nr.1.2] at hrv

/-- At a pc of the left domain, the point facts give `ra` one of the known return addresses. -/
theorem ra_of_pt {rets : List Word} {l : State}
    (kv : KHolds ((C.toCtx rets).kv l.pc) (RV64.Lower.view l) ∧
      Replace.KIn ((C.toCtx rets).kvIn l.pc) (RV64.Lower.view l))
    {q : Word} (hq : l.pc = q) (hne : (C.raAt q) ≠ []) : l.reg 1 ∈ C.raAt q := by
  subst hq
  unfold raAt at hne ⊢
  generalize hv0 : C.ra l.pc = ov at hne ⊢
  cases ov with
  | some v =>
    have := kv.1 (some 1, v) (by simp [toCtx, hv0] <;> exact List.mem_cons_self)
    simp only [List.mem_singleton]
    exact this
  | none =>
    have := kv.2 (some 1, C.ras l.pc) (by simp [toCtx, List.isEmpty_iff, hne])
    exact this

end CtxCert

/-- Every register agrees. -/
def allAgr (V : Reg → Bool) : Bool := (List.finRange 32).all V

theorem allAgr_sound {V : Reg → Bool} (h : allAgr V = true) (x : Reg) : V x = true :=
  List.all_eq_true.mp h x (List.mem_finRange x)

/-- RV64 facts of the covered code: an `ecall` (a system call of the shared code, handed to the
    environment) where every register agrees, before a valid point with no known `ra`; a `jalr`
    is a declared `ret`, and every declared `ret` is `jalr x0, 0(ra)`. -/
def codeOk (C : CtxCert) (rets : List Word) (cL : Code) : Bool :=
  C.pcs.all (fun p => match cL.instr p with
    | some .ecall => allAgr (C.agr p) && C.okPt (p + 4) && C.noRa (p + 4)
    | some (.jalr _ _ _) => rets.contains p
    | _ => true) &&
  rets.all (fun p => cL.instr p == some (.jalr 0 1 0))

/-- **The context check**: the shared rows (`Ctx.ctxOk`) and `codeOk`. -/
def ctxOk (C : CtxCert) (rets : List Word) (cL cR : Code) : Bool :=
  Replace.Ctx.ctxOk (C.toCtx rets) C.pcs cL.instr cR.instr regsAll && codeOk C rets cL

/-- The relation at compared points: the shared `Ctx.Inv` (left invariant `J`, agreement
    outside the zone `W`, valid points and the known `ra`). -/
abbrev InvT (C : CtxCert) (rets : List Word) (W : Word → Prop) (J : State → Prop) :
    State → State → Prop :=
  Replace.Ctx.Inv (C.toCtx rets) live J W

section Facts
variable {C : CtxCert} {rets : List Word} {cL cR : Code}

structure CtxFacts (C : CtxCert) (rets : List Word) (cL cR : Code) : Prop where
  rows : Replace.Ctx.RowsOk (C.toCtx rets) cL.instr cR.instr regsAll
  sys : ∀ p ∈ C.pcs, cL.instr p = some .ecall →
    allAgr (C.agr p) = true ∧ C.okPt (p + 4) = true ∧ C.noRa (p + 4) = true
  jalr : ∀ p ∈ C.pcs, ∀ rd rs1 off, cL.instr p = some (.jalr rd rs1 off) → p ∈ rets
  rets : ∀ p ∈ rets, cL.instr p = some (.jalr 0 1 0)

theorem ctxFacts (h : ctxOk C rets cL cR = true) : CtxFacts C rets cL cR := by
  simp only [ctxOk, codeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hrows, hc, hr⟩ := h
  refine ⟨Replace.Ctx.rowsOk_of_ctxOk _ hrows fun q hq => by simpa [CtxCert.toCtx] using hq,
    fun p hp e => ?_, fun p hp rd rs1 off e => ?_, hr⟩
  · have := hc p hp
    rw [e] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact ⟨this.1.1, this.1.2, this.2⟩
  · have := hc p hp
    rw [e] at this
    simpa using this

/-- The covered pcs are in both domains, with the same instruction. -/
theorem CtxFacts.row (f : CtxFacts C rets cL cR) {p : Word} (hp : p ∈ C.pcs) :
    C.domL.mem p ∧ C.domR.mem p ∧ cR.instr p = cL.instr p := by
  obtain ⟨h1, h2, i, hi, hj, _⟩ :=
    Replace.Ctx.rowOk_code _ (f.rows p (by simpa [CtxCert.toCtx] using hp))
  refine ⟨by simpa [CtxCert.toCtx, dom] using h1, by simpa [CtxCert.toCtx, dom] using h2, ?_⟩
  rw [hi, hj]

end Facts

/-! ## Helpers -/

/-- `[(e, n)] ⊆ D`, byte by byte. -/
def domSubB (e : Word) (n : Nat) (D : Dom) : Bool :=
  (List.range n).all fun k => decide (D.mem (e + BitVec.ofNat 64 k))

theorem domSubB_sub {e : Word} {n : Nat} {D : Dom} (h : domSubB e n D = true) :
    Shared.Dom.sub [(e, n)] D := by
  intro x hm
  have hk : (x - e).toNat < n := by simpa [Shared.Dom.mem] using hm
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rwa [show e + (x - e) = x by bv_omega] at this

theorem domSub_sound {e : Word} {n : Nat} {D : Dom} (h : domSubB e n D = true) :
    ∀ u, inDom [(e, n)] u → inDom D u :=
  fun _ ⟨hm, hx⟩ => ⟨domSubB_sub h _ hm, hx⟩

/-- Every register (but the hidden `x0`) is compared. -/
def outsAll (X : Cert) : Bool := (List.finRange 32).all fun x => x == 0 || X.outs.contains x

/-- `D' ⊆ D`, range by range (`domSubB`). -/
def domSubAllB (D' D : Dom) : Bool := D'.all fun r => domSubB r.1 r.2 D

theorem domSubAll_sound {D' D : Dom} (h : domSubAllB D' D = true) :
    ∀ u, inDom D' u → inDom D u := by
  intro u ⟨hm, hx⟩
  obtain ⟨r, hr, hrx⟩ := List.any_eq_true.mp hm
  refine domSub_sound (List.all_eq_true.mp h r hr) u ⟨?_, hx⟩
  simpa [Shared.Dom.mem] using hrx

theorem domSubAll_sub {D' D : Dom} (h : domSubAllB D' D = true) : Shared.Dom.sub D' D := by
  intro x hm
  obtain ⟨r, hr, hrx⟩ := List.any_eq_true.mp hm
  exact domSubB_sub (List.all_eq_true.mp h r hr) x (by simpa [Shared.Dom.mem] using hrx)

/-- No `ecall` at any byte of `D` (a region's code runs the same on every machine). -/
def noEcallDomB (c : Code) (D : Dom) : Bool :=
  D.all fun r => (List.range r.2).all fun k => c.instr (r.1 + BitVec.ofNat 64 k) != some .ecall

theorem noEcallDom_sound {c : Code} {D : Dom} (h : noEcallDomB c D = true) :
    ∀ s, inDom D s → c.instr s.pc ≠ some .ecall := by
  intro s ⟨hm, _⟩
  obtain ⟨r, hr, hrx⟩ := List.any_eq_true.mp hm
  have hk : (s.pc - r.1).toNat < r.2 := by simpa using hrx
  have := List.all_eq_true.mp (List.all_eq_true.mp h r hr) _ (List.mem_range.mpr hk)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, bne_iff_ne, ne_eq] at this
  rwa [show r.1 + (s.pc - r.1) = s.pc by bv_omega] at this

/-- A region's right domain: the candidate function's code and the domains of the **added
    helpers** it calls (`add`: functions of the candidate only, in free space). With no calls,
    `[(fR.entry, 4 * fR.size)]`. -/
def regionDR (fR : Typed.Fn) (add : List Typed.Fn) : Dom := fR.domIn (Typed.Prog.env [] add)

theorem regionDR_leaf {fR : Typed.Fn} (add : List Typed.Fn) (h : fR.callees = []) :
    regionDR fR add = [(fR.entry, 4 * fR.size)] := by
  simp [regionDR, Typed.Fn.domIn, h]

theorem env_append : ∀ (E : Typed.Env) (pre rest : List Typed.Fn),
    Typed.Prog.env E (pre ++ rest) = Typed.Prog.env (Typed.Prog.env E pre) rest
  | _, [], _ => rfl
  | E, f :: fs, rest => by simp only [List.cons_append, Typed.Prog.env]; exact env_append _ fs rest

theorem check_last : ∀ {c : Code} {E : Typed.Env} (pre : List Typed.Fn) {f : Typed.Fn},
    Typed.Prog.check c E (pre ++ [f]) = true → f.check c = true ∧ f.sig.isPartial = false
  | _, _, [], f, h => by
    simp only [List.nil_append, Typed.Prog.check, Generic.Typed.checkProgram, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  | _, _, g :: gs, _, h => by
    simp only [List.cons_append, Typed.Prog.check, Generic.Typed.checkProgram, Bool.and_eq_true] at h
    exact check_last gs h.2

/-- A region's left domain: the original function's code and the domains of the functions it
    calls (`sh`: functions of the original, typed on its image; unchanged functions the candidate
    calls too, through `add`). With no calls, `[(fL.entry, 4 * fL.size)]`. -/
def regionDL (fL : Typed.Fn) (sh : List Typed.Fn) : Dom := fL.domIn (Typed.Prog.env [] sh)

/-- The region's checker results, in one of two forms:
    - the left function a typed leaf, with unary cut facts on the left only, or on both sides for
      a right leaf;
    - the left function and the functions it calls (`sh`) a closed typed program of the original
      (Theorem D), with no unary cut facts.
    The right function and the added helpers `add` are a closed typed program of the candidate
    (Theorem D). The relational certificate is checked on `regionDL` and `regionDR` (the symbolic
    executor follows the calls on both sides). -/
def regionChecks (cL cR : Code) (fL fR : Typed.Fn) (X : Cert) (add : List Typed.Fn := [])
    (sh : List Typed.Fn := []) : Bool :=
  ((fL.check cL && fL.callees.isEmpty && !fL.sig.isPartial &&
      (X.uniOkL fL || (fR.callees.isEmpty && X.uniOkWith fL fR))) ||
    (Typed.Prog.check cL [] (sh ++ [fL]) && X.noUni)) &&
  Typed.Prog.check cR [] (add ++ [fR]) &&
  checkV cL (regionDL fL sh) fL.entry cR (regionDR fR add) fR.entry X &&
  sigPreOk2 fL.sig fR.sig X.pre && sigWeaker fL.sig fR.sig && fR.sig.memFree

/-- What `regionChecks` gives: the left function's totality on `regionDL` and the region
    refinement on `regionDL`, `regionDR`. -/
theorem regionChecks_sound {fL fR : Typed.Fn} {X : Cert} {add sh : List Typed.Fn}
    (hc : regionChecks cL cR fL fR X add sh = true) (ht : TableOk X.table) (T : Typed.TokEnv) :
    Typed.Meets cL (regionDL fL sh) fL.entry T fL.sig ∧
    Core.RegionRefines (Step cL Perm.top) (Step cR Perm.top)
      (inDom (regionDL fL sh)) (inDom (regionDR fR add))
      (typedZContractC fL fR (regionDL fL sh) (regionDR fR add) X T) := by
  simp only [regionChecks, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hl, hP⟩, hck⟩, hpre⟩, hw⟩, hmf⟩ := hc
  have hMR : Typed.Meets cR (regionDR fR add) fR.entry T fR.sig := by
    have hm : (fR.entry, fR.sig, regionDR fR add) ∈ Typed.Prog.env [] (add ++ [fR]) := by
      rw [env_append]; exact List.mem_cons_self ..
    exact Typed.Prog.check_sound_closed (T := T) hP _ hm
  rcases hl with ⟨⟨⟨hcL, hnL⟩, hpL'⟩, hu⟩ | ⟨hPL, hnu⟩
  · have hDL : regionDL fL sh = [(fL.entry, 4 * fL.size)] := regionDR_leaf sh hnL
    rw [hDL] at hck ⊢
    have hu' : X.uniOkL fL = true ∨ (fR.check cR = true ∧ fR.callees = [] ∧
        fR.sig.isPartial = false ∧ regionDR fR add = [(fR.entry, 4 * fR.size)] ∧
        X.uniOkWith fL fR = true) := by
      rcases hu with hu | ⟨hn, hu⟩
      · exact .inl hu
      · obtain ⟨h1, h2⟩ := check_last add hP
        exact .inr ⟨h1, hn, h2, regionDR_leaf add hn, hu⟩
    exact ⟨Typed.Fn.check_sound_leaf fL cL T hcL hnL hpL',
      regionRefines_of_typedZH hcL hnL hpL' hMR hck ht hpre hu' hw hmf⟩
  · have hML : Typed.Meets cL (regionDL fL sh) fL.entry T fL.sig := by
      have hm : (fL.entry, fL.sig, regionDL fL sh) ∈ Typed.Prog.env [] (sh ++ [fL]) := by
        rw [env_append]; exact List.mem_cons_self ..
      exact Typed.Prog.check_sound_closed (T := T) hPL _ hm
    exact ⟨hML, regionRefines_of_typedC hMR hck ht hpre hnu hw hmf⟩

theorem and_not_one {x : Word} (h : aligned x 4) : x &&& ~~~1#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_one]
  by_cases h0 : i = 0
  · subst h0
    have : x.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
      unfold aligned at h
      omega
    simp_all
  · simp [h0]

/-- `ret` jumps to an aligned `ra`. -/
theorem exec_ret {l l' : State} (hx : exec (.jalr 0 1 0) l = some l') (ha : aligned (l.reg 1) 4) :
    l'.pc = l.reg 1 := by
  simp only [exec, jumpTo] at hx
  split at hx
  · cases hx
    have := and_not_one ha
    simp at this ⊢
    exact this
  · cases hx

/-- `jal ra` keeps `sp`. -/
theorem exec_jal_sp {off : BitVec 21} {l l' : State} (hx : exec (.jal 1 off) l = some l') :
    l'.reg 2 = l.reg 2 := by
  simp only [exec, jumpTo] at hx
  split at hx
  · cases hx; simp [State.reg_setReg_other _ _ _ _ (by decide : (2 : Reg) ≠ 1)]
  · cases hx

theorem exec_of_step {c : Code} {l l' : State} {i : Instr} (hi : c.instr l.pc = some i)
    (ne : i ≠ .ecall) (st : Step c Perm.top l l') : exec i l = some l' := by
  cases st with
  | exec _ hi' _ hx => rw [hi] at hi'; cases hi'; exact hx
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl ne

/-! ## Agreement through a region -/

theorem view_reg (s : State) (x : Reg) : (RV64.Lower.view s).reg (some x) = s.reg x := rfl

/-- The registers, trace, exit and memory outside `Z` of states whose views agree on every
    register. -/
theorem agree_parts {V : RV64.Lower.Reg → Bool} {F : Shared.FlagBit → Bool} {Z : Word → Prop}
    {l r : State} (hV : ∀ x : Reg, V (some x) = true)
    (ag : MAgree V F Z (RV64.Lower.view l) (RV64.Lower.view r)) :
    (∀ x, l.reg x = r.reg x) ∧ l.regs 0 = r.regs 0 ∧ l.trace = r.trace ∧ l.exit = r.exit ∧
      l.pc = r.pc := by
  have ha := ag.aux
  simp only [RV64.Lower.view, Prod.mk.injEq] at ha
  exact ⟨fun x => ag.reg _ (hV x), ha.1, ha.2.1, ha.2.2, ag.pc⟩

/-- The agreement after a region from its observation `ObsFrom`. -/
theorem agree_of_obs {X : Cert} {N : Nat} {Z : Word → Prop} {V V' : RV64.Lower.Reg → Bool}
    {F F' : Shared.FlagBit → Bool} (ho : outsAll X = true) (hz : X.zone = N) {l r l' r' : State}
    (hW : ∀ x, Z x ↔ (Spec.stackRegion l N).mem x)
    (ag : MAgree V F Z (RV64.Lower.view l) (RV64.Lower.view r)) (h0 : l.regs 0 = r.regs 0)
    (h0l : l'.regs 0 = l.regs 0) (h0r : r'.regs 0 = r.regs 0)
    (h : ObsFrom X.obs l l' r' r.mem) :
    MAgree V' F' Z (RV64.Lower.view l') (RV64.Lower.view r') := by
  obtain ⟨hp, he, ht, hreg, hm⟩ := h
  refine ⟨fun x _ => ?_, fun _ _ => rfl, fun x hx => ?_, hp, ?_⟩
  · cases x with
    | none => rfl
    | some x =>
      show l'.reg x = r'.reg x
      have := List.all_eq_true.mp ho x (List.mem_finRange x)
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
      rcases this with e | e
      · subst e; simp [State.reg]
      · exact hreg x e
  · apply hm x
    · simpa [Cert.obs, hz, ← hW] using hx
    · exact ag.mem x hx
  · simp only [RV64.Lower.view, Prod.mk.injEq]
    exact ⟨by rw [h0l, h0r, h0], ht, he⟩

/-! ## Regions with a stack zone -/

/-- `leafSig` without the stack restriction (the stack bound comes from the context). -/
def leafSigZ (σ : Typed.Sig) : Bool :=
  σ.inRegs == [(10, ⟨0, [(1, 0)]⟩)] && σ.pre == .tt && σ.entryCaps.isEmpty

theorem pre_of_leafSigZ {σ : Typed.Sig} (T : Typed.TokEnv) (s : State) (h : leafSigZ σ = true)
    (hst : σ.stack ≤ (s.reg 2).toNat) : ∃ a : Typed.Val × Typed.TokFp, σ.Pre T a.1 a.2 s := by
  simp only [leafSigZ, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨(fun _ => ((s.reg 10).toNat : Int), fun _ => []), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hst⟩
  · intro p hp
    rw [h1] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [Typed.HasInt, Typed.IExpr.eval]
  · rw [h2]; rfl
  · intro c hc; rw [h3] at hc; cases hc
  · intro i j hi; rw [h3] at hi; cases hi
  · intro c hc; rw [h3] at hc; cases hc

/-- `regionFitsZ` without the signature's shape (the precondition comes from elsewhere). -/
def regionFitsC (C : CtxCert) (N : Nat) (fL fR : Typed.Fn) (X : Cert) (add : List Typed.Fn := [])
    (sh : List Typed.Fn := []) : Bool :=
  outsAll X && X.zone == N && X.entryZone == N && fR.entry == fL.entry &&
  0 < fL.size && C.entry fL.entry && domSubAllB (regionDL fL sh) C.domL &&
  domSubAllB (regionDR fR add) C.domR && allAgr (C.agr fL.entry) &&
  !(C.raAt fL.entry).isEmpty &&
  (C.raAt fL.entry).all fun v => !decide ((regionDL fL sh).mem v) &&
      !decide ((regionDR fR add).mem v) && decide (aligned v 4) && C.okPt v && C.noRa v

/-- A region in the context with the stack zone `N`: the certificate's entry and result zones
    `N`, the same entry on both sides, the domains inside the programs', every register agreeing
    at the entry, the return address known, outside the region and a valid point. -/
def regionFitsZ (C : CtxCert) (N : Nat) (fL fR : Typed.Fn) (X : Cert) (add : List Typed.Fn := [])
    (sh : List Typed.Fn := []) : Bool :=
  leafSigZ fL.sig && regionFitsC C N fL fR X add sh

/-! ## Regions as relational call contracts

A replaced region is an instance of the shared call model (`Core.RelContract` over
`rv64Target`, `Core/RelCall.lean`): on each side the call shape (the entry, the known return
address, the region's domain, the whole permission) and, between the two sides, the region's
typed/rel contract (`typedZContractC`). The region's checks give `RelContract.Refines`, and the
whole-program proof takes the region's segment from `RelContract.seg`. -/

/-- The relational call contract of a region returning to `v`. -/
def regionK (T : Typed.TokEnv) (fL fR : Typed.Fn) (X : Cert) (add sh : List Typed.Fn) (v : Word) :
    Core.RelContract rv64Target where
  left := { target := fL.entry, returnAddr := some v, callee := regionDL fL sh, arguments := [],
            stackBytes := 0, loans := Perm.top }
  right := { target := fR.entry, returnAddr := some v, callee := regionDR fR add, arguments := [],
             stackBytes := 0, loans := Perm.top }
  Rin := (typedZContractC fL fR (regionDL fL sh) (regionDR fR add) X T).Rin
  Rout := (typedZContractC fL fR (regionDL fL sh) (regionDR fR add) X T).Rout

/-- **The region meets its relational call contract.** -/
theorem regionK_refines {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {add sh : List Typed.Fn}
    (hc : regionChecks cL cR fL fR X add sh = true) (ht : TableOk X.table) (T : Typed.TokEnv)
    (v : Word) : (regionK T fL fR X add sh v).Refines cL cR Perm.top Perm.top :=
  fun s t hin => (regionChecks_sound hc ht T).2 s t hin.2.2

/-- The call shape holds at a region entry (whole permission, no stack bytes delegated). -/
theorem holds_entry {D : Dom} {e v : Word} {s : State} (hpc : s.pc = e) (hx : s.exit = none)
    (hra : s.reg 1 = v) (hout : ¬ D.mem v) (hal : aligned v 4) (hsp : aligned (s.reg 2) 16) :
    (({ target := e, returnAddr := some v, callee := D, arguments := [], stackBytes := 0,
        loans := Perm.top } : Core.CallContract rv64Target)).Holds Perm.top s :=
  ⟨hpc, hx, (fun _ h => by cases h; exact hra), (fun _ _ h => by cases h),
    ⟨hsp, by show aligned (s.reg 1) 4; rw [hra]; exact hal,
      by show ¬ D.mem (s.reg 1); rw [hra]; exact hout, Shared.Perm.top_canWrite _ _⟩,
    Shared.Perm.le_refl _⟩

variable {C : CtxCert} {rets : List Word} {cL cR : Code}

/-- **A region segment** (`regionSegZ` with the region's precondition given): a replaced function whose typed and rel checks
    are accepted and which fits the table gives, from related states at its entry, the matching
    right run, after which the states are related again (agreement outside the zone `W`, which is
    the stack zone of size `N` below the region's entry `sp`), at the known return address. The
    match is `RelContract.seg` of the region's contract `regionK`. -/
theorem regionSegC (T : Typed.TokEnv) {N : Nat} {fL fR : Typed.Fn} {X : Cert} {W : Word → Prop}
    {add sh : List Typed.Fn}
    (hc : regionChecks cL cR fL fR X add sh = true) (ht : TableOk X.table)
    (hf : regionFitsC C N fL fR X add sh = true) {l r : State}
    (hW : ∀ x, W x ↔ (Spec.stackRegion l N).mem x) (hpa : ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l)
    (hsp : aligned (l.reg 2) 16)
    (ag : MAgree ((C.toCtx rets).agr l.pc).1 ((C.toCtx rets).agr l.pc).2 W (RV64.Lower.view l)
      (RV64.Lower.view r))
    (kv : KHolds ((C.toCtx rets).kv l.pc) (RV64.Lower.view l) ∧
      Replace.KIn ((C.toCtx rets).kvIn l.pc) (RV64.Lower.view l))
    (hpc : l.pc = fL.entry) (hin : inDom C.domL l) :
    inDom (regionDL fL sh) l ∧
      (∀ u, inDom (regionDL fL sh) u → inDom C.domL u) ∧
      (∀ u, inDom (regionDR fR add) u → inDom C.domR u) ∧
      ∀ l', Core.Run (stepOf cL) (inDom (regionDL fL sh)) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom (regionDR fR add)) r r' ∧
          MAgree ((C.toCtx rets).agr l'.pc).1 ((C.toCtx rets).agr l'.pc).2 W (RV64.Lower.view l')
            (RV64.Lower.view r') ∧
          (l'.exit = none → C.okPt l'.pc = true ∧ C.noRa l'.pc = true) := by
  have hML := (regionChecks_sound hc ht T).1
  simp only [regionFitsC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, hz⟩, hez⟩, heR⟩, hsize⟩, _⟩, hsubL⟩, hsubR⟩, hall⟩, hne⟩, hras⟩ := hf
  have hmem := C.ra_of_pt kv hpc (by simpa using hne)
  generalize hv : l.reg 1 = v at hmem
  have hra := List.all_eq_true.mp hras v hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hra
  obtain ⟨⟨⟨⟨hretL, hretR⟩, hretA⟩, hretOk⟩, hrav⟩ := hra
  have hex : l.exit = none := hin.2
  have hral : l.reg 1 = v := hv
  have hV : ∀ x : Reg, ((C.toCtx rets).agr l.pc).1 (some x) = true := fun x => by
    simp only [CtxCert.toCtx, Option.elim, hpc]; exact allAgr_sound hall x
  obtain ⟨agall, h0, htr, hexit, hpcr⟩ := agree_parts hV ag
  have heL : Entry (regionDL fL sh) fL.entry l :=
    ⟨hpc, hex, by rw [show Reg.ra = 1 from rfl, hral]; exact hretL,
      by rw [show Reg.ra = 1 from rfl, hral]; exact hretA, hsp⟩
  obtain ⟨a, hpa⟩ := hpa
  have hrr : r.reg 1 = v := by rw [← agall, hral]
  have hpcR : r.pc = fR.entry := by rw [heR, ← hpcr, hpc]
  have heRe : Entry (regionDR fR add) fR.entry r :=
    ⟨hpcR, by rw [← hexit]; exact hex,
      by rw [show Reg.ra = 1 from rfl, hrr]; exact hretR,
      by rw [show Reg.ra = 1 from rfl, hrr]; exact hretA,
      by rw [show Reg.sp = 2 from rfl, ← agall]; exact hsp⟩
  have zt : ZoneEntry X.entryZone fR.entry l r :=
    ⟨hpcR, fun x => (agall x).symm, htr.symm, hexit.symm,
      fun x hx => (ag.mem x (by rw [hW, ← hez]; exact hx)).symm⟩
  have totL := exec_top (hML a l heL hpa)
  have hin0 : (regionDL fL sh).mem fL.entry := by
    simp [regionDL, Typed.Fn.domIn, Shared.Dom.mem]; omega
  have hl := holds_entry (D := regionDL fL sh) hpc hex hral hretL hretA hsp
  have hr := holds_entry (D := regionDR fR add) hpcR (by rw [← hexit]; exact hex) hrr hretR
    hretA (by rw [← agall]; exact hsp)
  refine ⟨⟨by rw [hpc]; exact hin0, hex⟩, domSubAll_sound hsubL, domSubAll_sound hsubR,
    fun l' run => ?_⟩
  obtain ⟨r', hr', hob⟩ := (regionK T fL fR X add sh v).seg (regionK_refines hc ht T v)
    (Shared.Perm.le_refl _) (Shared.Perm.le_refl _) hl hr ⟨heL, ⟨a, hpa⟩, heRe, zt⟩
    (totL.mono fun _ _ => trivial) l' run
  have done := Core.Exec.run_all (step' := stepOf cL) (fun _ _ _ _ h => h) totL l' run
  refine ⟨r', hr', agree_of_obs ho hz hW ag h0 (run_regs0 run) (run_regs0 hr') hob, fun hx => ?_⟩
  rcases done with ⟨_, hpc', _, _⟩ | ⟨hne, _⟩
  · rw [show Reg.ra = 1 from rfl, hral] at hpc'
    rw [hpc']
    exact ⟨hretOk, hrav⟩
  · exact absurd hx hne

/-- **A region segment with a stack zone**: a replaced function whose typed and rel checks
    are accepted and which fits the table gives, from related states at its entry, the matching
    right run, after which the states are related again (agreement outside the zone `W`, which is
    the stack zone of size `N` below the region's entry `sp`), at the known return address. The
    match is `RelContract.seg` of the region's contract `regionK` (`regionSegC`). -/
theorem regionSegZ (T : Typed.TokEnv) {N : Nat} {fL fR : Typed.Fn} {X : Cert} {W : Word → Prop}
    {add sh : List Typed.Fn}
    (hc : regionChecks cL cR fL fR X add sh = true) (ht : TableOk X.table)
    (hf : regionFitsZ C N fL fR X add sh = true) {l r : State}
    (hW : ∀ x, W x ↔ (Spec.stackRegion l N).mem x) (hstk : fL.sig.stack ≤ (l.reg 2).toNat)
    (hsp : aligned (l.reg 2) 16)
    (ag : MAgree ((C.toCtx rets).agr l.pc).1 ((C.toCtx rets).agr l.pc).2 W (RV64.Lower.view l)
      (RV64.Lower.view r))
    (kv : KHolds ((C.toCtx rets).kv l.pc) (RV64.Lower.view l) ∧
      Replace.KIn ((C.toCtx rets).kvIn l.pc) (RV64.Lower.view l))
    (hpc : l.pc = fL.entry) (hin : inDom C.domL l) :
    inDom (regionDL fL sh) l ∧
      (∀ u, inDom (regionDL fL sh) u → inDom C.domL u) ∧
      (∀ u, inDom (regionDR fR add) u → inDom C.domR u) ∧
      ∀ l', Core.Run (stepOf cL) (inDom (regionDL fL sh)) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom (regionDR fR add)) r r' ∧
          MAgree ((C.toCtx rets).agr l'.pc).1 ((C.toCtx rets).agr l'.pc).2 W (RV64.Lower.view l')
            (RV64.Lower.view r') ∧
          (l'.exit = none → C.okPt l'.pc = true ∧ C.noRa l'.pc = true) := by
  simp only [regionFitsZ, Bool.and_eq_true] at hf
  exact regionSegC T hc ht hf.2 hW (pre_of_leafSigZ T l hf.1 hstk) hsp ag kv hpc hin

/-! ## Zone arithmetic -/

theorem dead_step1 {sp : Word} {A N d : Nat} (hd : d ≤ A) (hA : A + N < 2 ^ 40) :
    sp - BitVec.ofNat 64 d =
      (sp - BitVec.ofNat 64 A - BitVec.ofNat 64 N) + BitVec.ofNat 64 (A + N - d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := sp.isLt
  rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show A + N - d < 2 ^ 64 by omega)]
  omega

theorem dead_step2 {b : Word} {c o j : Nat} (hc : c + o + j < 2 ^ 64) :
    (b + BitVec.ofNat 64 c + BitVec.ofNat 64 o + BitVec.ofNat 64 j - b).toNat = c + o + j := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  omega

/-- A load at `sp − d + o + j` (`d ≤ A`, `o ≥ 0`) misses the `N` bytes below `sp − A`. (Stated
    in two steps over `toNat`: `bv_omega` on the whole goal exceeded 3 GB.) -/
theorem miss_dead {sp : Word} {A N d o j : Nat} (hd : d ≤ A) (ho : o < 2 ^ 12) (hj : j < 8)
    (hA : A + N < 2 ^ 40) :
    ¬ (((sp - BitVec.ofNat 64 d + BitVec.ofNat 64 o + BitVec.ofNat 64 j) -
      (sp - BitVec.ofNat 64 A - BitVec.ofNat 64 N)).toNat < N) := by
  rw [dead_step1 hd hA, dead_step2 (by omega)]
  omega

theorem se_pos {off : BitVec 12} (h : off.msb = false) :
    off.signExtend 64 = BitVec.ofNat 64 off.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false h]
  apply BitVec.eq_of_toNat_eq
  have := off.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem sp_toNat {sp : Word} {A : Nat} (h : A ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 A).toNat = sp.toNat - A := by
  bv_omega

theorem LdOp.width_le (op : LdOp) : op.width ≤ 8 := by cases op <;> decide

/-! ## The typed original: `J` from the typed invariant of `main` -/

/-- The bytes of `[(e, n)]` hold the same instruction in both images. -/
def sameCodeB (cL cR : Code) (e : Word) (n : Nat) : Bool :=
  (List.range n).all fun j => cL.instr (e + BitVec.ofNat 64 j) == cR.instr (e + BitVec.ofNat 64 j)

theorem sameCode_sound {cL cR : Code} {e : Word} {n : Nat} (h : sameCodeB cL cR e n = true) :
    ∀ p, Shared.Dom.mem [(e, n)] p → cL.instr p = cR.instr p := by
  intro p hm
  have hk : (p - e).toNat < n := by simpa [Shared.Dom.mem] using hm
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  simp only [beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rwa [show e + (p - e) = p by bv_omega] at this

section Typed
variable (C) (cL cR) (rs : List (Typed.Fn × Typed.Fn × Cert)) (hs : List Typed.Fn)
  (sh : List Typed.Fn)

/-- The callee judgment for `main`'s calls: verified on the domain of one of the regions `rs`
    (`regionDL`: with the functions `sh` it calls) or of one of the unchanged callees `hs`, a
    region entry of the table. -/
def KT : Typed.CalleeJ := fun Dg e sp =>
  VerifiedImg cL Dg e sp ∧
    ((∃ x ∈ rs, x.1.entry = e ∧ Dg = regionDL x.1 sh) ∨
      (∃ h ∈ hs, h.entry = e ∧ Dg = [(h.entry, 4 * h.size)])) ∧
    C.entry e = true

/-- A call of `main` in progress: at a callee's entry, every return of the callee is `N`. -/
def Pending (N : State → Prop) (l : State) : Prop :=
  ∃ (α : Type) (sp : Spec α) (a : α) (Dg : Dom) (e : Word), KT C cL rs hs sh Dg e sp ∧ Entry Dg e l ∧
    sp.pre a l ∧
    ∀ s', sp.Done a l s' → (∀ x, ¬ (sp.perm a l).writable x → s'.mem x = l.mem x) → N s'

/-- The dead stack zone: `N` bytes below `main`'s frame of `A` bytes (the stack below every call's
    entry `sp`), where replaced regions may leave different bytes. -/
def deadZ (A N : Nat) (s0 : State) (x : Word) : Prop :=
  (⟨s0.reg 2 - BitVec.ofNat 64 A - BitVec.ofNat 64 N, N⟩ : Shared.Region 64).mem x

/-- `main` at a point (its typed invariant) or finished. -/
def NT (fM : Typed.Fn) (T : Typed.TokEnv) (a : Typed.Val × Typed.TokFp) (s0 : State)
    (l : State) : Prop :=
  fM.Finished T C.domL a s0 l ∨ fM.PtInv T a s0 l

/-- **The left invariant**: `main` at a point, finished, or in a call (entered with `sp` at
    `main`'s frame of `A` bytes). -/
def JT (A : Nat) (fM : Typed.Fn) (T : Typed.TokEnv) (a : Typed.Val × Typed.TokFp) (s0 : State)
    (l : State) : Prop :=
  NT C fM T a s0 l ∨ (Pending C cL rs hs sh (NT C fM T a s0) l ∧
    (C.domL.mem l.pc → l.reg 2 = s0.reg 2 - BitVec.ofNat 64 A))

/-- An unchanged callee: checked (any signature, no calls), the same code on both sides inside
    both domains, a table entry where every register agrees, returning to a valid point. -/
def sameFits (h : Typed.Fn) : Bool :=
  h.check cL && h.callees.isEmpty && !h.sig.isPartial && C.entry h.entry && decide (0 < h.size) &&
  domSubB h.entry (4 * h.size) C.domL && domSubB h.entry (4 * h.size) C.domR &&
  sameCodeB cL cR h.entry (4 * h.size) && allAgr (C.agr h.entry) &&
  match C.ra h.entry with
  | some v => C.okPt v && C.noRa v
  | none => false

/-- The span of `main`'s code a callee on `[(e, n)]` must avoid. -/
def awayB (fM : Typed.Fn) (g : Typed.Sig) (e : Word) (n : Nat) : Bool :=
  (List.range (fM.callSpan g)).all fun j => !decide (Shared.Dom.mem [(e, n)] (fM.pcOf j))

/-- The span of `main`'s code a callee on `D` must avoid. -/
def awayDB (fM : Typed.Fn) (g : Typed.Sig) (D : Dom) : Bool :=
  (List.range (fM.callSpan g)).all fun j => !decide (D.mem (fM.pcOf j))

/-- Every call (`jal ra`) of `main` at a point of depth `A`. -/
def callDepthB (fM : Typed.Fn) (A : Nat) : Bool :=
  (List.range fM.size).all fun k =>
    match cL.instr (fM.pcOf k) with
    | some (.jal rd _) => rd != 1 || (match fM.tyAt k with | some S => S.depth == A | none => false)
    | _ => true

/-- Every load of `main` from `sp` with a nonnegative offset, at a point of depth at most `A`
    (so it misses the dead zone below the frame). -/
def loadsB (fM : Typed.Fn) (A : Nat) : Bool :=
  (List.range fM.size).all fun k =>
    match cL.instr (fM.pcOf k) with
    | some (.load _ _ rs1 off) => rs1 == 2 && !off.msb &&
        (match fM.tyAt k with | some S => decide (S.depth ≤ A) | none => false)
    | _ => true

/-- **The Bool check of the typed original** (`main` calling the regions `rs` and the unchanged
    callees `hs`, frame `A` at calls, dead zone `N`):
- `main` checked, not partial, its points all shared (`pcs`), no shared pc a callee entry;
- each `ret` pc a point where `ra` holds its entry value (`keepsAt`);
- each callee a region of `rs` or an unchanged callee of `hs`, same signature, away from `main`;
- each region's checks and fit (`regionChecks`, `regionFitsZ` with zone `N`); each unchanged
  callee's `sameFits`;
- `main`'s entry a valid point with no known `ra`;
- the zone: calls at depth `A`; with `N > 0`, no unchanged callee and every load of `main`
  above the zone; the regions' stacks inside `main`'s. -/
def mainOk (A N : Nat) (fM : Typed.Fn) (rets : List Word) (add : List Typed.Fn := []) : Bool :=
  fM.check cL && !fM.sig.isPartial && decide (fM.size ≤ 2 ^ 62) &&
  (List.range fM.size).all (fun k => C.pcs.contains (fM.pcOf k)) &&
  C.pcs.all (fun p => !C.entry p) &&
  rets.all (fun p => (List.range fM.size).any fun k => fM.pcOf k == p && fM.keepsAt k 1) &&
  fM.callees.all (fun p => decide (aligned p.1 4) && C.entry p.1 &&
    ((rs.any fun x => x.1.entry == p.1 && x.1.sig == p.2 &&
        awayDB fM p.2 (regionDL x.1 sh)) ||
      (hs.any fun h => h.entry == p.1 && h.sig == p.2 && awayB fM p.2 h.entry (4 * h.size)))) &&
  rs.all (fun x => regionChecks cL cR x.1 x.2.1 x.2.2 add sh &&
    regionFitsZ C N x.1 x.2.1 x.2.2 add sh &&
    noEcallDomB cR (regionDR x.2.1 add)) &&
  hs.all (sameFits C cL cR) &&
  C.okPt fM.entry && C.noRa fM.entry &&
  (N == 0 || hs.isEmpty) && callDepthB cL fM A && (N == 0 || loadsB cL fM A) &&
  decide (A + N < 2 ^ 40) && rs.all (fun x => decide (A + x.1.sig.stack ≤ fM.sig.stack)) &&
  (N == 0 || C.pcs.all (fun p => cL.instr p != some .ecall))

variable {C cL cR rs hs sh}
variable {fM : Typed.Fn} {T : Typed.TokEnv} {A N : Nat}

structure MainFacts (C : CtxCert) (cL cR : Code) (rs : List (Typed.Fn × Typed.Fn × Cert))
    (hs sh : List Typed.Fn) (A N : Nat) (fM : Typed.Fn) (rets : List Word) (add : List Typed.Fn) :
    Prop where
  chk : fM.check cL = true
  np : fM.sig.isPartial = false
  size : fM.size ≤ 2 ^ 62
  pts : ∀ k < fM.size, fM.pcOf k ∈ C.pcs
  noEnt : ∀ p ∈ C.pcs, C.entry p = false
  rets : ∀ p ∈ rets, ∃ k < fM.size, fM.pcOf k = p ∧ fM.keepsAt k 1 = true
  calls : ∀ p ∈ fM.callees, aligned p.1 4 ∧ C.entry p.1 = true ∧
    ((∃ x ∈ rs, x.1.entry = p.1 ∧ x.1.sig = p.2 ∧ awayDB fM p.2 (regionDL x.1 sh) = true) ∨
      (∃ h ∈ hs, h.entry = p.1 ∧ h.sig = p.2 ∧ awayB fM p.2 h.entry (4 * h.size) = true))
  regs : ∀ x ∈ rs, (regionChecks cL cR x.1 x.2.1 x.2.2 add sh = true ∧
    regionFitsZ C N x.1 x.2.1 x.2.2 add sh = true) ∧ noEcallDomB cR (regionDR x.2.1 add) = true
  sames : ∀ h ∈ hs, sameFits C cL cR h = true
  okE : C.okPt fM.entry = true
  raE : C.noRa fM.entry = true
  zh : N = 0 ∨ hs = []
  calld : callDepthB cL fM A = true
  loads : N = 0 ∨ loadsB cL fM A = true
  small : A + N < 2 ^ 40
  stk : ∀ x ∈ rs, A + x.1.sig.stack ≤ fM.sig.stack
  sysz : N = 0 ∨ ∀ p ∈ C.pcs, cL.instr p ≠ some .ecall

theorem mainFacts {rets : List Word} {add : List Typed.Fn}
    (h : mainOk C cL cR rs hs sh A N fM rets add = true) : MainFacts C cL cR rs hs sh A N fM rets add := by
  simp only [mainOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.contains_iff_mem, List.any_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hp⟩, hs⟩, hpts⟩, hne⟩, hrets⟩, hcalls⟩, hregs⟩, hsame⟩, hok⟩, hra⟩,
    hzh⟩, hcd⟩, hld⟩, hsm⟩, hstk⟩, hsz⟩ := h
  refine ⟨hc, hp, hs, hpts, fun p hp => by simpa using hne p hp, ?_, ?_, hregs, hsame, hok, hra,
    hzh, hcd, hld, hsm, hstk, ?_⟩
  · intro p hp
    obtain ⟨k, hk, e, hkk⟩ := hrets p hp
    exact ⟨k, hk, e, hkk⟩
  · intro p hp
    obtain ⟨⟨hal, hent⟩, hx⟩ := hcalls p hp
    refine ⟨hal, hent, ?_⟩
    rcases hx with ⟨x, hx, ⟨hxe, hxs⟩, hsp⟩ | ⟨g, hg, ⟨hge, hgs⟩, hsp⟩
    · exact .inl ⟨x, hx, hxe, hxs, hsp⟩
    · exact .inr ⟨g, hg, hge, hgs, hsp⟩
  · rcases hsz with h0 | hall
    · exact .inl h0
    · exact .inr fun p hp => by simpa using hall p hp

theorem callDepth_sound (h : callDepthB cL fM A = true) {k : Nat} (hk : k < fM.size) {off : BitVec 21}
    (hi : cL.instr (fM.pcOf k) = some (.jal 1 off)) : ∃ S, fM.tyAt k = some S ∧ S.depth = A := by
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [hi] at this
  simp only [bne_self_eq_false, Bool.false_or] at this
  split at this
  · exact ⟨_, by assumption, by simpa using this⟩
  · cases this

theorem loads_sound (h : loadsB cL fM A = true) {k : Nat} (hk : k < fM.size) {op : LdOp} {rd rs1 : Reg}
    {off : BitVec 12} (hi : cL.instr (fM.pcOf k) = some (.load op rd rs1 off)) :
    rs1 = 2 ∧ off.msb = false ∧ ∃ S, fM.tyAt k = some S ∧ S.depth ≤ A := by
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [hi] at this
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, h2, ?_⟩
  split at h3
  · exact ⟨_, by assumption, by simpa using h3⟩
  · cases h3

theorem awayD_sound {g : Typed.Sig} {D : Dom} (h : awayDB fM g D = true) :
    ∀ j < fM.callSpan g, ¬ D.mem (fM.pcOf j) := by
  intro j hj
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hj)
  simpa using this

theorem away_sound {g : Typed.Sig} {e : Word} {n : Nat} (h : awayB fM g e n = true) :
    ∀ j < fM.callSpan g, ¬ Shared.Dom.mem [(e, n)] (fM.pcOf j) := by
  intro j hj
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hj)
  simpa using this

/-- The callee hypothesis of `Fn.pt_sound` (and of `Fn.check_sound`) from the facts. -/
theorem callsT {rets : List Word} {add : List Typed.Fn} (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (mf : MainFacts C cL cR rs hs sh A N fM rets add) :
    ∀ p ∈ fM.callees, aligned p.1 4 ∧ ∃ Dg, KT C cL rs hs sh Dg p.1 (p.2.spec T) ∧
      Dg.sub C.domL ∧ ∀ j < fM.callSpan p.2, ¬ Dg.mem (fM.pcOf j) := by
  intro p hp
  obtain ⟨hal, hent, hx⟩ := mf.calls p hp
  rcases hx with ⟨x, hx, hxe, hxs, hsp⟩ | ⟨g, hg, hge, hgs, hsp⟩
  · obtain ⟨⟨hc, hf⟩, -⟩ := mf.regs x hx
    have hmeets := (regionChecks_sound hc (ht x hx) T).1
    simp only [regionFitsZ, regionFitsC, Bool.and_eq_true] at hf
    obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hsubL⟩, -⟩, -⟩, -⟩, -⟩⟩ := hf
    refine ⟨hal, _, ⟨?_, .inl ⟨x, hx, hxe, rfl⟩, hent⟩, domSubAll_sub hsubL, awayD_sound hsp⟩
    rw [← hxe, ← hxs]
    exact hmeets
  · have hf := mf.sames g hg
    simp only [sameFits, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcL, hnL⟩, hpL⟩, -⟩, -⟩, hsubL⟩, -⟩, -⟩, -⟩, -⟩ := hf
    have hmeets := Typed.Fn.check_sound_leaf g cL T hcL hnL hpL
    refine ⟨hal, _, ⟨?_, .inr ⟨g, hg, hge, rfl⟩, hent⟩, domSubB_sub hsubL, away_sound hsp⟩
    rw [← hge, ← hgs]
    exact hmeets

/-- The covered pcs handed to the environment: the shared `ecall`s. -/
def handPc (cL : Code) (p : Word) : Bool := cL.instr p == some .ecall

/-- The shared step relations at covered pcs (`Ctx.relSimOn`'s `hsL`, `hsR`). -/
theorem stepsL {M : Code → State → State → Prop} (hM : Mach M) (cf : CtxFacts C rets cL cR) :
    ∀ s t, (C.toCtx rets).cov (Replace.Ctx.pcOf L s) = true →
      Replace.Ctx.inX (C.toCtx rets).domL live s → handPc cL (Replace.Ctx.pcOf L s) = false →
      (M cL s t ↔ Replace.Ctx.step L cL.instr Perm.top s t) := by
  intro s t _ hin hh
  have hne : cL.instr s.pc ≠ some .ecall := fun h => by simp [handPc] at hh; exact hh h
  rw [show (C.toCtx rets).domL = dom C.domL from rfl, inX_eq] at hin
  exact ⟨fun h => (step_iff hin.2 hne).mp (hM.sub h),
    fun h => hM.exact hne ((step_iff hin.2 hne).mpr h)⟩

theorem stepsR {M : Code → State → State → Prop} (hM : Mach M) (cf : CtxFacts C rets cL cR) :
    ∀ s t, (C.toCtx rets).cov (Replace.Ctx.pcOf L s) = true →
      Replace.Ctx.inX (C.toCtx rets).domR live s → handPc cL (Replace.Ctx.pcOf L s) = false →
      (M cR s t ↔ Replace.Ctx.step L cR.instr Perm.top s t) := by
  intro s t hc hin hh
  have hp : s.pc ∈ C.pcs := (C.cov_iff rets s).mp hc
  have hne : cR.instr s.pc ≠ some .ecall := by
    rw [(cf.row hp).2.2]; exact fun h => by simp [handPc] at hh; exact hh h
  rw [show (C.toCtx rets).domR = dom C.domR from rfl, inX_eq] at hin
  exact ⟨fun h => (step_iff hin.2 hne).mp (hM.sub h),
    fun h => hM.exact hne ((step_iff hin.2 hne).mpr h)⟩

/-- **The shared code, regions and unchanged callees of a typed original, as a `Core.RelSim`**,
    memory agreeing outside the dead zone. -/
theorem wholeSim {M : Code → State → State → Prop} (hM : Mach M) {rets : List Word}
    (hok : ctxOk C rets cL cR = true)
    {add : List Typed.Fn} (hm : mainOk C cL cR rs hs sh A N fM rets add = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry C.domL fM.entry s0)
    (hR0 : ¬ C.domR.mem (s0.reg 1)) (hpre : (fM.sig.spec T).pre a s0) :
    Core.RelSim (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ A N s0) (JT C cL rs hs sh A fM T a s0))
      (InvT C rets (deadZ A N s0) (JT C cL rs hs sh A fM T a s0)) := by
  have cf := ctxFacts hok
  have mf := mainFacts hm
  have hDf : ∀ k < fM.size, C.domL.mem (fM.pcOf k) := fun k hk => (cf.row (mf.pts k hk)).1
  have pt := fM.pt_sound cL T mf.chk hDf (KT C cL rs hs sh) (callsT ht mf) he hpre
  have hst : fM.StructSpec := by
    have h := mf.chk
    unfold Typed.Fn.check at h
    simp only [Bool.and_eq_true] at h
    exact Typed.Fn.structOk_spec h.1.1
  have notFin : ∀ l, C.domL.mem l.pc → l.exit = none → ¬ fM.Finished T C.domL a s0 l :=
    fun l hd hx ⟨hf, _⟩ => by rcases hf with h | h; exact h hd; exact h hx
  have notPend : ∀ {N'} l, l.pc ∈ C.pcs → ¬ Pending C cL rs hs sh N' l := by
    rintro N' l hp ⟨_, _, _, _, e, ⟨_, _, hce⟩, hE, _⟩
    have := mf.noEnt _ hp
    rw [hE.pc, hce] at this
    cases this
  -- `ret` at a declared pc returns to the entry `ra`
  have retPc : ∀ l l', fM.PtInv T a s0 l → l.pc ∈ rets → exec (.jalr 0 1 0) l = some l' →
      l'.pc = s0.reg 1 := by
    intro l l' hpt hr hx
    obtain ⟨k, hk, hpk, hkk⟩ := mf.rets _ hr
    have hra : l.reg 1 = s0.reg 1 := hpt.reg_eq hst hpk.symm hk mf.size hkk
    rw [exec_ret hx (by rw [hra]; exact he.retAligned), hra]
  -- a call step of `main` keeps `sp` at the frame `A` (a `ret` leaves the program)
  have callSp : ∀ {l s1 : State} {i : Instr}, fM.PtInv T a s0 l → l.pc ∈ C.pcs →
      cL.instr l.pc = some i → i.IsCall → exec i l = some s1 → C.domL.mem s1.pc →
      s1.reg 2 = s0.reg 2 - BitVec.ofNat 64 A := by
    intro l s1 i hpt hp hi hc hx1 hdom
    obtain ⟨k, ι, F, S, hS, hk, hpc, hI, hUF⟩ := hpt
    cases i with
    | jal rd off =>
      simp only [Instr.IsCall] at hc
      subst hc
      obtain ⟨S', hS', hdep⟩ := callDepth_sound mf.calld hk (hpc ▸ hi)
      rw [hS] at hS'; cases hS'
      rw [exec_jal_sp hx1, show (2 : Reg) = Reg.sp from rfl, hI.sp, hdep]
    | jalr rd rs1 off =>
      have hr := cf.jalr _ hp rd rs1 off hi
      have hi' := cf.rets _ hr
      rw [hi] at hi'
      cases hi'
      have := retPc l _ ⟨k, ι, F, S, hS, hk, hpc, hI, hUF⟩ hr hx1
      rw [this] at hdom
      exact absurd hdom he.ret
    | _ => simp [Instr.IsCall] at hc
  have sim := Replace.Ctx.relSimOn (C.toCtx rets) (live := live) (G := JT C cL rs hs sh A fM T a s0)
    (Z := deadZ A N s0) (stepL := M cL) (stepR := M cR) (hand := handPc cL) cf.rows regsAll_mem
    (stepsL hM cf) (stepsR hM cf) ?miss ?hG ?hret ?hjt ?hreg ?hsys
  · rw [show (C.toCtx rets).domL = dom C.domL from rfl,
      show (C.toCtx rets).domR = dom C.domR from rfl, inX_eq, inX_eq] at sim
    exact sim
  case miss =>
    -- loads of shared code miss the dead zone
    intro (l : State) i ops j hc hin hi hl e hev
    have hp : l.pc ∈ C.pcs := (C.cov_iff rets l).mp hc
    have hd := (cf.row hp).1
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    change e ∈ (Shared.MOp.run RV64.Lower.sem ops (RV64.Lower.view l)).2 at hev
    rw [RV64.Lower.lower_run i ops l hl] at hev
    change cL.instr l.pc = some i at hi
    rcases j with (hfin | ⟨k, ι, F, S, hS, hk, hpc, hI, _⟩) | ⟨hpe, _⟩
    · exact absurd hfin (notFin l hd hin.2)
    · cases i with
      | load op rd rs1 off =>
        simp only [RV64.Lower.evs, List.mem_singleton] at hev
        subst hev
        intro jj hjj
        rcases mf.loads with hN | hLd
        · subst hN; simp [deadZ, Shared.Region.mem]
        · obtain ⟨e1, hmsb, S', hS', hdep⟩ := loads_sound hLd hk (hpc ▸ hi)
          rw [hS] at hS'; cases hS'
          subst e1
          simp only [deadZ, Shared.Region.mem, ea]
          rw [show (2 : Reg) = Reg.sp from rfl, hI.sp, se_pos hmsb]
          exact miss_dead hdep (BitVec.isLt off) (by have := LdOp.width_le op; omega) mf.small
      | store op rs1 rs2 off =>
        simp only [RV64.Lower.evs, List.mem_singleton] at hev
        subst hev
        trivial
      | _ => simp [RV64.Lower.evs] at hev
    · exact absurd hpe (notPend l hp)
  case hG =>
    -- `J` along shared steps: `main`'s typed invariant (`Fn.pt_sound`)
    intro (l : State) (l' : State) j hc hin st
    replace st := hM.sub st
    have hp : l.pc ∈ C.pcs := (C.cov_iff rets l).mp hc
    have hd := (cf.row hp).1
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    have hx := hin.2
    rcases j with (hfin | hpt) | ⟨hpe, _⟩
    · exact absurd hfin (notFin l hd hx)
    · rcases pt.2 l hpt with hfin | nx
      · exact absurd hfin (notFin l hd hx)
      · cases nx with
        | exec _ _ hi _ hx1 hN =>
          cases st with
          | exec _ hi' _ hx' =>
            rw [hi] at hi'; cases hi'; rw [hx1] at hx'; cases hx'; exact .inl hN
          | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx1; cases hx1
        | sys _ _ hi _ _ hN =>
          cases st with
          | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx'; cases hx'
          | sys _ hi' _ hS => exact .inl (hN _ hS)
        | call a1 _ _ hi hc _ hx1 hK hE hpre1 _ _ hcont =>
          cases st with
          | exec _ hi' _ hx' =>
            rw [hi] at hi'; cases hi'; rw [hx1] at hx'; cases hx'
            exact .inr ⟨⟨_, _, a1, _, _, hK, hE, hpre1, hcont⟩, fun hdom => callSp hpt hp hi hc hx1 hdom⟩
          | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx1; cases hx1
    · exact absurd hpe (notPend l hp)
  case hret =>
    -- `ret` leaves both programs: `ra` holds the entry `ra` (`keepsAt`)
    intro (l : State) (l' : State) j hc hin hr st
    replace st := hM.sub st
    have hp : l.pc ∈ C.pcs := (C.cov_iff rets l).mp hc
    have hd := (cf.row hp).1
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    have hr' : l.pc ∈ rets := by simpa [CtxCert.toCtx, pcOf_eq] using hr
    have hi := cf.rets _ hr'
    rcases j with (hfin | hpt) | ⟨hpe, _⟩
    · exact absurd hfin (notFin l hd hin.2)
    · have e := retPc l l' hpt hr' (exec_of_step hi (by decide) st)
      refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      · simpa [CtxCert.toCtx, dom, e, pcOf_eq] using he.ret
      · simpa [CtxCert.toCtx, dom, e, pcOf_eq] using hR0
    · exact absurd hpe (notPend l hp)
  case hjt =>
    intro l l' _ _ _ h _
    simp [CtxCert.toCtx] at h
  case hreg =>
    -- callee entries: a pending call of `main`; a region's segment (`regionSegZ`) or the same
    -- run of an unchanged callee (`sameRun`); the callee's typed run gives `main`'s invariant
    -- after the return
    rintro (l : State) (r : State) ⟨j, ag, ptl⟩ hc hent hin
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    suffices h : ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inDom C.domL u) ∧
        (∀ u, DR u → inDom C.domR u) ∧ ∀ l', Core.Run (M cL) DL l l' →
          ∃ r', Core.Run (M cR) DR r r' ∧
            InvT C rets (deadZ A N s0) (JT C cL rs hs sh A fM T a s0) l' r' by
      obtain ⟨DL, DR, h1, h2, h3, h4⟩ := h
      exact ⟨DL, DR, h1, fun u hu => (inX_iff C.domL u).mpr (h2 u hu),
        fun u hu => (inX_iff C.domR u).mpr (h3 u hu), h4⟩
    have hp : l.pc ∉ C.pcs := fun h => by
      rw [(C.cov_iff rets l).mpr h] at hc; cases hc
    have kv := (ptl ((live_iff l).mpr hin.2)).2 (by simpa [CtxCert.toCtx, dom, pcOf_eq] using hin.1)
    rcases j with (hfin | ⟨k, _, _, _, _, hk, hpc, _⟩) |
      ⟨⟨α, sp, a', Dg, e, ⟨hV, hwhich, _⟩, hE, hpre', hcont⟩, hspf⟩
    · exact absurd hfin (notFin l hin.1 hin.2)
    · exact absurd (hpc ▸ mf.pts k hk) hp
    · have back : ∀ l', Core.Run (M cL) (inDom Dg) l l' →
          JT C cL rs hs sh A fM T a s0 l' ∧ (l'.exit = none → l'.pc = l.reg 1) := by
        intro l' run
        replace run := hM.run_sub run
        have fr := Core.Exec.run_all (step' := stepOf cL) (fun _ _ _ _ h => h)
          (exec_top (hV.frame a' l hE hpre')) l' run
        refine ⟨.inl (hcont l' fr.1 fr.2), fun hx => ?_⟩
        rcases fr.1 with ⟨_, hpc', _⟩ | ⟨hne, _⟩
        · exact hpc'
        · exact absurd hx hne
      have hsp := hspf hin.1
      rcases hwhich with ⟨x, hx, hxe, hDg⟩ | ⟨h, hh, hhe, hDg⟩
      · subst hDg
        have hpc : l.pc = x.1.entry := hE.pc.trans hxe.symm
        obtain ⟨⟨hc, hf⟩, hne⟩ := mf.regs x hx
        have hW : ∀ y, deadZ A N s0 y ↔ (Spec.stackRegion l N).mem y := by
          intro y
          simp only [deadZ, Spec.stackRegion, show Reg.sp = 2 from rfl, hsp]
        have hs0 : fM.sig.stack ≤ (s0.reg 2).toNat := hpre.2.2.2.2.2
        have hstk : x.1.sig.stack ≤ (l.reg 2).toNat := by
          have := mf.stk x hx
          rw [hsp, sp_toNat (by omega)]; omega
        obtain ⟨hl, hsubL, hsubR, hrun⟩ :=
          regionSegZ (rets := rets) T hc (ht x hx) hf hW hstk hE.sp ag kv hpc hin
        refine ⟨_, _, hl, hsubL, hsubR, fun l' run => ?_⟩
        obtain ⟨r', hr', ag', ok'⟩ := hrun l' (hM.run_sub run)
        exact ⟨r', hM.run_of (noEcallDom_sound hne) hr', (back l' run).1, ag', C.pt_of_ra ok'⟩
      · subst hDg
        have hN : N = 0 := by
          rcases mf.zh with h0 | h0
          · exact h0
          · rw [h0] at hh; cases hh
        subst hN
        have hpc : l.pc = h.entry := hE.pc.trans hhe.symm
        have hf := mf.sames h hh
        simp only [sameFits, Bool.and_eq_true, decide_eq_true_eq] at hf
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hsz⟩, hsubL⟩, hsubR⟩, hsame⟩, hall⟩, hra⟩ := hf
        generalize hv0 : C.ra h.entry = ov at hra
        cases ov with
        | none => cases hra
        | some v =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hra
        obtain ⟨hvok, hvra⟩ := hra
        have hral : l.reg 1 = v := kv.1 (some 1, v) (by simp [CtxCert.toCtx, pcOf_eq, hpc, hv0] <;> exact List.mem_cons_self)
        have hlr : l = r := eq_of_agree (V := ((C.toCtx rets).agr l.pc).1)
          (fun x => by simp only [CtxCert.toCtx, Option.elim, hpc]; exact allAgr_sound hall x)
          ⟨ag.reg, ag.flag, fun y _ => ag.mem y (by simp [deadZ, Shared.Region.mem]), ag.pc, ag.aux⟩
        subst hlr
        refine ⟨inDom [(h.entry, 4 * h.size)], inDom [(h.entry, 4 * h.size)],
          ⟨?_, hin.2⟩, domSub_sound hsubL, domSub_sound hsubR, fun l' run => ?_⟩
        · rw [hpc]; simp [Shared.Dom.mem]; omega
        obtain ⟨hJ', hpc'⟩ := back l' run
        refine ⟨l', hM.sameRun (sameCode_sound hsame) run, hJ', MAgree.rfl', C.pt_of_ra ?_⟩
        intro hx
        rw [hpc' hx, hral]
        exact ⟨hvok, hvra⟩
  case hsys =>
    -- a shared `ecall`: every register agrees and there is no zone, so the states are equal,
    -- and the candidate takes the same step (`Mach.sysc`)
    rintro (l : State) (r : State) (l' : State) ⟨_, ag, _⟩ hc hh _ st
    have hp : l.pc ∈ C.pcs := (C.cov_iff rets l).mp hc
    have hi : cL.instr l.pc = some .ecall := by simpa [handPc, pcOf_eq] using hh
    obtain ⟨hall, hok4, hra4⟩ := cf.sys _ hp hi
    have hN : N = 0 := mf.sysz.resolve_right fun h => h _ hp hi
    subst hN
    have hlr : l = r := eq_of_agree (V := ((C.toCtx rets).agr l.pc).1)
      (fun x => by simp only [CtxCert.toCtx, Option.elim]; exact allAgr_sound hall x)
      ⟨ag.reg, ag.flag, fun y _ => ag.mem y (by simp [deadZ, Shared.Region.mem]), ag.pc, ag.aux⟩
    subst hlr
    have hiR : cR.instr l.pc = some .ecall := by rw [(cf.row hp).2.2]; exact hi
    refine ⟨l', hM.sysc hi hiR st, fun h => sys_ne (step_sys hiR (hM.sub h)).2 rfl, MAgree.rfl',
      C.pt_of_ra fun hx => ?_⟩
    have e : (l'.pc : Word) = l.pc + 4 := sys_pc (step_sys hi (hM.sub st)).2 hx
    show C.okPt l'.pc = true ∧ C.noRa l'.pc = true
    rw [e]
    exact ⟨hok4, hra4⟩

/-- **Whole-program total refinement from certificates**, the original's totality from `main`'s
    typed certificate (`Fn.check_sound`, the callees' `Fn.check_sound_leaf`); memory agrees
    outside the dead zone below `main`'s frame. -/
theorem wholeRefineM {M : Code → State → State → Prop} (hM : Mach M) {rets : List Word}
    (hok : ctxOk C rets cL cR = true)
    {add : List Typed.Fn} (hm : mainOk C cL cR rs hs sh A N fM rets add = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hdet : Core.Det (M cR) (inDom C.domR))
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry C.domL fM.entry s0)
    (hR0 : ¬ C.domR.mem (s0.reg 1)) (hpre : (fM.sig.spec T).pre a s0) :
    Core.TotalRefine (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ A N s0) (JT C cL rs hs sh A fM T a s0)) s0 s0 := by
  have cf := ctxFacts hok
  have mf := mainFacts hm
  have hDf : ∀ k < fM.size, C.domL.mem (fM.pcOf k) := fun k hk => (cf.row (mf.pts k hk)).1
  have pt := fM.pt_sound cL T mf.chk hDf (KT C cL rs hs sh) (callsT ht mf) he hpre
  have hmeets : Typed.Meets cL C.domL fM.entry T fM.sig :=
    fM.check_sound cL T mf.chk mf.np hDf fun p hp =>
      let ⟨hal, Dg, ⟨hV, _⟩, hs, hsp⟩ := callsT (T := T) ht mf p hp
      ⟨hal, Dg, hV, hs, hsp⟩
  exact (wholeSim hM hok hm ht he hR0 hpre).totalRefine hdet
    ⟨.inl (.inr pt.1), MAgree.rfl', C.pt_of_ra fun _ => ⟨he.pc ▸ mf.okE, he.pc ▸ mf.raE⟩⟩
    (hM.reach_of ((exec_top (hmeets a s0 he hpre)).mono fun _ _ => trivial))

/-- **Whole-program total refinement from certificates** on the hardware step (any kernel
    answer), for a deterministic candidate (e.g. one without `ecall`). -/
theorem wholeRefine {rets : List Word} (hok : ctxOk C rets cL cR = true)
    {add : List Typed.Fn} (hm : mainOk C cL cR rs hs sh A N fM rets add = true)
    (ht : ∀ x ∈ rs, TableOk x.2.2.table) (hdet : Core.Det (stepOf cR) (inDom C.domR))
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry C.domL fM.entry s0)
    (hR0 : ¬ C.domR.mem (s0.reg 1)) (hpre : (fM.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ A N s0) (JT C cL rs hs sh A fM T a s0)) s0 s0 :=
  wholeRefineM machOf hok hm ht hdet he hR0 hpre

/-- **Whole-program total refinement in every fixed environment**: both programs answered by the
    same kernel `E` (system calls in the shared code included); no determinism hypothesis. -/
theorem wholeRefineE (E : SysEnv) {rets : List Word} (hok : ctxOk C rets cL cR = true)
    {add : List Typed.Fn} (hm : mainOk C cL cR rs hs sh A N fM rets add = true)
    (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry C.domL fM.entry s0)
    (hR0 : ¬ C.domR.mem (s0.reg 1)) (hpre : (fM.sig.spec T).pre a s0) :
    Core.TotalRefine (stepE E cL) (stepE E cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ A N s0) (JT C cL rs hs sh A fM T a s0)) s0 s0 :=
  wholeRefineM (machE E) hok hm ht (stepE_det E cR _) he hR0 hpre

end Typed

end NoCompiler.Rel.ReplaceCtxRV64
