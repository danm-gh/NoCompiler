import NoCompiler.Rel.Replacement.Context.RV64

/-!
RV64 **congruence modulo a memory zone** `Z` (whole-program replacement with differing bytes,
docs/implementation/replacement-notes.md §5): two states equal but for memory in `Z` (`AgZ`) take matching steps
when the step's permission reads no byte of `Z` (`step_congrZ`, from the lowering's
`Lowered.exec_congr` with every register agreeing: `post_all`), and matching runs along a typed
`Exec` (`run_congrZ`). Used for in-place replacement, where the two images differ in the replaced
code bytes: a candidate region whose permission misses them runs the same from both memories.
-/
namespace NoCompiler.Rel.ReplaceCongrRV64
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Shared

section
variable {w : Nat} {R X : Type} [DecidableEq R]

omit [DecidableEq R] in
theorem vok_all : ∀ e : VExp w R, vok (fun _ => true) (fun _ => true) e = true
  | .lit _ => rfl
  | .reg _ => rfl
  | .pc => rfl
  | .bin _ a b => by simp [vok, vok_all a, vok_all b]
  | .not a | .zext _ a | .sext _ a => by simp [vok, vok_all a]
  | .flag _ => rfl

omit [DecidableEq R] in
theorem cok_all : ∀ c : CExp w R, cok (fun _ => true) (fun _ => true) c = true
  | .tt => rfl
  | .eq a b | .ult a b | .slt a b => by simp [cok, vok_all a, vok_all b]
  | .flag _ => rfl
  | .not c => by simp [cok, cok_all c]
  | .and c d | .or c d => by simp [cok, cok_all c, cok_all d]

@[simp] theorem addR_all (d : R) : addR (fun _ => true) d = fun _ => true := by
  funext r; simp [addR]

@[simp] theorem addRs_all (ds : List R) : addRs (fun _ => true) ds = fun _ => true := by
  funext r; simp [addRs]

omit [DecidableEq R] in
@[simp] theorem meet_all : meet ((fun _ => true : R → Bool), (fun _ => true : FlagBit → Bool))
    (fun _ => true, fun _ => true) = (fun _ => true, fun _ => true) := rfl

end

/-- With every register and flag agreeing before, every one agrees after (no `ecall`). -/
theorem post_all (i : Instr) (ops : List RV64.Lower.Op) (hl : RV64.Lower.lower i = some ops)
    (hne : i ≠ .ecall) :
    postList (fun _ => 0) true (fun _ : RV64.Lower.Reg => true) (fun _ => true) ops =
      some (fun _ => true, fun _ => true) := by
  have hw : ∀ rd e (os : List RV64.Lower.Op),
      postList (fun _ => 0) true (fun _ : RV64.Lower.Reg => true) (fun _ => true)
        (RV64.Lower.write rd e ++ os) =
      postList (fun _ => 0) true (fun _ : RV64.Lower.Reg => true) (fun _ => true) os := by
    intro rd e os
    unfold RV64.Lower.write
    split
    · rfl
    · simp [postList, postOp, isSys, vok_all]
  have hwo : ∀ rd x srcs (os : List RV64.Lower.Op),
      postList (fun _ => 0) true (fun _ : RV64.Lower.Reg => true) (fun _ => true)
        (RV64.Lower.writeOp rd x srcs ++ os) =
      postList (fun _ => 0) true (fun _ : RV64.Lower.Reg => true) (fun _ => true) os := by
    intro rd x srcs os
    unfold RV64.Lower.writeOp
    split
    · rfl
    · simp [postList, postOp, isSys, allFlags]
  have hal : ∀ rd e x srcs,
      postList (fun _ => 0) true (fun _ : RV64.Lower.Reg => true) (fun _ => true)
        (RV64.Lower.alu rd e x srcs) = some (fun _ => true, fun _ => true) := by
    intro rd e x srcs
    unfold RV64.Lower.alu
    split
    · rw [hw]; simp [postList, postOp, isSys, RV64.Lower.next, vok]
    · rw [hwo]; simp [postList, postOp, isSys, RV64.Lower.next, vok]
  cases i <;> simp [RV64.Lower.lower] at hl <;> subst hl
  all_goals first
    | exact hal _ _ _ _
    | (simp [postList, postOp, isSys, RV64.Lower.next, vok_all, cok_all, hw]; done)
    | (split <;> simp [postList, postOp, isSys, RV64.Lower.next, vok_all]; done)

/-- Two RV64 states equal but for memory in `Z`. -/
abbrev AgZ (Z : Word → Prop) (s t : State) : Prop :=
  MAgree (fun _ => true) (fun _ => true) Z (RV64.Lower.view s) (RV64.Lower.view t)

theorem runAt_ok {i : Instr} {ops : List RV64.Lower.Op} {s s' : State}
    (hl : RV64.Lower.lower i = some ops) (he : exec i s = some s') :
    (L.runAt i ops s).1 = .ok (RV64.Lower.view s') := by
  show (MOp.run RV64.Lower.sem ops (RV64.Lower.view s)).1 = _
  rw [RV64.Lower.lower_run i ops s hl, RV64.Lower.outcome_some he]
  rfl

/-- **Step congruence modulo `Z`**: a step under a permission whose readable bytes miss `Z`,
    from a state equal to another but for memory in `Z`, is matched by a step of the other, the
    results again equal but for memory in `Z`. -/
theorem step_congrZ {c : Code} {P : Perm} {Z : Word → Prop} (hP : ∀ x, P.readable x → ¬ Z x)
    {s s' t : State} (st : Step c P s s') (hne : c.instr s.pc ≠ some .ecall) (ag : AgZ Z s t) :
    ∃ t', Step c P t t' ∧ AgZ Z s' t' := by
  cases st with
  | sys _ hi _ _ => exact absurd hi hne
  | exec hx hi hok he =>
    rename_i i
    obtain ⟨ops, hl⟩ := lower_some i
    have hie : i ≠ .ecall := fun e => hne (e ▸ hi)
    have hp := post_all i ops hl hie
    have hr := runAt_ok hl he
    have hacc := (L.lower_access_ok P hl hr).mp hok
    have miss : ∀ e ∈ (L.runAt i ops s).2, MissesRd Z e := by
      intro e he'
      have := hacc e he'
      cases e with
      | rd a n => intro j hj; exact hP _ (this j hj)
      | wr => trivial
    obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
      Lowered.exec_congr L (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _) hl hp ag miss
    · exact absurd he (by rw [show exec i s = L.exec i s from rfl, h.1]; simp)
    · have e1 : s1 = s' := by
        have : L.exec i s = exec i s := rfl
        rw [this, he] at hs1; cases hs1; rfl
      subst e1
      have hpc' : t.pc = s.pc := ag.pc.symm
      have hxt : t.exit = none := by
        have := ag.aux
        simp only [RV64.Lower.view, Prod.mk.injEq] at this
        rw [← this.2.2]; exact hx
      have hrt := runAt_ok hl (show exec i t = some t1 from ht1)
      have hokt : InstrOk P i t := (Lowered.instrOk_congr L P hl ev hr hrt).mp hok
      exact ⟨t1, .exec hxt (hpc' ▸ hi) hokt ht1, ag1⟩

theorem agz_pc {Z : Word → Prop} {s t : State} (ag : AgZ Z s t) : s.pc = t.pc := MAgree.pc ag

theorem agz_exit {Z : Word → Prop} {s t : State} (ag : AgZ Z s t) : s.exit = t.exit := by
  have := ag.aux
  simp only [RV64.Lower.view, Prod.mk.injEq] at this
  exact this.2.2

theorem agz_inDom {Z : Word → Prop} {D : Dom} {s t : State} (ag : AgZ Z s t) :
    inDom D s ↔ inDom D t := by
  unfold inDom; rw [agz_pc ag, agz_exit ag]

/-- **Run congruence modulo `Z`**: along a run whose steps are permitted by `P` (a typed `Exec`
    from its start), a state equal but for memory in `Z` runs to a state equal to the end but for
    memory in `Z`. -/
theorem run_congrZ {c : Code} {P : Perm} {Z : Word → Prop} {D : Dom} {Q : State → Prop}
    (hP : ∀ x, P.readable x → ¬ Z x) (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {s s' : State} (run : Core.Run (stepOf c) (inDom D) s s')
    (h : Core.Exec (Step c P) (inDom D) Q s) {t : State} (ag : AgZ Z s t) :
    ∃ t', Core.Run (stepOf c) (inDom D) t t' ∧ AgZ Z s' t' := by
  induction run generalizing t with
  | done hn => exact ⟨t, .done fun ht => hn ((agz_inDom ag).mpr ht), ag⟩
  | @step u u1 _ hin st _ ih =>
    unfold Core.Exec at h
    cases h with
    | done hq => exact absurd hin hq.1
    | step _ hex hall =>
      obtain ⟨_, h1⟩ := hex
      have stP : Step c P u u1 := Step.restrict h1 st
      obtain ⟨t1, st1, ag1⟩ := step_congrZ hP stP (hne u hin) ag
      obtain ⟨t', run', ag'⟩ := ih (hall u1 stP) ag1
      exact ⟨t', .step ((agz_inDom ag).mp hin) (st1.mono (Shared.Perm.le_top P)) run', ag'⟩

/-! ## Regions -/

theorem regionChecks_meetsR {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {add sh : List Typed.Fn}
    (hc : regionChecks cL cR fL fR X add sh = true) (T : Typed.TokEnv) :
    Typed.Meets cR (regionDR fR add) fR.entry T fR.sig := by
  simp only [regionChecks, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, hP⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hm : (fR.entry, fR.sig, regionDR fR add) ∈ Typed.Prog.env [] (add ++ [fR]) := by
    rw [env_append]; exact List.mem_cons_self ..
  exact Typed.Prog.check_sound_closed (T := T) hP _ hm

theorem regionChecks_preR {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {add sh : List Typed.Fn}
    (hc : regionChecks cL cR fL fR X add sh = true) {T : Typed.TokEnv}
    {a : Typed.Val × Typed.TokFp} {l : State} (h : fL.sig.Pre T a.1 a.2 l) :
    fR.sig.Pre T a.1 a.2 l := by
  simp only [regionChecks, Bool.and_eq_true] at hc
  obtain ⟨⟨_, hw⟩, hmf⟩ := hc
  exact Typed.Sig.pre_of_regs hmf (sigWeaker_sound hw h l.pc) fun _ => rfl

/-- At a region entry fitting the table (every register agreeing, `ra` one of the known return
    addresses), the candidate's entry facts. -/
theorem entryR_of_fits {C : CtxCert} {rets : List Word} {N : Nat} {fL fR : Typed.Fn} {X : Cert}
    {add sh : List Typed.Fn} (hf : regionFitsC C N fL fR X add sh = true) {l : State}
    (kv : KHolds ((C.toCtx rets).kv l.pc) (RV64.Lower.view l) ∧
      Replace.KIn ((C.toCtx rets).kvIn l.pc) (RV64.Lower.view l))
    (hpc : l.pc = fL.entry) (hx : l.exit = none) (hsp : aligned (l.reg 2) 16) :
    Entry (regionDR fR add) fR.entry l := by
  simp only [regionFitsC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, heR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hne⟩, hras⟩ := hf
  have hmem := C.ra_of_pt kv hpc (by simpa using hne)
  have hra := List.all_eq_true.mp hras _ hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hra
  exact ⟨hpc.trans heR.symm, hx, hra.1.1.1.2, hra.1.1.2, hsp⟩

/-- Agreement on `V`, `F` with no zone, then equality but for memory in `Z`. -/
theorem MAgree.trans_agz {V : RV64.Lower.Reg → Bool} {F : FlagBit → Bool} {Z : Word → Prop}
    {a b c : State} (h1 : MAgree V F (fun _ => False) (RV64.Lower.view a) (RV64.Lower.view b))
    (h2 : AgZ Z b c) : MAgree V F Z (RV64.Lower.view a) (RV64.Lower.view c) :=
  ⟨fun r hr => (h1.reg r hr).trans (h2.reg r rfl), fun f hf => (h1.flag f hf).trans (h2.flag f rfl),
    fun x hx => (h1.mem x id).trans (h2.mem x hx), h1.pc.trans h2.pc, h1.aux.trans h2.aux⟩

end NoCompiler.Rel.ReplaceCongrRV64
