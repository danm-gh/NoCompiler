import NoCompiler.Rel.ReplaceCtxRV64
import NoCompiler.Rel.TypedInv

/-!
The RV64 context certificate with a left-side invariant `J` (docs/rel/replacement.md §5): the
shared code may return to its caller (`ret`) and move `sp`, which the plain table
(`ReplaceCtxRV64.ctxOk`) cannot justify by itself. What the table cannot see comes from `J`, an
invariant of the original program's runs, here the typed one (`Typed.Fn.PtInv`, from the typed
soundness proof).

- `ctxOkT out rets`: the rows of `ctxOk`, without the `sp` restriction, plus `ret` rows at the pcs
  `rets` (successor: the caller, outside both programs, where the registers `out` agree).
- `relSimT`: a `Core.RelSim` for `InvT J` (the known `ra` values, `J`, agreement, valid point),
  from `ctxOkT`, `J` preserved by shared steps, `ret` leaving both programs, and the regions.
-/
namespace NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler NoCompiler.Rel NoCompiler.Rel.AgreeRV64

variable (C : CtxCert)

/-- A shared row, with `ret` at the pcs `rets`. -/
def rowOkT (out : Reg → Bool) (rets : List Word) (cL cR : Code) (p : Word) : Bool :=
  C.domL.mem p && C.domR.mem p &&
  match cL.instr p, cR.instr p with
  | some i, some j =>
    i == j && i != .ecall && readsOk (C.agr p) i &&
    match succs p i with
    | some qs => qs.all fun q => okPt C q && sub (C.agr q) (after (C.agr p) i) && raOk C p i q
    | none => i == .jalr 0 1 0 && rets.contains p && sub out (after (C.agr p) i)
  | _, _ => false

/-- **The context check with returns.** -/
def ctxOkT (out : Reg → Bool) (rets : List Word) (cL cR : Code) : Bool :=
  C.pcs.all (rowOkT C out rets cL cR)

/-- The known `ra` values. -/
def GR (l : State) : Prop := l.exit = none → ∀ v, C.ra l.pc = some v → l.reg 1 = v

/-- The relation at compared points, with the left invariant `J`. -/
def InvT (J : State → Prop) (l r : State) : Prop :=
  GR C l ∧ J l ∧ Agree (C.agr l.pc) l r ∧ (l.exit = none → okPt C l.pc = true)

theorem GR_step {p : Word} {i : Instr} {l l' : State} (g : GR C l) (hp : l.pc = p)
    (hx : exec i l = some l') (hra : raOk C p i l'.pc = true) (live : l.exit = none) :
    GR C l' := by
  intro _ v hv
  unfold raOk at hra
  rw [hv] at hra
  cases i with
  | jal rd off =>
    simp only at hra
    by_cases e : rd = 1
    · subst e
      simp only [beq_self_eq_true, ite_true, beq_iff_eq] at hra
      rw [exec_jal_ra hx, hp, hra]
    · have hne : (rd == 1) = false := by simpa using e
      simp only [hne, Bool.false_eq_true, ite_false, beq_iff_eq] at hra
      have hd : dest (.jal rd off) ≠ some 1 := by simp [dest, e]
      rw [exec_reg hx hd]
      exact g live v (hp ▸ hra)
  | _ =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hra
    rw [exec_reg hx hra.1]
    exact g live v (hp ▸ hra.2)

variable {C} {cL cR : Code} {out : Reg → Bool} {rets : List Word} {J : State → Prop}

/-- **Soundness of the context check with returns.** -/
theorem relSimT (hok : ctxOkT C out rets cL cR = true)
    (hout : ∀ q, ¬ C.domL.mem q → sub (C.agr q) out = true ∧ C.ra q = none)
    (hJ : ∀ l l', J l → l.pc ∈ C.pcs → l.exit = none → stepOf cL l l' → J l')
    (hret : ∀ l l', J l → l.pc ∈ C.pcs → cL.instr l.pc = some (.jalr 0 1 0) → l.pc ∈ rets →
      l.exit = none → stepOf cL l l' → ¬ C.domL.mem l'.pc ∧ ¬ C.domR.mem l'.pc)
    (hreg : ∀ l r, InvT C J l r → l.pc ∉ C.pcs → C.entry l.pc = true → inDom C.domL l →
      ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inDom C.domL u) ∧ (∀ u, DR u → inDom C.domR u) ∧
        ∀ l', Core.Run (stepOf cL) DL l l' → ∃ r', Core.Run (stepOf cR) DR r r' ∧ InvT C J l' r') :
    Core.RelSim (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR) (InvT C J) (InvT C J) where
  dom := by
    rintro l r ⟨_, _, ag, ok⟩
    simp only [inDom]
    rw [← ag.pc, ← ag.exit]
    by_cases hx : l.exit = none
    · have ok := ok hx
      simp only [okPt, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at ok
      rw [ok.2]
    · exact ⟨fun h => absurd h.2 hx, fun h => absurd h.2 hx⟩
  final := fun _ _ h _ => h
  seg := by
    intro l r inv hin
    obtain ⟨g, j, ag, ok0⟩ := inv
    have ok := ok0 hin.2
    by_cases hp : l.pc ∈ C.pcs
    · have row := List.all_eq_true.mp hok _ hp
      have hp0 := hp
      generalize hpp : l.pc = p at row hp ag ok g
      have hpr : r.pc = p := by rw [← hpp]; exact ag.pc.symm
      simp only [rowOkT, Bool.and_eq_true] at row
      obtain ⟨⟨_, hdR⟩, row⟩ := row
      split at row
      · next i j' hci hcj =>
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at row
        obtain ⟨⟨⟨eij, ne⟩, rd⟩, row⟩ := row
        subst eij
        -- the one-step segment, common to both kinds of row
        suffices key : ∀ l', stepOf cL l l' → ∀ t', Agree (after (C.agr p) i) l' t' →
            InvT C J l' t' by
          refine ⟨(· = l), fun u => u = r ∧ ¬ stepOf cR r r, rfl,
            fun u e => e ▸ hin, fun u ⟨e, _⟩ => ?_, fun l' run => ?_⟩
          · subst e
            exact ⟨by rw [hpr]; exact hdR, by rw [← ag.exit]; exact hin.2⟩
          · have hs1 := (Core.Run.single run).1
            obtain ⟨t', hsR, ag', uniq⟩ := step_agree ag (hpp ▸ hci) (hpr ▸ hcj) rd ne hs1
            refine ⟨t', ?_, key l' hs1 t' ag'⟩
            by_cases hself : stepOf cR r r
            · have : t' = r := (uniq r hself).symm
              subst this
              exact .done (fun h => h.2 hself)
            · refine .step ⟨rfl, hself⟩ hsR (.done ?_)
              rintro ⟨e, _⟩
              subst e
              exact hself hsR
        intro l' hs1 t' ag'
        have hx := exec_of_step (hpp ▸ hci) ne hs1
        have j' := hJ l l' j hp0 hin.2 hs1
        split at row
        · next qs hs =>
          have hq : l'.pc ∈ qs := exec_succ hx qs (hpp ▸ hs)
          have chk := List.all_eq_true.mp row _ hq
          simp only [Bool.and_eq_true] at chk
          obtain ⟨⟨okq, subq⟩, raq⟩ := chk
          exact ⟨GR_step C g hpp hx raq hin.2, j', ag'.mono (sub_sound subq), fun _ => okq⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at row
          obtain ⟨⟨hi0, hr⟩, subo⟩ := row
          subst hi0
          obtain ⟨nL, nR⟩ := hret l l' j hp0 (hpp ▸ hci) (hpp ▸ hr) hin.2 hs1
          obtain ⟨so, rn⟩ := hout _ nL
          refine ⟨fun _ v hv => (by rw [rn] at hv; cases hv), j',
            ag'.mono fun x hx => sub_sound subo x (sub_sound so x hx), fun _ => ?_⟩
          simp [okPt, nL, nR]
      · cases row
    · have hent : C.entry l.pc = true := by
        simp only [okPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.contains_iff_mem] at ok
        rcases ok.1 with (h | h) | h
        · exact absurd h hp
        · exact h
        · simp [hin.1] at h
      exact hreg l r ⟨g, j, ag, ok0⟩ hp hent hin

/-! ## Helpers -/

theorem pcs_dom (hok : ctxOkT C out rets cL cR = true) : ∀ p ∈ C.pcs, C.domL.mem p := by
  intro p hp
  have row := List.all_eq_true.mp hok _ hp
  simp only [rowOkT, Bool.and_eq_true, decide_eq_true_eq] at row
  exact row.1.1

theorem domSubB_sub {e : Word} {n : Nat} {D : Dom} (h : domSubB e n D = true) :
    Shared.Dom.sub [(e, n)] D := by
  intro x hm
  have hk : (x - e).toNat < n := by simpa [Shared.Dom.mem] using hm
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rwa [show e + (x - e) = x by bv_omega] at this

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

/-! ## The typed original: `J` from the typed invariant of `main` -/

/-! ## Unchanged code: the same run on both sides -/

/-- The bytes of `[(e, n)]` hold the same instruction in both images, never ECALL. -/
def sameCodeB (cL cR : Code) (e : Word) (n : Nat) : Bool :=
  (List.range n).all fun j =>
    cL.instr (e + BitVec.ofNat 64 j) == cR.instr (e + BitVec.ofNat 64 j) &&
      cL.instr (e + BitVec.ofNat 64 j) != some .ecall

theorem sameCode_sound {cL cR : Code} {e : Word} {n : Nat} (h : sameCodeB cL cR e n = true) :
    ∀ p, Shared.Dom.mem [(e, n)] p → cL.instr p = cR.instr p ∧ cL.instr p ≠ some .ecall := by
  intro p hm
  have hk : (p - e).toNat < n := by simpa [Shared.Dom.mem] using hm
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, BitVec.ofNat_toNat,
    BitVec.setWidth_eq] at this
  rwa [show e + (p - e) = p by bv_omega] at this

/-- **The same code runs the same**: in a domain where both images hold the same instructions
    (no ECALL), every left run has a right run from an agreeing state, ending agreeing. -/
theorem sameRun {cL cR : Code} {D : Dom}
    (hs : ∀ p, D.mem p → cL.instr p = cR.instr p ∧ cL.instr p ≠ some .ecall) :
    ∀ {l l'}, Core.Run (stepOf cL) (inDom D) l l' → ∀ r, Agree (fun _ => true) l r →
      ∃ r', Core.Run (stepOf cR) (inDom D) r r' ∧ Agree (fun _ => true) l' r' := by
  intro l l' run
  induction run with
  | done hn =>
    intro r ag
    refine ⟨r, .done fun h => hn ?_, ag⟩
    rw [inDom, ag.pc, ag.exit]; exact h
  | step hin st _ ih =>
    intro r ag
    obtain ⟨i, hi, _, _⟩ := st.instrOk
    obtain ⟨heq, hne⟩ := hs _ hin.1
    have ne : i ≠ .ecall := fun e => hne (e ▸ hi)
    have hiR : cR.instr r.pc = some i := by rw [← ag.pc, ← heq, hi]
    obtain ⟨t, hsR, ag', -⟩ := step_agree ag hi hiR (by simp [readsOk]) ne st
    obtain ⟨r', hr', ag''⟩ := ih t (ag'.mono fun x _ => by unfold after add; cases dest i <;> simp)
    exact ⟨r', .step (by rw [inDom, ← ag.pc, ← ag.exit]; exact hin) hsR hr', ag''⟩

/-! ## The typed original: `J` from the typed invariant of `main` -/

section Typed
variable (C) (cL cR) (rs : List (Typed.Fn × Typed.Fn × Cert)) (hs : List Typed.Fn)

/-- The callee judgment for `main`'s calls: verified on the domain of one of the regions `rs`
    or of one of the unchanged callees `hs`, a region entry of the table. -/
def KT : Typed.CalleeJ := fun Dg e sp =>
  VerifiedImg cL Dg e sp ∧
    ((∃ x ∈ rs, x.1.entry = e ∧ Dg = [(x.1.entry, 4 * x.1.size)]) ∨
      (∃ h ∈ hs, h.entry = e ∧ Dg = [(h.entry, 4 * h.size)])) ∧
    C.entry e = true

/-- A call of `main` in progress: at a callee's entry, every return of the callee is `N`. -/
def Pending (N : State → Prop) (l : State) : Prop :=
  ∃ (α : Type) (sp : Spec α) (a : α) (Dg : Dom) (e : Word), KT C cL rs hs Dg e sp ∧ Entry Dg e l ∧
    sp.pre a l ∧
    ∀ s', sp.Done a l s' → (∀ x, ¬ (sp.perm a l).writable x → s'.mem x = l.mem x) → N s'

/-- `main` at a point (its typed invariant) or finished. -/
def NT (fM : Typed.Fn) (T : Typed.TokEnv) (a : Typed.Val × Typed.TokFp) (s0 : State)
    (l : State) : Prop :=
  fM.Finished T C.domL a s0 l ∨ fM.PtInv T a s0 l

/-- **The left invariant**: `main` at a point, finished, or in a call. -/
def JT (fM : Typed.Fn) (T : Typed.TokEnv) (a : Typed.Val × Typed.TokFp) (s0 : State)
    (l : State) : Prop :=
  NT C fM T a s0 l ∨ Pending C cL rs hs (NT C fM T a s0) l

/-- An unchanged callee: checked (any signature, no calls), the same code on both sides inside
    both domains, a table entry where every register agrees, returning to a valid point. -/
def sameFits (h : Typed.Fn) : Bool :=
  h.check cL && h.callees.isEmpty && !h.sig.isPartial && C.entry h.entry && decide (0 < h.size) &&
  domSubB h.entry (4 * h.size) C.domL && domSubB h.entry (4 * h.size) C.domR &&
  sameCodeB cL cR h.entry (4 * h.size) && sub (fun _ => true) (C.agr h.entry) &&
  match C.ra h.entry with
  | some v => okPt C v && C.ra v == none
  | none => false

/-- The span of `main`'s code a callee on `[(e, n)]` must avoid. -/
def awayB (fM : Typed.Fn) (g : Typed.Sig) (e : Word) (n : Nat) : Bool :=
  (List.range (fM.callSpan g)).all fun j => !decide (Shared.Dom.mem [(e, n)] (fM.pcOf j))

/-- **The Bool check of the typed original** (`main` calling the regions `rs` and the unchanged
    callees `hs`):
- `main` checked, not partial, its points all shared (`pcs`), no shared pc a callee entry;
- each `ret` pc a point where `ra` holds its entry value (`keepsAt`);
- each callee a region of `rs` or an unchanged callee of `hs`, same signature, away from `main`;
- each region's checks and fit (`regionChecks`, `regionFits`); each unchanged callee's `sameFits`;
- `main`'s entry a valid point with no known `ra`. -/
def mainOk (fM : Typed.Fn) (rets : List Word) : Bool :=
  fM.check cL && !fM.sig.isPartial && decide (fM.size ≤ 2 ^ 62) &&
  (List.range fM.size).all (fun k => C.pcs.contains (fM.pcOf k)) &&
  C.pcs.all (fun p => !C.entry p) &&
  rets.all (fun p => (List.range fM.size).any fun k => fM.pcOf k == p && fM.keepsAt k 1) &&
  fM.callees.all (fun p => decide (aligned p.1 4) && C.entry p.1 &&
    ((rs.any fun x => x.1.entry == p.1 && x.1.sig == p.2 &&
        awayB fM p.2 x.1.entry (4 * x.1.size)) ||
      (hs.any fun h => h.entry == p.1 && h.sig == p.2 && awayB fM p.2 h.entry (4 * h.size)))) &&
  rs.all (fun x => regionChecks cL cR x.1 x.2.1 x.2.2 && regionFits C x.1 x.2.1 x.2.2) &&
  hs.all (sameFits C cL cR) &&
  okPt C fM.entry && C.ra fM.entry == none

variable {C cL cR rs hs}
variable {fM : Typed.Fn} {T : Typed.TokEnv}

structure MainFacts (C : CtxCert) (cL cR : Code) (rs : List (Typed.Fn × Typed.Fn × Cert))
    (hs : List Typed.Fn) (fM : Typed.Fn) (rets : List Word) : Prop where
  chk : fM.check cL = true
  np : fM.sig.isPartial = false
  size : fM.size ≤ 2 ^ 62
  pts : ∀ k < fM.size, fM.pcOf k ∈ C.pcs
  noEnt : ∀ p ∈ C.pcs, C.entry p = false
  rets : ∀ p ∈ rets, ∃ k < fM.size, fM.pcOf k = p ∧ fM.keepsAt k 1 = true
  calls : ∀ p ∈ fM.callees, aligned p.1 4 ∧ C.entry p.1 = true ∧
    ((∃ x ∈ rs, x.1.entry = p.1 ∧ x.1.sig = p.2 ∧ awayB fM p.2 x.1.entry (4 * x.1.size) = true) ∨
      (∃ h ∈ hs, h.entry = p.1 ∧ h.sig = p.2 ∧ awayB fM p.2 h.entry (4 * h.size) = true))
  regs : ∀ x ∈ rs, regionChecks cL cR x.1 x.2.1 x.2.2 = true ∧ regionFits C x.1 x.2.1 x.2.2 = true
  sames : ∀ h ∈ hs, sameFits C cL cR h = true
  okE : okPt C fM.entry = true
  raE : C.ra fM.entry = none

theorem mainFacts {rets : List Word} (h : mainOk C cL cR rs hs fM rets = true) :
    MainFacts C cL cR rs hs fM rets := by
  simp only [mainOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hp⟩, hs⟩, hpts⟩, hne⟩, hrets⟩, hcalls⟩, hregs⟩, hsame⟩, hok⟩, hra⟩ := h
  refine ⟨hc, hp, hs, hpts, fun p hp => by simpa using hne p hp, ?_, ?_, hregs, hsame, hok, hra⟩
  · intro p hp
    obtain ⟨k, hk, e, hkk⟩ := hrets p hp
    exact ⟨k, hk, e, hkk⟩
  · intro p hp
    obtain ⟨⟨hal, hent⟩, hx⟩ := hcalls p hp
    refine ⟨hal, hent, ?_⟩
    rcases hx with ⟨x, hx, ⟨hxe, hxs⟩, hsp⟩ | ⟨g, hg, ⟨hge, hgs⟩, hsp⟩
    · exact .inl ⟨x, hx, hxe, hxs, hsp⟩
    · exact .inr ⟨g, hg, hge, hgs, hsp⟩

theorem away_sound {g : Typed.Sig} {e : Word} {n : Nat} (h : awayB fM g e n = true) :
    ∀ j < fM.callSpan g, ¬ Shared.Dom.mem [(e, n)] (fM.pcOf j) := by
  intro j hj
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hj)
  simpa using this

/-- The callee hypothesis of `Fn.pt_sound` (and of `Fn.check_sound`) from the facts. -/
theorem callsT (mf : MainFacts C cL cR rs hs fM rets) :
    ∀ p ∈ fM.callees, aligned p.1 4 ∧ ∃ Dg, KT C cL rs hs Dg p.1 (p.2.spec T) ∧
      Dg.sub C.domL ∧ ∀ j < fM.callSpan p.2, ¬ Dg.mem (fM.pcOf j) := by
  intro p hp
  obtain ⟨hal, hent, hx⟩ := mf.calls p hp
  rcases hx with ⟨x, hx, hxe, hxs, hsp⟩ | ⟨g, hg, hge, hgs, hsp⟩
  · obtain ⟨hc, hf⟩ := mf.regs x hx
    simp only [regionChecks, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcL, -⟩, hnL⟩, -⟩, hpL⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
    have hmeets := Typed.Fn.check_sound_leaf x.1 cL T hcL hnL hpL
    simp only [regionFits, Bool.and_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hsubL⟩, -⟩, -⟩, -⟩ := hf
    refine ⟨hal, _, ⟨?_, .inl ⟨x, hx, hxe, rfl⟩, hent⟩, domSubB_sub hsubL, away_sound hsp⟩
    rw [← hxe, ← hxs]
    exact hmeets
  · have hf := mf.sames g hg
    simp only [sameFits, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcL, hnL⟩, hpL⟩, -⟩, -⟩, hsubL⟩, -⟩, -⟩, -⟩, -⟩ := hf
    have hmeets := Typed.Fn.check_sound_leaf g cL T hcL hnL hpL
    refine ⟨hal, _, ⟨?_, .inr ⟨g, hg, hge, rfl⟩, hent⟩, domSubB_sub hsubL, away_sound hsp⟩
    rw [← hge, ← hgs]
    exact hmeets

/-- **The shared code, regions and unchanged callees of a typed original, as a `Core.RelSim`.** -/
theorem wholeSim (hok : ctxOkT C out rets cL cR = true)
    (hout : ∀ q, ¬ C.domL.mem q → sub (C.agr q) out = true ∧ C.ra q = none)
    (hm : mainOk C cL cR rs hs fM rets = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry C.domL fM.entry s0)
    (hR0 : ¬ C.domR.mem (s0.reg 1)) (hpre : (fM.sig.spec T).pre a s0) :
    Core.RelSim (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C (JT C cL rs hs fM T a s0)) (InvT C (JT C cL rs hs fM T a s0)) := by
  have mf := mainFacts hm
  have hDf : ∀ k < fM.size, C.domL.mem (fM.pcOf k) := fun k hk => pcs_dom hok _ (mf.pts k hk)
  have pt := fM.pt_sound cL T mf.chk hDf (KT C cL rs hs) (callsT mf) he hpre
  have notFin : ∀ l, C.domL.mem l.pc → l.exit = none → ¬ fM.Finished T C.domL a s0 l :=
    fun l hd hx ⟨hf, _⟩ => by rcases hf with h | h; exact h hd; exact h hx
  have notPend : ∀ {N} l, l.pc ∈ C.pcs → ¬ Pending C cL rs hs N l := by
    rintro N l hp ⟨_, _, _, _, e, ⟨_, _, hce⟩, hE, _⟩
    have := mf.noEnt _ hp
    rw [hE.pc, hce] at this
    cases this
  refine relSimT hok hout ?_ ?_ ?_
  · -- `J` along shared steps: `main`'s typed invariant (`Fn.pt_sound`)
    intro l l' j hp hx st
    have hd := pcs_dom hok _ hp
    rcases j with (hfin | hpt) | hpe
    · exact absurd hfin (notFin l hd hx)
    · rcases pt.2 l hpt with hfin | nx
      · exact absurd hfin (notFin l hd hx)
      · cases nx with
        | exec _ _ hi _ hs hN =>
          cases st with
          | exec _ hi' _ hx' =>
            rw [hi] at hi'; cases hi'; rw [hs] at hx'; cases hx'; exact .inl hN
          | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hs; cases hs
        | sys _ _ hi _ _ hN =>
          cases st with
          | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx'; cases hx'
          | sys _ hi' _ hS => exact .inl (hN _ hS)
        | call a1 _ _ hi _ _ hs hK hE hpre1 _ _ hcont =>
          cases st with
          | exec _ hi' _ hx' =>
            rw [hi] at hi'; cases hi'; rw [hs] at hx'; cases hx'
            exact .inr ⟨_, _, a1, _, _, hK, hE, hpre1, hcont⟩
          | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hs; cases hs
    · exact absurd hpe (notPend l hp)
  · -- `ret` leaves both programs: `ra` holds the entry `ra` (`keepsAt`)
    intro l l' j hp hi hr hx st
    have hd := pcs_dom hok _ hp
    rcases j with (hfin | hpt) | hpe
    · exact absurd hfin (notFin l hd hx)
    · obtain ⟨k, hk, hpk, hkk⟩ := mf.rets _ hr
      have hst := by
        have h := mf.chk
        unfold Typed.Fn.check at h
        simp only [Bool.and_eq_true] at h
        exact Typed.Fn.structOk_spec h.1.1
      have hra : l.reg 1 = s0.reg 1 := hpt.reg_eq hst hpk.symm hk mf.size hkk
      have hl' := exec_ret (exec_of_step hi (by decide) st) (by rw [hra]; exact he.retAligned)
      rw [hl', hra]
      exact ⟨he.ret, hR0⟩
    · exact absurd hpe (notPend l hp)
  · -- callee entries: a pending call of `main`; a region's segment (`regionSegD`) or the same
    -- run of an unchanged callee (`sameRun`); the callee's typed run gives `main`'s invariant
    -- after the return
    rintro l r ⟨g, j, ag, okp⟩ hp hent hin
    rcases j with (hfin | ⟨k, _, _, _, _, hk, hpc, _⟩) |
      ⟨α, sp, a', Dg, e, ⟨hV, hwhich, _⟩, hE, hpre', hcont⟩
    · exact absurd hfin (notFin l hin.1 hin.2)
    · exact absurd (hpc ▸ mf.pts k hk) hp
    · have back : ∀ l', Core.Run (stepOf cL) (inDom Dg) l l' → JT C cL rs hs fM T a s0 l' ∧
          (l'.exit = none → l'.pc = l.reg 1) := by
        intro l' run
        have fr := Core.Exec.run_all (step' := stepOf cL) (fun _ _ _ _ h => h)
          (exec_top (hV.frame a' l hE hpre')) l' run
        refine ⟨.inl (hcont l' fr.1 fr.2), fun hx => ?_⟩
        rcases fr.1 with ⟨_, hpc', _⟩ | ⟨hne, _⟩
        · exact hpc'
        · exact absurd hx hne
      rcases hwhich with ⟨x, hx, hxe, hDg⟩ | ⟨h, hh, hhe, hDg⟩
      · subst hDg
        have hpc : l.pc = x.1.entry := hE.pc.trans hxe.symm
        obtain ⟨hc, hf⟩ := mf.regs x hx
        have inv0 : Inv C l r := ⟨fun hx => ⟨hE.sp, g hx⟩, ag, okp⟩
        obtain ⟨DR, hl, hsubL, hsubR, hrun⟩ := regionSegD T hc (ht x hx) hf inv0 hpc hin
        refine ⟨_, DR, hl, hsubL, hsubR, fun l' run => ?_⟩
        obtain ⟨r', hr', g', ag', ok'⟩ := hrun l' run
        exact ⟨r', hr', fun hx => (g' hx).2, (back l' run).1, ag', ok'⟩
      · subst hDg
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
        have hral : l.reg 1 = v := g hin.2 v (by rw [hpc]; exact hv0)
        have agall : Agree (fun _ => true) l r :=
          ag.mono fun x _ => hpc ▸ sub_sound hall x rfl
        refine ⟨inDom [(h.entry, 4 * h.size)], inDom [(h.entry, 4 * h.size)],
          ⟨?_, hin.2⟩, domSub_sound hsubL, domSub_sound hsubR, fun l' run => ?_⟩
        · rw [hpc]; simp [Shared.Dom.mem]; omega
        obtain ⟨r', hr', ag'⟩ := sameRun (sameCode_sound hsame) run r agall
        obtain ⟨hJ', hpc'⟩ := back l' run
        refine ⟨r', hr', fun hx v' hv' => ?_, hJ', ag'.mono fun _ _ => rfl, fun hx => ?_⟩
        · rw [hpc' hx, hral, hvra] at hv'; cases hv'
        · rw [hpc' hx, hral]; exact hvok

/-- **Whole-program total refinement from certificates**, the original's totality from `main`'s
    typed certificate (`Fn.check_sound`, the callees' `Fn.check_sound_leaf`). -/
theorem wholeRefine (hok : ctxOkT C out rets cL cR = true)
    (hout : ∀ q, ¬ C.domL.mem q → sub (C.agr q) out = true ∧ C.ra q = none)
    (hm : mainOk C cL cR rs hs fM rets = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hdet : Core.Det (stepOf cR) (inDom C.domR))
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry C.domL fM.entry s0)
    (hR0 : ¬ C.domR.mem (s0.reg 1)) (hpre : (fM.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C (JT C cL rs hs fM T a s0)) s0 s0 := by
  have mf := mainFacts hm
  have hDf : ∀ k < fM.size, C.domL.mem (fM.pcOf k) := fun k hk => pcs_dom hok _ (mf.pts k hk)
  have pt := fM.pt_sound cL T mf.chk hDf (KT C cL rs hs) (callsT mf) he hpre
  have hmeets : Typed.Meets cL C.domL fM.entry T fM.sig :=
    fM.check_sound cL T mf.chk mf.np hDf fun p hp =>
      let ⟨hal, Dg, ⟨hV, _⟩, hs, hsp⟩ := callsT (T := T) mf p hp
      ⟨hal, Dg, hV, hs, hsp⟩
  refine (wholeSim hok hout hm ht he hR0 hpre).totalRefine hdet
    ⟨fun _ v hv => ?_, .inl (.inr pt.1), ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
      fun _ => he.pc ▸ mf.okE⟩
    ((exec_top (hmeets a s0 he hpre)).mono fun _ _ => trivial)
  rw [he.pc, mf.raE] at hv
  cases hv

end Typed

end NoCompiler.Rel.ReplaceCtxRV64
