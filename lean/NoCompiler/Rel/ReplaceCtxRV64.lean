import NoCompiler.Rel.ReplaceAgreeRV64
import NoCompiler.Rel.ReplaceAdapter

/-!
The RV64 context certificate of a whole-program replacement (docs/rel/replacement.md §5, §11):
the shared code between replaced regions, checked once by a Bool table (`ctxOk`, kernel
`decide`), sound as a `Core.RelSim` (`relSim`). It is the interim RV64 form of `Rel.ReplaceCtx`
(the ISA-generic check over `IsaLowering`), on the RV64 congruence `AgreeRV64.step_agree`.

The table (`CtxCert`), per compared pc `p`:
- `agr p`: the registers the two states agree on (pc, memory, trace and exit always agree);
- `ra p`: the value of `ra` on the left, when known (`ra = p₀ + 4` after `jal ra` at `p₀`):
  what a region entry needs (its return address);
- region entries `entry`, the two programs' domains.

`rowOk p` checks the shared instruction at `p`:
- the same instruction in both images, not ECALL, no write to `sp`, reading only `agr p`;
- every static successor (no indirect jump) is a valid point;
- the successor's `agr` is covered and its `ra` is justified.

The left-side invariant `G` (an aligned `sp`, `ra` as the table says) is what the regions'
entry conditions need; shared code preserves it by the table.
-/
namespace NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler NoCompiler.Rel NoCompiler.Rel.AgreeRV64

structure CtxCert where
  /-- The compared (shared) pcs. -/
  pcs : List Word
  agr : Word → Reg → Bool
  ra : Word → Option Word
  entry : Word → Bool
  domL : Dom
  domR : Dom

variable (C : CtxCert)

/-- A valid point: covered, a region entry, or outside the left program; the domains agree. -/
def okPt (q : Word) : Bool :=
  (C.pcs.contains q || C.entry q || !C.domL.mem q) && (C.domL.mem q == C.domR.mem q)

/-- `ra` at the successor `q` of `i` at `p` is justified. -/
def raOk (p : Word) (i : Instr) (q : Word) : Bool :=
  match C.ra q with
  | none => true
  | some v =>
    match i with
    | .jal rd _ => if rd == 1 then v == p + 4 else C.ra p == some v
    | _ => dest i != some 1 && C.ra p == some v

def rowOk (cL cR : Code) (p : Word) : Bool :=
  C.domL.mem p && C.domR.mem p &&
  match cL.instr p, cR.instr p with
  | some i, some j =>
    i == j && i != .ecall && dest i != some 2 && readsOk (C.agr p) i &&
    match succs p i with
    | some qs => qs.all fun q => okPt C q && sub (C.agr q) (after (C.agr p) i) && raOk C p i q
    | none => false
  | _, _ => false

/-- **The context check.** -/
def ctxOk (cL cR : Code) : Bool := C.pcs.all (rowOk C cL cR)

/-- The left-side invariant at compared points. -/
def G (l : State) : Prop :=
  l.exit = none → aligned (l.reg 2) 16 ∧ ∀ v, C.ra l.pc = some v → l.reg 1 = v

/-- The relation at compared points. -/
def Inv (l r : State) : Prop :=
  G C l ∧ Agree (C.agr l.pc) l r ∧ (l.exit = none → okPt C l.pc = true)

/-! ## Soundness of the shared steps -/

abbrev stepOf (c : Code) := Step c Perm.top

theorem exec_of_step {c : Code} {l l' : State} {i : Instr} (hi : c.instr l.pc = some i)
    (ne : i ≠ .ecall) (st : Step c Perm.top l l') : exec i l = some l' := by
  cases st with
  | exec _ hi' _ hx => rw [hi] at hi'; cases hi'; exact hx
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl ne

theorem exec_jal_ra {off : BitVec 21} {l l' : State} (hx : exec (.jal 1 off) l = some l') :
    l'.reg 1 = l.pc + 4 := by
  simp only [exec, jumpTo] at hx
  split at hx
  · cases hx; simp [State.reg_setReg_same _ _ _ (by decide : (1 : Reg) ≠ 0)]
  · cases hx

/-- `G` after a shared step whose row is checked. -/
theorem G_step {p : Word} {i : Instr} {l l' : State} (g : G C l) (hp : l.pc = p)
    (hx : exec i l = some l') (hsp : dest i ≠ some 2) (hra : raOk C p i l'.pc = true)
    (live : l.exit = none) : G C l' := by
  intro _
  obtain ⟨al, hra0⟩ := g live
  refine ⟨by rw [exec_reg hx hsp]; exact al, fun v hv => ?_⟩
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
      exact hra0 v (hp ▸ hra)
  | _ =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hra
    rw [exec_reg hx hra.1]
    exact hra0 v (hp ▸ hra.2)

variable {C} {cL cR : Code}

/-- **Soundness of the context check.** With `ctxOk`, the two programs' runs are a `Core.RelSim`
    for `Inv`: shared pcs instruction by instruction (`step_agree`), region entries by `hreg`
    (what the region checkers give, `hreg_of_regions`). -/
theorem relSim (hok : ctxOk C cL cR = true)
    (hreg : ∀ l r, Inv C l r → l.pc ∉ C.pcs → C.entry l.pc = true → inDom C.domL l →
      ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inDom C.domL u) ∧ (∀ u, DR u → inDom C.domR u) ∧
        ∀ l', Core.Run (stepOf cL) DL l l' → ∃ r', Core.Run (stepOf cR) DR r r' ∧ Inv C l' r') :
    Core.RelSim (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR) (Inv C) (Inv C) where
  dom := by
    rintro l r ⟨_, ag, ok⟩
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
    obtain ⟨g, ag, ok0⟩ := inv
    have ok := ok0 hin.2
    by_cases hp : l.pc ∈ C.pcs
    · have row := List.all_eq_true.mp hok _ hp
      generalize hpp : l.pc = p at row hp ag ok g
      have hpr : r.pc = p := by rw [← hpp]; exact ag.pc.symm
      simp only [rowOk, Bool.and_eq_true] at row
      obtain ⟨⟨_, hdR⟩, row⟩ := row
      split at row
      · next i j hci hcj =>
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at row
        obtain ⟨⟨⟨⟨eij, ne⟩, nsp⟩, rd⟩, row⟩ := row
        subst eij
        split at row
        · next qs hs =>
          refine ⟨(· = l), fun u => u = r ∧ ¬ stepOf cR r r, rfl,
            fun u e => e ▸ hin, fun u ⟨e, _⟩ => ?_, fun l' run => ?_⟩
          · subst e
            exact ⟨by rw [hpr]; exact hdR, by rw [← ag.exit]; exact hin.2⟩
          · have hs1 := (Core.Run.single run).1
            have hx := exec_of_step (hpp ▸ hci) ne hs1
            obtain ⟨t', hsR, ag', uniq⟩ := step_agree ag (hpp ▸ hci) (hpr ▸ hcj) rd ne hs1
            have hq : l'.pc ∈ qs := exec_succ hx qs (hpp ▸ hs)
            have chk := List.all_eq_true.mp row _ hq
            simp only [Bool.and_eq_true] at chk
            obtain ⟨⟨okq, subq⟩, raq⟩ := chk
            refine ⟨t', ?_, G_step C g hpp hx nsp raq hin.2,
              ag'.mono (sub_sound subq), fun _ => okq⟩
            by_cases hself : stepOf cR r r
            · have : t' = r := (uniq r hself).symm
              subst this
              exact .done (fun h => h.2 hself)
            · refine .step ⟨rfl, hself⟩ hsR (.done ?_)
              rintro ⟨e, _⟩
              subst e
              exact hself hsR
        · cases row
      · cases row
    · have hent : C.entry l.pc = true := by
        simp only [okPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.contains_iff_mem] at ok
        rcases ok.1 with (h | h) | h
        · exact absurd h hp
        · exact h
        · simp [hin.1] at h
      exact hreg l r ⟨g, ag, ok0⟩ hp hent hin

/-! ## Regions: the typed + rel certificates of a replaced leaf function -/

/-- The left signature's shape the regions use: one integer argument in `a0`, no precondition,
    no capabilities, no stack (so the precondition holds of every state). General preconditions
    need context facts (future work). -/
def leafSig (σ : Typed.Sig) : Bool :=
  σ.inRegs == [(10, ⟨0, [(1, 0)]⟩)] && σ.pre == .tt && σ.entryCaps.isEmpty && σ.stack == 0

theorem pre_of_leafSig {σ : Typed.Sig} (T : Typed.TokEnv) (s : State) (h : leafSig σ = true) :
    ∃ a : Typed.Val × Typed.TokFp, σ.Pre T a.1 a.2 s := by
  simp only [leafSig, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨(fun _ => ((s.reg 10).toNat : Int), fun _ => []), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [h1] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [Typed.HasInt, Typed.IExpr.eval]
  · rw [h2]; rfl
  · intro c hc; rw [h3] at hc; cases hc
  · intro i j hi; rw [h3] at hi; cases hi
  · intro c hc; rw [h3] at hc; cases hc
  · rw [h4]; exact Nat.zero_le _

/-- `[(e, n)] ⊆ D`, byte by byte. -/
def domSubB (e : Word) (n : Nat) (D : Dom) : Bool :=
  (List.range n).all fun k => decide (D.mem (e + BitVec.ofNat 64 k))

theorem domSub_sound {e : Word} {n : Nat} {D : Dom} (h : domSubB e n D = true) :
    ∀ u, inDom [(e, n)] u → inDom D u := by
  intro u ⟨hm, hx⟩
  refine ⟨?_, hx⟩
  have hk : (u.pc - e).toNat < n := by simpa [Shared.Dom.mem] using hm
  have := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rwa [show e + (u.pc - e) = u.pc by bv_omega] at this

/-- Every register (but the hidden `x0`) is compared. -/
def outsAll (X : Cert) : Bool := (List.finRange 32).all fun x => x == 0 || X.outs.contains x

/-- The region's checker results. -/
def regionChecks (cL cR : Code) (fL fR : Typed.Fn) (X : Cert) : Bool :=
  fL.check cL && fR.check cR && fL.callees.isEmpty && fR.callees.isEmpty &&
  !fL.sig.isPartial && !fR.sig.isPartial &&
  checkV cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry X &&
  sigPreOk2 fL.sig fR.sig X.pre && X.uniOkWith fL fR && sigWeaker fL.sig fR.sig && fR.sig.memFree

/-- The region in the context: entry, domains inside the programs', every register agreeing at
    entry and compared at exit, the return address known, outside the region and a valid point. -/
def regionFits (C : CtxCert) (fL fR : Typed.Fn) (X : Cert) : Bool :=
  leafSig fL.sig && outsAll X && X.zone == 0 && fR.entry == fL.entry && 0 < fL.size &&
  C.entry fL.entry && domSubB fL.entry (4 * fL.size) C.domL &&
  domSubB fR.entry (4 * fR.size) C.domR && sub (fun _ => true) (C.agr fL.entry) &&
  match C.ra fL.entry with
  | some v => !decide (Shared.Dom.mem [(fL.entry, 4 * fL.size)] v) &&
      !decide (Shared.Dom.mem [(fR.entry, 4 * fR.size)] v) && decide (aligned v 4) &&
      okPt C v && C.ra v == none
  | none => false

theorem agree_of_obs {X : Cert} {V W : Reg → Bool} (ho : outsAll X = true) (hz : X.zone = 0)
    {l r l' r' : State} (ag : Agree V l r) (h : ObsFrom X.obs l l' r' r.mem) : Agree W l' r' := by
  obtain ⟨hp, he, ht, hreg, hm⟩ := h
  refine ⟨hp, ?_, ht, he, fun x _ => ?_⟩
  · funext x
    apply hm x
    · simp [Spec.stackRegion, Shared.Region.mem, Cert.obs, hz]
    · rw [ag.mem]
  · have := List.all_eq_true.mp ho x (List.mem_finRange x)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    rcases this with e | e
    · subst e; simp [State.reg]
    · exact hreg x e

/-- **A region segment from certificates**: a replaced leaf function whose typed and rel checks
    are accepted (`regionChecks`, `TableOk`) and which fits the context table (`regionFits`)
    gives the segment `relSim`'s `hreg` asks for at its entry. -/
theorem regionSegD (T : Typed.TokEnv) {fL fR : Typed.Fn} {X : Cert}
    (hc : regionChecks cL cR fL fR X = true) (ht : TableOk X.table) (hf : regionFits C fL fR X = true)
    {l r : State} (inv : Inv C l r) (hpc : l.pc = fL.entry) (hin : inDom C.domL l) :
    ∃ DR : State → Prop, inDom [(fL.entry, 4 * fL.size)] l ∧
      (∀ u, inDom [(fL.entry, 4 * fL.size)] u → inDom C.domL u) ∧ (∀ u, DR u → inDom C.domR u) ∧
      ∀ l', Core.Run (stepOf cL) (inDom [(fL.entry, 4 * fL.size)]) l l' →
        ∃ r', Core.Run (stepOf cR) DR r r' ∧ Inv C l' r' := by
  simp only [regionChecks, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcL, hcR⟩, hnL⟩, hnR⟩, hpL'⟩, hpR'⟩, hck⟩, hpre⟩, hu⟩, hw⟩, hmf⟩ := hc
  simp only [regionFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsig, ho⟩, hz⟩, heR⟩, hsize⟩, _⟩, hsubL⟩, hsubR⟩, hall⟩, hra⟩ := hf
  generalize hv0 : C.ra fL.entry = ov at hra
  cases ov with
  | none => cases hra
  | some v =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    beq_iff_eq] at hra
  obtain ⟨⟨⟨⟨hretL, hretR⟩, hretA⟩, hretOk⟩, hrav⟩ := hra
  obtain ⟨g, ag, _⟩ := inv
  have hex : l.exit = none := hin.2
  obtain ⟨hsp, hra0⟩ := g hex
  have hral : l.reg 1 = v := hra0 v (by rw [hpc]; exact hv0)
  have agall : ∀ x, l.reg x = r.reg x := fun x => ag.reg x (hpc ▸ sub_sound hall x rfl)
  have heL : Entry [(fL.entry, 4 * fL.size)] fL.entry l :=
    ⟨hpc, hex, by rw [show Reg.ra = 1 from rfl, hral]; exact hretL,
      by rw [show Reg.ra = 1 from rfl, hral]; exact hretA, hsp⟩
  obtain ⟨a, hpa⟩ := pre_of_leafSig T l hsig
  have heRe : Entry [(fR.entry, 4 * fR.size)] fR.entry r :=
    ⟨by rw [heR, ← ag.pc, hpc], by rw [← ag.exit]; exact hex,
      by rw [show Reg.ra = 1 from rfl, ← agall, hral]; exact hretR,
      by rw [show Reg.ra = 1 from rfl, ← agall, hral]; exact hretA,
      by rw [show Reg.sp = 2 from rfl, ← agall]; exact hsp⟩
  have zt : ZoneEntry X.entryZone fR.entry l r :=
    ⟨by rw [heR, ← ag.pc, hpc], fun x => (agall x).symm, ag.trace.symm, ag.exit.symm,
      fun x _ => by rw [ag.mem]⟩
  have rr := regionRefines_of_typedZ (T := T) hcL hcR hnL hnR hpL' hpR' hck ht hpre hu hw hmf
  have totL := exec_top ((Typed.Fn.check_sound_leaf fL cL T hcL hnL hpL') a l heL hpa)
  have hin0 : Shared.Dom.mem [(fL.entry, 4 * fL.size)] fL.entry := by
    simp [Shared.Dom.mem]; omega
  refine ⟨inDom [(fR.entry, 4 * fR.size)],
    ⟨by rw [hpc]; exact hin0, hex⟩, domSub_sound hsubL, domSub_sound hsubR, fun l' run => ?_⟩
  obtain ⟨r', hr', hob⟩ := rr.matchRun ⟨heL, ⟨a, hpa⟩, heRe, zt⟩
    (totL.mono fun _ _ => trivial) l' run
  refine ⟨r', hr', ?_, agree_of_obs ho hz ag hob, ?_⟩
  · intro hx
    have done := Core.Exec.run_all (step' := stepOf cL) (fun _ _ _ _ h => h) totL l' run
    rcases done with ⟨_, hpc', hpres, _⟩ | ⟨hne, _⟩
    · rw [show Reg.ra = 1 from rfl, hral] at hpc'
      refine ⟨by rw [hpres 2 (by decide)]; exact hsp, fun w hw => ?_⟩
      rw [hpc', hrav] at hw; cases hw
    · exact absurd hx hne
  · intro hx
    have done := Core.Exec.run_all (step' := stepOf cL) (fun _ _ _ _ h => h) totL l' run
    rcases done with ⟨_, hpc', _, _⟩ | ⟨hne, _⟩
    · rw [show Reg.ra = 1 from rfl, hral] at hpc'
      rw [hpc']; exact hretOk
    · exact absurd hx hne

/-- `regionSegD` in the form of `relSim`'s region hypothesis. -/
theorem regionSeg (T : Typed.TokEnv) {fL fR : Typed.Fn} {X : Cert}
    (hc : regionChecks cL cR fL fR X = true) (ht : TableOk X.table) (hf : regionFits C fL fR X = true)
    {l r : State} (inv : Inv C l r) (hpc : l.pc = fL.entry) (hin : inDom C.domL l) :
    ∃ DL DR : State → Prop, DL l ∧ (∀ u, DL u → inDom C.domL u) ∧ (∀ u, DR u → inDom C.domR u) ∧
      ∀ l', Core.Run (stepOf cL) DL l l' → ∃ r', Core.Run (stepOf cR) DR r r' ∧ Inv C l' r' :=
  let ⟨DR, h⟩ := regionSegD T hc ht hf inv hpc hin
  ⟨_, DR, h⟩

end NoCompiler.Rel.ReplaceCtxRV64
