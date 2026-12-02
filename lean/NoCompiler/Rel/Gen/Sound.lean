import NoCompiler.Rel.Gen.Check
import NoCompiler.Rel.Sound
import NoCompiler.Core.Equiv

/-!
# Soundness of the generic relational checker

A machine (`Mach`): states, a step relation per code image, the pc, liveness, registers 0 to 31,
`nB` boolean registers (slots `32 + k` of a symbolic state, e.g. flags), and the memory as bytes.
A symbolic state represents a machine state (`Rep`); an instruction set's symbolic step is sound
(`Sym`) when it represents every machine step from a represented state.

`checkWith_sound`: an accepted certificate gives, for any two finished runs from the same entry
state, equal pcs, both live, equal result and kept registers, and equal memory outside the stack
zone. The proof is Rel/Sound.lean's, with the machine abstracted: an induction on the length of
the two runs; each segment's explored path ends are found along the runs (`explore_sound`), and
`checkPair` compares the final states or re-establishes a cut's invariant.
-/
namespace NoCompiler.Rel.Gen

/-- A machine, as the relational checker's soundness proof sees it. -/
structure Mach where
  S : Type
  step : Code → S → S → Prop
  pc : S → Word
  /-- Not ended or faulted. -/
  live : S → Prop
  /-- Registers 0 to 31 in the certificate's numbering. -/
  reg : S → Nat → Word
  /-- Boolean registers, at slots `32 + k` of a symbolic state. -/
  nB : Nat
  flag : S → Nat → Bool
  mem : S → Mem
  /-- The same state at another pc (the right side's entry). -/
  setPc : S → Word → S
  setPc_pc : ∀ s p, pc (setPc s p) = p
  setPc_live : ∀ s p, live (setPc s p) ↔ live s
  setPc_reg : ∀ s p r, reg (setPc s p) r = reg s r
  setPc_mem : ∀ s p, mem (setPc s p) = mem s
  /-- Further state at slots 64 on (AArch64's vector registers): what a symbolic state's slots
      say about it. -/
  xrep : Env → (Nat → Tm) → S → Prop
  /-- The words the slots from 64 on hold at the entry and at a cut (as `var r` and `hv side r`). -/
  xw : S → Nat → Word
  /-- Slots holding those words, none of them a literal, say what the state has. -/
  xrep_init : ∀ (ρ : Env) (regs : Nat → Tm) (s : S),
    (∀ r, 64 ≤ r → (∀ w, regs r ≠ .lit w) ∧ (regs r).W ρ = xw s r) → xrep ρ regs s
  setPc_xrep : ∀ ρ regs s p, xrep ρ regs (setPc s p) ↔ xrep ρ regs s
  setPc_xw : ∀ s p r, xw (setPc s p) r = xw s r
  /-- The interpretation of the uninterpreted functions (`Tm.uf`): the machine's operations they
      stand for. -/
  uf : Nat → Word → Word → Word → Word

variable (M : Mach)

def Mach.inD (D : Dom) (s : M.S) : Prop := D.mem (M.pc s) ∧ M.live s

/-- `σ` represents the machine state `s` under `ρ`; a returned side is at the entry's return
    address (`var ra`). A boolean slot holding a word term says nothing (unknown). -/
def Rep (ra : Nat) (ρ : Env) (σ : Side) (s : M.S) : Prop :=
  (match σ.pc with | some p => M.pc s = p | none => M.pc s = ρ.w ra) ∧ M.live s ∧
    (∀ r, r < 32 → M.reg s r = (get σ r).W ρ) ∧
    (∀ k, k < M.nB → (get σ (32 + k)).isB = true → (get σ (32 + k)).B ρ = M.flag s k) ∧
    M.mem s = σ.mem.M ρ ∧ M.xrep ρ σ.regs s

/-- What a symbolic step promises about the machine's successor `s'`. -/
def Covers (ra : Nat) (ρ : Env) (s' : M.S) : Res → Prop
  | .next σ' => Rep M ra ρ σ' s'
  | .fork c t f => (c.B ρ = true ∧ Rep M ra ρ t s') ∨ (c.B ρ = false ∧ Rep M ra ρ f s')
  | .dead => False
  | .stuck => True

/-- The instruction set's symbolic step represents the machine's steps. -/
structure Sym (I : Isa) : Prop where
  ra_lt : I.ra < 32
  sp_lt : I.sp < 32
  sound : ∀ (c : Code) (ld : LdOp → Tm → Tm → Tm) (ρ : Env) (σ : Side) (s s' : M.S) (p : Word),
    (∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) → Rep M I.ra ρ σ s →
    σ.pc = some p → aligned (ρ.w I.ra) 4 → ρ.u = M.uf → M.step c s s' →
    Covers M I.ra ρ s' (I.sym c ld p σ)

variable {M}

theorem Rep.get {ra : Nat} {ρ : Env} {σ : Side} {s : M.S} (h : Rep M ra ρ σ s) {r : Nat}
    (hr : r < 32) : (Gen.get σ r).W ρ = M.reg s r := (h.2.2.1 r hr).symm

/-! ## Exploring one side -/

abbrev RunN (c : Code) (D : Dom) := Core.Run.N (M.step c) (M.inD D)

/-- Some explored end represents a state of the run, with fewer steps left. -/
def Reached (ra : Nat) (K : Cfg) (ρ : Env) (outs : List (Side × Path)) (n : Nat) (sf : M.S) : Prop :=
  ∃ o ∈ outs, o.2.Holds ρ ∧ ∃ u m, Rep M ra ρ o.1 u ∧ RunN (M := M) K.c K.D m u sf ∧ m < n

theorem Reached.mono {ra : Nat} {K : Cfg} {ρ : Env} {outs outs' : List (Side × Path)}
    {n n' : Nat} {sf : M.S} (h : Reached ra K ρ outs n sf) (hs : ∀ o ∈ outs, o ∈ outs')
    (hn : n ≤ n') : Reached ra K ρ outs' n' sf := by
  obtain ⟨o, ho, hp, u, m, hr, hru, hm⟩ := h
  exact ⟨o, hs o ho, hp, u, m, hr, hru, by omega⟩

theorem arrive_sound {ra : Nat} {K : Cfg} {ρ : Env} {sf : M.S}
    {k : List (Word × Nat) → Side → Path → Option (List (Side × Path))}
    (hk : ∀ cnt σ P outs, k cnt σ P = some outs → ∀ (s : M.S) n, Rep M ra ρ σ s → P.Holds ρ →
      σ.pc.isSome → RunN (M := M) K.c K.D n s sf → Reached ra K ρ outs n sf)
    {cnt : List (Word × Nat)} {σ : Side} {P : Path} {outs : List (Side × Path)}
    (h : arrive K k cnt σ P = some outs) {s : M.S} {n : Nat} (hr : Rep M ra ρ σ s)
    (hP : P.Holds ρ) (hrun : RunN (M := M) K.c K.D n s sf) : Reached ra K ρ outs (n + 1) sf := by
  unfold arrive at h
  split at h
  · cases h; exact ⟨_, List.mem_singleton_self _, hP, s, n, hr, hrun, by omega⟩
  · rename_i p hp
    split at h
    · simp only at h; split at h
      · cases h; exact ⟨_, List.mem_singleton_self _, hP, s, n, hr, hrun, by omega⟩
      · exact (hk _ _ _ _ h s n hr hP (by simp [hp]) hrun).mono (fun _ h => h) (by omega)
    · exact (hk _ _ _ _ h s n hr hP (by simp [hp]) hrun).mono (fun _ h => h) (by omega)

theorem explore_sound {I : Isa} (hI : Sym M I) (K : Cfg) (hdec : DecSound K.dec)
    (hld : LdSound K.ldf) {ρ : Env} (hra : aligned (ρ.w I.ra) 4) (hu : ρ.u = M.uf) {sf : M.S} :
    ∀ fuel cnt σ P outs, explore I K fuel cnt σ P = some outs → ∀ (s : M.S) n, Rep M I.ra ρ σ s →
      P.Holds ρ → σ.pc.isSome → RunN (M := M) K.c K.D n s sf → Reached I.ra K ρ outs n sf := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [explore] at h
  | succ fuel ih =>
    intro cnt σ P outs h s n hr hP hsome hrun
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hsome
    have hspc : M.pc s = pc := by have := hr.1; rw [hpc] at this; exact this
    unfold explore at h
    rw [hpc] at h; simp only at h
    split at h
    · rename_i hD
      cases hrun with
      | done hf => exact absurd (by unfold Mach.inD; rw [hspc]; exact ⟨hD, hr.2.1⟩) hf
      | step hdm hst hrun' =>
        have hk := fun cnt σ P outs h s n hr hP hs hrun =>
          ih cnt σ P outs h s n hr hP hs hrun
        have hcov := hI.sound K.c (K.ldf P) ρ σ s _ pc (fun op m a => hld ρ P op m a hP) hr hpc
          hra hu hst
        revert hcov h
        generalize I.sym K.c (K.ldf P) pc σ = R
        intro h hcov
        cases R with
        | stuck => cases h
        | dead => exact hcov.elim
        | next σ' => exact arrive_sound hk h hcov hP hrun'
        | fork cnd t f =>
          simp only at h
          split at h
          · rename_i hd
            have hb := hdec ρ P cnd true hd hP
            rcases hcov with ⟨_, hc⟩ | ⟨hc, _⟩
            · exact arrive_sound hk h hc hP hrun'
            · rw [hb] at hc; cases hc
          · rename_i hd
            have hb := hdec ρ P cnd false hd hP
            rcases hcov with ⟨hc, _⟩ | ⟨_, hc⟩
            · rw [hb] at hc; cases hc
            · exact arrive_sound hk h hc hP hrun'
          · split at h
            · rename_i a b ha hb'
              split at h
              case isFalse => cases h
              cases h
              have hl := litOf_B ρ cnd
              rcases hcov with ⟨hc, hrt⟩ | ⟨hc, hrf⟩
              · refine (arrive_sound hk ha hrt ?_ hrun').mono
                  (fun o ho => List.mem_append_left _ ho) (Nat.le_refl _)
                intro q hq
                rcases List.mem_cons.1 hq with e | hq
                · subst e; rw [hc] at hl; simp only at hl ⊢
                  revert hl; cases (litOf cnd).1.B ρ <;> cases (litOf cnd).2 <;> simp
                · exact hP q hq
              · refine (arrive_sound hk hb' hrf ?_ hrun').mono
                  (fun o ho => List.mem_append_right _ ho) (Nat.le_refl _)
                intro q hq
                rcases List.mem_cons.1 hq with e | hq
                · subst e; rw [hc] at hl; simp only at hl ⊢
                  revert hl; cases (litOf cnd).1.B ρ <;> cases (litOf cnd).2 <;> simp
                · exact hP q hq
            · cases h
    · cases h

/-! ## Memory -/

theorem inZone_sound (I : Isa) (ρ : Env) {z : Nat} {a : Tm} {w : Nat} (h : inZone I z a w = true)
    {x : Word} (hx : (x - a.W ρ).toNat < w) : (zoneRegion (ρ.w I.sp) z).mem x := by
  unfold inZone at h
  split at h
  · rename_i k hk
    have hk' := LinW.const?_eval ρ hk
    simp only [LinW.eval_sub, lin_eval, Tm.W_var] at hk'
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    unfold zoneRegion Region.mem
    simp only
    have hd : (-k).toNat < 2 ^ 64 := (-k).isLt
    have ea : a.W ρ = ρ.w I.sp - BitVec.ofNat 64 (-k).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [ea] at hx
    generalize (-k).toNat = d at *
    have hz : (BitVec.ofNat 64 z).toNat = z := by simp; omega
    have hdd : (BitVec.ofNat 64 d).toNat = d := by simp; omega
    bv_omega
  · cases h

theorem readLE_lt' (m : Word → Byte) : ∀ (n : Nat) (a : Word), readLE m a n < 256 ^ n
  | 0, _ => by simp [readLE]
  | n + 1, a => by
    have := readLE_lt' m n (a + 1)
    have := (m a).isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem readLE_eq_byte {m m' : Word → Byte} : ∀ (n : Nat) (a : Word),
    readLE m a n = readLE m' a n → ∀ i < n, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, a, h, i, hi => by
    simp only [readLE] at h
    have h1 := (m a).isLt; have h2 := (m' a).isLt
    have e0 : (m a).toNat = (m' a).toNat := by omega
    have er : readLE m (a + 1) n = readLE m' (a + 1) n := by omega
    cases i with
    | zero => simpa using BitVec.eq_of_toNat_eq e0
    | succ j =>
      have := readLE_eq_byte n (a + 1) er j (by omega)
      have e : a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rwa [e] at this

/-- A word load of width 2, 4 or 8 is the bytes read as a number. -/
theorem ld_width_W (ρ : Env) (M a : Tm) {w : Nat} (hw : (w == 2 || w == 4 || w == 8) = true) :
    (Tm.ld (ldOfWidth w) M a).W ρ = BitVec.ofNat 64 (readLE (M.M ρ) (a.W ρ) w) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with (rfl | rfl) | rfl <;> simp [ldOfWidth, evalR, loadVal, read16, read32, read64]

theorem wordEq_byte (ρ : Env) {eq : Tm → Tm → Bool}
    (heq : ∀ a b, eq a b = true → a.W ρ = b.W ρ) {ML MR a : Tm} {w : Nat}
    (h : wordEq eq ML MR a w = true) :
    ∀ i < w, ML.M ρ (a.W ρ + BitVec.ofNat 64 i) = MR.M ρ (a.W ρ + BitVec.ofNat 64 i) := by
  unfold wordEq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, he⟩ := h
  have e := heq _ _ he
  rw [nf_W, nf_W, ld_width_W ρ ML a hw, ld_width_W ρ MR a hw] at e
  have hw8 : w ≤ 8 := by simp only [Bool.or_eq_true, beq_iff_eq] at hw; omega
  have l1 := readLE_lt' (ML.M ρ) w (a.W ρ)
  have l2 := readLE_lt' (MR.M ρ) w (a.W ρ)
  have p8 : 256 ^ w ≤ 2 ^ 64 := by
    calc 256 ^ w ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) hw8
      _ = 2 ^ 64 := by decide
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact readLE_eq_byte w _ this

theorem memEq_sound (I : Isa) (ρ : Env) {eq : Tm → Tm → Bool}
    (heq : ∀ a b, eq a b = true → a.W ρ = b.W ρ) {z : Option Nat} {ML MR : Tm}
    (h : memEq I eq z ML MR = true) (x : Word)
    (hx : ∀ Z, z = some Z → ¬ (zoneRegion (ρ.w I.sp) Z).mem x) : ML.M ρ x = MR.M ρ x := by
  unfold memEq at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with e | ⟨hb, hall⟩
  · rw [e]
  · by_cases hin : ∃ p ∈ stores ML ++ stores MR, (x - p.1.W ρ).toNat < p.2
    · obtain ⟨p, hp, hlt⟩ := hin
      have := hall p hp
      simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
      rcases this with (hz | hw) | hbytes
      · cases hzz : z with
        | none => simp [hzz] at hz
        | some Z => simp only [hzz] at hz; exact absurd (inZone_sound I ρ hz hlt) (hx Z hzz)
      · have := wordEq_byte ρ heq hw _ hlt
        rwa [add_ofNat_sub] at this
      · have e := hbytes _ hlt
        have e2 := heq _ _ e
        rw [byteAt_W, byteAt_W, add_ofNat_sub] at e2
        exact eq_of_read8 e2
    · have hn : ∀ p ∈ stores ML ++ stores MR, p.2 ≤ (x - p.1.W ρ).toNat := fun p hp =>
        Nat.le_of_not_lt fun hl => hin ⟨p, hp, hl⟩
      rw [M_of_not_stores ρ x ML (fun p hp => hn p (List.mem_append_left _ hp)),
        M_of_not_stores ρ x MR (fun p hp => hn p (List.mem_append_right _ hp)), hb]

/-! ## Cuts -/

def regN (s : M.S) (r : Nat) : Word := if r < 32 then M.reg s r else if 64 ≤ r then M.xw s r else 0

/-- The invariant of a cut, on machine states. -/
def CutHolds (ra : Nat) (C : Cut) (ρ : Env) (raw : Word) (uL uR : M.S) : Prop :=
  (match C.pcLo with | some p => M.pc uL = p | none => M.pc uL = raw) ∧ M.pc uR = C.pcR ∧
    M.live uL ∧ M.live uR ∧
    (∀ q ∈ C.regsL, M.reg uL q.1.val = q.2.W ρ) ∧ (∀ q ∈ C.regsR, M.reg uR q.1.val = q.2.W ρ) ∧
    M.mem uL = C.memL.M ρ ∧ M.mem uR = C.memR.M ρ ∧ (∀ f ∈ C.facts, f.B ρ = true)

/-- The valuation a segment from a cut starts with: the registers the invariant does not
    mention are the states' own. -/
def startEnv (ρ : Env) (uL uR : M.S) : Env :=
  { ρ with h := fun side r => if side then regN uR r else regN uL r }

theorem cutSide_rep' {ra : Nat} (side : Bool) {p : Option Word} {regs : List (Reg × Tm)}
    {slots : List (Tm × Nat × Tm)} {mv : Nat} {ρ : Env} {u : M.S}
    (hp : match p with | some p => M.pc u = p | none => M.pc u = ρ.w ra) (hx : M.live u)
    (hregs : ∀ q ∈ regs, M.reg u q.1.val = q.2.W ρ) (hn : ∀ q ∈ regs, noHv q.2 = true)
    (hnm : noHv (cutMem slots mv) = true)
    (hm : M.mem u = (cutMem slots mv).M ρ) (h' : Bool → Nat → Word)
    (hh : ∀ r, r < 32 → h' side r = M.reg u r) (hxw : ∀ r, 64 ≤ r → h' side r = M.xw u r) :
    Rep M ra { ρ with h := h' } (cutSide side p regs slots mv) u := by
  have hm' : M.mem u = (cutMem slots mv).M { ρ with h := h' } := by
    rw [Tm.M, noHv_eval _ _ hnm, ← Tm.M]; exact hm
  refine ⟨hp, hx, ?_, ?_, hm', ?_⟩
  rotate_left 2
  · apply M.xrep_init
    intro r hr
    have hn : regs.find? (fun q => q.1.val == r) = none := by
      rw [List.find?_eq_none]; intro q _; have := q.1.isLt; simp only [beq_iff_eq]; omega
    simp only [cutSide, hn]
    exact ⟨(fun w h => by cases h), by simp [Tm.W, Tm.eval, hxw r hr]⟩
  · intro r hr
    simp only [Gen.get, cutSide]
    split
    · rename_i q hq
      have hmq := List.mem_of_find?_eq_some hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      rw [Tm.W, noHv_eval _ _ (hn q hmq), ← Tm.W, ← he]; exact hregs q hmq
    · simp [hh r hr]
  · intro k _ hb
    simp only [Gen.get, cutSide] at hb ⊢
    split at hb
    · rename_i q hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      have := q.1.isLt; omega
    · simp [Tm.isB] at hb

theorem cutSide_rep {ra : Nat} {C : Cut} {ρ : Env} {raw : Word} {uL uR : M.S}
    (hwf : C.wf = true) (hc : CutHolds ra C ρ raw uL uR) (hra : ρ.w ra = raw) :
    Rep M ra (startEnv ρ uL uR) (cutSide false C.pcLo C.regsL C.slotsL C.mem) uL ∧
    Rep M ra (startEnv ρ uL uR) (cutSide true (some C.pcR) C.regsR C.slotsR C.mem) uR := by
  obtain ⟨hpL, hpR, hxL, hxR, hrL, hrR, hmL, hmR, _⟩ := hc
  simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hnL⟩, hnR⟩, _⟩, hmL'⟩, hmR'⟩, _⟩, _⟩ := hwf
  refine ⟨cutSide_rep' false ?_ hxL hrL hnL hmL' hmL _ (fun r hr => by simp [regN, hr])
      (fun r hr => by simp [regN, hr, show ¬ r < 32 by omega]),
    cutSide_rep' true hpR hxR hrR hnR hmR' hmR _ (fun r hr => by simp [regN, hr])
      (fun r hr => by simp [regN, hr, show ¬ r < 32 by omega])⟩
  revert hpL; cases C.pcLo <;> simp [startEnv, hra]

theorem eval_of_isWT {t : Tm} (h : isWT t = true) (ρ : Env) : t.eval ρ = .w (t.W ρ) := by
  induction t with
  | ite c a b _ iha ihb =>
    simp only [isWT, Bool.and_eq_true] at h
    have ea := iha h.1
    have eb := ihb h.2
    simp only [Tm.W, Tm.eval]
    split <;> simp_all
  | _ => exact Tm.eval_of_isW (by simpa [isWT] using h) ρ

theorem subst_eval' (ρ : Env) {θ : Nat → Option Tm} {mv : Nat} {Mt : Tm}
    (hθ : ∀ i t, θ i = some t → isWT t = true) (hM : Mt.isM = true) :
    ∀ e, (subst θ mv Mt e).eval ρ = e.eval (ρ.cut θ mv Mt) := by
  intro e
  induction e with
  | var i =>
    simp only [subst, Tm.eval, Env.cut]
    cases hi : θ i with
    | none => rfl
    | some t => simp only [Option.getD_some]; exact eval_of_isWT (hθ i t hi) ρ
  | mvar j =>
    simp only [subst, Env.cut]
    split
    · rename_i hj; subst hj; rw [Tm.eval_of_isM hM]; simp [Tm.eval]
    · rename_i hj; simp [Tm.eval, hj]
  | hv => rfl
  | lit => rfl
  | blit => rfl
  | _ => simp_all [subst, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

theorem pin_isW {C : Cut} {cr : List (Nat × Tm)} {σL σR : Side}
    (h : C.vars.all (fun v => match pin C cr σL σR v with
      | some t => isWT t | none => false) = true) :
    ∀ i t, pin C cr σL σR i = some t → isWT t = true := by
  intro i t hi
  have hv : i ∈ C.vars := by
    unfold pin at hi; split at hi
    · assumption
    · cases hi
  have := List.all_eq_true.1 h i hv
  rw [hi] at this; exact this

theorem pin_none {C : Cut} {cr : List (Nat × Tm)} {σL σR : Side} {i : Nat} (hi : i ∉ C.vars) :
    pin C cr σL σR i = none := by
  unfold pin; simp [hi]

theorem checkCut_sound {I : Isa} {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {C : Cut}
    {cr : List (Nat × Tm)} {σL σR : Side} {P : Path} (h : checkCut I dec C cr σL σR P = true)
    {ρ : Env} {uL uR : M.S} (hL : Rep M I.ra ρ σL uL) (hR : Rep M I.ra ρ σR uR)
    (hpL : σL.pc = C.pcLo) (hpR : σR.pc = some C.pcR) (hP : P.Holds ρ) :
    CutHolds (M := M) I.ra C (ρ.cut (pin C cr σL σR) C.mem (C.base σL σR)) (ρ.w I.ra) uL uR := by
  unfold checkCut at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hvars, hM⟩, hregL⟩, hregR⟩, hmemL⟩, hmemR⟩, hfacts⟩ := h
  have hθ := pin_isW (List.all_eq_true.2 hvars)
  have hsub := fun e => subst_eval' ρ (mv := C.mem) hθ hM e
  have hmL := memEq_sound I ρ (fun a b h => eqUnder_sound hdec _ _ a b h hP) hmemL
  have hmR := memEq_sound I ρ (fun a b h => eqUnder_sound hdec _ _ a b h hP) hmemR
  refine ⟨?_, ?_, hL.2.1, hR.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · have := hL.1; rw [hpL] at this; exact this
  · have := hR.1; rw [hpR] at this; exact this
  · intro q hq
    have e := eqUnder_sound hdec _ _ _ _ (hregL q hq) hP
    rw [Tm.W, hsub, ← Tm.W] at e
    rw [e, hL.get q.1.isLt]
  · intro q hq
    have e := eqUnder_sound hdec _ _ _ _ (hregR q hq) hP
    rw [Tm.W, hsub, ← Tm.W] at e
    rw [e, hR.get q.1.isLt]
  · rw [hL.2.2.2.2.1]
    show Tm.M ρ σL.mem = _
    rw [show Tm.M (ρ.cut (pin C cr σL σR) C.mem (C.base σL σR)) C.memL =
        Tm.M ρ (subst (pin C cr σL σR) C.mem (C.base σL σR) C.memL) by unfold Tm.M; rw [hsub]]
    funext x; exact (hmL x (fun _ h => by cases h)).symm
  · rw [hR.2.2.2.2.1]
    show Tm.M ρ σR.mem = _
    rw [show Tm.M (ρ.cut (pin C cr σL σR) C.mem (C.base σL σR)) C.memR =
        Tm.M ρ (subst (pin C cr σL σR) C.mem (C.base σL σR) C.memR) by unfold Tm.M; rw [hsub]]
    funext x; exact (hmR x (fun _ h => by cases h)).symm
  · intro f hf
    have := hdec ρ P _ true (hfacts f hf) hP
    rw [norm_B, Tm.B, hsub, ← Tm.B] at this
    exact this

/-! ## Segments -/

/-- What the whole proof keeps about the valuation. -/
structure Ctx (I : Isa) (ρ : Env) (s0 : M.S) (DL DR : Dom) : Prop where
  retL : ¬ DL.mem (ρ.w I.ra)
  retR : ¬ DR.mem (ρ.w I.ra)
  aligned : aligned (ρ.w I.ra) 4
  /-- `var r` is the entry register `r` throughout (cut variables are at or above 32). -/
  regs : ∀ i, i < 32 → ρ.w i = M.reg s0 i
  /-- The uninterpreted functions are the machine's. -/
  uf : ρ.u = M.uf

theorem Ctx.cut {I : Isa} {ρ : Env} {s0 : M.S} {DL DR : Dom} (hI : Sym M I)
    (h : Ctx I ρ s0 DL DR) {C : Cut} (hwf : C.wf = true)
    (cr : List (Nat × Tm)) (σL σR : Side) (Mt : Tm) (uL uR : M.S) :
    Ctx I (startEnv (M := M) (ρ.cut (pin C cr σL σR) C.mem Mt) uL uR) s0 DL DR := by
  simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hn : ∀ i, i < 32 → i ∉ C.vars := fun i hi hm => by
    have := hwf.1.1.1.1.1.1.1 i hm; omega
  have e : ∀ i, i < 32 → (startEnv (M := M) (ρ.cut (pin C cr σL σR) C.mem Mt) uL uR).w i = ρ.w i :=
    fun i hi => by simp [startEnv, Env.cut, pin_none (hn i hi)]
  have e1 := e I.ra hI.ra_lt
  refine ⟨e1 ▸ h.retL, e1 ▸ h.retR, e1 ▸ h.aligned, ?_, by simp [startEnv, Env.cut, h.uf]⟩
  intro i hi
  rw [e i hi]; exact h.regs i hi

/-- What the checker proves of two finished runs. -/
def Final (keep : List Reg) (I : Isa) (outs : List Reg) (zone : Nat) (s0 sL sR : M.S) : Prop :=
  M.pc sL = M.pc sR ∧ M.live sL ∧ M.live sR ∧
    (∀ r ∈ outs ++ keep, M.reg sL r.val = M.reg sR r.val) ∧
    (∀ x, ¬ (zoneRegion (M.reg s0 I.sp) zone).mem x → M.mem sL x = M.mem sR x)

theorem final_obs {I : Isa} (hI : Sym M I) {keep : List Reg} {dec : Path → Tm → Option Bool}
    (hdec : DecSound dec) {P : Path} {X : Cert}
    {σL σR : Side} {ρ : Env} {s0 uL uR : M.S} {DL DR : Dom} (hP : P.Holds ρ)
    (hpair : (X.outs ++ keep).all (fun r => eqUnder dec 4 P (get σL r) (get σR r)) = true)
    (hmem : memEq I (eqUnder dec 4 P) (some X.zone) σL.mem σR.mem = true)
    (hctx : Ctx I ρ s0 DL DR)
    (hL : Rep M I.ra ρ σL uL) (hR : Rep M I.ra ρ σR uR) (hpL : σL.pc = none) (hpR : σR.pc = none) :
    Final keep I X.outs X.zone s0 uL uR := by
  have pL : M.pc uL = ρ.w I.ra := by have := hL.1; rw [hpL] at this; exact this
  have pR : M.pc uR = ρ.w I.ra := by have := hR.1; rw [hpR] at this; exact this
  refine ⟨by rw [pL, pR], hL.2.1, hR.2.1, ?_, ?_⟩
  · intro r hr
    have e := eqUnder_sound hdec _ _ _ _ (List.all_eq_true.1 hpair r hr) hP
    rw [← hL.get r.isLt, ← hR.get r.isLt, e]
  · intro x hx
    rw [hL.2.2.2.2.1, hR.2.2.2.2.1]
    apply memEq_sound I ρ (fun a b h => eqUnder_sound hdec _ _ a b h hP) hmem x
    intro Z hZ; cases hZ
    rw [hctx.regs I.sp hI.sp_lt]; exact hx

theorem sideRun_sound {I : Isa} (hI : Sym M I) (K : Cfg) (hdec : DecSound K.dec)
    (hld : LdSound K.ldf) {ρ : Env} (hra : aligned (ρ.w I.ra) 4) (hu : ρ.u = M.uf) {fuel : Nat} {step : Bool}
    {σ : Side} {P : Path} {outs : List (Side × Path)} (h : sideRun I K fuel step σ P = some outs)
    {s sf : M.S} {n : Nat} (hr : Rep M I.ra ρ σ s) (hP : P.Holds ρ)
    (hs : step = true → σ.pc.isSome) (hrun : RunN (M := M) K.c K.D n s sf) :
    ∃ o ∈ outs, o.2.Holds ρ ∧ ∃ u m, Rep M I.ra ρ o.1 u ∧ RunN (M := M) K.c K.D m u sf ∧
      (if step then m < n else m = n) := by
  unfold sideRun at h
  split at h
  · rename_i hst
    obtain ⟨o, ho, hPo, u, m, hru, hrun', hm⟩ :=
      explore_sound hI K hdec hld hra hu _ _ _ _ _ h _ _ hr hP (hs hst) hrun
    exact ⟨o, ho, hPo, u, m, hru, hrun', by simp [hst, hm]⟩
  · rename_i hst
    cases h
    exact ⟨(σ, P), List.mem_singleton_self _, hP, s, n, hr, hrun, by simp [hst]⟩

section
variable {I : Isa} {keep : List Reg} {dec : Path → Tm → Option Bool} {cL cR : Code}
  {DL DR : Dom} {eL eR : Word} {X : Cert}

theorem seg_sound (hI : Sym M I) (hdec : DecSound dec)
    (hck : checkWith I dec keep cL DL eL cR DR eR X = true) (s0 sL sR : M.S) :
    ∀ n (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) (ρ : Env)
      (uL uR : M.S) (nL nR : Nat), nL + nR = n → (stL || stR) = true →
      checkSeg I dec keep X cL DL cR DR stL stR cr σL σR P = true →
      (stL = true → σL.pc.isSome) → (stR = true → σR.pc.isSome) →
      Ctx I ρ s0 DL DR → Rep M I.ra ρ σL uL → Rep M I.ra ρ σR uR → P.Holds ρ →
      RunN (M := M) cL DL nL uL sL → RunN (M := M) cR DR nR uR sR →
      Final keep I X.outs X.zone s0 sL sR := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro stL stR cr σL σR P ρ uL uR nL nR hn hst hseg hsL hsR hctx hL hR hP hrL hrR
  unfold checkSeg at hseg
  split at hseg
  · cases hseg
  · rename_i outsL hexL
    obtain ⟨oL, hoL, hPL, u'L, mL, hrepL, hrunL, hmL⟩ :=
      sideRun_sound hI (cfgL dec X cL DL) hdec (resolveP_ld hdec) hctx.aligned hctx.uf hexL hL hP hsL hrL
    have hseg' := List.all_eq_true.1 hseg oL hoL
    split at hseg'
    · cases hseg'
    · rename_i outsR hexR
      obtain ⟨oR, hoR, hPR, u'R, mR, hrepR, hrunR, hmR⟩ :=
        sideRun_sound hI (cfgR dec X cR DR) hdec (resolveP_ld hdec) hctx.aligned hctx.uf hexR hR hPL hsR hrR
      have hlt : mL + mR < n := by
        subst hn
        cases stL <;> cases stR <;> simp at hst hmL hmR <;> omega
      have hpair := List.all_eq_true.1 hseg' oR hoR
      -- a pair of path ends at a cut: the next segment
      have next : ∀ C ∈ X.cuts, oL.1.pc = C.pcLo → oR.1.pc = some C.pcR →
          checkCut I dec C cr oL.1 oR.1 oR.2 = true → Final keep I X.outs X.zone s0 sL sR := by
        intro C hCm hpl hpr hcc
        have hcut := checkCut_sound hdec hcc hrepL hrepR hpl hpr hPR
        unfold checkWith at hck
        simp only [Bool.and_eq_true, List.all_eq_true] at hck
        have hwf := hck.1.1 C hCm
        have hsegC := hck.2 C hCm
        have hwf' := hwf
        simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at hwf'
        have hstC : (C.stepL || C.stepR) = true := by simp [hwf'.1.2]
        have hctx' := hctx.cut hI hwf cr oL.1 oR.1 (C.base oL.1 oR.1) u'L u'R
        have hnra : I.ra ∉ C.vars := fun hm => by
          simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have := hwf.1.1.1.1.1.1.1 I.ra hm; have := hI.ra_lt; omega
        obtain ⟨rL, rR⟩ := cutSide_rep (M := M) hwf hcut (by
          simp [startEnv, Env.cut, pin_none hnra])
        exact ih (mL + mR) hlt _ _ _ _ _ _ _ _ _ mL mR rfl hstC hsegC
          (by intro h; unfold cutSide Cut.pcLo; rcases hwf'.2 with h' | h' <;> simp_all)
          (by simp [cutSide]) hctx' rL rR (factsPath_holds (fun f hf => by
            have := hcut.2.2.2.2.2.2.2.2 f hf
            unfold startEnv
            rw [Tm.B, noHv_eval _ f (by
              simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
              exact hwf.1.1.1.1.2 f hf), ← Tm.B]
            exact this)) hrunL hrunR
      unfold checkPair at hpair
      split at hpair
      · -- both returned
        rename_i hpl hpr
        simp only [Bool.and_eq_true] at hpair
        have fL : ¬ M.inD DL u'L := by
          unfold Mach.inD; have := hrepL.1; rw [hpl] at this; rw [this]; exact fun h => hctx.retL h.1
        have fR : ¬ M.inD DR u'R := by
          unfold Mach.inD; have := hrepR.1; rw [hpr] at this; rw [this]; exact fun h => hctx.retR h.1
        have eL := hrunL.final fL
        have eR := hrunR.final fR
        subst eL; subst eR
        exact final_obs hI hdec hPR hpair.1 hpair.2 hctx hrepL hrepR hpl hpr
      · -- both at a cut
        rename_i pL pR hpl hpr
        split at hpair
        · rename_i C hC
          have hCe := List.find?_some hC
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCe
          exact next C (List.mem_of_find?_eq_some hC)
            (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1.1, hCe.1.2]) (by rw [hpr, hCe.2]) hpair
        · cases hpair
      · -- the left side has returned, the right one at a cut
        rename_i pR hpl hpr
        split at hpair
        · rename_i C hC
          have hCe := List.find?_some hC
          simp only [Bool.and_eq_true, beq_iff_eq] at hCe
          exact next C (List.mem_of_find?_eq_some hC)
            (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1]) (by rw [hpr, hCe.2]) hpair
        · cases hpair
      · cases hpair

/-- The valuation of an entry state: `var r` is register `r`, `mvar 0` the memory. -/
def entryEnv (s : M.S) : Env := ⟨regN s, fun _ _ => 0, fun _ => M.mem s, M.uf⟩

/-- The certificate's entry facts, on the entry state. -/
def Pre (X : Cert) (s : M.S) : Prop := ∀ f ∈ X.pre, f.B (entryEnv s) = true

theorem entrySide_rep (ra : Nat) (s : M.S) (e : Word) (he : M.pc s = e) (hx : M.live s) :
    Rep M ra (entryEnv s) (entrySide e) s := by
  refine ⟨he, hx, ?_, ?_, rfl, ?_⟩
  · intro r hr; simp [Gen.get, entrySide, entryEnv, regN, hr]
  · intro k _ hb; simp [Gen.get, entrySide, Tm.isB] at hb
  · apply M.xrep_init
    intro r hr
    exact ⟨(fun w h => by cases h), by simp [entrySide, Tm.W, Tm.eval, entryEnv, regN, hr,
      show ¬ r < 32 by omega]⟩

/-- **Soundness.** An accepted certificate: from a state entering the left function at `eL`,
    live, with its return address outside both regions and aligned, and the certificate's entry
    facts, any finished run of the left side and any of the right side (the same state at `eR`)
    end at the same pc, live, with equal result and kept registers and equal memory outside the
    stack zone. -/
theorem checkWith_sound (hI : Sym M I) (hdec : DecSound dec)
    (hck : checkWith I dec keep cL DL eL cR DR eR X = true) (s sL sR : M.S)
    (hpc : M.pc s = eL) (hlive : M.live s) (hretL : ¬ DL.mem (M.reg s I.ra))
    (hretR : ¬ DR.mem (M.reg s I.ra)) (hal : aligned (M.reg s I.ra) 4) (hpre : Pre X s)
    (hrL : Core.Run (M.step cL) (M.inD DL) s sL)
    (hrR : Core.Run (M.step cR) (M.inD DR) (M.setPc s eR) sR) :
    Final keep I X.outs X.zone s sL sR := by
  obtain ⟨n, hn⟩ := hrL.toN
  obtain ⟨nR, hnR⟩ := hrR.toN
  have hseg : checkSeg I dec keep X cL DL cR DR true true [] (entrySide eL) (entrySide eR)
      (factsPath X.pre) = true := by
    unfold checkWith at hck; simp only [Bool.and_eq_true] at hck; exact hck.1.2
  have era : (entryEnv s).w I.ra = M.reg s I.ra := by simp [entryEnv, regN, hI.ra_lt]
  have hctx : Ctx I (entryEnv s) s DL DR :=
    ⟨by rw [era]; exact hretL, by rw [era]; exact hretR, by rw [era]; exact hal,
      fun i hi => by simp [entryEnv, regN, hi], rfl⟩
  have hR : Rep M I.ra (entryEnv s) (entrySide eR) (M.setPc s eR) := by
    have e : entryEnv (M := M) (M.setPc s eR) = entryEnv s := by
      have : regN (M := M) (M.setPc s eR) = regN s := by funext r; simp [regN, M.setPc_reg, M.setPc_xw]
      simp only [entryEnv, this, M.setPc_mem]
    have := entrySide_rep I.ra (M.setPc s eR) eR (M.setPc_pc s eR) ((M.setPc_live s eR).2 hlive)
    rw [e] at this; exact this
  exact seg_sound hI hdec hck s sL sR (n + nR) _ _ _ _ _ _ _ _ _ n nR rfl rfl hseg (fun _ => rfl)
    (fun _ => rfl) hctx (entrySide_rep I.ra s eL hpc hlive) hR (factsPath_holds hpre) hn hnR

end

end NoCompiler.Rel.Gen
