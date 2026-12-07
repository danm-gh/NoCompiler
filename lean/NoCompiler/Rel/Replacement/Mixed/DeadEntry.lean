import NoCompiler.Rel.Replacement.Mixed.DeadX

/-!
# Dead registers at the region's entry

`simVS`/`refineVS` (`ReplaceMixedDead`) let the caller-saved registers the region's certificate
does not observe differ after the region while they are dead, but the region is entered with
every register agreeing (`hKD`: the dead map lists no pc of the region). A caller that calls the
region again before overwriting those registers (a loop calling the replaced function, the
arguments rewritten but not the other caller-saved registers) breaks that: the dead map's walk
reaches the region's entry with registers still dead.

Here the dead map `K` may list the region's pcs too, the entry `e` with the registers that may
still differ there. The region equivalence is unchanged (`RegionEqV`, from states equal but for
memory); the candidate's own words carry the difference through its run:
- `regionInOk` (a kernel `decide` over the candidate's image): at every pc of the region, the
  instruction reads no memory and no register that may differ there, and the registers agreeing
  after it cover those agreeing at each successor (every pc of the region for a dynamic jump) and
  the observed ones `V`;
- `run_congrIn`: then the candidate's run from a state agreeing with another as `K` allows at its
  pc is matched by the other's run, the ends agreeing on `V`;
- `simVSE`/`refineVSE`: `simVS`/`refineVS` with the entry's dead registers: the candidate runs from
  its own state and from the same state with the original's registers (`withRegs`, equal to the
  original's state but for memory in `Z`), the region equivalence relating the latter, the scan
  relating the two;
- the dead map's scan outside the region: `deadOkXE` (`deadOkX` skipping the region's pcs),
  giving the step fact outside the region (`DeadStepHypOut`).

New lemmas only: no checker or ISA change.
-/

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.RV64MixedLower (isa)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv stepOf regionDL regionDR outsAll)
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)

/-! ## Agreement -/

theorem agV_trans {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {a b c : RV64Mixed.State}
    (h1 : AgV V Z a b) (h2 : AgV V Z b c) : AgV V Z a c :=
  ⟨fun r hr => (h1.reg r hr).trans (h2.reg r hr), fun f hf => (h1.flag f hf).trans (h2.flag f hf),
    fun x hx => (h1.mem x hx).trans (h2.mem x hx), h1.pc.trans h2.pc, h1.aux.trans h2.aux⟩

theorem agV_trans_none {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {a b c : RV64Mixed.State}
    (h1 : AgV V Z a b) (h2 : AgV V (fun _ => False) b c) : AgV V Z a c :=
  ⟨fun r hr => (h1.reg r hr).trans (h2.reg r hr), fun f hf => (h1.flag f hf).trans (h2.flag f hf),
    fun x hx => (h1.mem x hx).trans (h2.mem x id), h1.pc.trans h2.pc, h1.aux.trans h2.aux⟩

/-- `r` with the integer registers of `l`. -/
def withRegs (r l : RV64Mixed.State) : RV64Mixed.State :=
  { r with integer := { r.integer with regs := l.integer.regs } }

theorem withRegs_pc (r l : RV64Mixed.State) : (withRegs r l).integer.pc = r.integer.pc := rfl

theorem withRegs_exit (r l : RV64Mixed.State) : (withRegs r l).integer.exit = r.integer.exit := rfl

/-- The original's state and the candidate's with the original's registers: equal but for
    memory in `Z`. -/
theorem agM_withRegs {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {l r : RV64Mixed.State}
    (ag : AgV V Z l r) : AgM Z l (withRegs r l) := by
  obtain ⟨_, htr, hex, hext⟩ := agV_parts ag
  have hi := agV_int ag
  refine agV_of ⟨fun x _ => ?_, fun _ _ => rfl, fun a ha => hi.mem a ha, hi.pc, ?_⟩ hext
  · cases x <;> rfl
  · show (l.integer.regs 0, l.integer.trace, l.integer.exit) =
      (l.integer.regs 0, r.integer.trace, r.integer.exit)
    rw [htr, hex]

/-- The candidate's state with the original's registers agrees with its own on the registers
    the original's and its agree on. -/
theorem agV_withRegs {V : RV64MixedLower.Reg → Bool} {Z Z' : Word → Prop} {l r : RV64Mixed.State}
    (ag : AgV V Z l r) : AgV V Z' (withRegs r l) r := by
  obtain ⟨h0, _, _, _⟩ := agV_parts ag
  refine ⟨fun x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
  · have := ag.reg x hx
    cases x with
    | none => rfl
    | some x => exact this
  · show ((l.integer.regs 0, r.integer.trace, r.integer.exit), RV64MixedLower.extOf r) =
      ((r.integer.regs 0, r.integer.trace, r.integer.exit), RV64MixedLower.extOf r)
    rw [h0]

/-! ## Every pc of a domain -/

/-- `f` at every byte address of `D`. -/
def dAll (D : Dom) (f : Word → Bool) : Bool :=
  D.all fun r => (List.range r.2).all fun k => f (r.1 + BitVec.ofNat 64 k)

theorem dAll_mem {D : Dom} {f : Word → Bool} (h : dAll D f = true) {pc : Word} (hm : D.mem pc) :
    f pc = true := by
  obtain ⟨r, hr, hrx⟩ := List.any_eq_true.mp hm
  have hk : (pc - r.1).toNat < r.2 := by simpa using hrx
  have := List.all_eq_true.mp (List.all_eq_true.mp h r hr) _ (List.mem_range.mpr hk)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rwa [show r.1 + (pc - r.1) = pc by bv_omega] at this

/-! ## The candidate's region with dead registers -/

/-- The results an opaque operation writes, at least (`RV64MixedLower.sem`): one for a
    fixed-width operation (e.g. Zbb `max`), a value read from a floating-point register and a
    store-conditional's check; none counted for the rest. With it, an opaque operation's
    destination joins the agreeing set (`postOp`), as `postAt` (arity `0`) does not. -/
def arM : RV64MixedLower.Opaque → Nat
  | .int _ => 1
  | .fromFp _ _ => 1
  | .scCheck => 1
  | _ => 0

theorem arM_le (x : RV64MixedLower.Opaque) (vs : List Word) (f : Flags)
    (a : RV64MixedLower.Aux) : arM x ≤ (RV64MixedLower.sem.opSem x vs f a).1.length := by
  cases x <;> simp [arM, RV64MixedLower.sem]

/-- `postAt` with the arity `arM`. -/
def postAtA (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap) (pc : Word) :
    Option (Ab RV64MixedLower.Reg) :=
  match fetch pc with
  | some raw =>
    match decodeFetched raw with
    | some op =>
      if op = .integer .ecall then none else
      match RV64MixedLower.lower (raw.1, op) with
      | some ops => postList arM true (vAt K pc) (fun _ => true) ops
      | none => none
    | none => none
  | none => none

theorem postAtA_spec {fetch : Word → Option (Width × BitVec 32)} {K : DeadMap} {pc : Word}
    {a : Ab RV64MixedLower.Reg} (h : postAtA fetch K pc = some a)
    {raw : Width × BitVec 32} {op : Operation} (hf : fetch pc = some raw)
    (hd : decodeFetched raw = some op) :
    op ≠ .integer .ecall ∧ ∃ ops, RV64MixedLower.lower (raw.1, op) = some ops ∧
      postList arM true (vAt K pc) (fun _ => true) ops = some a := by
  unfold postAtA at h
  rw [hf] at h; simp only at h; rw [hd] at h; simp only at h
  by_cases he : op = .integer .ecall
  · rw [if_pos he] at h; cases h
  rw [if_neg he] at h
  refine ⟨he, ?_⟩
  cases hl : RV64MixedLower.lower (raw.1, op) with
  | none => rw [hl] at h; cases h
  | some ops => rw [hl] at h; exact ⟨ops, rfl, h⟩


/-- The candidate's step at `pc` of its region `D`: the agreeing set computed (`postAt`: it
    reads no register that may differ), covering the observed registers `V` and the agreeing sets
    of the successors (of every pc of `D` for a dynamic one). A pc fetching or decoding nothing
    has no step. -/
def inStepOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap)
    (V : RV64MixedLower.Reg → Bool) (pc : Word) : Bool :=
  match fetch pc with
  | none => true
  | some raw =>
    match decodeFetched raw with
    | none => true
    | some op =>
      match postAtA fetch K pc with
      | none => false
      | some a =>
        fAll a.2 && vLe V a.1 &&
          match staticSuccs pc raw.1 op with
          | some L => L.all fun q => vLe (vAt K q) a.1
          | none => dAll D fun q => vLe (vAt K q) a.1

/-- **The candidate's region scan with dead registers**: `inStepOk` at every byte of `D`. -/
def regionInOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap)
    (V : RV64MixedLower.Reg → Bool) : Bool :=
  dAll D (inStepOk fetch D K V)

theorem inStep_spec {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    {V : RV64MixedLower.Reg → Bool} {pc : Word} (h : inStepOk fetch D K V pc = true)
    {raw : Width × BitVec 32} {op : Operation} (hf : fetch pc = some raw)
    (hd : decodeFetched raw = some op) :
    ∃ a, postAtA fetch K pc = some a ∧ (∀ f, a.2 f = true) ∧
      (∀ r, V r = true → a.1 r = true) ∧
      ∀ q, (∀ L, staticSuccs pc raw.1 op = some L → q ∈ L) →
        (staticSuccs pc raw.1 op = none → D.mem q) → ∀ r, vAt K q r = true → a.1 r = true := by
  unfold inStepOk at h
  rw [hf] at h; simp only at h; rw [hd] at h; simp only at h
  cases hp : postAtA fetch K pc with
  | none => rw [hp] at h; cases h
  | some a =>
    rw [hp] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hF, hV⟩, hs⟩ := h
    refine ⟨a, rfl, flagBit_all _ hF, fun r hr => vLe_sound hV r hr, fun q hL hN r hr => ?_⟩
    cases hss : staticSuccs pc raw.1 op with
    | some L =>
      rw [hss] at hs
      exact vLe_sound (List.all_eq_true.mp hs q (hL L hss)) r hr
    | none =>
      rw [hss] at hs
      exact vLe_sound (dAll_mem hs (hN hss)) r hr

/-- No `ecall` in a scanned region. -/
theorem inStep_noEcall {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    {V : RV64MixedLower.Reg → Bool} {pc : Word} (h : inStepOk fetch D K V pc = true) :
    fetch pc ≠ some (.ordinary, 0x00000073) := by
  intro hf
  have hd : decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide
  obtain ⟨a, hp, _⟩ := inStep_spec h hf hd
  unfold postAtA at hp
  rw [hf] at hp; simp only at hp; rw [hd] at hp; simp at hp

/-- `step_congr_post` with any target set covered by the computed one. -/
theorem step_congr_postW {img : Image} {Z : Word → Prop} {K : DeadMap}
    {W : RV64MixedLower.Reg → Bool} {s s' t : RV64Mixed.State}
    (st : RV64Mixed.Step img Perm.top s s')
    {a : Ab RV64MixedLower.Reg} (hp : postAtA img.fetch K s.integer.pc = some a)
    (hF : ∀ f, a.2 f = true) (hcov : ∀ r, W r = true → a.1 r = true)
    (miss : ∀ raw op, img.fetch s.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ RV64MixedLower.evs (raw.1, op) s, MissesRd Z e)
    (ag : AgV (vAt K s.integer.pc) Z s t) :
    ∃ t', RV64Mixed.Step img Perm.top t t' ∧ AgV W Z s' t' := by
  cases st with
  | @exec raw op f d live allowed run =>
    obtain ⟨_, ops, hl, hpl⟩ := postAtA_spec hp f d
    have hrun : ∀ u : RV64Mixed.State, isa.runAt (raw.1, op) ops u =
        (RV64MixedLower.outcome (raw.1, op) u, RV64MixedLower.evs (raw.1, op) u) :=
      fun u => RV64MixedLower.lower_run (raw.1, op) ops u hl
    have miss' : ∀ e ∈ (isa.runAt (raw.1, op) ops s).2, MissesRd Z e := by
      rw [hrun]; exact miss raw op f d
    obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
      Lowered.exec_congr isa arM arM_le hl hpl ag miss'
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

theorem inDom_of_agV {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {D : Dom}
    {s t : RV64Mixed.State} (ag : AgV V Z s t) : inDom D s.integer ↔ inDom D t.integer := by
  unfold inDom; rw [agV_pc ag, (agV_parts ag).2.2.1]

/-- **The candidate's run with dead registers** (`regionInOk`): from a state in its region
    agreeing with another as `K` allows at its pc, with the same memory, its run in the region is
    matched by the other's, the ends agreeing on `V` and on memory. -/
theorem run_congrIn {E : SysEnv} {img : Image} {D : Dom} {K : DeadMap}
    {V : RV64MixedLower.Reg → Bool} (hscan : regionInOk img.fetch D K V = true) :
    ∀ {s s' t : RV64Mixed.State}, Core.Run (stepM E img) (fun u => inDom D u.integer) s s' →
      inDom D s.integer → AgV (vAt K s.integer.pc) (fun _ => False) s t →
      ∃ t', Core.Run (stepM E img) (fun u => inDom D u.integer) t t' ∧
        AgV V (fun _ => False) s' t' := by
  intro s s' t run
  induction run generalizing t with
  | done hn => intro hin; exact absurd hin hn
  | @step x x1 y hin st rest ih =>
    intro _ ag
    have hok := dAll_mem hscan hin.1
    have htin : inDom D t.integer := (inDom_of_agV ag).mp hin
    rcases st with sm | ⟨hf, _, _⟩
    · cases hsm : sm with
      | @exec raw op f d live allowed run =>
        obtain ⟨a, hp, hF, hV, hcov⟩ := inStep_spec hok f d
        have miss : ∀ raw' op', img.fetch x.integer.pc = some raw' →
            decodeFetched raw' = some op' →
            ∀ e ∈ RV64MixedLower.evs (raw'.1, op') x, MissesRd (fun _ => False) e := by
          intro _ _ _ _ e _
          cases e with
          | rd => intro _ _ h; exact h
          | wr => trivial
        have hsucc : ∀ L, staticSuccs x.integer.pc raw.1 op = some L → x1.integer.pc ∈ L :=
          fun L hL => step_succ sm f d hL
        by_cases h1 : inDom D x1.integer
        · obtain ⟨t1, st1, ag1⟩ := step_congr_postW (W := vAt K x1.integer.pc) sm hp hF
            (hcov _ hsucc (fun _ => h1.1)) miss ag
          obtain ⟨t', run', ag'⟩ := ih h1 ag1
          exact ⟨t', .step htin (stepM_of_step st1) run', ag'⟩
        · obtain ⟨t1, st1, ag1⟩ := step_congr_postW (W := V) sm hp hF hV miss ag
          cases rest with
          | done _ =>
            exact ⟨t1, .step htin (stepM_of_step st1) (.done fun h => h1 ((inDom_of_agV ag1).mpr h)),
              ag1⟩
          | step h _ _ => exact absurd h h1
    · exact absurd hf (inStep_noEcall hok)

/-! ## The dead map outside the region -/

/-- `deadStepOk` with the arity `arM` (`postAtA`): an opaque operation's destination joins the
    agreeing set (e.g. `mulw`, Zbb `sext.h`). -/
def deadStepOkA (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap) (pc : Word) : Bool :=
  match fetch pc with
  | some raw =>
    match decodeFetched raw with
    | some op =>
      match postAtA fetch K pc, staticSuccs pc raw.1 op with
      | some a, some L => fAll a.2 && L.all fun q => vLe (vAt K q) a.1
      | _, _ => false
    | none => true
  | none => true

theorem deadStepA_post {fetch : Word → Option (Width × BitVec 32)} {K : DeadMap} {pc : Word}
    (h : deadStepOkA fetch K pc = true) {raw : Width × BitVec 32} {op : Operation}
    (hf : fetch pc = some raw) (hd : decodeFetched raw = some op) :
    ∃ a L, postAtA fetch K pc = some a ∧ staticSuccs pc raw.1 op = some L ∧ fAll a.2 = true ∧
      ∀ q ∈ L, vLe (vAt K q) a.1 = true := by
  unfold deadStepOkA at h
  rw [hf] at h; simp only at h; rw [hd] at h; simp only at h
  cases hp : postAtA fetch K pc with
  | none => rw [hp] at h; cases h
  | some a =>
    cases hs : staticSuccs pc raw.1 op with
    | none => rw [hp, hs] at h; cases h
    | some L =>
      rw [hp, hs] at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨a, L, rfl, rfl, h.1, h.2⟩

/-- **The dead map with exceptions, the region's pcs skipped**: `deadOkX` at the pcs of `K`
    outside `D` (the region's pcs are the candidate's, scanned by `regionInOk`). -/
def deadOkXE (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap) (Xs : List Word) :
    Bool :=
  K.all fun p => decide (D.mem p.1) ||
    if fetch p.1 = some (.ordinary, 0x00000073) then deadSysOk K p.1
    else if Xs.contains p.1 then deadJumpOk fetch K p.1 else deadStepOkA fetch K p.1

/-- `deadOkXE` at one entry of the map (to split the scan of a long map). -/
def deadOkXEAt (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap)
    (Xs : List Word) (p : Word × List NoCompiler.Reg) : Bool :=
  decide (D.mem p.1) ||
    if fetch p.1 = some (.ordinary, 0x00000073) then deadSysOk K p.1
    else if Xs.contains p.1 then deadJumpOk fetch K p.1 else deadStepOkA fetch K p.1

theorem deadOkXE_eq (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap)
    (Xs : List Word) : deadOkXE fetch D K Xs = K.all (deadOkXEAt fetch D K Xs) := rfl

theorem deadOkXE_mem {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    {Xs : List Word} (h : deadOkXE fetch D K Xs = true) {pc : Word} {ks : List NoCompiler.Reg}
    (hk : K.lookup pc = some ks) (hD : ¬ D.mem pc) :
    (fetch pc = some (.ordinary, 0x00000073) → deadSysOk K pc = true) ∧
      (fetch pc ≠ some (.ordinary, 0x00000073) → Xs.contains pc = true → deadJumpOk fetch K pc = true) ∧
      (fetch pc ≠ some (.ordinary, 0x00000073) → Xs.contains pc = false → deadStepOkA fetch K pc = true) := by
  have := List.all_eq_true.mp h _ (lookup_mem hk)
  rw [Bool.or_eq_true] at this
  rcases this with hd | hc
  · exact absurd (by simpa using hd) hD
  refine ⟨fun he => ?_, fun he hx => ?_, fun he hx => ?_⟩
  · rw [if_pos he] at hc; exact hc
  · rw [if_neg he, if_pos hx] at hc; exact hc
  · rw [if_neg he, if_neg (by rw [hx]; decide)] at hc; exact hc

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **The dead-register step fact outside the region**: `DeadStepHyp` at the pcs outside `D`. -/
def DeadStepHypOut (D : Dom) (Z : Word → Prop) (K : DeadMap) : Prop :=
  ∀ l t l', ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.integer.pc →
    (K.lookup l.integer.pc).isSome = true →
    imgL.fetch l.integer.pc ≠ some (.ordinary, 0x00000073) →
    AgV (vAt K l.integer.pc) Z l t → RV64Mixed.Step imgL Perm.top l l' →
    ∃ t', RV64Mixed.Step imgL Perm.top t t' ∧ AgV (vAt K l'.integer.pc) Z l' t'

end

/-- **The scan outside the region with exceptions and H-deadjump give the step fact there.** -/
theorem deadStepHypOut_of_scanXE {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {D : Dom} {Z : Word → Prop} {K : DeadMap} {Xs : List Word}
    (hdead : deadOkXE imgL.fetch D K Xs = true) (hmiss : MissHypM E imgL P s0 D Z)
    (hjump : DeadJumpHyp E imgL P s0 K Xs) : DeadStepHypOut E imgL P s0 D Z K := by
  intro l t l' reach hl hD hk hs ag st
  cases hks : K.lookup l.integer.pc with
  | none => rw [hks] at hk; cases hk
  | some ks =>
    have ⟨_, hj, hstep⟩ := deadOkXE_mem hdead hks hD
    cases hx : Xs.contains l.integer.pc with
    | false =>
      have hk' := hstep hs hx
      cases st with
      | @exec raw op f d live allowed run =>
        obtain ⟨a, L, hp, hL, hF, hcov⟩ := deadStepA_post hk' f d
        have st' : RV64Mixed.Step imgL Perm.top l l' := .exec f d live allowed run
        exact step_congr_postW st' hp (flagBit_all _ hF)
          (fun r hr => vLe_sound (hcov _ (step_succ st' f d hL)) r hr) (hmiss l reach hl hD) ag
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

/-! ## The simulation with dead registers at the region's entry -/

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State}

/-- **The relational simulation with dead registers at the region's entry**: `simVS`, the dead
    map listing the region's pcs (the candidate's, `regionInOk` over its image) and the step fact
    outside the region only. -/
theorem simVSE {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (h : RegionEqV cL cR D e Pr V) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hin : regionInOk imgR.fetch D K V = true)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadStepHypOut E imgL P s0 D Z K)
    (hexit : ExitHyp E imgL P s0 D K V) (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) (InvV E imgL P s0 D e Z K) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r hi hl := by
    obtain ⟨reach, ag, hat⟩ := hi
    rw [vSt_live hl.2] at ag
    by_cases hD : D.mem l.integer.pc
    · have hpc := hat hl.2 hD
      obtain ⟨hsp, hral, hrout, hp⟩ := hentry l reach hl hpc
      have heL : Entry D e l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
      refine ⟨fun u => inDom D u.integer, fun u => inDom D u.integer,
        ⟨hD, hl.2⟩, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r0', hr0', ag0'⟩ := regionSegEq (E := E) h hbL hbR heL hp (agM_withRegs ag) l' run
      have hpc0 : (withRegs r l).integer.pc = l.integer.pc := (agV_pc ag).symm
      have hin0 : inDom D (withRegs r l).integer := (inDom_of_agV (agM_withRegs ag)).mp ⟨hD, hl.2⟩
      have ag0 : AgV (vAt K (withRegs r l).integer.pc) (fun _ => False) (withRegs r l) r := by
        rw [hpc0]; exact agV_withRegs ag
      obtain ⟨r', hr', ag''⟩ := run_congrIn hin hr0' hin0 ag0
      have ag' := agV_trans_none ag0' ag''
      have hend := run_last run
      refine ⟨r', hr', reach.trans (run_steps hsubL run), agV_mono ?_ ag',
        fun hl' hD' => absurd ⟨hD', hl'⟩ hend⟩
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hD, hl.2⟩
        have hnD : ¬ D.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
        exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
      · cases hx
    · refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← (agV_parts ag).2.2.1, ← agV_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') Z l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · cases hk : K.lookup l.integer.pc with
            | none =>
              rw [vAt_none hk] at ag
              obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hD) (hmiss l reach hl hD) ag
              exact ⟨r', stepM_of_step sr, agV_mono (fun _ _ => rfl) ag'⟩
            | some ks =>
              obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl hD (by rw [hk]; rfl) hs ag sm
              have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
                rw [← agV_pc ag]; exact hfetch _ hD
              exact ⟨r', stepM_of_step (step_transfer sr hf), agV_mono (vSt_le K l') ag'⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag', hcfi.2 l l' reach hl hD st⟩

/-- **Whole-program refinement in place with dead registers at the region's entry**: `refineVS`
    with the dead map listing the region's pcs, the candidate's words scanned (`regionInOk`). -/
theorem refineVSE {cL cR : Code} {D : Dom} {e : Word}
    {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (h : RegionEqV cL cR D e Pr V) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hin : regionInOk imgR.fetch D K V = true)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadStepHypOut E imgL P s0 D Z K)
    (hexit : ExitHyp E imgL P s0 D K V) (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) s0 r0 :=
  (simVSE h hbL hbR hfetch hsub hin hcfi hentry hmiss hstep hexit hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_mono (fun _ _ => rfl) ag0, hcfi.1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

/-- **H-sys with dead registers from H-sys**, when no pc of the dead map fetches as `ecall`: at a
    reached `ecall` every register agrees (`vAt` is everything), so `SysHypM`'s answer, equal but
    for memory in `Z`, agrees as the dead map allows after it. -/
theorem sysHypV_of_sysHypM {Z : Word → Prop} {K : DeadMap}
    (hK : ∀ p ∈ K, imgL.fetch p.1 ≠ some (.ordinary, 0x00000073))
    (hsys : SysHypM E imgL imgR P s0 Z) : SysHypV E imgL imgR P s0 Z K := by
  intro l r l' reach _ hf ag st
  have hv : vAt K l.integer.pc = fun _ => true := by
    cases hk : K.lookup l.integer.pc with
    | none => exact vAt_none hk
    | some ks => exact absurd hf (hK _ (lookup_mem hk))
  rw [hv] at ag
  obtain ⟨r', st', ag'⟩ := hsys l r l' reach hf ag st
  exact ⟨r', st', agV_mono (fun _ _ => rfl) ag'⟩

end

end NoCompiler.Rel.ReplaceMixed
