import NoCompiler.Rel.Replacement.Mixed.Cfi

/-!
Discharging **H-entry** of the table-free mixed replacement (docs/implementation/replacement-notes.md §13, §16) by
checks over the original's image.

H-entry (`EntryHypM`) asks, at every reached entry of the replaced region `D` (entry `e`): `sp`
16-aligned, `ra` 4-aligned and outside `D`, and the region's signature precondition. It follows
from an invariant of the original's reached states (`EntInv`): a running state in `D` is at a word
of the region with `sp` 16-aligned and `ra` 4-aligned and outside `D`. The invariant is shown by
induction over the run:
- **inside `D`** (`regionOk`, a scan of the region's words): every word is an ordinary integer
  instruction that writes neither `ra` nor `sp`, its static successors in `D` are words of the
  region, and its only dynamic jump is `ret` (to `ra`, outside `D`); no `ecall`;
- **entering `D`** from outside, by H-cfi (`CfiHyp`) at `e`:
  - no static step enters `D` (`cfiOk` scan with an `e'` outside `D`; for person no instruction
    outside the region has a static successor in it — requant is called by `auipc`+`jalr`);
  - a dynamic step (`jalr`, `ecall`) into `e` comes from a listed call site (**H-call**, input contract,
    `CallHyp`; supported by the address-taken scan `ReplaceMixedAddr`), each checked to be a 4-byte `jalr ra, …` whose return address is 4-aligned and
    outside `D` (`callOk`), so `ra` is that return address and `sp` is unchanged;
  - `sp` is 16-aligned at the call sites (**H-callsp**, input contract, `CallSpHyp`: a scan cannot give it,
    since the program also writes `sp` by `alloca`, frame-pointer restores and loads).
- the precondition: a signature without facts, capabilities or stack whose inputs are distinct
  plain variables (`freePre`) holds in every state (`pre_of_free`).
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv regionDL)

/-! ## Register effects of an integer instruction -/

/-- The register an integer instruction may write (`none`: none). -/
def rdOf : Instr → Option Reg
  | .lui rd _ | .auipc rd _ | .jal rd _ | .jalr rd _ _ | .load _ rd _ _ | .iop _ rd _ _
  | .addiw rd _ _ | .shift _ rd _ _ | .shiftw _ rd _ _ | .rop _ rd _ _ | .rwop _ rd _ _
  | .uop _ rd _ => some rd
  | .branch .. | .store .. | .ecall | .unimp => none

theorem setPc_reg (s : NoCompiler.State) (pc : Word) (r : Reg) : (s.setPc pc).reg r = s.reg r := rfl

theorem setMem_reg (s : NoCompiler.State) (m) (r : Reg) : (s.setMem m).reg r = s.reg r := rfl

/-- **An integer step keeps every register it does not write.** -/
theorem execInteger_reg {w : Width} {i : Instr} {u u' : NoCompiler.State}
    (h : RV64Mixed.execInteger w i u = some u') {r : Reg} (hr : rdOf i ≠ some r) :
    u'.reg r = u.reg r := by
  have hne : ∀ rd, rdOf i = some rd → r ≠ rd := fun rd h1 h2 => hr (h2 ▸ h1)
  unfold RV64Mixed.execInteger at h
  cases i with
  | jal rd off =>
    simp only at h; split at h
    · cases h; rw [setPc_reg, State.reg_setReg_other _ _ _ _ (hne rd rfl)]
    · cases h
  | jalr rd rs off =>
    simp only at h; split at h
    · cases h; rw [setPc_reg, State.reg_setReg_other _ _ _ _ (hne rd rfl)]
    · cases h
  | branch op a b off =>
    simp only at h; split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | ecall => simp [NoCompiler.exec] at h
  | unimp => simp [NoCompiler.exec] at h
  | store op a b off =>
    simp only at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [NoCompiler.exec] at hv
    split at hv
    · cases hv; rfl
    · cases hv
  | load op rd a off =>
    simp only at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [NoCompiler.exec] at hv
    split at hv
    · cases hv; rw [setPc_reg, setPc_reg, State.reg_setReg_other _ _ _ _ (hne rd rfl)]
    · cases hv
  | _ =>
    simp only at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [NoCompiler.exec, Option.some.injEq] at hv
    subst hv
    rw [setPc_reg, setPc_reg, State.reg_setReg_other _ _ _ _ (hne _ rfl)]

/-- The pc after an integer `jalr`. -/
theorem execInteger_jalr {w : Width} {rd rs : Reg} {off : BitVec 12} {u u' : NoCompiler.State}
    (h : RV64Mixed.execInteger w (.jalr rd rs off) u = some u') :
    u'.pc = (u.reg rs + off.signExtend 64) &&& ~~~1 ∧ (rd ≠ 0 → u'.reg rd = u.pc + w.bytes) := by
  unfold RV64Mixed.execInteger at h
  simp only at h; split at h
  · cases h
    exact ⟨rfl, fun h0 => by rw [setPc_reg, State.reg_setReg_same _ _ _ h0]⟩
  · cases h

/-! ## The checks -/

/-- A region instruction: writes neither `ra` nor `sp`, and its only dynamic jump is `ret`
    (`jalr x0, 0(ra)`); not `ecall`. -/
def keepsRS : Instr → Bool
  | .jalr rd rs off => rd == 0 && rs == Reg.ra && off == 0
  | .ecall => false
  | .branch .. | .store .. | .unimp => true
  | .lui rd _ | .auipc rd _ | .jal rd _ | .load _ rd _ _ | .iop _ rd _ _ | .addiw rd _ _
  | .shift _ rd _ _ | .shiftw _ rd _ _ | .rop _ rd _ _ | .rwop _ rd _ _ | .uop _ rd _ =>
    rd != Reg.ra && rd != Reg.sp

theorem keepsRS_rd {i : Instr} (hk : keepsRS i = true) :
    rdOf i ≠ some Reg.ra ∧ rdOf i ≠ some Reg.sp := by
  cases i with
  | jalr rd rs off =>
    simp only [keepsRS, Bool.and_eq_true, beq_iff_eq] at hk
    rw [hk.1.1]; simp only [rdOf]; decide
  | ecall => simp [keepsRS] at hk
  | branch | store | unimp => simp [rdOf]
  | _ =>
    simp only [keepsRS, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
    simp only [rdOf, ne_eq, Option.some.injEq]
    exact hk

/-- The word at `pc` of the region `D` (entry `e`): an ordinary integer instruction that keeps
    `ra` and `sp` (`keepsRS`), whose static successors in `D` are words of the region. -/
def regionOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (e pc : Word) : Bool :=
  match fetch pc with
  | some (.ordinary, w) =>
    match decodeFetched (.ordinary, w) with
    | some (.integer i) =>
      keepsRS i &&
        match staticSuccs pc .ordinary (.integer i) with
        | some L => L.all fun t => !decide (D.mem t) || (t - e).toNat % 4 == 0
        | none => true
    | _ => false
  | _ => false

/-- A call site of the region: a 4-byte `jalr ra, off(rs)` whose return address is 4-aligned and
    outside `D`. -/
def callOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (pc : Word) : Bool :=
  match fetch pc with
  | some (.ordinary, w) =>
    match decodeFetched (.ordinary, w) with
    | some (.integer (.jalr rd _ _)) =>
      rd == Reg.ra && (pc + 4).toNat % 4 == 0 && !decide (D.mem (pc + 4))
    | _ => false
  | _ => false

/-- A signature with no facts, capabilities or stack, whose input registers carry distinct plain
    variables: its precondition holds in every state (`pre_of_free`). -/
def freePre (σ : Typed.Sig) : Bool :=
  (match σ.pre with | .tt => true | _ => false) && σ.entryCaps.isEmpty && σ.stack == 0 &&
    σ.inRegs.all (fun p => p.2.const == 0 && match p.2.terms with | [(1, _)] => true | _ => false) &&
    σ.inRegs.all (fun p => σ.inRegs.all fun q => p.2 != q.2 || p.1 == q.1)

/-- The valuation reading each input variable from its register. -/
def freeVal (σ : Typed.Sig) (s : NoCompiler.State) : Typed.Val := fun x =>
  match σ.inRegs.find? (fun p => p.2 == Typed.IExpr.var x) with
  | some p => (s.reg p.1).toNat
  | none => 0

/-- **The precondition of a `freePre` signature holds in every state.** -/
theorem pre_of_free {σ : Typed.Sig} (h : freePre σ = true) (T : Typed.TokEnv)
    (s : NoCompiler.State) : ∃ a : Typed.Val × Typed.TokFp, σ.Pre T a.1 a.2 s := by
  simp only [freePre, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hpre, hcaps⟩, hst⟩, hvar⟩, hdist⟩ := h
  refine ⟨(freeVal σ s, fun _ => []), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hc, ht⟩ := hvar p hp
    obtain ⟨r, ⟨c, ts⟩⟩ := p
    simp only at hc ht ⊢
    subst hc
    match ts, ht with
    | [(1, x)], _ =>
      have hfind : ∃ q, σ.inRegs.find? (fun p => p.2 == Typed.IExpr.var x) = some q := by
        apply Option.isSome_iff_exists.mp
        rw [List.find?_isSome]
        exact ⟨_, hp, by simp [Typed.IExpr.var]⟩
      obtain ⟨q, hq⟩ := hfind
      have hqm := List.mem_of_find?_eq_some hq
      have hqe : q.2 = Typed.IExpr.var x := by simpa using List.find?_some hq
      have hr : q.1 = r := by
        rcases hdist q hqm ⟨r, ⟨0, [(1, x)]⟩⟩ hp with h1 | h1
        · exact absurd (hqe.trans rfl) h1
        · exact h1
      simp only [Typed.HasInt, Typed.IExpr.eval, freeVal, hq, hr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero, Int.zero_add]
  · show Typed.Constr.eval _ σ.pre = true
    revert hpre; cases σ.pre <;> simp [Typed.Constr.eval]
  · intro c hc; rw [List.isEmpty_iff.mp hcaps] at hc; cases hc
  · intro i j hi; rw [List.isEmpty_iff.mp hcaps] at hi; cases hi
  · intro c hc; rw [List.isEmpty_iff.mp hcaps] at hc; cases hc
  · rw [hst]; exact Nat.zero_le _

/-- `f` at the `n` words `pc, pc + 4, …`. -/
def scan4 (f : Word → Bool) (pc : Word) : Nat → Bool
  | 0 => true
  | k + 1 => f pc && scan4 f (pc + 4) k

theorem scan4_sound {f : Word → Bool} : ∀ {pc : Word} {n : Nat}, scan4 f pc n = true →
    ∀ x : Word, (x - pc).toNat < 4 * n → (x - pc).toNat % 4 = 0 → f x = true
  | _, 0, _, _, h1, _ => absurd h1 (by omega)
  | pc, n + 1, h, x, h1, h2 => by
    simp only [scan4, Bool.and_eq_true] at h
    by_cases e : x = pc
    · exact e ▸ h.1
    · refine scan4_sound h.2 x ?_ ?_
      · have : (x - pc).toNat ≠ 0 := fun h0 => e (by bv_omega)
        have : (x - (pc + 4)).toNat = (x - pc).toNat - 4 := by bv_omega
        omega
      · have : (x - pc).toNat ≠ 0 := fun h0 => e (by bv_omega)
        have : (x - (pc + 4)).toNat = (x - pc).toNat - 4 := by bv_omega
        omega

/-- `f` at the `n` halfwords `pc, pc + 2, …`. -/
def scan2 (f : Word → Bool) (pc : Word) : Nat → Bool
  | 0 => true
  | k + 1 => f pc && scan2 f (pc + 2) k

theorem scan2_sound {f : Word → Bool} : ∀ {pc : Word} {n : Nat}, scan2 f pc n = true →
    ∀ x : Word, (x - pc).toNat < 2 * n → (x - pc).toNat % 2 = 0 → f x = true
  | _, 0, _, _, h1, _ => absurd h1 (by omega)
  | pc, n + 1, h, x, h1, h2 => by
    simp only [scan2, Bool.and_eq_true] at h
    by_cases e : x = pc
    · exact e ▸ h.1
    · have : (x - pc).toNat ≠ 0 := fun h0 => e (by bv_omega)
      have : (x - (pc + 2)).toNat = (x - pc).toNat - 2 := by bv_omega
      exact scan2_sound h.2 x (by omega) (by omega)

/-! ## The invariant -/

theorem decode_ecall : decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by
  decide +kernel

/-- A run from `a` keeps a property preserved by every step taken from a state reached from `a`. -/
theorem steps_inv {σ : Type} {step : σ → σ → Prop} {D Q : σ → Prop} {a b : σ}
    (h : Core.Steps step D a b) (hq : Q a)
    (hs : ∀ x y, Core.Steps step D a x → D x → step x y → Q x → Q y) : Q b := by
  induction h with
  | refl => exact hq
  | step hd st _ ih =>
    exact ih (hs _ _ (.refl _) hd st hq)
      fun x y r hx sxy qx => hs x y (.step hd st r) hx sxy qx

/-- A machine step: the fetched instruction, decoded, executed. -/
theorem step_inv {img : Image} {P : Perm} {s t : RV64Mixed.State} (st : RV64Mixed.Step img P s t) :
    ∃ raw op, img.fetch s.integer.pc = some raw ∧ decodeFetched raw = some op ∧
      RV64Mixed.Allowed P op s ∧ RV64Mixed.exec raw.1 op s = some t := by
  cases st with
  | exec f d _ a r => exact ⟨_, _, f, d, a, r⟩

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- The invariant: a running state in `D` is at a word of the region (entry `e`), with `sp`
    16-aligned and `ra` 4-aligned and outside `D`. -/
def EntInv (D : Dom) (e : Word) (l : RV64Mixed.State) : Prop :=
  live l → D.mem l.integer.pc → (l.integer.pc - e).toNat % 4 = 0 ∧
    aligned (l.integer.reg Reg.sp) 16 ∧ aligned (l.integer.reg Reg.ra) 4 ∧
    ¬ D.mem (l.integer.reg Reg.ra)

/-- **H-call** (input contract): a step of a reached running state outside `D` with a dynamic
    instruction (`jalr`, or `ecall`, answered by the environment) that lands at the entry `e`
    comes from one of the call sites `S`. **The original program enters the replaced function
    dynamically only from its listed call sites.** Supported by the address-taken scan
    (`Rel/ReplaceMixedAddr`). -/
def CallHyp (D : Dom) (e : Word) (S : List Word) : Prop :=
  ∀ l l', ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.integer.pc → stepM E imgL l l' →
    live l' → l'.integer.pc = e →
    (∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      staticSuccs l.integer.pc raw.1 op = none) →
    l.integer.pc ∈ S

/-- **H-callsp** (input contract): at a reached running state at a call site, `sp` is
    16-aligned. **The original program keeps the stack pointer 16-aligned at its calls of the
    replaced function.** -/
def CallSpHyp (S : List Word) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → l.integer.pc ∈ S → aligned (l.integer.reg Reg.sp) 16

variable {E imgL P s0}

theorem ret_target {ra : Word} (h : aligned ra 4) :
    (ra + (0 : BitVec 12).signExtend 64) &&& ~~~1 = ra := by
  simp only [aligned] at h
  have h0 : (0 : BitVec 12).signExtend 64 = 0 := by decide
  rw [h0, show ra + (0 : Word) = ra from by simp]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have : ra.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero]
      have : ra.toNat % 2 = 0 := by omega
      simp [Nat.one_and_eq_mod_two, this]
    rw [this, Bool.false_and]
  · simp [hi, hi0]

/-- **The invariant holds at every reached state.** -/
theorem entInv_reached {D : Dom} {e e' : Word} {S : List Word}
    (hcfi : CfiHyp E imgL P s0 D e)
    (hscan : ∀ pc, cfiOk imgL.fetch D e' pc = true) (he' : ¬ D.mem e')
    (hreg : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → regionOk imgL.fetch D e pc = true)
    (hcalls : ∀ pc ∈ S, callOk imgL.fetch D pc = true)
    (h0 : EntInv D e s0) (hcall : CallHyp E imgL P s0 D e S) (hsp : CallSpHyp E imgL P s0 S)
    {l : RV64Mixed.State} (reach : ReachedM E imgL P s0 l) : EntInv D e l := by
  refine steps_inv reach h0 fun l l' rl hl st J => ?_
  intro hl' hD'
  by_cases hD : D.mem l.integer.pc
  · -- inside the region
    obtain ⟨hal, hsp0, hra4, hraD⟩ := J hl.2 hD
    have hr := hreg _ hD hal
    unfold regionOk at hr
    rcases st with sm | ⟨f, _, _⟩
    · obtain ⟨raw, op, f, d, ha, run⟩ := step_inv sm
      rw [f] at hr
      obtain ⟨wd, w⟩ := raw
      cases wd with
      | compressed => simp at hr
      | ordinary =>
        simp only at hr
        rw [d] at hr
        cases op with
        | integer i =>
          simp only [Bool.and_eq_true] at hr
          obtain ⟨hk, hs⟩ := hr
          simp only [RV64Mixed.exec] at run
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
          have hkr : ∀ r, (r = Reg.ra ∨ r = Reg.sp) → u.reg r = l.integer.reg r := by
            intro r hr
            have := keepsRS_rd hk
            rcases hr with rfl | rfl
            · exact execInteger_reg hu this.1
            · exact execInteger_reg hu this.2
          cases hsc : staticSuccs l.integer.pc .ordinary (.integer i) with
          | some L =>
            rw [hsc] at hs
            have hmem := step_succ sm f d hsc
            have hnj : ∀ rs off, i ≠ .jalr 0 rs off := by
              rintro rs off rfl; simp [staticSuccs, succI] at hsc
            have := List.all_eq_true.mp hs _ hmem
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              beq_iff_eq] at this
            refine ⟨this.resolve_left (fun h => h hD'), ?_, ?_, ?_⟩
            · show aligned (u.reg Reg.sp) 16
              rw [hkr _ (.inr rfl)]; exact hsp0
            · show aligned (u.reg Reg.ra) 4
              rw [hkr _ (.inl rfl)]; exact hra4
            · show ¬ D.mem (u.reg Reg.ra)
              rw [hkr _ (.inl rfl)]; exact hraD
          | none =>
            -- a dynamic jump of the region: `ret`
            cases i with
            | jalr rd rs off =>
              simp only [keepsRS, Bool.and_eq_true, beq_iff_eq] at hk
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
              have ⟨hpc, _⟩ := execInteger_jalr hu
              exact absurd (show D.mem u.pc from hD') (by rw [hpc, ret_target hra4]; exact hraD)
            | ecall => simp [keepsRS] at hk
            | _ => simp [staticSuccs, succI] at hsc
        | _ => simp at hr
    · rw [f] at hr; dsimp only at hr; rw [decode_ecall] at hr; simp [keepsRS] at hr
  · -- entering the region: at its entry
    have hpc : l'.integer.pc = e := hcfi.2 l l' rl hl hD st hl' hD'
    by_cases hdy : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
        staticSuccs l.integer.pc raw.1 op = none
    · have hS := hcall l l' rl hl hD st hl' hpc hdy
      have hc := hcalls _ hS
      have hsp1 := hsp l rl hl hS
      unfold callOk at hc
      rcases st with sm | ⟨f, _, _⟩
      · obtain ⟨raw, op, f, d, _, run⟩ := step_inv sm
        rw [f] at hc
        obtain ⟨wd, w⟩ := raw
        cases wd with
        | compressed => simp at hc
        | ordinary =>
          simp only at hc
          rw [d] at hc
          cases op with
          | integer i =>
            cases i with
            | jalr rd rs off =>
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                decide_eq_false_iff_not] at hc
              obtain ⟨⟨rfl, h4⟩, hout⟩ := hc
              simp only [RV64Mixed.exec] at run
              obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
              have hra := (execInteger_jalr hu).2 (by decide)
              have hsp2 : u.reg Reg.sp = l.integer.reg Reg.sp :=
                execInteger_reg hu (by simp [rdOf]; decide)
              show (u.pc - e).toNat % 4 = 0 ∧ aligned (u.reg Reg.sp) 16 ∧
                aligned (u.reg Reg.ra) 4 ∧ ¬ D.mem (u.reg Reg.ra)
              have hw : (Width.ordinary).bytes = 4 := rfl
              rw [hra, hsp2, hw]
              exact ⟨by rw [show u.pc = e from hpc]; simp, hsp1, h4, hout⟩
            | _ => simp at hc
          | _ => simp at hc
      · rw [f] at hc; dsimp only at hc; rw [decode_ecall] at hc; simp at hc
    · exfalso
      have hex : ∃ raw op, imgL.fetch l.integer.pc = some raw ∧ decodeFetched raw = some op ∧
          staticSuccs l.integer.pc raw.1 op ≠ none := by
        apply Classical.byContradiction; intro hn; apply hdy; intro raw op hf hd
        apply Classical.byContradiction; intro hne; exact hn ⟨raw, op, hf, hd, hne⟩
      obtain ⟨raw, op, hf, hd, hL⟩ := hex
      obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hL
      rcases st with sm | ⟨f, _, _⟩
      · have hmem := step_succ sm hf hd hL
        have hc := hscan l.integer.pc
        simp only [cfiOk, hD, decide_false, Bool.false_or, hf, hd, hL, List.all_eq_true] at hc
        have := hc _ hmem
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
        rcases this with h | h
        · exact h hD'
        · exact he' (h ▸ hD')
      · rw [f] at hf; cases hf
        rw [decode_ecall] at hd; cases hd
        simp [staticSuccs, succI] at hL

variable (E imgL P s0) in
/-- **H-pre** (input contract): at a reached running state at the entry, the original's
    precondition holds (ranges of the arguments, the memory its borrows name, its stack frame):
    **every caller passes arguments the replaced function's signature admits.** A signature with
    no facts, capabilities or stack over plain variables has it for free (`preHyp_of_free`). -/
def PreHyp (fL : Typed.Fn) (T : Typed.TokEnv) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → l.integer.pc = fL.entry →
    ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l.integer

theorem preHyp_of_free {fL : Typed.Fn} {T : Typed.TokEnv} (h : freePre fL.sig = true) :
    PreHyp E imgL P s0 fL T :=
  fun l _ _ _ => pre_of_free h T l.integer

/-- **H-entry from the checks**, with the input contracts H-call (`CallHyp`), H-callsp
    (`CallSpHyp`) and H-pre (`PreHyp`). -/
theorem entryHyp_of_scanP {fL : Typed.Fn} (T : Typed.TokEnv) {e' : Word} {S : List Word}
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry)
    (hscan : ∀ pc, cfiOk imgL.fetch (regionDL fL []) e' pc = true)
    (he' : ¬ (regionDL fL []).mem e')
    (hreg : ∀ pc, (regionDL fL []).mem pc → (pc - fL.entry).toNat % 4 = 0 →
      regionOk imgL.fetch (regionDL fL []) fL.entry pc = true)
    (hcalls : ∀ pc ∈ S, callOk imgL.fetch (regionDL fL []) pc = true)
    (hpre : PreHyp E imgL P s0 fL T) (hent : (regionDL fL []).mem fL.entry)
    (h0 : EntInv (regionDL fL []) fL.entry s0)
    (hcall : CallHyp E imgL P s0 (regionDL fL []) fL.entry S) (hsp : CallSpHyp E imgL P s0 S) :
    EntryHypM E imgL P s0 fL T := by
  intro l reach hl hpc
  have hD : (regionDL fL []).mem l.integer.pc := hpc ▸ hent
  obtain ⟨_, h1, h2, h3⟩ := entInv_reached hcfi hscan he' hreg hcalls h0 hcall hsp reach hl.2 hD
  exact ⟨h1, h2, h3, hpre l reach hl hpc⟩

/-- **H-entry from the checks**, with the input contracts H-call (`CallHyp`) and H-callsp (`CallSpHyp`). -/
theorem entryHyp_of_scan {fL : Typed.Fn} (T : Typed.TokEnv) {e' : Word} {S : List Word}
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry)
    (hscan : ∀ pc, cfiOk imgL.fetch (regionDL fL []) e' pc = true)
    (he' : ¬ (regionDL fL []).mem e')
    (hreg : ∀ pc, (regionDL fL []).mem pc → (pc - fL.entry).toNat % 4 = 0 →
      regionOk imgL.fetch (regionDL fL []) fL.entry pc = true)
    (hcalls : ∀ pc ∈ S, callOk imgL.fetch (regionDL fL []) pc = true)
    (hfree : freePre fL.sig = true) (hent : (regionDL fL []).mem fL.entry)
    (h0 : EntInv (regionDL fL []) fL.entry s0)
    (hcall : CallHyp E imgL P s0 (regionDL fL []) fL.entry S) (hsp : CallSpHyp E imgL P s0 S) :
    EntryHypM E imgL P s0 fL T := by
  intro l reach hl hpc
  have hD : (regionDL fL []).mem l.integer.pc := hpc ▸ hent
  obtain ⟨_, h1, h2, h3⟩ := entInv_reached hcfi hscan he' hreg hcalls h0 hcall hsp reach hl.2 hD
  exact ⟨h1, h2, h3, pre_of_free hfree T l.integer⟩

end

end NoCompiler.Rel.ReplaceMixed
