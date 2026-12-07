import Unzip.Prog.Rel
import Unzip.Prog.Agree
import Unzip.Prog.Bitfield

/-!
# The regions of the context

At an entry pc the context hands over to a region proof (`RegionOk`): crc32's entry (`cbz`, and
the null path at a different address in each file), crc32's loop (the M1 proof, `Code.relSimZ`,
with the memories differing in crc32's bytes), and the 52 bitfield moves whose destination
register may differ (`bf_agree`).
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace NoCompiler.Unzip
open NoCompiler.A64.Lower (Slot view)

attribute [local instance] IsaLowering.decR

/-! ## The context step against the region proofs' step -/

theorem step_iff {c : _} {cW : Word → Option Arm64.Instr} {s t : Arm64.State}
    (hc : cW s.pc = A64.instrAt c s.pc) (hx : A64.extAt c s.pc = none)
    (hs : A64.instrAt c s.pc ≠ some (.system false 0#16)) :
    Ctx.step L cW P s t ↔ A64.Step c P s t := by
  cases hi : A64.instrAt c s.pc with
  | none =>
    constructor
    · rintro ⟨i, h, -⟩
      change cW s.pc = some i at h
      rw [hc, hi] at h; cases h
    · intro h
      cases h with
      | exec _ h' => rw [hi] at h'; cases h'
      | ext _ h' => rw [hx] at h'; cases h'
      | svc _ h' => rw [hi] at h'; cases h'
  | some i =>
    rw [NoCompiler.Rel.ReplaceCtxA64.checkedStep_iff hi (fun e => hs (by rw [hi, e]))]
    unfold Ctx.step
    rw [NoCompiler.Rel.ReplaceCtxA64.pc_eq, hc]

theorem run_of {c : _} {cW : Word → Option Arm64.Instr} {D : Arm64.State → Prop}
    (h : ∀ s, D s → cW s.pc = A64.instrAt c s.pc ∧ A64.extAt c s.pc = none ∧
      A64.instrAt c s.pc ≠ some (.system false 0#16))
    {s t : Arm64.State} (run : Run (Ctx.step L cW P) D s t) : Run (A64.Step c P) D s t := by
  induction run with
  | done h => exact .done h
  | step hs st _ ih =>
    obtain ⟨a, b, c⟩ := h _ hs
    exact .step hs ((step_iff a b c).1 st) ih

theorem run_to {c : _} {cW : Word → Option Arm64.Instr} {D : Arm64.State → Prop}
    (h : ∀ s, D s → cW s.pc = A64.instrAt c s.pc ∧ A64.extAt c s.pc = none ∧
      A64.instrAt c s.pc ≠ some (.system false 0#16))
    {s t : Arm64.State} (run : Run (A64.Step c P) D s t) : Run (Ctx.step L cW P) D s t := by
  induction run with
  | done h => exact .done h
  | step hs st _ ih =>
    obtain ⟨a, b, c⟩ := h _ hs
    exact .step hs ((step_iff a b c).2 st) ih

/-- At every byte of crc32's loop region the table's code is the region proof's. -/
def loopCodeL : Bool :=
  (List.range 0xf8).all fun k =>
    let p := 0x21cb30#64 + BitVec.ofNat 64 k
    decide (cWL p = A64.instrAt Code.codeL p) && (A64.extAt Code.codeL p).isNone &&
      decide (A64.instrAt Code.codeL p ≠ some (.system false 0#16))

def loopCodeR : Bool :=
  (List.range 0x48).all fun k =>
    let p := 0x21cb30#64 + BitVec.ofNat 64 k
    decide (cWR p = A64.instrAt Code.codeR p) && (A64.extAt Code.codeR p).isNone &&
      decide (A64.instrAt Code.codeR p ≠ some (.system false 0#16))

theorem loopCodeL_ok : loopCodeL = true := by decide +kernel
theorem loopCodeR_ok : loopCodeR = true := by decide +kernel

theorem dom_off {n : Nat} {p : Word} (h : Dom.mem [(0x21cb30#64, n)] p) :
    p = 0x21cb30#64 + BitVec.ofNat 64 (p - 0x21cb30#64).toNat ∧ (p - 0x21cb30#64).toNat < n := by
  refine ⟨?_, by simpa [Dom.mem] using h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem codeL_at {s : Arm64.State} (h : A64.InD Code.DL s) :
    cWL s.pc = A64.instrAt Code.codeL s.pc ∧ A64.extAt Code.codeL s.pc = none ∧
      A64.instrAt Code.codeL s.pc ≠ some (.system false 0#16) := by
  obtain ⟨e, hk⟩ := dom_off h.1
  have := List.all_eq_true.mp loopCodeL_ok _ (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
  rw [e]
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem codeR_at {s : Arm64.State} (h : A64.InD Code.DR s) :
    cWR s.pc = A64.instrAt Code.codeR s.pc ∧ A64.extAt Code.codeR s.pc = none ∧
      A64.instrAt Code.codeR s.pc ≠ some (.system false 0#16) := by
  obtain ⟨e, hk⟩ := dom_off h.1
  have := List.all_eq_true.mp loopCodeR_ok _ (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
  rw [e]
  exact ⟨this.1.1, this.1.2, this.2⟩

/-! ## Table facts at crc32's points -/

theorem row_cb0c : T.row 0x21cb0c#64 = none ∧ bfMask.lookup 0x21cb0c#64 = none := by decide +kernel
theorem row_cb30 : T.row 0x21cb30#64 = none ∧ bfMask.lookup 0x21cb30#64 = none := by decide +kernel
theorem row_cb10 : T.row 0x21cb10#64 = some 1536 ∧ Ctx.okPt C 0x21cb10#64 = true := by
  decide +kernel
/-- At each of crc32's return sites: only x9 and x10 may differ, the point is admitted, and it
    lies outside both loop regions. -/
def retSitesOk : Bool :=
  returnSites.all fun q => decide (T.row q = some 1536) && Ctx.okPt C q &&
    !decide (Code.DL.mem q) && !decide (Code.DR.mem q) &&
    !decide (q = 0x21cb0c#64) && !decide (q = 0x21cc28#64) && !decide (q = 0x21cc2c#64) &&
    !decide (q = 0x21cb78#64) && !decide (q = 0x21cb7c#64)

theorem retSitesOk_eq : retSitesOk = true := by decide +kernel

theorem rows_ret (q : Word) (h : q ∈ returnSites) :
    T.row q = some 1536 ∧ Ctx.okPt C q = true := by
  have := List.all_eq_true.mp retSitesOk_eq q h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2⟩

theorem ret_out (q : Word) (h : q ∈ returnSites) : ¬ Code.DL.mem q ∧ ¬ Code.DR.mem q := by
  have := List.all_eq_true.mp retSitesOk_eq q h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact ⟨this.1.1.1.1.1.1.2, this.1.1.1.1.1.2⟩

theorem ret_ne (q : Word) (h : q ∈ returnSites) : q ≠ 0x21cb0c#64 ∧ q ≠ 0x21cc28#64 ∧
    q ≠ 0x21cc2c#64 ∧ q ≠ 0x21cb78#64 ∧ q ≠ 0x21cb7c#64 := by
  have := List.all_eq_true.mp retSitesOk_eq q h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact ⟨this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem agr_none {q : Word} (h : T.row q = none) :
    C.agr q = dec ((bfMask.lookup q).getD x9x10) := by
  simp only [C, SegTable.cert, h]; rfl

theorem agr_x9x10 {q : Word} (h : T.row q = none ∧ bfMask.lookup q = none) :
    C.agr q = dec x9x10 := by
  rw [agr_none h.1, h.2]; rfl

theorem agr_1536 {q : Word} (h : T.row q = some 1536) : C.agr q = dec x9x10 := by
  simp only [C, SegTable.cert, h]; rfl

theorem decF : (dec x9x10).2 = allF := by funext f; rfl

theorem decF' {m : Nat} (hm : m.testBit 31 = false) : (dec m).2 = allF := by
  funext f; simp [dec, hm, allF]

theorem live_iff {s : Arm64.State} : live (view s).aux = true ↔ s.status = .Running := by
  simp only [live, NoCompiler.Rel.ReplaceCtxA64.live, view]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem kvIn_of {q : Word} (h : T.row q = some 1536) : C.kvIn q = [] := by
  have : q ≠ 0x21cb0c#64 := by
    rintro rfl
    rw [row_cb0c.1] at h; cases h
  show kvInF q = []
  unfold kvInF
  rw [if_neg this]


/-- A related pair at a point whose row is `x9x10`. -/
theorem rel_of {G : Arm64.State → Prop} {l r : Arm64.State} (g : G l) (hr : T.row l.pc = some 1536)
    (hp : Ctx.okPt C l.pc = true) (hk : C.kv l.pc = []) (ag : MAgree (dec x9x10).1 allF Zc (view l) (view r)) :
    Rel G l r := by
  refine ⟨g, ?_, ?_⟩
  · change MAgree (C.agr l.pc).1 (C.agr l.pc).2 Zc (view l) (view r)
    rw [agr_1536 hr, decF]; exact ag
  · intro _
    refine ⟨hp, fun _ => ⟨?_, ?_⟩⟩
    · intro rv hrv; change rv ∈ C.kv l.pc at hrv; rw [hk] at hrv; cases hrv
    · intro rv hrv; change rv ∈ C.kvIn l.pc at hrv; rw [kvIn_of hr] at hrv; cases hrv

theorem agree_atM {G : Arm64.State → Prop} {l r : Arm64.State} {m : Nat} (inv : Rel G l r) (h : C.agr l.pc = dec m)
    (hm : m.testBit 31 = false) : MAgree (dec m).1 allF Zc (view l) (view r) := by
  have ag := inv.2.1
  change MAgree (C.agr l.pc).1 (C.agr l.pc).2 Zc (view l) (view r) at ag
  rwa [h, decF' hm] at ag

theorem agree_at {G : Arm64.State → Prop} {l r : Arm64.State} (inv : Rel G l r) (h : C.agr l.pc = dec x9x10) :
    MAgree (dec x9x10).1 allF Zc (view l) (view r) :=
  agree_atM inv h rfl

/-- The region's exit as the context's agreement. -/
theorem agree_of_exit {Z Rt : Word → Prop} {l r : Arm64.State} (h : Code.Exit Z Rt l r) :
    MAgree (dec x9x10).1 allF Z (view l) (view r) := by
  obtain ⟨hpc, -, hsp, hm, hr, hfl, haux, -, -, -⟩ := h
  refine ⟨?_, ?_, ?_, hpc, haux⟩
  · intro x hx
    cases x with
    | gpr j =>
      rw [dec_gpr] at hx
      simp only [bne_iff_ne, Bool.and_eq_true, ne_eq] at hx
      have := hr j hx.1 hx.2
      simpa [view, Arm64.RegFile.read, rg] using this
    | sp => exact hsp
    | _ => rfl
  · intro f _; simp [view, hfl]
  · intro a ha; exact hm a ha

theorem text_of_dom {n : Nat} (hn : n ≤ 0x200) {p : Word} (h : Dom.mem [(0x21cb30#64, n)] p) :
    inText p = true := by
  obtain ⟨e, hk⟩ := dom_off h
  rw [e]
  generalize (p - 0x21cb30#64).toNat = k at hk
  have : (0x21cb30#64 + BitVec.ofNat 64 k).toNat = 0x21cb30 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  simp only [inText, this, decide_eq_true_eq]; omega

/-! ## crc32's loop (entry 0x21cb30): the M1 proof with the zone -/

theorem regionLoop (G : Arm64.State → Prop) (hc : Closed G) (h : Hyps G) : RegionOk G 0x21cb30#64 := by
  intro l r inv hpc hin
  have ag := agree_at inv (by rw [hpc]; exact agr_x9x10 row_cb30)
  have g := inv.1
  have hs : l.status = .Running := live_iff.1 hin.2
  obtain ⟨ht, hret, hf, hz⟩ := h.crcLoop l g hpc
  have cut : Code.Cut Zc (· ∈ returnSites) 0 0x21cb30#64 0x21cb30#64 l r := by
    refine ⟨l, r.mem, l.pstate, rg l 8#5, rg l 9#5, rg l 10#5, rg l 19#5, rg l 20#5, rg r 9#5,
      rg r 10#5, ?_, ?_, ⟨hs, ht, ret_out _ hret⟩, ⟨fun a ha => (ag.mem a ha).symm, ?_⟩, hf, hz,
      Nat.zero_le _, hret⟩
    · rw [← hpc]; exact (St_self l).symm
    · rw [← hpc]; exact eq_of_agree ag
    · exact (congrArg (fun s : Arm64.State => s.mem) ag.aux).symm
  refine ⟨A64.InD Code.DL, A64.InD Code.DR, ⟨by rw [hpc]; decide, hs⟩, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨text_of_dom (by decide) hu.1, live_iff.2 hu.2⟩
  · intro u hu
    exact ⟨text_of_dom (by decide) hu.1, live_iff.2 hu.2⟩
  · intro l' runL
    obtain ⟨r', runR, ex⟩ := (Code.relSimZ Zc (· ∈ returnSites)).match_finished_run (.inl cut)
      (run_of (fun _ hs => codeL_at hs) runL)
    refine ⟨r', run_to (fun _ hs => codeR_at hs) runR, ?_⟩
    obtain ⟨ha, hp⟩ := rows_ret _ ex.2.2.2.2.2.2.2.2.2
    exact rel_of (hc.run g runL) ha hp (kv_ret ex.2.2.2.2.2.2.2.2.2) (agree_of_exit ex)

/-! ## One context step at a known instruction -/

theorem step_eq {cW : Word → Option Arm64.Instr} {s t : Arm64.State} {i : Arm64.Instr}
    (hc : cW s.pc = some i) (h : Ctx.step L cW P s t) : t = A64.exec i s := by
  obtain ⟨j, hj, -, he⟩ := h
  change cW s.pc = some j at hj
  rw [hc] at hj; cases hj
  change A64.Lower.execute i s = some t at he
  unfold A64.Lower.execute at he
  split at he
  · cases he; rfl
  · cases he

theorem step_mk {cW : Word → Option Arm64.Instr} {s : Arm64.State} {i : Arm64.Instr}
    (hc : cW s.pc = some i) (hs : s.status = .Running) (hp : A64.access i s = .pure)
    (ht : (A64.exec i s).status = .Running) : Ctx.step L cW P s (A64.exec i s) := by
  refine ⟨i, hc, ?_, ?_⟩
  · change A64.InstrOk P i s
    unfold A64.InstrOk; rw [hp]; trivial
  · change A64.Lower.execute i s = some (A64.exec i s)
    simp [A64.Lower.execute, hs, ht]

section
variable {V : Slot → Bool} {F : FlagBit → Bool} {Z : Word → Prop} {l r : Arm64.State}

theorem agree_setR (ag : MAgree V F Z (view l) (view r)) (j : BitVec 5) (v : Word) :
    MAgree V F Z (view (setR l j v)) (view (setR r j v)) := by
  refine ⟨?_, ag.flag, ag.mem, ag.pc, ag.aux⟩
  intro x hx
  cases x with
  | gpr i =>
    simp only [view, setR, Arm64.RegFile.read, Arm64.RegFile.write]
    split
    · rfl
    · simpa [view, Arm64.RegFile.read] using ag.reg (.gpr i) hx
  | sp => exact ag.reg .sp hx
  | _ => rfl

theorem agree_setPC (ag : MAgree V F Z (view l) (view r)) (p : Word) :
    MAgree V F Z (view (l.setPC p)) (view (r.setPC p)) :=
  ⟨ag.reg, ag.flag, ag.mem, rfl, ag.aux⟩

theorem agree_adv (ag : MAgree V F Z (view l) (view r)) :
    MAgree V F Z (view l.advancePC) (view r.advancePC) :=
  ⟨ag.reg, ag.flag, ag.mem, congrArg (· + 4#64) ag.pc, ag.aux⟩
end

/-! ## crc32's entry (0x21cb0c): `cbz x1` to the null path, at a different address in each file -/

def DLA (u : Arm64.State) : Prop :=
  (u.pc = 0x21cb0c#64 ∨ u.pc = 0x21cc28#64 ∨ u.pc = 0x21cc2c#64) ∧ u.status = .Running
def DRA (u : Arm64.State) : Prop :=
  (u.pc = 0x21cb0c#64 ∨ u.pc = 0x21cb78#64 ∨ u.pc = 0x21cb7c#64) ∧ u.status = .Running

abbrev iZero : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0

theorem codeA : cWL 0x21cb0c#64 = some (.cbz .W64 false (.gpr 1#5) 0x11c#64) ∧
    cWL 0x21cc28#64 = some iZero ∧ cWL 0x21cc2c#64 = some (.ret (.gpr 30#5)) ∧
    cWR 0x21cb0c#64 = some (.cbz .W64 false (.gpr 1#5) 0x6c#64) ∧
    cWR 0x21cb78#64 = some iZero ∧ cWR 0x21cb7c#64 = some (.ret (.gpr 30#5)) := by
  decide +kernel

theorem exec_zero (s : Arm64.State) : A64.exec iZero s = (setR s 0#5 0#64).advancePC := by
  step_simp []

/-- The null path's end: x0 cleared, at the return address. -/
theorem null_end (s : Arm64.State) (a : Word) :
    ((setR (s.setPC a) 0#5 0#64).advancePC).setPC (rg ((setR (s.setPC a) 0#5 0#64).advancePC) 30#5) =
      (setR s 0#5 0#64).setPC (rg s 30#5) := by
  simp [setR, rg, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.write]

theorem reg_eq {V : Slot → Bool} {F : FlagBit → Bool} {Z : Word → Prop} {l r : Arm64.State}
    (ag : MAgree V F Z (view l) (view r)) (j : BitVec 5) (h : V (.gpr j) = true) :
    rg l j = rg r j := by
  simpa [view, Arm64.RegFile.read, rg] using ag.reg (.gpr j) h

theorem regionEntry (G : Arm64.State → Prop) (hc : Closed G) (h : Hyps G) : RegionOk G 0x21cb0c#64 := by
  intro l r inv hpc hin
  have ag := agree_at inv (by rw [hpc]; exact agr_x9x10 row_cb0c)
  have g := inv.1
  have hs : l.status = .Running := live_iff.1 hin.2
  have hsr : r.status = .Running := by
    have := congrArg (fun s : Arm64.State => s.status) ag.aux
    simp only [view] at this
    rw [← this]; exact hs
  have hpcr : r.pc = 0x21cb0c#64 := by have := ag.pc; simp only [view] at this; rw [← this, hpc]
  have hret : rg l 30#5 ∈ returnSites := by
    have pt := ((inv.2.2 hin.2).2 hin.1).2 (.gpr 30#5, returnSites)
      (by
        change _ ∈ kvInF l.pc
        rw [hpc]; unfold kvInF; rw [if_pos rfl]; exact List.mem_singleton.mpr rfl)
    have pt' : (view l).reg (.gpr 30#5) ∈ returnSites := pt
    simpa [view, Arm64.RegFile.read, rg] using pt'
  have h1 := reg_eq ag 1#5 (by decide)
  have h30 := reg_eq ag 30#5 (by decide)
  obtain ⟨c0, c1, c2, d0, d1, d2⟩ := codeA
  refine ⟨DLA, DRA, ⟨.inl hpc, hs⟩, ?_, ?_, ?_⟩
  · rintro u ⟨hu, hus⟩
    refine ⟨?_, live_iff.2 hus⟩
    change inText u.pc = true
    rcases hu with e | e | e <;> rw [e] <;> decide
  · rintro u ⟨hu, hus⟩
    refine ⟨?_, live_iff.2 hus⟩
    change inText u.pc = true
    rcases hu with e | e | e <;> rw [e] <;> decide
  intro l' run
  cases run with
  | done hn => exact absurd ⟨.inl hpc, hs⟩ hn
  | step _ st1 run =>
  have e1 := step_eq (by rw [hpc]; exact c0) st1
  rw [exec_cbz l 1#5 0x11c#64 (by decide)] at e1
  by_cases hz : rg l 1#5 = 0#64
  · -- the null path
    simp only [hz, ↓reduceIte] at e1
    subst e1
    have hp1 : (l.setPC (l.pc + 0x11c#64)).pc = 0x21cc28#64 := by
      simp [Arm64.State.setPC, hpc]
    cases run with
    | done hn => exact absurd ⟨.inr (.inl hp1), hs⟩ hn
    | step _ st2 run =>
    have e2 := step_eq (by rw [hp1]; exact c1) st2
    rw [exec_zero] at e2
    subst e2
    have hp2 : ((setR (l.setPC (l.pc + 0x11c#64)) 0#5 0#64).advancePC).pc = 0x21cc2c#64 := by
      simp [Arm64.State.setPC, Arm64.State.advancePC, setR, hpc]
    cases run with
    | done hn => exact absurd ⟨.inr (.inr hp2), hs⟩ hn
    | step _ st3 run =>
    have e3 := step_eq (by rw [hp2]; exact c2) st3
    rw [exec_ret, null_end l (l.pc + 0x11c#64)] at e3
    subst e3
    have hp3 : ((setR l 0#5 0#64).setPC (rg l 30#5)).pc = rg l 30#5 := rfl
    obtain ⟨n0, n1, n2, n3, n4⟩ := ret_ne _ hret
    have hout : ¬ DLA ((setR l 0#5 0#64).setPC (rg l 30#5)) := by
      rintro ⟨hu, -⟩
      rcases hu with e | e | e
      · exact n0 e
      · exact n1 e
      · exact n2 e
    cases run with
    | step hin' _ _ => exact absurd hin' hout
    | done _ =>
    -- the patched side: the same three steps at its own addresses
    have q1 : (r.setPC (r.pc + 0x6c#64)).pc = 0x21cb78#64 := by simp [Arm64.State.setPC, hpcr]
    have q2 : ((setR (r.setPC (r.pc + 0x6c#64)) 0#5 0#64).advancePC).pc = 0x21cb7c#64 := by
      simp [Arm64.State.setPC, Arm64.State.advancePC, setR, hpcr]
    have hz' : rg r 1#5 = 0#64 := h1 ▸ hz
    have s1 : A64.exec (.cbz .W64 false (.gpr 1#5) 0x6c#64) r = r.setPC (r.pc + 0x6c#64) := by
      rw [exec_cbz r 1#5 0x6c#64 (by decide)]; simp only [hz', ↓reduceIte]
    have s3 := null_end r (r.pc + 0x6c#64)
    refine ⟨(setR r 0#5 0#64).setPC (rg r 30#5), ?_, ?_⟩
    · have t1 := step_mk (cW := cWR) (i := .cbz .W64 false (.gpr 1#5) 0x6c#64) (by rw [hpcr]; exact d0)
        hsr rfl (by rw [s1]; exact hsr)
      rw [s1] at t1
      have t2 := step_mk (cW := cWR) (s := r.setPC (r.pc + 0x6c#64)) (i := iZero)
        (by rw [q1]; exact d1) hsr rfl
        (by rw [exec_zero]; exact hsr)
      rw [exec_zero] at t2
      have t3 := step_mk (cW := cWR) (s := (setR (r.setPC (r.pc + 0x6c#64)) 0#5 0#64).advancePC)
        (i := .ret (.gpr 30#5)) (by rw [q2]; exact d2) hsr rfl
        (by rw [exec_ret]; exact hsr)
      rw [exec_ret, s3] at t3
      refine .step ⟨.inl hpcr, hsr⟩ t1 ?_
      refine .step ⟨.inr (.inl q1), hsr⟩ t2 ?_
      refine .step ⟨.inr (.inr q2), hsr⟩ t3 ?_
      refine .done ?_
      rintro ⟨hu, -⟩
      change rg r 30#5 = _ ∨ rg r 30#5 = _ ∨ rg r 30#5 = _ at hu
      rw [← h30] at hu
      rcases hu with e | e | e
      · exact n0 e
      · exact n3 e
      · exact n4 e
    · have hr := rows_ret _ hret
      refine rel_of (hc _ _ (hc _ _ (hc _ _ g st1) st2) st3) (by rw [hp3]; exact hr.1)
        (by rw [hp3]; exact hr.2) (by rw [hp3]; exact kv_ret hret) ?_
      rw [← h30]
      exact agree_setPC (agree_setR ag 0#5 0#64) _
  · -- x1 ≠ 0: on to the shared prologue
    simp only [hz, ↓reduceIte] at e1
    subst e1
    have hp1 : l.advancePC.pc = 0x21cb10#64 := by simp [Arm64.State.advancePC, hpc]
    have hout : ¬ DLA l.advancePC := by
      rintro ⟨hu, -⟩; rw [hp1] at hu; rcases hu with e | e | e <;> simp at e
    cases run with
    | step hin' _ _ => exact absurd hin' hout
    | done _ =>
    have hz' : ¬ rg r 1#5 = 0#64 := h1 ▸ hz
    have s1 : A64.exec (.cbz .W64 false (.gpr 1#5) 0x6c#64) r = r.advancePC := by
      rw [exec_cbz r 1#5 0x6c#64 (by decide)]; simp only [hz', ↓reduceIte]
    have q1 : r.advancePC.pc = 0x21cb10#64 := by simp [Arm64.State.advancePC, hpcr]
    refine ⟨r.advancePC, ?_, ?_⟩
    · have t1 := step_mk (cW := cWR) (i := .cbz .W64 false (.gpr 1#5) 0x6c#64) (by rw [hpcr]; exact d0)
        hsr rfl (by rw [s1]; exact hsr)
      rw [s1] at t1
      refine .step ⟨.inl hpcr, hsr⟩ t1 ?_
      refine .done ?_
      rintro ⟨hu, -⟩; rw [q1] at hu; rcases hu with e | e | e <;> simp at e
    · exact rel_of (hc _ _ g st1) (by rw [hp1]; exact row_cb10.1) (by rw [hp1]; exact row_cb10.2)
        (by rw [hp1]; exact kv_cb10) (agree_adv ag)

/-! ## The bitfield moves whose destination may differ -/

/-- The check of a bitfield entry `e`: the same UBFM/SBFM in both files, its source agreeing,
    and after it everything agreeing that the next pc needs, but the destination. -/
def bfOk (e : Word) : Bool :=
  let m := (bfMask.lookup e).getD x9x10
  match cWL e with
  | some (.bitfield w op rd rn immr imms) =>
    decide (cWR e = some (.bitfield w op rd rn immr imms)) && decide (op ≠ .BFM) &&
      srcOk (dec m).1 rn && decide (T.row e = none) && !m.testBit 31 && inText e &&
      regs.all (fun x => !(C.agr (e + 4#64)).1 x || (dec m).1 x ||
        decide (slotOf rd = some x)) &&
      Ctx.okPt C (e + 4#64) && decide (e + 4#64 ≠ 0x21cb0c#64)
  | _ => false

theorem bfOk_all : bfEntries.all bfOk = true := by decide +kernel

theorem bfOk_spec {e : Word} (h : bfOk e = true) :
    let m := (bfMask.lookup e).getD x9x10
    ∃ w op rd rn immr imms, cWL e = some (.bitfield w op rd rn immr imms) ∧
      cWR e = some (.bitfield w op rd rn immr imms) ∧ op ≠ .BFM ∧ srcOk (dec m).1 rn = true ∧
      T.row e = none ∧ m.testBit 31 = false ∧ inText e = true ∧
      (∀ x, (C.agr (e + 4#64)).1 x = true → (dec m).1 x = true ∨ slotOf rd = some x) ∧
      Ctx.okPt C (e + 4#64) = true ∧ e + 4#64 ≠ 0x21cb0c#64 := by
  intro m
  unfold bfOk at h
  split at h
  · rename_i w op rd rn immr imms hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR, hop⟩, hrn⟩, hrow⟩, h31⟩, ht⟩, hall⟩, hp⟩, hk⟩ := h
    refine ⟨w, op, rd, rn, immr, imms, hc, hR, hop, hrn, hrow, h31, ht, ?_, hp, hk⟩
    intro x hx
    have := hall x (regs_complete x)
    simp only [hx, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · cases h

theorem pc_bf (w : Arm64.Width) (op : Arm64.BitfieldOp) (rd rn : Arm64.Reg) (immr imms : Nat)
    (s : Arm64.State) : (A64.exec (.bitfield w op rd rn immr imms) s).pc = s.pc + 4#64 := by
  rw [exec_bitfield]
  simp only [Arm64.execBitfield, Arm64.State.advancePC]
  cases rd <;> simp [Arm64.State.writeReg, Arm64.State.writeReg64] <;> split <;> rfl

theorem regionBf (G : Arm64.State → Prop) (hc : Closed G) {e : Word} (hm : e ∈ bfEntries)
    (he : bfOk e = true) : RegionOk G e := by
  obtain ⟨w, op, rd, rn, immr, imms, cL, cR, hop, hrn, hrow, h31, ht, hV, hp, hk⟩ := bfOk_spec he
  intro l r inv hpc hin
  have ag := agree_atM inv (by rw [hpc]; exact agr_none hrow) h31
  have g := inv.1
  have hs : l.status = .Running := live_iff.1 hin.2
  have hsr : r.status = .Running := by
    have := congrArg (fun s : Arm64.State => s.status) ag.aux
    simp only [view] at this
    rw [← this]; exact hs
  have hpcr : r.pc = e := by have := ag.pc; simp only [view] at this; rw [← this, hpc]
  have ne4 : e + 4#64 ≠ e := by
    intro h4
    have := congrArg (fun x : Word => x - e) h4
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at this
    exact absurd this (by decide)
  refine ⟨fun u => u.pc = e ∧ u.status = .Running, fun u => u.pc = e ∧ u.status = .Running,
    ⟨hpc, hs⟩, ?_, ?_, ?_⟩
  · rintro u ⟨hu, hus⟩
    refine ⟨?_, live_iff.2 hus⟩
    change inText u.pc = true
    rw [hu]; exact ht
  · rintro u ⟨hu, hus⟩
    refine ⟨?_, live_iff.2 hus⟩
    change inText u.pc = true
    rw [hu]; exact ht
  intro l' run
  cases run with
  | done hn => exact absurd ⟨hpc, hs⟩ hn
  | step _ st run =>
  have e1 := step_eq (by rw [hpc]; exact cL) st
  subst e1
  have ag' := bf_agree (w := w) (immr := immr) (imms := imms) hop ag hrn hV
  have hl1 : (A64.exec (.bitfield w op rd rn immr imms) l).pc = e + 4#64 := by rw [pc_bf, hpc]
  cases run with
  | step hd _ _ => exact absurd (hl1 ▸ hd.1) ne4
  | done _ =>
  have hr1 : (A64.exec (.bitfield w op rd rn immr imms) r).pc = e + 4#64 := by rw [pc_bf, hpcr]
  have hst : (A64.exec (.bitfield w op rd rn immr imms) r).status = .Running := by
    have := congrArg (fun s : Arm64.State => s.status) ag'.aux
    simp only [view] at this
    rw [← this]
    have := st
    obtain ⟨j, hj, -, hx⟩ := this
    change A64.Lower.execute j l = some _ at hx
    change cWL l.pc = some j at hj
    rw [hpc, cL] at hj; cases hj
    unfold A64.Lower.execute at hx
    split at hx
    · rename_i hh; exact hh.2
    · cases hx
  refine ⟨_, .step ⟨hpcr, hsr⟩ (step_mk (by rw [hpcr]; exact cR) hsr rfl hst) (.done ?_), ?_⟩
  · rintro ⟨hu, -⟩; rw [hr1] at hu; exact ne4 hu
  refine ⟨hc _ _ g st, ?_, ?_⟩
  · change MAgree (C.agr (A64.exec _ l).pc).1 (C.agr (A64.exec _ l).pc).2 Zc _ _
    rw [hl1]
    exact ⟨ag'.reg, fun f _ => ag'.flag f rfl, ag'.mem, ag'.pc, ag'.aux⟩
  · intro _
    change Ctx.okPt C (A64.exec _ l).pc = true ∧ _
    rw [hl1]
    refine ⟨hp, fun _ => ⟨?_, ?_⟩⟩
    · intro rv hrv; change rv ∈ C.kv (A64.exec _ l).pc at hrv; rw [hl1, kv_bf hm] at hrv; cases hrv
    · intro rv hrv
      change rv ∈ kvInF (A64.exec _ l).pc at hrv
      rw [hl1] at hrv; unfold kvInF at hrv; rw [if_neg hk] at hrv; cases hrv

/-- **Every region entry of the table is proved.** -/
theorem regions (G : Arm64.State → Prop) (hc : Closed G) (h : Hyps G) (e : Word)
    (he : C.entry e = true) : RegionOk G e := by
  change (e == 0x21cb0c#64 || e == 0x21cb30#64 || bfEntries.contains e) = true at he
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at he
  rcases he with (rfl | rfl) | hm
  · exact regionEntry G hc h
  · exact regionLoop G hc h
  · exact regionBf G hc hm (List.all_eq_true.mp bfOk_all e hm)

end NoCompiler.Unzip.Prog
