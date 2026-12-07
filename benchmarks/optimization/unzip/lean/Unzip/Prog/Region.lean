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

theorem row_cb0c : T.row 0x21cb0c#64 = none := by decide +kernel
theorem row_cb30 : T.row 0x21cb30#64 = none := by decide +kernel
theorem row_cb10 : T.row 0x21cb10#64 = some 1536 ∧ Ctx.okPt T.cert 0x21cb10#64 = true := by
  decide +kernel
/-- At each of crc32's return sites: only x9 and x10 may differ, the point is admitted, and it
    lies outside both loop regions. -/
def retSitesOk : Bool :=
  returnSites.all fun q => decide (T.row q = some 1536) && Ctx.okPt T.cert q &&
    !decide (Code.DL.mem q) && !decide (Code.DR.mem q)

theorem retSitesOk_eq : retSitesOk = true := by decide +kernel

theorem rows_ret (q : Word) (h : q ∈ returnSites) :
    T.row q = some 1536 ∧ Ctx.okPt T.cert q = true := by
  have := List.all_eq_true.mp retSitesOk_eq q h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact ⟨this.1.1.1, this.1.1.2⟩

theorem ret_out (q : Word) (h : q ∈ returnSites) : ¬ Code.DL.mem q ∧ ¬ Code.DR.mem q := by
  have := List.all_eq_true.mp retSitesOk_eq q h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact ⟨this.1.2, this.2⟩

theorem agr_none {q : Word} (h : T.row q = none) : T.cert.agr q = dec x9x10 := by
  simp only [SegTable.cert, h]; rfl

theorem agr_1536 {q : Word} (h : T.row q = some 1536) : T.cert.agr q = dec x9x10 := by
  simp only [SegTable.cert, h]; rfl

theorem decF : (dec x9x10).2 = allF := by funext f; rfl

theorem live_iff {s : Arm64.State} : live (view s).aux = true ↔ s.status = .Running := by
  simp only [live, NoCompiler.Rel.ReplaceCtxA64.live, view]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- A related pair at a point whose agreeing set is `dec x9x10`. -/
theorem rel_of {l0 l r : Arm64.State} (g : Reached l0 l) (ha : T.cert.agr l.pc = dec x9x10)
    (hp : Ctx.okPt T.cert l.pc = true) (ag : MAgree (dec x9x10).1 allF Zc (view l) (view r)) :
    Rel l0 l r := by
  refine ⟨g, ?_, ?_⟩
  · change MAgree (T.cert.agr l.pc).1 (T.cert.agr l.pc).2 Zc (view l) (view r)
    rw [ha, decF]; exact ag
  · intro _
    refine ⟨hp, fun _ => ⟨?_, ?_⟩⟩
    · intro rv hrv; simp [SegTable.cert] at hrv
    · intro rv hrv; simp [SegTable.cert] at hrv

theorem agree_at {l0 l r : Arm64.State} (inv : Rel l0 l r) (h : T.cert.agr l.pc = dec x9x10) :
    MAgree (dec x9x10).1 allF Zc (view l) (view r) := by
  have ag := inv.2.1
  change MAgree (T.cert.agr l.pc).1 (T.cert.agr l.pc).2 Zc (view l) (view r) at ag
  rwa [h, decF] at ag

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

theorem regionLoop (l0 : Arm64.State) (h : Hyps l0) : RegionOk l0 0x21cb30#64 := by
  intro l r inv hpc hin
  have ag := agree_at inv (by rw [hpc]; exact agr_none row_cb30)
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
    exact rel_of (g.run runL) (agr_1536 ha) hp (agree_of_exit ex)

end NoCompiler.Unzip.Prog
