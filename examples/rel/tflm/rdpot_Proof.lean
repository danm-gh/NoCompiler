import NoCompiler.Rel.Checker.Soundness
import Std.Tactic.BVDecide

namespace RoundingDivideByPOT
open NoCompiler NoCompiler.Rel

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def entry : Word := 0x11120

def baseline : Code := ⟨entry, #[
  0xfff00613#32, 0x00b61633#32, 0xfff64693#32, 0x40c57633#32,
  0x4016d69b#32, 0x01f5571b#32, 0x0006061b#32, 0x00e686b3#32,
  0x40b5553b#32, 0x00c6a5b3#32, 0x00b5053b#32, 0x00008067#32]⟩

def widened : Code := ⟨entry, #[
  0x00100613#32, 0x000526b3#32, 0x00b61633#32, 0x00158593#32,
  0x40d60633#32, 0x20c52533#32, 0x40b55533#32, 0x00008067#32]⟩

def rotate : Code := ⟨entry, #[
  0x43f55613#32, 0x00c50633#32, 0x60b656b3#32, 0x40b65533#32,
  0x03f6d693#32, 0x00d50533#32, 0x00008067#32]⟩

def dom (code : Code) : Dom := [(entry, 4 * code.words.size)]

private def cfg (code : Code) : Cfg where
  c := code
  D := dom code
  cuts := []
  dec := Path.lookup

private def explored (code : Code) : Option (List (Side × Path)) :=
  explore (cfg code) code.words.size [] (entrySide entry) []

private def output (code : Code) : Side :=
  (((explored code).getD []).headD (entrySide entry, [])).1

private def baselineValue (x e : Word) : Word :=
  let top := evalR .sll (-1) e
  let threshold := evalShW .srliw x 31 + evalShW .sraiw ((-1) ^^^ top) 1
  let remainder := evalRW .addw (evalR .andn x top) 0
  evalRW .addw (evalRW .sraw x e + bool64 (threshold.slt remainder)) 0

private def widenedValue (x e : Word) : Word :=
  evalR .sra (2 * x + evalR .sll 1 e + (-1) * bool64 (x.slt 0)) (e + 1)

private def rotateValue (x e : Word) : Word :=
  let y := x + evalSh .srai x 63
  evalR .sra y e + evalSh .srli (evalR .ror y e) 63

private theorem baselineResult (ρ : Env) :
    ((output baseline).get 10).W ρ = baselineValue (ρ.w 10) (ρ.w 11) := rfl

private theorem widenedResult (ρ : Env) :
    ((output widened).get 10).W ρ = widenedValue (ρ.w 10) (ρ.w 11) := rfl

private theorem rotateResult (ρ : Env) :
    ((output rotate).get 10).W ρ = rotateValue (ρ.w 10) (ρ.w 11) := rfl

private theorem valuesEqual (x e : Word) (hx : x = sext32 x) (he : e.toNat < 32) :
    baselineValue x e = widenedValue x e ∧ baselineValue x e = rotateValue x e := by
  have he32 : (e.setWidth 32).toNat % 32 = e.toNat := by
    simp only [BitVec.toNat_setWidth]
    omega
  have he64 : e.toNat % 64 = e.toNat := by omega
  have nextNat : (e + (1 : Word)).toNat = e.toNat + 1 := by
    rw [BitVec.toNat_add]
    change (e.toNat + 1) % (2^64) = e.toNat + 1
    omega
  have next64 : (e + (1 : Word)).toNat % 64 = (e + 1).toNat := by omega
  have back : 64 - e.toNat = ((64 : Word) - e).toNat := by
    rw [BitVec.toNat_sub]
    change 64 - e.toNat = (2^64 - e.toNat + 64) % (2^64)
    omega
  have inRange : e.ult 32 = true := decide_eq_true he
  simp only [baselineValue, widenedValue, rotateValue, evalR, evalRW, evalSh, evalShW, w32, bool64]
  simp only [he32, he64, next64, BitVec.rotateRight_def, back]
  unfold sext32 at hx
  clear he he32 he64 nextNat next64 back
  constructor <;> bv_decide

/-- The symbolic explorer's single returned state represents the end of any finished run. -/
private theorem representedReturn (code : Code)
    (hExplore : explored code = some [(output code, [])])
    (hReturn : (output code).pc = none)
    {s final : State} (hPc : s.pc = entry) (hLive : s.exit = none)
    (hAligned : aligned (s.reg Reg.ra) 4) (hOutside : ¬ (dom code).mem (s.reg Reg.ra))
    (hRun : Run code (dom code) s final) :
    (output code).Rep (entryEnv s) s.trace final := by
  obtain ⟨n, hn⟩ := hRun.toN
  have hLoad : LdSound (cfg code).ldf := by
    intro ρ _ op m a _
    exact nf_eval ρ (.ld op m a)
  have reached := explore_sound (cfg code) lookup_sound hLoad
    (show aligned ((entryEnv s).w 1) 4 from hAligned)
    _ _ _ _ _ hExplore s n (entrySide_rep s entry hPc hLive) (by simp [Path.Holds])
    rfl hn
  obtain ⟨o, ho, _, state, _, hRep, hRest, _, _⟩ := reached
  have hEnd : o = (output code, []) := List.mem_singleton.mp ho
  subst o
  have hPc' : state.pc = s.reg Reg.ra := by
    have hp := hRep.1
    rw [hReturn] at hp
    exact hp
  have hFinal : Final (dom code) state := .inl (hPc' ▸ hOutside)
  rw [hRest.final hFinal]
  exact hRep

/-- The RV64 representation of the source contract. -/
def pre (s : State) : Prop :=
  s.reg Reg.a0 = sext32 (s.reg Reg.a0) ∧ (s.reg Reg.a1).toNat < 32

private theorem equivalent (right : Code)
    (hExplore : explored right = some [(output right, [])])
    (hReturn : (output right).pc = none)
    (hMemory : (output right).mem = .mvar 0)
    (hResult : ∀ s, pre s → ((output baseline).get Reg.a0).W (entryEnv s) =
                             ((output right).get Reg.a0).W (entryEnv s)) :
    PartialEquiv baseline (dom baseline) entry right (dom right) entry pre ⟨[Reg.a0], 0⟩ := by
  intro s sL sR hPc hEntry hPre hRunL hRunR
  have left := representedReturn baseline rfl rfl hPc hEntry.live hEntry.retAligned hEntry.retL hRunL
  have right' := representedReturn right hExplore hReturn (s := s.setPc entry)
    rfl hEntry.live hEntry.retAligned hEntry.retR hRunR
  change (output right).Rep (entryEnv s) s.trace sR at right'
  have pcL : sL.pc = s.reg Reg.ra := left.1
  have pcR : sR.pc = s.reg Reg.ra := by
    have hp := right'.1
    rw [hReturn] at hp
    exact hp
  have memL : sL.mem = s.mem := left.2.2.2.2
  have memR : sR.mem = s.mem := by
    have hm := right'.2.2.2.2
    rw [hMemory] at hm
    exact hm
  refine ⟨pcL.trans pcR.symm, left.2.1.trans right'.2.1.symm,
    left.2.2.1.trans right'.2.2.1.symm, ?_, ?_⟩
  · intro r hr
    have : r = Reg.a0 := List.mem_singleton.mp hr
    subst r
    rw [← left.get Reg.a0, ← right'.get Reg.a0]
    exact hResult s hPre
  · intro address _
    rw [memL, memR]

theorem widened_equiv :
    PartialEquiv baseline (dom baseline) entry widened (dom widened) entry pre ⟨[Reg.a0], 0⟩ := by
  apply equivalent widened rfl rfl rfl
  intro s h
  rw [baselineResult, widenedResult]
  exact (valuesEqual _ _ h.1 h.2).1

theorem rotate_equiv :
    PartialEquiv baseline (dom baseline) entry rotate (dom rotate) entry pre ⟨[Reg.a0], 0⟩ := by
  apply equivalent rotate rfl rfl rfl
  intro s h
  rw [baselineResult, rotateResult]
  exact (valuesEqual _ _ h.1 h.2).2

#print axioms widened_equiv
#print axioms rotate_equiv

end RoundingDivideByPOT
