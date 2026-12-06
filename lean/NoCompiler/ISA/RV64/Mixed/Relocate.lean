import NoCompiler.ISA.RV64.Mixed
import NoCompiler.Core.Equiv
open NoCompiler

namespace NoCompiler.Rel.RV64Mixed

def Instr.relocatesPc : NoCompiler.Instr → Bool
  | .jal rd _ => rd == 0
  | .auipc .. | .jalr .. => false
  | _ => true

def shiftPc (d : Word) (s : NoCompiler.State) : NoCompiler.State :=
  s.setPc (s.pc + d)

private theorem shiftAligned {pc d : Word} (h : aligned d 2) :
    aligned (pc + d) 2 ↔ aligned pc 2 := by
  unfold aligned at *
  rw [BitVec.toNat_add]
  omega

theorem execInteger_shiftPc (i : NoCompiler.Instr) (w : Width) (d : Word)
    (s : NoCompiler.State) (half : aligned d 2) (ok : Instr.relocatesPc i = true) :
    execInteger w i (shiftPc d s) =
      (execInteger w i s).map (shiftPc d) := by
  have swap (a b : Word) : a + d + b = a + b + d := by
    rw [BitVec.add_assoc, BitVec.add_comm d b, ← BitVec.add_assoc]
  have regPc (a : Word) (r : Reg) (v : Word) :
      ((s.setPc a).setReg r v).regs = (s.setReg r v).regs := by
    by_cases zero : r = 0 <;> simp [NoCompiler.State.setPc, NoCompiler.State.setReg, zero]
  cases i <;>
    simp only [Instr.relocatesPc, Bool.false_eq_true] at ok
  all_goals
    simp [execInteger, shiftPc, NoCompiler.exec, NoCompiler.State.setPc,
      NoCompiler.State.reg, ea, swap, shiftAligned half]
  case lui => simpa only [NoCompiler.State.setPc] using regPc _ _ _
  case branch =>
    rename_i op r1 r2 off
    by_cases take : evalBr op (s.reg r1) (s.reg r2) = true <;>
      by_cases dest : aligned (s.pc + off.signExtend 64) 2 <;>
      simp [NoCompiler.State.reg] at take <;>
      simp [take, dest, shiftPc, NoCompiler.State.setPc]
  all_goals try (split <;> simp_all [NoCompiler.State.setPc, NoCompiler.State.setReg,
    NoCompiler.State.setMem])
  all_goals try (split <;> simp_all [NoCompiler.State.setPc, NoCompiler.State.setReg,
    NoCompiler.State.setMem, shiftPc, swap, shiftAligned half])

def shiftMixedPc (d : Word) (s : State) : State :=
  {s with integer := shiftPc d s.integer}

theorem allowed_shiftMixedPc (P : Perm) (op : Operation) (d : Word) (s : State) :
    Allowed P op (shiftMixedPc d s) ↔ Allowed P op s := by
  cases op with
  | integer i => cases i <;> rfl
  | _ => rfl

def Operation.relocatesPc : Operation → Bool
  | .integer i => Instr.relocatesPc i
  | _ => true

theorem shiftPc_setReg (d : Word) (s : NoCompiler.State) (r : Reg) (v : Word) :
    (shiftPc d s).setReg r v = shiftPc d (s.setReg r v) := by
  unfold shiftPc NoCompiler.State.setReg NoCompiler.State.setPc
  by_cases h : r = 0 <;> simp [h]

theorem shiftPc_setMem (d : Word) (s : NoCompiler.State) (m : Word → Byte) :
    (shiftPc d s).setMem m = shiftPc d (s.setMem m) := rfl

theorem shiftPc_setPc (d : Word) (s : NoCompiler.State) (p : Word) :
    (shiftPc d s).setPc (p + d) = shiftPc d (s.setPc p) := rfl

theorem setReg_pc' (s : NoCompiler.State) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  unfold NoCompiler.State.setReg; split <;> rfl

theorem exec_shiftMixedPc (op : Operation) (w : Width) (d : Word)
    (s : State) (half : aligned d 2) (ok : op.relocatesPc = true) :
    exec w op (shiftMixedPc d s) = (exec w op s).map (shiftMixedPc d) := by
  have swap (a b : Word) : a + d + b = a + b + d := by
    rw [BitVec.add_assoc, BitVec.add_comm d b, ← BitVec.add_assoc]
  cases op with
  | integer i =>
    simp [exec, shiftMixedPc, execInteger_shiftPc i w d s.integer half ok, Option.map_map,
      Function.comp_def]
  | lr dbl rd rs1 =>
    have hreg : (shiftPc d s.integer).reg rs1 = s.integer.reg rs1 := rfl
    simp only [exec, shiftMixedPc, hreg]
    by_cases ha : aligned (s.integer.reg rs1) (amoBytes dbl)
    · simp only [ha, ite_true, Option.map_some]
      have hm : (shiftPc d s.integer).mem = s.integer.mem := rfl
      have hp : (shiftPc d s.integer).pc + w.bytes = s.integer.pc + w.bytes + d := swap _ _
      rw [hm, hp, shiftPc_setReg, shiftPc_setPc]
      rfl
    · simp [ha]
  | sc dbl rd rs1 rs2 =>
    have hreg : ∀ r, (shiftPc d s.integer).reg r = s.integer.reg r := fun _ => rfl
    simp only [exec, shiftMixedPc, hreg]
    have hm : (shiftPc d s.integer).mem = s.integer.mem := rfl
    have hp : (shiftPc d s.integer).pc + w.bytes = s.integer.pc + w.bytes + d := swap _ _
    by_cases ha : aligned (s.integer.reg rs1) (amoBytes dbl)
    · by_cases hr : s.resv = some (s.integer.reg rs1)
      · simp only [ha, hr, ite_true, Option.map_some]
        rw [hm, hp, shiftPc_setMem, shiftPc_setReg, shiftPc_setPc]
        rfl
      · simp only [ha, hr, ite_true, ite_false, Option.map_some]
        rw [hp, shiftPc_setReg, shiftPc_setPc]
        rfl
    · simp [ha]
  | amo op dbl rd rs1 rs2 =>
    have hreg : ∀ r, (shiftPc d s.integer).reg r = s.integer.reg r := fun _ => rfl
    simp only [exec, shiftMixedPc, hreg]
    have hm : (shiftPc d s.integer).mem = s.integer.mem := rfl
    have hp : (shiftPc d s.integer).pc + w.bytes = s.integer.pc + w.bytes + d := swap _ _
    by_cases ha : aligned (s.integer.reg rs1) (amoBytes dbl)
    · simp only [ha, ite_true, Option.map_some]
      rw [hm, hp, shiftPc_setMem, shiftPc_setReg, shiftPc_setPc]
      rfl
    · simp [ha]
  | unmodeled raw =>
    have hreg : (shiftPc d s.integer).reg = s.integer.reg := rfl
    simp only [exec, shiftMixedPc, hreg, Option.map_some]
    congr 2
    simp only [shiftPc, NoCompiler.State.setPc, swap]
  | _ =>
    simp [exec, shiftMixedPc, shiftPc, NoCompiler.State.setPc, NoCompiler.State.setMem,
      NoCompiler.State.reg, NoCompiler.State.setReg, ea, swap]
    try (split <;> simp_all)

theorem Step.relocatePc {L R : Image} {P : Perm} {s t : State} (d : Word)
    (half : aligned d 2)
    (fetches : ∀ raw, L.fetch s.integer.pc = some raw →
      R.fetch (s.integer.pc + d) = some raw)
    (rebase : ∀ raw op, L.fetch s.integer.pc = some raw →
      decodeFetched raw = some op → op.relocatesPc = true)
    (step : Step L P s t) : Step R P (shiftMixedPc d s) (shiftMixedPc d t) := by
  cases step with
  | exec fetch decode live permitted run =>
    exact .exec (fetches _ fetch) decode live
      ((allowed_shiftMixedPc ..).2 permitted)
      (by rw [exec_shiftMixedPc _ _ _ _ half (rebase _ _ fetch decode), run]; rfl)


theorem exec_absoluteJump_shiftMixedPc (source : Reg) (off : BitVec 12)
    (w : Width) (d : Word) (s : State) :
    exec w (.integer (.jalr 0 source off)) (shiftMixedPc d s) =
      exec w (.integer (.jalr 0 source off)) s := by
  simp [exec, execInteger, shiftMixedPc, shiftPc, NoCompiler.State.setPc,
    NoCompiler.State.reg, NoCompiler.State.setReg]

theorem Step.relocatePc_absoluteJump {L R : Image} {P : Perm} {s t : State}
    (d : Word) (raw : Width × BitVec 32) (source : Reg) (off : BitVec 12)
    (fetchL : L.fetch s.integer.pc = some raw)
    (fetchR : R.fetch (s.integer.pc + d) = some raw)
    (decode : decodeFetched raw = some (.integer (.jalr 0 source off)))
    (step : Step L P s t) : Step R P (shiftMixedPc d s) t := by
  cases step with
  | exec fetch innerDecode live permitted run =>
    cases Option.some.inj (fetch.symm.trans fetchL)
    cases Option.some.inj (innerDecode.symm.trans decode)
    exact .exec fetchR decode live
      ((allowed_shiftMixedPc ..).2 permitted)
      (by rw [exec_absoluteJump_shiftMixedPc, run])


/-- Reuse a finished run of relocated code. A non-linking indirect jump
may transfer control to the same address outside both code regions. -/
theorem run_relocatePc {L R : Image} {P : Perm} {inL inR : Word → Prop} {s t : State} (d : Word)
    (half : aligned d 2)
    (inside : ∀ q, inL q ↔ inR (q+d))
    (fetches : ∀ q raw, inL q → L.fetch q = some raw → R.fetch (q+d) = some raw)
    (instruction : ∀ q raw op, inL q → L.fetch q = some raw →
      decodeFetched raw = some op → op.relocatesPc = true ∨
        ∃ source off, op = .integer (.jalr 0 source off))
    (outside : ∀ u v raw source off, inL u.integer.pc →
      L.fetch u.integer.pc = some raw → decodeFetched raw = some (.integer (.jalr 0 source off)) →
      Step L P u v → ¬ inL v.integer.pc ∧ ¬ inR v.integer.pc)
    (run : Core.Run (Step L P) (fun u => inL u.integer.pc) s t) :
    ∃ u, Core.Run (Step R P) (fun v => inR v.integer.pc) (shiftMixedPc d s) u ∧
      (u = shiftMixedPc d t ∨ u = t) := by
  induction run with
  | @done u done =>
    exact ⟨_, .done (fun h => done ((inside _).2 h)), .inl rfl⟩
  | @step u v target active step rest ih =>
    have rightActive : inR (shiftMixedPc d u).integer.pc := (inside _).1 active
    cases step with
    | @exec raw op fetch dec live perm execute =>
      have whole : Step L P u v := .exec fetch dec live perm execute
      rcases instruction _ _ _ active fetch dec with safe | ⟨source,off,rfl⟩
      · have rightStep := Step.relocatePc d half (fetches _ · active ·)
          (fun r i f a => by cases Option.some.inj (fetch.symm.trans f)
                             cases Option.some.inj (dec.symm.trans a)
                             exact safe) whole
        obtain ⟨result,rerun,bound⟩ := ih
        exact ⟨result,.step rightActive rightStep rerun,bound⟩
      · obtain ⟨outL,outR⟩ := outside _ _ _ _ _ active fetch dec whole
        cases rest with
        | done _ =>
          exact ⟨v,.step rightActive (Step.relocatePc_absoluteJump d raw source off fetch
            (fetches _ _ active fetch) dec whole) (.done outR), .inr rfl⟩
        | step invalid _ _ => exact False.elim (outL invalid)


theorem run_unique {image : Image} {P : Perm} {active : State → Prop} {s l r : State}
    (left : Core.Run (Step image P) active s l)
    (right : Core.Run (Step image P) active s r) : l = r := by
  induction left with
  | done outside =>
    cases right with
    | done _ => rfl
    | step inside _ _ => exact False.elim (outside inside)
  | step inside step _ ih =>
    cases right with
    | done outside => exact False.elim (outside inside)
    | step _ other rest =>
      cases step.deterministic other
      exact ih rest

end NoCompiler.Rel.RV64Mixed
