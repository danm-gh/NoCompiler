import NoCompiler.ISA.RV64.Lemmas
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.SimdStep

/-! Permission-checked single steps for instruction words extracted from an ELF. -/

namespace NoCompiler.Code

/-- Each recorded instruction word is fetched at the same virtual address. -/
def Binds (c : Code) (entries : List (Word × BitVec 32)) : Prop :=
  entries.all (fun p => decide (c.fetch p.1 = some p.2)) = true

instance (c : Code) (entries : List (Word × BitVec 32)) : Decidable (c.Binds entries) :=
  inferInstanceAs (Decidable (_ = true))

theorem Binds.fetch {c : Code} {entries : List (Word × BitVec 32)} {pc : Word}
    {word : BitVec 32} (binding : c.Binds entries) (entry : (pc, word) ∈ entries) :
    c.fetch pc = some word := by
  unfold Binds at binding
  rw [List.all_eq_true] at binding
  exact of_decide_eq_true (binding (pc, word) entry)

end NoCompiler.Code

namespace NoCompiler.Rel.ImageStep

/-- The only possible general-purpose register write of a regular RV64 instruction. -/
def destination : Instr → Option Reg
  | .lui rd _ | .auipc rd _ | .jal rd _ | .jalr rd _ _ | .load _ rd _ _
  | .iop _ rd _ _ | .addiw rd _ _ | .shift _ rd _ _ | .shiftw _ rd _ _
  | .rop _ rd _ _ | .rwop _ rd _ _ | .uop _ rd _ => some rd
  | _ => none

def writesMemory : Instr → Bool
  | .store .. => true
  | _ => false

def writeRegion (i : Instr) (s : State) : Option Region :=
  match i with
  | .store op rs1 _ off => some ⟨ea s rs1 off, op.width⟩
  | _ => none

/-- Observable fields preserved by a successful non-syscall step. -/
structure Preserves (i : Instr) (s t : State) : Prop where
  registers : ∀ r, destination i ≠ some r → t.reg r = s.reg r
  memory : writesMemory i = false → t.mem = s.mem
  trace : t.trace = s.trace
  exit : t.exit = s.exit

theorem Preserves.outside {i : Instr} {s t : State} (h : Preserves i s t)
    (run : exec i s = some t) {a : Word}
    (outside : ∀ r, writeRegion i s = some r → ¬ r.mem a) :
    t.mem a = s.mem a := by
  cases i <;> try exact congrFun (h.memory rfl) a
  case store op rs1 rs2 off =>
    simp only [exec] at run
    split at run <;> try contradiction
    cases run
    exact writeLE_other _ _ _ _ _ (Nat.le_of_not_lt (outside _ rfl))

theorem preserves_of_exec {i : Instr} {s t : State} (h : exec i s = some t) :
    Preserves i s t := by
  constructor
  · intro r hr
    cases i <;> simp only [destination, ne_eq, Option.some.injEq] at hr <;> simp only [exec] at h
    all_goals first
      | contradiction
      | (cases h; simp [State.reg_setReg, Ne.symm hr])
      | (simp only [jumpTo] at h; split at h <;> try contradiction
         cases h; simp [State.reg_setReg, Ne.symm hr])
      | (split at h <;> try contradiction
         all_goals first
           | (cases h; simp [State.reg_setReg, Ne.symm hr])
           | (simp only [jumpTo] at h; split at h <;> try contradiction
              cases h; simp))
  · intro hm
    cases i <;> simp only [writesMemory] at hm <;> simp only [exec, jumpTo] at h <;>
      (repeat' split at h) <;> first | contradiction |
        (cases h; simp [State.setReg, State.setPc, State.setMem] <;> split <;> rfl)
  · cases i <;> simp only [exec, jumpTo] at h <;>
      (repeat' split at h) <;> first | contradiction |
        (cases h; simp [State.setReg, State.setPc, State.setMem] <;> split <;> rfl)
  · cases i <;> simp only [exec, jumpTo] at h <;>
      (repeat' split at h) <;> first | contradiction |
        (cases h; simp [State.setReg, State.setPc, State.setMem] <;> split <;> rfl)

/-- A successful RV64 instruction step, with its frame facts. -/
theorem rv64 {c : Code} {P : Perm} {D : Dom} {pc : Word} {word : BitVec 32}
    {i : Instr} {s t : State} (fetch : c.fetch pc = some word) (decodeWord : decode word = some i)
    (atPc : s.pc = pc) (inside : D.mem pc) (live : s.exit = none)
    (allowed : InstrOk P i s) (run : exec i s = some t) :
    Reach c P D (· = t) s ∧ Preserves i s t := by
  have decoded : c.instr s.pc = some i := by
    simp [Code.instr, atPc, fetch, decodeWord]
  refine ⟨Reach.exec_step (atPc ▸ inside) live decoded allowed ?_, preserves_of_exec run⟩
  rw [run, Reach.opt_some]
  exact .done rfl

end NoCompiler.Rel.ImageStep

namespace NoCompiler.A64.Rel.ImageStep

/-- A normal AArch64 instruction, as opposed to an extension instruction or SVC. -/
theorem upstream {c : Code} {P : Perm} {D : Dom} {pc : Word} {s : Arm64.State}
    {i : Arm64.Instr} (decoded : instrAt c pc = some i) (atPc : s.pc = pc)
    (inside : D.mem pc) (live : s.status = .Running)
    (allowed : InstrOk P i s) (ok : (exec i s).status = .Running) :
    Reach c P D (· = exec i s) s := by
  have hi : instrAt c s.pc = some i := atPc ▸ decoded
  exact Core.Reach.one ⟨atPc ▸ inside, live⟩ ⟨_, .exec live hi allowed ok⟩
    (fun _ step => (Step.upstream hi allowed step).1)

/-- An extension step also preserves memory, general-purpose registers and SP. -/
theorem extension {c : Code} {P : Perm} {D : Dom} {pc : Word} {s : Arm64.State}
    {i : Ext.Instr} (decoded : extAt c pc = some i) (atPc : s.pc = pc)
    (inside : D.mem pc) (live : s.status = .Running) (allowed : ExtOk P i s) :
    Reach c P D (· = Ext.exec i s) s ∧ (Ext.exec i s).mem = s.mem ∧
      (Ext.exec i s).regs = s.regs ∧ (Ext.exec i s).sp = s.sp := by
  have hi : extAt c s.pc = some i := atPc ▸ decoded
  obtain ⟨hm, hr, hs, _, hstatus, _⟩ := Ext.exec_fields i s
  exact ⟨Core.Reach.one ⟨atPc ▸ inside, live⟩ ⟨_, .ext live hi allowed (hstatus.trans live)⟩
    (fun _ step => (Step.extension hi step).1), hm, hr, hs⟩

/-- Execution and its permission predicate, for either AArch64 decoder. -/
def run (i : Arm64.Instr ⊕ Ext.Instr) (s : Arm64.State) : Arm64.State :=
  i.elim (fun j => exec j s) (fun j => Ext.exec j s)

def ok (P : Perm) (i : Arm64.Instr ⊕ Ext.Instr) (s : Arm64.State) : Prop :=
  i.elim (fun j => InstrOk P j s) (fun j => ExtOk P j s)

/-- Upstream instruction families with a reusable memory frame lemma. -/
def hasMemoryFrame : Arm64.Instr → Bool
  | .nop | .b .. | .bl .. | .bCond .. | .br .. | .blr .. | .ret ..
  | .adr .. | .addSubImm .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .logicalImm .. | .logicalShift .. | .moveWide .. | .bitfield .. | .extr ..
  | .simdThreeSame .. | .simdThreeDiff .. | .simdAcrossLanes .. => true
  | _ => false

private theorem writeReg_mem (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg)
    (v : Word) : (s.writeReg w r v).mem = s.mem := by
  cases w <;> cases r <;> rfl

theorem upstreamMemory {i : Arm64.Instr} (h : hasMemoryFrame i = true) (s : Arm64.State) :
    (exec i s).mem = s.mem := by
  cases i <;> simp only [hasMemoryFrame, Bool.false_eq_true] at h
  all_goals first
    | exact threeSame_mem _ _ _ _ _ _ _ _
    | exact threeDiff_mem _ _ _ _ _ _ _ _
    | exact across_mem _ _ _ _ _ _ _
    | rfl
    | (simp [exec, Arm64.execInstWithSvc, Arm64.State.advancePC, Arm64.State.setPC,
         Arm64.State.setPState, writeReg_mem] <;> split <;>
         simp [Arm64.State.setPState, writeReg_mem])
    | (simp only [exec, Arm64.execInstWithSvc]; split <;> rfl)

def Preserves (i : Arm64.Instr ⊕ Ext.Instr) (s t : Arm64.State) : Prop :=
  match i with
  | .inl j => hasMemoryFrame j = true → t.mem = s.mem
  | .inr _ => t.mem = s.mem ∧ t.regs = s.regs ∧ t.sp = s.sp

theorem aarch64 {c : Code} {P : Perm} {D : Dom} {pc : Word} {word : BitVec 32}
    {i : Arm64.Instr ⊕ Ext.Instr} {s : Arm64.State}
    (fetch : c.fetch pc = some word) (decodeWord : decodeAll word = some i)
    (atPc : s.pc = pc) (inside : D.mem pc) (live : s.status = .Running)
    (allowed : ok P i s) (next : (run i s).status = .Running) :
    Reach c P D (· = run i s) s ∧ Preserves i s (run i s) := by
  cases i with
  | inl j =>
    have hi : Arm64.decode word = some j := by
      unfold decodeAll at decodeWord
      cases h : Arm64.decode word with
      | none => cases hx : Ext.decode word <;> simp_all
      | some k => simpa [h] using decodeWord
    exact ⟨upstream (by simp [instrAt, fetch, hi]) atPc inside live allowed next,
      fun h => upstreamMemory h s⟩
  | inr j =>
    have hi : extAt c pc = some j := by
      simp [extAt, fetch, decodeWord]
    exact extension hi atPc inside live allowed

end NoCompiler.A64.Rel.ImageStep
