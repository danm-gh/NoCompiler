import NoCompiler.ISA.AArch64.Machine

/-
Facts about the extension layer the proofs use (not part of the trusted base): an extension
instruction is never where upstream decodes the word, it writes one vector register and the pc
and nothing else, and dot product is in the profile (`extAccess` is `pure`).
-/
namespace NoCompiler.A64
open Arm64

theorem extAt_none_of_instrAt {c : Code} {pc : Word} {i : Arm64.Instr}
    (h : instrAt c pc = some i) : extAt c pc = none := by
  unfold instrAt at h
  unfold extAt
  cases hf : c.fetch pc with
  | none => rfl
  | some w =>
    rw [hf] at h
    simp only [Option.bind_some, decodeAll] at h ⊢
    rw [h]

theorem instrAt_none_of_extAt {c : Code} {pc : Word} {i : Ext.Instr}
    (h : extAt c pc = some i) : instrAt c pc = none := by
  cases hi : instrAt c pc with
  | none => rfl
  | some j => rw [extAt_none_of_instrAt hi] at h; cases h

/-- An extension instruction leaves everything but the vector registers and the pc. -/
theorem Ext.exec_fields (i : Ext.Instr) (s : Arm64.State) :
    (Ext.exec i s).mem = s.mem ∧ (Ext.exec i s).regs = s.regs ∧ (Ext.exec i s).sp = s.sp ∧
    (Ext.exec i s).pstate = s.pstate ∧ (Ext.exec i s).status = s.status ∧
    (Ext.exec i s).pc = s.pc + 4#64 := by
  cases i
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Dot product is in the profile: it touches no memory. -/
theorem extOk_dot (P : Perm) (i : Ext.Dot.Instr) (s : Arm64.State) : ExtOk P (.dot i) s := trivial

/-- `svc` has no access condition: it steps only by `Step.svc`. -/
theorem access_svc (s : Arm64.State) : access (.system false 0#16) s = .none := rfl

/-- Where the image has an upstream instruction, a step is that instruction's. -/
theorem Step.upstream {c : Code} {P P0 : Perm} {s s' : Arm64.State} {i : Arm64.Instr}
    (hi : instrAt c s.pc = some i) (hok0 : InstrOk P0 i s) (h : Step c P s s') :
    s' = A64.exec i s ∧ InstrOk P i s ∧ (A64.exec i s).status = .Running := by
  cases h with
  | exec _ hi' hok hx => rw [hi] at hi'; cases hi'; exact ⟨rfl, hok, hx⟩
  | ext _ he _ _ => rw [extAt_none_of_instrAt hi] at he; cases he
  | svc _ hi' _ _ =>
    rw [hi] at hi'; cases hi'
    unfold InstrOk at hok0
    rw [access_svc] at hok0
    exact hok0.elim

/-- Where the image has an extension instruction, a step is that instruction's. -/
theorem Step.extension {c : Code} {P : Perm} {s s' : Arm64.State} {i : Ext.Instr}
    (hi : extAt c s.pc = some i) (h : Step c P s s') :
    s' = Ext.exec i s ∧ ExtOk P i s ∧ (Ext.exec i s).status = .Running := by
  cases h with
  | exec _ hi' _ _ => rw [instrAt_none_of_extAt hi] at hi'; cases hi'
  | ext _ he hok hx => rw [hi] at he; cases he; exact ⟨rfl, hok, hx⟩
  | svc _ hi' _ _ => rw [instrAt_none_of_extAt hi] at hi'; cases hi'

theorem ExtOk.mono {P P' : Perm} (hp : P.le P') {i : Ext.Instr} {s : Arm64.State}
    (h : ExtOk P i s) : ExtOk P' i s := by
  unfold ExtOk at h ⊢
  revert h
  cases extAccess i s with
  | none => exact id
  | pure => exact id
  | rd a n => exact fun h j hj => hp.read _ (h j hj)
  | wr a n => exact fun h j hj => hp.write _ (h j hj)

namespace Rel

theorem instrOk_mono {P Q : Perm} (hle : P.le Q) {i : Arm64.Instr} {s : Arm64.State}
    (h : InstrOk P i s) : InstrOk Q i s := by
  unfold InstrOk at h ⊢
  revert h
  cases access i s with
  | none => exact id
  | pure => exact id
  | rd a n => exact Shared.Perm.canRead_mono hle
  | wr a n => exact Shared.Perm.canWrite_mono hle

theorem sysOk_mono {P Q : Perm} (hle : P.le Q) {s : Arm64.State} (h : sysEnv.Ok P s) :
    sysEnv.Ok Q s := by
  obtain ⟨c, hc, hn, hok⟩ := h
  refine ⟨c, hc, hn, fun x hx => ?_⟩
  have := hok x hx
  split at this
  · rw [if_pos ‹_›]; exact hle.write _ this
  · rw [if_neg ‹_›]; exact hle.read _ this

theorem step_top {c : Code} {P : Perm} {s s' : Arm64.State} (h : A64.Step c P s s') :
    A64.Step c Perm.top s s' := by
  cases h with
  | exec h1 h2 h3 h4 => exact .exec h1 h2 (instrOk_mono (Shared.Perm.le_top P) h3) h4
  | ext h1 h2 h3 h4 => exact .ext h1 h2 (ExtOk.mono (Shared.Perm.le_top P) h3) h4
  | svc h1 h2 h3 h4 => exact .svc h1 h2 (sysOk_mono (Shared.Perm.le_top P) h3) h4

/-- A state that steps under `P` steps the same way under every permission: the machine is
    deterministic and the permission only adds a condition. -/
theorem step_restrict {c : Code} {P : Perm} {s s₁ s' : Arm64.State} (h1 : A64.Step c P s s₁)
    (h2 : A64.Step c Perm.top s s') : A64.Step c P s s' := by
  cases h1 with
  | exec a1 a2 a3 a4 =>
    obtain ⟨rfl, _, _⟩ := Step.upstream a2 a3 h2
    exact .exec a1 a2 a3 a4
  | ext a1 a2 a3 a4 =>
    obtain ⟨rfl, _, _⟩ := Step.extension a2 h2
    exact .ext a1 a2 a3 a4
  | svc a1 a2 a3 _ =>
    cases h2 with
    | exec _ b2 b3 _ =>
      rw [a2] at b2; cases b2
      unfold InstrOk at b3; rw [access_svc] at b3; exact b3.elim
    | ext _ b2 _ _ => rw [extAt_none_of_instrAt a2] at b2; cases b2
    | svc _ _ _ b4 => exact .svc a1 a2 a3 b4

end Rel

end NoCompiler.A64
