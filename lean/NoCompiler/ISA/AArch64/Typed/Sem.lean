import NoCompiler.ISA.AArch64.Spec
import NoCompiler.Typed.Signature

/-
The meaning ⟦σ⟧ of a signature on AArch64: RV64's `Sig.Pre` and `Sig.Post`
(ISA/RV64/Typed/Sem.lean) read through `A64.reg` and `A64.mem` (registers x0 to x30 and sp as
0 to 31). Capabilities, their validity, separation, the pool and the token meanings are
Typed/Capability.lean's and Typed/Signature.lean's, unchanged: they speak of bytes, not of a
machine.

Part of the trusted base of an AArch64 result.
-/
namespace NoCompiler.A64
open NoCompiler.Typed

namespace Sig
variable (σ : Typed.Sig)

def RegsHave (ι : Val) (s : Arm64.State) (rs : List (Reg × IExpr)) : Prop :=
  ∀ p ∈ rs, HasInt ι (reg s p.1) p.2

/-- The entry conditions: registers as `in` says, the entry constraint, every `borrow`/`take`
    capability valid and separated, none meeting the stack region, the stack below sp. -/
def Pre (T : TokEnv) (ι : Val) (F : TokFp) (s : Arm64.State) : Prop :=
  RegsHave ι s σ.inRegs ∧ σ.pre.holds ι ∧
    (∀ c ∈ σ.entryCaps, c.valid T ι F (mem s)) ∧ Separated ι F σ.entryCaps ∧
    (∀ c ∈ σ.entryCaps, ∀ x, c.fp ι F x → ¬ (Spec.stackRegion s σ.stack).mem x) ∧
    σ.stack ≤ (reg s Reg.sp).toNat

/-- The exit conditions, as Typed/Sem.lean's `Sig.Post`. -/
def Post (T : TokEnv) (ι : Val) (F : TokFp) (s : Arm64.State) (s' : Arm64.State) : Prop :=
  ∃ ι' : Val, ∃ F' : TokFp, (∀ x, x ∉ σ.outVars → ι' x = ι x) ∧
    RegsHave ι' s' σ.outRegs ∧ σ.post.holds ι' ∧
    (∀ c ∈ σ.exitCaps, c.valid T ι' F' (mem s')) ∧ Separated ι' F' σ.exitCaps ∧
    (∀ c ∈ σ.fresh, ∀ x, c.fp ι' F' x → σ.pool ι F x) ∧
    (∀ r, (T heapTok).unit (F heapTok) r → (∀ x, r.mem x → ¬ σ.pool ι F x ∧
      ¬ (Spec.stackRegion s σ.stack).mem x) → (T heapTok).unit (F' heapTok) r)

def spec (T : TokEnv) : Spec (Val × TokFp) where
  pre a s := Pre σ T a.1 a.2 s
  post a s s' := Post σ T a.1 a.2 s s'
  reads a _ := σ.readRegions a.1 a.2
  writes a _ := σ.writeRegions a.1 a.2
  stack := σ.stack
  mayExit := σ.exits.Allows

end Sig

/-- ⟦σ⟧, total, on AArch64: the function at `entry`, with code region `D` in image `c`, meets
    its signature under the token meanings `T`. -/
def Meets (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) : Prop :=
  VerifiedImg c D entry (Sig.spec σ T)

/-- ⟦σ⟧ with the memory frame (`VerifiedImgF`): what the checker proves of a function, and what
    a call assumes of its callee. -/
def MeetsF (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) : Prop :=
  VerifiedImgF c D entry (Sig.spec σ T)

/-- ⟦σ⟧ with the frame, without termination (`partial`). -/
def MeetsFP (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) : Prop :=
  VerifiedImgFP c D entry (Sig.spec σ T)

/-- What a function's signature promises: `MeetsFP` for a `partial` one, else `MeetsF`. -/
def MeetsFA (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) : Prop :=
  if σ.isPartial then MeetsFP c D entry T σ else MeetsF c D entry T σ

theorem MeetsFA.total {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    (h : MeetsFA c D entry T σ) (hp : σ.isPartial = false) : MeetsF c D entry T σ := by
  unfold MeetsFA at h; rw [hp] at h; exact h

theorem MeetsFA.partial {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    (h : MeetsFA c D entry T σ) : MeetsFP c D entry T σ := by
  unfold MeetsFA at h
  split at h
  · exact h
  · exact VerifiedImgF.partial h

theorem MeetsF.meets {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    (h : MeetsF c D entry T σ) : Meets c D entry T σ := VerifiedImgF.verified h

end NoCompiler.A64
