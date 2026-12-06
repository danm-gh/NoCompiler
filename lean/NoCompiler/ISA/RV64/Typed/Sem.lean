import NoCompiler.Typed.Signature

/-
The meaning ⟦σ⟧ of a signature (D1–D5) on RV64,
total version: a `Spec` for the existing judgment `VerifiedImg`, so that a function
accepted by the checker, an unsafe function proved by hand, and an assumed contract all
state the same thing.

Part of the trusted base: what a checked or proved function guarantees is exactly what
this file, `Typed/Capability` and `Typed/Signature` say.

Entry (P1–P6): `Entry` gives P1 (pc at the entry, `ra` 4-aligned, outside the function)
and 16 ∣ sp; `pre` gives the rest: registers as `in` says, the entry constraint, every
`borrow`/`take` capability valid, the capabilities separated, none of them meeting the
stack region, and the stack fitting below sp.

During the run: the permission is one region per capability (read-only for `ro`,
writable for `rw` and for the regions of a token) and the stack region (M7). Every
access stays in it (decision 10: byte by byte), as `Step` enforces.

Exit (Q1–Q4), at the return address: sp, gp, tp, s0–s11 as on entry (`Spec.Done`); a
valuation extending the entry one on the `out` variables under which the `out`
registers have their types and the exit constraint holds; the borrowed capabilities,
with their exit fields, and the given ones valid and separated; every byte of a token
or a given capability one of the bytes of the `take` capabilities and borrowed tokens
(the Pool). A run that ends the process promises nothing more.
-/
namespace NoCompiler.Typed

namespace Sig
variable (σ : Sig)

def RegsHave (ι : Val) (s : State) (rs : List (Reg × IExpr)) : Prop :=
  ∀ p ∈ rs, HasInt ι (s.reg p.1) p.2

/-- The entry conditions P2–P6 (P1 and 16 ∣ sp are `Entry`). -/
def Pre (T : TokEnv) (ι : Val) (F : TokFp) (s : State) : Prop :=
  RegsHave ι s σ.inRegs ∧ σ.pre.holds ι ∧
    (∀ c ∈ σ.entryCaps, c.valid T ι F s.mem) ∧ Separated ι F σ.entryCaps ∧
    (∀ c ∈ σ.entryCaps, ∀ x, c.fp ι F x → ¬ (Spec.stackRegion s σ.stack).mem x) ∧
    σ.stack ≤ (s.reg Reg.sp).toNat

/-- The exit conditions Q2–Q4 (Q1 is `Spec.Done`'s `Preserved`). -/
def Post (T : TokEnv) (ι : Val) (F : TokFp) (s : State) (s' : State) : Prop :=
  ∃ ι' : Val, ∃ F' : TokFp, (∀ x, x ∉ σ.outVars → ι' x = ι x) ∧
    RegsHave ι' s' σ.outRegs ∧ σ.post.holds ι' ∧
    (∀ c ∈ σ.exitCaps, c.valid T ι' F' s'.mem) ∧ Separated ι' F' σ.exitCaps ∧
    (∀ c ∈ σ.fresh, ∀ x, c.fp ι' F' x → σ.pool ι F x) ∧
    -- Q5: the allocator's units that miss the Pool and the stack survive
    (∀ r, (T heapTok).unit (F heapTok) r → (∀ x, r.mem x → ¬ σ.pool ι F x ∧
      ¬ (Spec.stackRegion s σ.stack).mem x) → (T heapTok).unit (F' heapTok) r)

/-- The signature as a specification: the logical argument is the valuation of the
    parameters and the footprints of the entry tokens. -/
def spec (T : TokEnv) : Spec (Val × TokFp) where
  pre a s := σ.Pre T a.1 a.2 s
  post a s s' := σ.Post T a.1 a.2 s s'
  onExit _ _ _ := σ.exits.Allows
  reads a _ := σ.readRegions a.1 a.2
  writes a _ := σ.writeRegions a.1 a.2
  stack := σ.stack

end Sig

/-- ⟦σ⟧, total: the function at `entry`, with code region `D` in image `c`, meets its
    signature under the token meanings `T`. -/
def Meets (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Sig) : Prop :=
  VerifiedImg c D entry (σ.spec T)

end NoCompiler.Typed
