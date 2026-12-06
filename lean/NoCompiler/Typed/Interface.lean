import NoCompiler.Typed.Capability

/-!
# A signature's entry and exit conditions over a small ISA interface

`Sig.Pre` and `Sig.Post` read only a few things from a machine state: the registers the signature
names, memory bytes, and `sp`, all at one word width. `Typed.Machine` is that interface.
`Machine.Pre` and `Machine.Post` are the conditions once for all ISAs; each ISA's definitions are
these at its instance, by `rfl` (`ISA/<X>/Typed/Interface.lean`: `pre_eq`, `post_eq`).

`Meets` is not shared, and it is not reasonable to share. What a run is (`Exec`, the step
relation with its permission check), the entry conditions (`Entry`: RV64 `ra` 4-aligned and
16 ∣ sp, A64 `x30`, Thumb `lr` with the Thumb bit and IT state clear), how a run returns
(`Spec.Done`: RV64 `exit`, A64 `status`, Thumb `halted`/`itState`, each ISA's callee-saved
registers), and the loader assumptions (A64 `Mapped`, `Protected`; Thumb's profile) all differ.
An interface for `Meets` would have to carry all of these, and so would be each ISA's `Spec`
module again. The common part of `Meets` is `Core.Exec` and the exit policy
(`Typed/ExitPolicy.lean`), and those are already shared.
-/
namespace NoCompiler.Typed

/-- What a signature's meaning reads from a machine state. -/
structure Machine where
  /-- The word width. -/
  w : Nat
  /-- The bytes of a word field (`.word` in a capability). -/
  k : Nat
  State : Type
  /-- Register `r` of the signature's numbering (RV64's x0..x31; A64 x0..x30, sp; Thumb r0..r15). -/
  reg : State → NoCompiler.Reg → BitVec w
  mem : State → BitVec w → BitVec 8
  sp : State → BitVec w

namespace Machine
variable (M : Machine)

/-- `x : int(e)`: the word is `e` modulo `2^w`. -/
def HasInt (ι : Val) (x : BitVec M.w) (e : IExpr) : Prop :=
  (x.toNat : Int) % 2 ^ M.w = e.eval ι % 2 ^ M.w

/-- The `n` bytes below `sp`. -/
def stackRegion (s : M.State) (n : Nat) : Shared.Region M.w := ⟨M.sp s - BitVec.ofNat M.w n, n⟩

def RegsHave (ι : Val) (s : M.State) (rs : List (NoCompiler.Reg × IExpr)) : Prop :=
  ∀ p ∈ rs, M.HasInt ι (M.reg s p.1) p.2

variable (σ : Sig)

/-- The entry conditions: registers as `in` says, the entry constraint, every `borrow`/`take`
    capability valid and separated, none meeting the stack region, the stack below sp. -/
def Pre (T : Shared.TokEnvW M.w) (ι : Val) (F : Shared.TokFpW M.w) (s : M.State) : Prop :=
  M.RegsHave ι s σ.inRegs ∧ σ.pre.holds ι ∧
    (∀ c ∈ σ.entryCaps, Shared.CapW.valid M.k T ι F (M.mem s) c) ∧
    Shared.CapW.Separated ι F σ.entryCaps ∧
    (∀ c ∈ σ.entryCaps, ∀ x, Shared.CapW.fp ι F c x → ¬ (M.stackRegion s σ.stack).mem x) ∧
    σ.stack ≤ (M.sp s).toNat

/-- The exit conditions: a valuation agreeing off the `out` variables under which the `out`
    registers and the exit constraint hold, the exit capabilities valid and separated, fresh
    footprints from the Pool, and the allocator's units outside the Pool and the stack kept. -/
def Post (T : Shared.TokEnvW M.w) (ι : Val) (F : Shared.TokFpW M.w) (s s' : M.State) : Prop :=
  ∃ ι' : Val, ∃ F' : Shared.TokFpW M.w, (∀ x, x ∉ σ.outVars → ι' x = ι x) ∧
    M.RegsHave ι' s' σ.outRegs ∧ σ.post.holds ι' ∧
    (∀ c ∈ σ.exitCaps, Shared.CapW.valid M.k T ι' F' (M.mem s') c) ∧
    Shared.CapW.Separated ι' F' σ.exitCaps ∧
    (∀ c ∈ σ.fresh, ∀ x, Shared.CapW.fp ι' F' c x → Shared.SigW.pool σ ι F x) ∧
    (∀ r, (T Shared.heapTok).unit (F Shared.heapTok) r →
      (∀ x, r.mem x → ¬ Shared.SigW.pool σ ι F x ∧ ¬ (M.stackRegion s σ.stack).mem x) →
      (T Shared.heapTok).unit (F' Shared.heapTok) r)

end Machine

end NoCompiler.Typed
