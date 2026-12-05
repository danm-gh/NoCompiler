import NoCompiler.Armv7em.Spec
import NoCompiler.Typed.Lang

/-
The 32-bit meaning ⟦σ⟧ of a typed signature (`NoCompiler.Typed.Sig`) on ARMv7E-M under AAPCS32.

Reuses `Typed.IExpr`, `Typed.Constr`, `Typed.Cap`, `Typed.Borrow`, `Typed.Sig` directly, while
interpreting register values modulo `2^32` (`HasInt32`) and capabilities over 32-bit byte regions
(`Region32`, `base + len ≤ 2^32`, 4-byte word fields / 1-byte fields).

Part of the trusted base of an ARMv7E-M typed proof.
-/
namespace NoCompiler.Armv7em
open NoCompiler.Typed

/-- `w : int32(e)`: the 32-bit word equals `e` modulo `2^32`. -/
def HasInt32 (ι : Val) (w : Word32) (e : IExpr) : Prop :=
  (w.toNat : Int) % 2 ^ 32 = e.eval ι % 2 ^ 32

/-- Token meaning over 32-bit memory. -/
structure TokDef32 where
  inv : List Region32 → (Addr32 → Byte) → Prop
  local_ : ∀ fp m m', (∀ x, (∃ r ∈ fp, r.mem x) → m x = m' x) → inv fp m → inv fp m'
  unit : List Region32 → Region32 → Prop := fun _ _ => False

abbrev TokEnv32 := String → TokDef32
abbrev TokFp32 := String → List Region32

def heapTok32 : String := "Heap"

def regOfTyped (r : NoCompiler.Reg) : Reg4 :=
  ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩

def bytesCapRegion32 (ι : Val) (b : BytesCap) : Region32 :=
  ⟨BitVec.ofInt 32 (b.base.eval ι), (b.len.eval ι).toNat⟩

def capRegions32 (ι : Val) (F : TokFp32) (c : Cap) : List Region32 :=
  if c.guard.eval ι then
    match c.kind with
    | .bytes b => [bytesCapRegion32 ι b]
    | .token t => F t
  else []

def capFp32 (ι : Val) (F : TokFp32) (c : Cap) (x : Addr32) : Prop :=
  ∃ r ∈ capRegions32 ι F c, r.mem x

def capExclusive32 (c : Cap) : Bool :=
  match c.kind with
  | .bytes b => b.mode == .rw
  | .token _ => true

/-- On ARMv7E-M (32-bit), non-byte fields are 4-byte aligned 32-bit words; byte fields are exact
    unsigned bytes in `[0, 256)`. -/
def fieldHolds32 (ι : Val) (m : Addr32 → Byte) (b : BytesCap) (f : Field) : Prop :=
  if f.byte then
    (f.off : Int) + 1 ≤ b.len.eval ι ∧
      ((m (BitVec.ofInt 32 (b.base.eval ι + f.off))).toNat : Int) = f.ty.eval ι
  else
    (f.off : Int) + 4 ≤ b.len.eval ι ∧ (b.base.eval ι + f.off) % 4 = 0 ∧
      HasInt32 ι (read32 m (BitVec.ofInt 32 (b.base.eval ι + f.off))) f.ty

def capValid32 (T : TokEnv32) (ι : Val) (F : TokFp32) (m : Addr32 → Byte) (c : Cap) : Prop :=
  c.guard.holds ι →
    match c.kind with
    | .bytes b =>
      0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 32 ∧
        (∀ f ∈ b.fields, fieldHolds32 ι m b f) ∧
        (b.heap = true → (T heapTok32).unit (F heapTok32) (bytesCapRegion32 ι b))
    | .token t => (T t).inv (F t) m

def Separated32 (ι : Val) (F : TokFp32) (cs : List Cap) : Prop :=
  ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → capExclusive32 cs[i] = true →
    ∀ x, capFp32 ι F cs[i] x → ¬ capFp32 ι F cs[j] x

namespace Sig32
variable (σ : Typed.Sig)

def entryCaps : List Cap := σ.borrow.map (·.cap) ++ σ.take
def exitCaps : List Cap :=
  σ.borrow.map (fun b =>
    match b.cap.kind with
    | .bytes x => { b.cap with kind := .bytes { x with fields := b.outFields } }
    | .token _ => b.cap) ++ σ.give

def pool (ι : Val) (F : TokFp32) (x : Addr32) : Prop :=
  (∃ c ∈ σ.take, capFp32 ι F c x) ∨
    (∃ b ∈ σ.borrow, (match b.cap.kind with | .token _ => true | .bytes _ => false) = true ∧
      capFp32 ι F b.cap x)

def fresh : List Cap :=
  (σ.borrow.map (·.cap)).filter (fun c => match c.kind with | .token _ => true | .bytes _ => false)
    ++ σ.give

def readRegions (ι : Val) (F : TokFp32) : List Region32 :=
  ((entryCaps σ).filter (fun c => !capExclusive32 c)).flatMap (capRegions32 ι F)

def writeRegions (ι : Val) (F : TokFp32) : List Region32 :=
  ((entryCaps σ).filter capExclusive32).flatMap (capRegions32 ι F)

def RegsHave (ι : Val) (s : State) (rs : List (NoCompiler.Reg × IExpr)) : Prop :=
  ∀ p ∈ rs, HasInt32 ι (s.reg (regOfTyped p.1)) p.2

def Pre (T : TokEnv32) (ι : Val) (F : TokFp32) (s : State) : Prop :=
  RegsHave ι s σ.inRegs ∧ σ.pre.holds ι ∧
    (∀ c ∈ entryCaps σ, capValid32 T ι F s.mem c) ∧ Separated32 ι F (entryCaps σ) ∧
    (∀ c ∈ entryCaps σ, ∀ x, capFp32 ι F c x → ¬ (Spec.stackRegion s σ.stack).mem x) ∧
    σ.stack ≤ (s.reg Reg4.sp).toNat

def Post (T : TokEnv32) (ι : Val) (F : TokFp32) (s s' : State) : Prop :=
  ∃ ι' : Val, ∃ F' : TokFp32, (∀ x, x ∉ σ.outVars → ι' x = ι x) ∧
    RegsHave ι' s' σ.outRegs ∧ σ.post.holds ι' ∧
    (∀ c ∈ exitCaps σ, capValid32 T ι' F' s'.mem c) ∧ Separated32 ι' F' (exitCaps σ) ∧
    (∀ c ∈ fresh σ, ∀ x, capFp32 ι' F' c x → pool σ ι F x) ∧
    (∀ r, (T heapTok32).unit (F heapTok32) r → (∀ x, r.mem x → ¬ pool σ ι F x ∧
      ¬ (Spec.stackRegion s σ.stack).mem x) → (T heapTok32).unit (F' heapTok32) r)

def spec (T : TokEnv32) : Spec (Val × TokFp32) where
  pre a s := Pre σ T a.1 a.2 s
  post a s s' := Post σ T a.1 a.2 s s'
  reads a _ := readRegions σ a.1 a.2
  writes a _ := writeRegions σ a.1 a.2
  stack := σ.stack

end Sig32

/-- ⟦σ⟧, total, on ARMv7E-M under profile `prof`. -/
def Meets (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : Typed.Sig) : Prop :=
  VerifiedImg prof c D entry (Sig32.spec σ T)

/-- ⟦σ⟧ with memory frame (`VerifiedImgF`). -/
def MeetsF (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : Typed.Sig) : Prop :=
  VerifiedImgF prof c D entry (Sig32.spec σ T)

/-- ⟦σ⟧ with frame, without termination (`partial`). -/
def MeetsFP (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : Typed.Sig) : Prop :=
  VerifiedImgFP prof c D entry (Sig32.spec σ T)

def MeetsFA (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : Typed.Sig) : Prop :=
  if σ.isPartial then MeetsFP prof c D entry T σ else MeetsF prof c D entry T σ

theorem MeetsF.meets {prof c D entry T σ} (h : MeetsF prof c D entry T σ) :
    Meets prof c D entry T σ := VerifiedImgF.verified h

theorem MeetsF.partial {prof c D entry T σ} (h : MeetsF prof c D entry T σ) :
    MeetsFP prof c D entry T σ := VerifiedImgF.partial h

end NoCompiler.Armv7em
