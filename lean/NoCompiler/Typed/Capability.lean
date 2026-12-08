import NoCompiler.Typed.Lang
import NoCompiler.Shared.Cap

/-
What a capability of the signature language means at 64 bits (D2, D3): the token meanings,
the regions and footprint of a capability, its validity in a memory, and separation.

It speaks of bytes and regions, not of a machine: RV64 (`ISA/RV64/Typed/Sem`) and AArch64
(`ISA/AArch64/Typed/Sem`) read a signature through it. ARMv7E-M uses the same definitions at
32 bits (`Shared.CapW` at `w = 32`, `k = 4`).

Part of the trusted base (docs/trust.md), with `Typed/Signature` and the per-ISA `Sem`.
-/
namespace NoCompiler.Typed

/-- What an unsafe module says a token means (`Shared.TokDefW`, at 64 bits): an invariant of
    the memory in its footprint, which depends only on the bytes of the footprint (U1), and
    for the allocator's token its live units. -/
abbrev TokDef := Shared.TokDefW 64

abbrev TokEnv := String → TokDef

/-- The allocator's token: a `heap` byte capability is one of its live units. -/
def heapTok : String := "Heap"
/-- The footprint of each token, a logical value chosen with the valuation. -/
abbrev TokFp := String → List Region

/-- The region of a byte capability: `len` bytes from `base`. -/
def BytesCap.region (ι : Val) (b : BytesCap) : Region :=
  ⟨BitVec.ofInt 64 (b.base.eval ι), (b.len.eval ι).toNat⟩

namespace Cap

/-- The regions of a capability's footprint; none when its guard fails. -/
def regions (ι : Val) (F : TokFp) (c : Cap) : List Region :=
  if c.guard.eval ι then
    match c.kind with
    | .bytes b => [b.region ι]
    | .token t => F t
  else []

/-- `x` is in the footprint. -/
def fp (ι : Val) (F : TokFp) (c : Cap) (x : Word) : Prop := ∃ r ∈ c.regions ι F, r.mem x

/-- A field holds in memory `m` (D2): an aligned word inside the range that is `int(ty)`,
    or, for a byte field, a byte inside the range whose value is `ty`, or, for a 4-byte field
    (`w4`), an aligned 4-byte little-endian word inside the range that is `ty` modulo `2^32`,
    `ty` a signed 32-bit integer (`i32(ty)`). -/
def Field.holds (ι : Val) (m : Word → Byte) (b : BytesCap) (f : Field) : Prop :=
  if f.byte then
    (f.off : Int) + 1 ≤ b.len.eval ι ∧
      ((m (BitVec.ofInt 64 (b.base.eval ι + f.off))).toNat : Int) = f.ty.eval ι
  else if f.w4 then
    (f.off : Int) + 4 ≤ b.len.eval ι ∧ (b.base.eval ι + f.off) % 4 = 0 ∧
      -2 ^ 31 ≤ f.ty.eval ι ∧ f.ty.eval ι < 2 ^ 31 ∧
      ((readLE m (BitVec.ofInt 64 (b.base.eval ι + f.off)) 4 : Nat) : Int) % 2 ^ 32 =
        f.ty.eval ι % 2 ^ 32
  else
    (f.off : Int) + 8 ≤ b.len.eval ι ∧ (b.base.eval ι + f.off) % 8 = 0 ∧
      HasInt ι (read64 m (BitVec.ofInt 64 (b.base.eval ι + f.off))) f.ty

/-- A capability is valid in memory `m` (D2): a byte range inside the address space with
    its fields holding, or a token whose invariant holds; anything when the guard fails. -/
def valid (T : TokEnv) (ι : Val) (F : TokFp) (m : Word → Byte) (c : Cap) : Prop :=
  c.guard.holds ι →
    match c.kind with
    | .bytes b =>
      0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 64 ∧
        (∀ f ∈ b.fields, Field.holds ι m b f) ∧
        (b.heap = true → (T heapTok).unit (F heapTok) (b.region ι))
    | .token t => (T t).inv (F t) m

end Cap

/-- A list of capabilities is separated (D3): the footprint of each writable capability
    and token meets no other one's. -/
def Separated (ι : Val) (F : TokFp) (cs : List Cap) : Prop :=
  ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → cs[i].exclusive = true →
    ∀ x, cs[i].fp ι F x → ¬ cs[j].fp ι F x

/-! The 64-bit meaning is `Shared.CapW` at `w = 64`, `k = 8` (by definition). -/

theorem BytesCap.region_eq (ι : Val) (b : BytesCap) :
    b.region ι = Shared.CapW.bytesRegion 64 ι b := rfl
theorem Cap.regions_eq (ι : Val) (F : TokFp) (c : Cap) :
    c.regions ι F = Shared.CapW.regions ι F c := rfl
theorem Cap.fp_eq (ι : Val) (F : TokFp) (c : Cap) (x : Word) :
    c.fp ι F x = Shared.CapW.fp ι F c x := rfl
theorem Cap.Field.holds_eq (ι : Val) (m : Word → Byte) (b : BytesCap) (f : Field) :
    Cap.Field.holds ι m b f = Shared.CapW.fieldHolds 8 ι m b f := rfl
theorem Cap.valid_eq (T : TokEnv) (ι : Val) (F : TokFp) (m : Word → Byte) (c : Cap) :
    c.valid T ι F m = Shared.CapW.valid 8 T ι F m c := rfl
theorem Separated_eq (ι : Val) (F : TokFp) (cs : List Cap) :
    Separated ι F cs = Shared.CapW.Separated ι F cs := rfl
end NoCompiler.Typed
