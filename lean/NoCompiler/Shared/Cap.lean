import NoCompiler.Shared.BV
import NoCompiler.Shared.Access

/-!
Layer 1 of `docs/implementation/soundness.md`: what a capability means, for an address width `w`
and a word of `k` bytes.

The signature language (`Typed.Cap`, `Typed.Sig`) does not depend on the machine; its meaning
does, only through the width of addresses (`Region w`, `BitVec w → Byte`) and the size of a
field word. RV64 and AArch64 read it at `w = 64`, `k = 8` (`Typed/Sem`), ARMv7E-M at `w = 32`,
`k = 4` (`Armv7em/Sem`); the definitions and the lemmas that do not look at an instruction are
here once.
-/

/-! The width-free part of the meaning: which capabilities are held, kept under their `Typed`
    names. -/
namespace NoCompiler.Typed

/-- Writable capabilities and tokens exclude every other footprint (D3). -/
def Cap.exclusive (c : Cap) : Bool :=
  match c.kind with
  | .bytes b => b.mode == .rw
  | .token _ => true

/-- A borrowed capability as it comes back: the same range, the exit fields. -/
def Borrow.exitCap (b : Borrow) : Cap :=
  match b.cap.kind with
  | .bytes x => { b.cap with kind := .bytes { x with fields := b.outFields } }
  | .token _ => b.cap

namespace Sig
variable (σ : Sig)

/-- The capabilities held on entry: borrowed, then taken. -/
def entryCaps : List Cap := σ.borrow.map (·.cap) ++ σ.take

/-- The capabilities held on exit: borrowed (with their exit fields), then given. -/
def exitCaps : List Cap := σ.borrow.map Borrow.exitCap ++ σ.give

/-- The returned capabilities whose footprint must come from the pool: tokens, and
    every given capability. -/
def fresh : List Cap :=
  (σ.borrow.map (·.cap)).filter (fun c => match c.kind with | .token _ => true | .bytes _ => false)
    ++ σ.give

end Sig

end NoCompiler.Typed

namespace NoCompiler.Shared
open NoCompiler.Typed

/-- The region does not wrap around the address space (review item 7): required of allocations,
    stack frames and ELF segments; `Region.mem` itself stays modular. -/
def Region.NoWrap {w : Nat} (r : Region w) : Prop := r.base.toNat + r.size ≤ 2 ^ w

theorem Region.mem_iff_of_noWrap {w : Nat} {r : Region w} (h : r.NoWrap) (x : BitVec w) :
    r.mem x ↔ r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size :=
  sub_lt_iff x r.base r.size h

/-- What an unsafe module says a token means: an invariant of the memory in its footprint,
    which depends only on the bytes of the footprint (U1); for the allocator's token, its live
    units. -/
structure TokDefW (w : Nat) where
  inv : List (Region w) → (BitVec w → Byte) → Prop
  local_ : ∀ fp m m', (∀ x, (∃ r ∈ fp, r.mem x) → m x = m' x) → inv fp m → inv fp m'
  unit : List (Region w) → Region w → Prop := fun _ _ => False

abbrev TokEnvW (w : Nat) := String → TokDefW w
/-- The footprint of each token, a logical value chosen with the valuation. -/
abbrev TokFpW (w : Nat) := String → List (Region w)

/-- The allocator's token. -/
def heapTok : String := "Heap"

/-- A `k`-byte little-endian word at `a`, as a `w`-bit word. -/
def readW (w k : Nat) (m : BitVec w → Byte) (a : BitVec w) : BitVec w :=
  BitVec.ofNat w (readLE m a k)

namespace CapW
variable {w : Nat}

/-- The region of a byte capability: `len` bytes from `base`. -/
def bytesRegion (w : Nat) (ι : Val) (b : BytesCap) : Region w :=
  Region.ofInt w (b.base.eval ι) (b.len.eval ι)

/-- The regions of a capability's footprint; none when its guard fails. -/
def regions (ι : Val) (F : TokFpW w) (c : Cap) : List (Region w) :=
  if c.guard.eval ι then
    match c.kind with
    | .bytes b => [bytesRegion w ι b]
    | .token t => F t
  else []

/-- `x` is in the footprint. -/
def fp (ι : Val) (F : TokFpW w) (c : Cap) (x : BitVec w) : Prop := ∃ r ∈ regions ι F c, r.mem x

/-- A field holds (D2): an aligned `k`-byte word inside the range that is `int(ty)`, or, for a
    byte field, a byte inside the range whose value is `ty`, or, for a 4-byte field (`w4`), an
    aligned 4-byte little-endian word inside the range that is `ty` modulo `2^32`, `ty` a signed
    32-bit integer (`i32(ty)`). -/
def fieldHolds (k : Nat) (ι : Val) (m : BitVec w → Byte) (b : BytesCap) (f : Field) : Prop :=
  if f.byte then
    (f.off : Int) + 1 ≤ b.len.eval ι ∧
      ((m (BitVec.ofInt w (b.base.eval ι + f.off))).toNat : Int) = f.ty.eval ι
  else if f.w4 then
    (f.off : Int) + 4 ≤ b.len.eval ι ∧ (b.base.eval ι + f.off) % 4 = 0 ∧
      -2 ^ 31 ≤ f.ty.eval ι ∧ f.ty.eval ι < 2 ^ 31 ∧
      ((readLE m (BitVec.ofInt w (b.base.eval ι + f.off)) 4 : Nat) : Int) % 2 ^ 32 =
        f.ty.eval ι % 2 ^ 32
  else
    (f.off : Int) + k ≤ b.len.eval ι ∧ (b.base.eval ι + f.off) % k = 0 ∧
      HasIntW w ι (readW w k m (BitVec.ofInt w (b.base.eval ι + f.off))) f.ty

/-- A capability is valid (D2): a byte range inside the address space with its fields
    holding, or a token whose invariant holds; anything when the guard fails. -/
def valid (k : Nat) (T : TokEnvW w) (ι : Val) (F : TokFpW w) (m : BitVec w → Byte) (c : Cap) :
    Prop :=
  c.guard.holds ι →
    match c.kind with
    | .bytes b =>
      0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ w ∧
        (∀ f ∈ b.fields, fieldHolds k ι m b f) ∧
        (b.heap = true → (T heapTok).unit (F heapTok) (bytesRegion w ι b))
    | .token t => (T t).inv (F t) m

/-- Separated (D3): the footprint of each writable capability and token meets no other one's. -/
def Separated (ι : Val) (F : TokFpW w) (cs : List Cap) : Prop :=
  ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → cs[i].exclusive = true →
    ∀ x, fp ι F cs[i] x → ¬ fp ι F cs[j] x

/-! ### Lemmas that do not look at an instruction -/

/-- A valid byte capability's region does not wrap. -/
theorem bytesRegion_noWrap {ι : Val} {b : BytesCap} (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι)
    (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w) : (bytesRegion w ι b).NoWrap := by
  have e := natCast_two_pow w
  unfold bytesRegion Region.ofInt Region.NoWrap
  simp only
  have := Int.toNat_of_nonneg h1
  have hlt := (BitVec.ofInt w (b.base.eval ι)).isLt
  by_cases hb : b.base.eval ι < 2 ^ w
  · have hA := toNat_ofInt_of (w := w) (a := b.base.eval ι) h0 hb
    omega
  · omega


/-- A field's bytes are in the region, so it depends on memory only there. -/
theorem fieldHolds_congr {k : Nat} {ι : Val} {b : BytesCap} {fd : Field} {m m' : BitVec w → Byte}
    (hk0 : 0 < k)
    (h0 : 0 ≤ b.base.eval ι) (h1 : 0 ≤ b.len.eval ι) (h2 : b.base.eval ι + b.len.eval ι ≤ 2 ^ w)
    (hf : fieldHolds k ι m b fd) (hm : ∀ x, (bytesRegion w ι b).mem x → m x = m' x) :
    fieldHolds k ι m' b fd := by
  have e := natCast_two_pow w
  unfold fieldHolds at hf ⊢
  have hoff := Int.natCast_nonneg fd.off
  split at hf
  · rename_i hby
    rw [if_pos hby]
    obtain ⟨k1, k2⟩ := hf
    refine ⟨k1, ?_⟩
    have hA := toNat_ofInt_of (w := w) (a := b.base.eval ι + fd.off) (by omega) (by omega)
    rw [← hm _ (by unfold bytesRegion; rw [Region.ofInt_mem_iff h0 h1 h2]; omega)]; exact k2
  rename_i hby
  rw [if_neg hby]
  split at hf
  · rename_i h4
    rw [if_pos h4]
    obtain ⟨k1, k2, k3, k4, k5⟩ := hf
    refine ⟨k1, k2, k3, k4, ?_⟩
    have hA := toNat_ofInt_of (w := w) (a := b.base.eval ι + fd.off) (by omega) (by omega)
    rw [readLE_congr (n := 4) (m := m') (m' := m) (fun j hj => ?_)]
    · exact k5
    refine (hm _ ?_).symm
    unfold bytesRegion
    rw [Region.ofInt_mem_iff h0 h1 h2]
    have := toNat_add_ofNat (A := BitVec.ofInt w (b.base.eval ι + fd.off)) (i := j) (by omega)
    omega
  rename_i h4
  rw [if_neg h4]
  obtain ⟨k1, k2, k3⟩ := hf
  refine ⟨k1, k2, ?_⟩
  have hA := toNat_ofInt_of (w := w) (a := b.base.eval ι + fd.off) (by omega) (by omega)
  have : readW w k m' (BitVec.ofInt w (b.base.eval ι + fd.off)) =
      readW w k m (BitVec.ofInt w (b.base.eval ι + fd.off)) := by
    unfold readW
    rw [readLE_congr (n := k) (m := m') (m' := m) (fun j hj => ?_)]
    refine (hm _ ?_).symm
    unfold bytesRegion
    rw [Region.ofInt_mem_iff h0 h1 h2]
    have := toNat_add_ofNat (A := BitVec.ofInt w (b.base.eval ι + fd.off)) (i := j) (by omega)
    omega
  rw [this]; exact k3

/-- Validity depends on memory only in the footprint. -/
theorem valid_congr {k : Nat} {T : TokEnvW w} {ι : Val} {F : TokFpW w} {c : Cap}
    {m m' : BitVec w → Byte} (hk0 : 0 < k) (hv : valid k T ι F m c) (hm : ∀ x, fp ι F c x → m x = m' x) :
    valid k T ι F m' c := by
  unfold valid at *
  intro hg
  have hv := hv hg
  have hg' : c.guard.eval ι = true := hg
  split at hv
  · rename_i b hk
    obtain ⟨h0, h1, h2, hf, hu⟩ := hv
    refine ⟨h0, h1, h2, fun fd hfd => fieldHolds_congr hk0 h0 h1 h2 (hf fd hfd) (fun x hx => hm x ?_), hu⟩
    unfold fp regions; rw [if_pos hg', hk]; exact ⟨_, List.mem_singleton_self _, hx⟩
  · rename_i t hk
    refine (T t).local_ _ _ _ (fun x hx => hm x ?_) hv
    unfold fp regions; rw [if_pos hg', hk]; exact hx

/-- A capability depends on the token footprints only through its own token's. -/
theorem fp_F_congr {c : Cap} {F F' : TokFpW w} (h : ∀ t, c.kind = .token t → F t = F' t)
    (ι : Val) (x : BitVec w) : fp ι F c x ↔ fp ι F' c x := by
  unfold fp regions
  cases hk : c.kind with
  | bytes b => simp
  | token t => simp [h t hk]

theorem valid_F_congr {k : Nat} {T : TokEnvW w} {c : Cap} {F F' : TokFpW w}
    (h : ∀ t, c.kind = .token t → F t = F' t)
    (hH : ∀ b, c.kind = .bytes b → b.heap = true → F heapTok = F' heapTok) (ι : Val)
    (m : BitVec w → Byte) : valid k T ι F m c ↔ valid k T ι F' m c := by
  unfold valid
  cases hk : c.kind with
  | bytes b =>
    by_cases hh : b.heap = true
    · simp [hH b hk hh]
    · simp [hh]
  | token t => simp [h t hk]

/-- A token's footprint is its name's regions under `F`, when unguarded. -/
theorem fp_token {c : Cap} {t : String} (hk : c.kind = .token t) (hg : c.guard = .tt)
    (ι : Val) (F : TokFpW w) (x : BitVec w) : fp ι F c x ↔ ∃ r ∈ F t, r.mem x := by
  unfold fp regions
  rw [hg, hk]; simp [Constr.eval]

end CapW

namespace SigW
variable {w : Nat} (σ : Sig)

/-- Where returned tokens and given capabilities may come from (D4). -/
def pool (ι : Val) (F : TokFpW w) (x : BitVec w) : Prop :=
  (∃ c ∈ σ.take, CapW.fp ι F c x) ∨
    (∃ b ∈ σ.borrow, (match b.cap.kind with | .token _ => true | .bytes _ => false) = true ∧
      CapW.fp ι F b.cap x)

def readRegions (ι : Val) (F : TokFpW w) : List (Region w) :=
  (σ.entryCaps.filter (fun c => !c.exclusive)).flatMap (CapW.regions ι F)

def writeRegions (ι : Val) (F : TokFpW w) : List (Region w) :=
  (σ.entryCaps.filter (·.exclusive)).flatMap (CapW.regions ι F)

end SigW

end NoCompiler.Shared
