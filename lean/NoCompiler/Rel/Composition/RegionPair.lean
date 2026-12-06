import NoCompiler.Rel.Checker.SigPre
import NoCompiler.ISA.RV64.Mem

/-!
A relational entry identifies regions by their typed byte capabilities.
The regions' addresses are evaluated separately. Only the length and
corresponding bytes are compared.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

structure RegionPair where
  left : Nat
  right : Nat
  deriving Repr

/-- Look up the unguarded byte capability at the given signature index.
A token or a guarded capability needs its own proof of a live byte range. -/
def byteCapAt (sig : Sig) (index : Nat) : Option BytesCap :=
  sig.entryCaps[index]?.bind bytesOf

private theorem byteCapAt_lookup {sig : Sig} {index : Nat} {b : BytesCap}
    (selected : byteCapAt sig index = some b) :
    sig.entryCaps[index]? = some ⟨.tt, .bytes b⟩ := by
  unfold byteCapAt at selected
  cases lookup : sig.entryCaps[index]? with
  | none => simp [lookup] at selected
  | some cap =>
    simp only [lookup, Option.bind_some] at selected
    obtain ⟨guard, kind⟩ := bytesOf_some selected
    cases cap
    simp_all

theorem byteCapAt_mem {sig : Sig} {index : Nat} {b : BytesCap}
    (selected : byteCapAt sig index = some b) : (⟨.tt, .bytes b⟩ : Cap) ∈ sig.entryCaps :=
  List.mem_of_getElem? (byteCapAt_lookup selected)

/-- Address space and range facts come from the unary typed contract on
each side, including capabilities whose length is a symbolic parameter. -/
theorem byteCapAt_bounds {sig : Sig} {index : Nat} {b : BytesCap}
    {T : TokEnv} {ι : Val} {F : TokFp} {m : Mem}
    (selected : byteCapAt sig index = some b)
    (valid : ∀ cap ∈ sig.entryCaps, cap.valid T ι F m) :
    0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 64 := by
  have h := valid _ (byteCapAt_mem selected)
  have h := h (show Constr.holds ι Typed.Constr.tt from rfl)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem byteCapAt_read {sig : Sig} {index : Nat} {b : BytesCap}
    {ι : Val} {F : TokFp} (selected : byteCapAt sig index = some b) :
    b.region ι ∈ sig.readRegions ι F ++ sig.writeRegions ι F := by
  have h := byteCapAt_mem selected
  cases mode : b.mode with
  | ro =>
    apply List.mem_append_left
    unfold Sig.readRegions
    apply List.mem_flatMap.mpr
    exact ⟨⟨.tt, .bytes b⟩, List.mem_filter.mpr ⟨h, by simp [Cap.exclusive, mode]⟩,
      by simp [Cap.regions, Constr.eval]⟩
  | rw =>
    apply List.mem_append_right
    unfold Sig.writeRegions
    apply List.mem_flatMap.mpr
    exact ⟨⟨.tt, .bytes b⟩, List.mem_filter.mpr ⟨h, by simp [Cap.exclusive, mode]⟩,
      by simp [Cap.regions, Constr.eval]⟩

theorem byteCapAt_write {sig : Sig} {index : Nat} {b : BytesCap}
    {ι : Val} {F : TokFp} (selected : byteCapAt sig index = some b) (mode : b.mode = .rw) :
    b.region ι ∈ sig.writeRegions ι F := by
  unfold Sig.writeRegions
  exact List.mem_flatMap.mpr ⟨⟨.tt, .bytes b⟩,
    List.mem_filter.mpr ⟨byteCapAt_mem selected, by simp [Cap.exclusive, mode]⟩,
    by simp [Cap.regions, Constr.eval]⟩

/-- The signature separates a writable capability from every other
capability. This result applies independently in the two executions. -/
theorem byteCapAt_disjoint {sig : Sig} {i j : Nat} {b c : BytesCap}
    {ι : Val} {F : TokFp} (separated : Separated ι F sig.entryCaps)
    (ne : i ≠ j) (left : byteCapAt sig i = some b) (right : byteCapAt sig j = some c)
    (mode : b.mode = .rw) :
    ∀ x, (b.region ι).mem x → ¬ (c.region ι).mem x := by
  obtain ⟨hi, bi⟩ := List.getElem_of_getElem? (byteCapAt_lookup left)
  obtain ⟨hj, cj⟩ := List.getElem_of_getElem? (byteCapAt_lookup right)
  have disjoint := separated i j hi hj ne
  rw [bi, cj] at disjoint
  intro x hx hy
  apply disjoint (by simp [Cap.exclusive, mode]) x
  · exact ⟨b.region ι, by simp [Cap.regions, Constr.eval], hx⟩
  · exact ⟨c.region ι, by simp [Cap.regions, Constr.eval], hy⟩

namespace RegionPair

def Holds (pair : RegionPair) (sigL sigR : Sig) (valL valR : Val) (memL memR : Mem) : Prop :=
  ∃ capL capR, byteCapAt sigL pair.left = some capL ∧ byteCapAt sigR pair.right = some capR ∧
    (capL.region valL).size = (capR.region valR).size ∧
    BytesAgree memL memR (capL.region valL).base (capR.region valR).base (capL.region valL).size

/-- The two selected ranges exist and have the same length, including
output ranges whose initial contents may differ. -/
def Layout (pair : RegionPair) (sigL sigR : Sig) (valL valR : Val) : Prop :=
  ∃ bL bR, byteCapAt sigL pair.left = some bL ∧ byteCapAt sigR pair.right = some bR ∧
    (bL.region valL).size = (bR.region valR).size

/-- Agreement of an initialized prefix inside two paired ranges. -/
def Prefix (pair : RegionPair) (sigL sigR : Sig) (valL valR : Val) (mL mR : Mem) (n : Nat) : Prop :=
  ∃ bL bR, byteCapAt sigL pair.left = some bL ∧ byteCapAt sigR pair.right = some bR ∧
    n ≤ (bL.region valL).size ∧ n ≤ (bR.region valR).size ∧
    BytesAgree mL mR (bL.region valL).base (bR.region valR).base n

theorem Layout.emptyPrefix {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    (layout : pair.Layout sigL sigR valL valR) : pair.Prefix sigL sigR valL valR mL mR 0 := by
  obtain ⟨bL, bR, left, right, _⟩ := layout
  exact ⟨bL, bR, left, right, Nat.zero_le _, Nat.zero_le _, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

/-- Once the initialized prefix reaches the capability length, the output
satisfies the same relation as a completely initialized input. -/
theorem Prefix.full {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    {bL : BytesCap} (layout : pair.Layout sigL sigR valL valR)
    (selected : byteCapAt sigL pair.left = some bL)
    (done : pair.Prefix sigL sigR valL valR mL mR (bL.region valL).size) :
    pair.Holds sigL sigR valL valR mL mR := by
  obtain ⟨cL, cR, left, right, sizes⟩ := layout
  obtain ⟨dL, dR, left', right', _, _, same⟩ := done
  rw [selected] at left left'
  rw [right] at right'
  cases left
  cases left'
  cases right'
  exact ⟨bL, cR, selected, right, sizes, same⟩

theorem Prefix.store_extend {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    {bL bR : BytesCap} {n width : Nat} (prior : pair.Prefix sigL sigR valL valR mL mR n)
    (left : byteCapAt sigL pair.left = some bL) (right : byteCapAt sigR pair.right = some bR)
    (fitsL : n + width ≤ (bL.region valL).size) (fitsR : n + width ≤ (bR.region valR).size)
    (addressable : width ≤ 2^64) (value : Nat) :
    pair.Prefix sigL sigR valL valR
      (writeLE mL ((bL.region valL).base + BitVec.ofNat 64 n) value width)
      (writeLE mR ((bR.region valR).base + BitVec.ofNat 64 n) value width) (n + width) := by
  obtain ⟨cL, cR, hL, hR, _, _, same⟩ := prior
  rw [left] at hL
  rw [right] at hR
  cases hL
  cases hR
  exact ⟨bL, bR, left, right, fitsL, fitsR, same.writeLE_extend value width addressable⟩

/-- A window can be expressed using the actual pointer words from each
side's typed entry contract. This step is shared by both ISAs. -/
theorem readWindow {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {mL mR : Mem} {bL bR : BytesCap} {baseL baseR : Word} {size : Nat}
    (left : byteCapAt sigL pair.left = some bL) (right : byteCapAt sigR pair.right = some bR)
    (ptrL : HasInt valL baseL bL.base) (ptrR : HasInt valR baseR bR.base)
    (related : pair.Holds sigL sigR valL valR mL mR) (within : size ≤ (bL.region valL).size) :
    BytesAgree mL mR baseL baseR size := by
  have address {v : Val} {w : Word} {b : BytesCap} (h : HasInt v w b.base) : (b.region v).base = w := by
    unfold HasInt at h
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 (b.base.eval v)).toNat = w.toNat
    rw [BitVec.toNat_ofInt]
    have := w.isLt
    omega
  obtain ⟨a, b, selL, selR, _, same⟩ := related
  rw [left] at selL
  rw [right] at selR
  cases selL
  cases selR
  rw [← address (b := bL) ptrL, ← address (b := bR) ptrR]
  intro i hi
  exact same i (Nat.lt_of_lt_of_le hi within)

theorem load_agrees {memL memR : Mem} {baseL baseR : Word} {size offset : Nat}
    (bytes : BytesAgree memL memR baseL baseR size) (op : LdOp) (fits : offset + op.width ≤ size) :
    loadVal op memL (baseL + BitVec.ofNat 64 offset) =
      loadVal op memR (baseR + BitVec.ofNat 64 offset) := by
  have reads := bytes.readLE_at fits
  cases op <;> simp_all [loadVal, read8, read16, read32, read64, LdOp.width]

/-- Readable input windows keyed by the entry register that holds each base. -/
abbrev ReadWindows := List (Nat × Nat)

def windowFits (windows : ReadWindows) (base : Nat) (offset : Word) (op : LdOp) : Bool :=
  windows.any fun w => w.1 == base && decide (offset.toNat + op.width ≤ w.2)

theorem windowFits_sound {windows : ReadWindows} {mL mR : Mem} {rL rR : Nat → Word}
    {base : Nat} {offset : Word} {op : LdOp}
    (memory : ∀ w ∈ windows, BytesAgree mL mR (rL w.1) (rR w.1) w.2)
    (fits : windowFits windows base offset op = true) :
    loadVal op mL (rL base + offset) = loadVal op mR (rR base + offset) := by
  simp only [windowFits, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fits
  obtain ⟨⟨reg, size⟩, member, rfl, inside⟩ := fits
  have read := load_agrees (memory (reg, size) member) op inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at read
  exact read

/-- The same symbolic offset fits each concrete range. The two base
addresses occur only in their own side's coverage judgment. -/
theorem covers_at {r : Region} {offset width : Nat} (fits : offset + width ≤ r.size) :
    r.covers (r.base + BitVec.ofNat 64 offset) width := by
  unfold Shared.Region.covers
  rw [show r.base + BitVec.ofNat 64 offset - r.base = BitVec.ofNat 64 offset by bv_omega, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) fits

/-- A matched in-bounds store leaves all paired regions outside the
writable destination related, even if their bases are different. -/
theorem store_frame {dest : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    {fpL fpR : TokFp} {bL bR : BytesCap} {offset value width : Nat}
    (left : byteCapAt sigL dest.left = some bL) (right : byteCapAt sigR dest.right = some bR)
    (modeL : bL.mode = .rw) (modeR : bR.mode = .rw)
    (sepL : Separated valL fpL sigL.entryCaps) (sepR : Separated valR fpR sigR.entryCaps)
    (fitsL : offset + width ≤ (bL.region valL).size)
    (fitsR : offset + width ≤ (bR.region valR).size) :
    ∀ other : RegionPair, dest.left ≠ other.left → dest.right ≠ other.right →
      other.Holds sigL sigR valL valR mL mR →
      other.Holds sigL sigR valL valR
        (writeLE mL ((bL.region valL).base + BitVec.ofNat 64 offset) value width)
        (writeLE mR ((bR.region valR).base + BitVec.ofNat 64 offset) value width) := by
  intro other neL neR prior
  obtain ⟨cL, cR, hL, hR, sizes, same⟩ := prior
  refine ⟨cL, cR, hL, hR, sizes, ?_⟩
  intro i hi
  have inside {r : Region} (bound : i < r.size) : r.mem (r.base + BitVec.ofNat 64 i) := by
    unfold Shared.Region.mem
    rw [show r.base + BitVec.ofNat 64 i - r.base = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) bound
  have outsideL := fun bad => byteCapAt_disjoint sepL neL left hL modeL _ bad (inside hi)
  have outsideR := fun bad => byteCapAt_disjoint sepR neR right hR modeR _ bad (inside (sizes ▸ hi))
  rw [writeLE_of_not_mem (covers_at fitsL) outsideL, writeLE_of_not_mem (covers_at fitsR) outsideR]
  exact same i hi

theorem byteCapAt_canRead {sig : Sig} {index : Nat} {b : BytesCap} {ι : Val} {F : TokFp}
    {stack : List Region} (selected : byteCapAt sig index = some b) {offset width : Nat}
    (fits : offset + width ≤ (b.region ι).size) :
    (Shared.Perm.mk (sig.readRegions ι F) (sig.writeRegions ι F ++ stack)).canRead
      ((b.region ι).base + BitVec.ofNat 64 offset) width := by
  apply Shared.Perm.canRead_of_covers (r := b.region ι)
  · simp only [← List.append_assoc]
    exact List.mem_append_left _ (byteCapAt_read selected)
  · exact covers_at fits

theorem byteCapAt_canWrite {sig : Sig} {index : Nat} {b : BytesCap} {ι : Val} {F : TokFp}
    {stack : List Region} (selected : byteCapAt sig index = some b) (mode : b.mode = .rw)
    {offset width : Nat} (fits : offset + width ≤ (b.region ι).size) :
    (Shared.Perm.mk (sig.readRegions ι F) (sig.writeRegions ι F ++ stack)).canWrite
      ((b.region ι).base + BitVec.ofNat 64 offset) width :=
  Shared.Perm.canWrite_of_covers (List.mem_append_left _ (byteCapAt_write selected mode)) (covers_at fits)

/-- Same-offset loads supply an equality in the existing term language.
The address terms can be different expressions in the two segments. -/
theorem load_fact {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {ρ : Env} {leftMem rightMem leftAddr rightAddr : Tm} {capL capR : BytesCap}
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (op : LdOp) {offset : Nat} (fits : offset + op.width ≤ (capL.region valL).size)
    (atLeft : leftAddr.W ρ = (capL.region valL).base + BitVec.ofNat 64 offset)
    (atRight : rightAddr.W ρ = (capR.region valR).base + BitVec.ofNat 64 offset) :
    (Tm.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)).B ρ = true := by
  obtain ⟨bL, bR, hL, hR, _, same⟩ := related
  rw [leftCap] at hL
  rw [rightCap] at hR
  cases hL
  cases hR
  change evalBr .beq (loadVal op (leftMem.M ρ) (leftAddr.W ρ))
    (loadVal op (rightMem.M ρ) (rightAddr.W ρ)) = true
  rw [atLeft, atRight, load_agrees same op fits]
  simp [evalBr]

/-- Add a load equality to the path used by the existing relational
decision procedure. The offset can be a symbolic expression (for example
an induction variable at a loop cut). -/
theorem load_path {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {ρ : Env} {P : Path} {leftMem rightMem leftAddr rightAddr offset : Tm} {capL capR : BytesCap}
    (path : P.Holds ρ)
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (op : LdOp) (fits : (offset.W ρ).toNat + op.width ≤ (capL.region valL).size)
    (atLeft : leftAddr.W ρ = (capL.region valL).base + offset.W ρ)
    (atRight : rightAddr.W ρ = (capR.region valR).base + offset.W ρ) :
    (pushLit (.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)) true P).Holds ρ := by
  have off : BitVec.ofNat 64 (offset.W ρ).toNat = offset.W ρ := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact pushLit_holds path (load_fact related leftCap rightCap op fits
    (by rw [off]; exact atLeft) (by rw [off]; exact atRight))

/-- A paired store transports the relation to the next symbolic memory. -/
theorem store {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {memL memR : Mem}
    (related : pair.Holds sigL sigR valL valR memL memR) {capL capR : BytesCap}
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR) (offset value width : Nat) :
    pair.Holds sigL sigR valL valR
      (writeLE memL ((capL.region valL).base + BitVec.ofNat 64 offset) value width)
      (writeLE memR ((capR.region valR).base + BitVec.ofNat 64 offset) value width) := by
  obtain ⟨bL, bR, hL, hR, lengths, same⟩ := related
  rw [leftCap] at hL
  rw [rightCap] at hR
  cases hL
  cases hR
  exact ⟨capL, capR, leftCap, rightCap, lengths, same.writeLE_at offset value width⟩

/-- Recognize paired accesses on the existing symbolic path. Each address
must equal its own capability base plus the same offset, and the offset
must be at most the last valid start of the load. -/
def checkLoadAccess (dec : Path → Tm → Option Bool) (P : Path) (fuel : Nat)
    (leftAddr rightAddr leftBase rightBase offset limit : Tm) : Bool :=
  eqUnder dec fuel P leftAddr (.rop .add leftBase offset) &&
  eqUnder dec fuel P rightAddr (.rop .add rightBase offset) &&
  match norm (.br .bgeu limit offset) with
  | .blit value => value
  | bound => dec P bound == some true

/-- A successful paired-access check supplies both affine addresses and
the unsigned bound under the current path. -/
theorem checkAccess_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {ρ : Env} {P : Path} {fuel : Nat} {addrL addrR baseL baseR offset limit : Tm}
    (path : P.Holds ρ)
    (checked : checkLoadAccess dec P fuel addrL addrR baseL baseR offset limit = true) :
    addrL.W ρ = baseL.W ρ + offset.W ρ ∧ addrR.W ρ = baseR.W ρ + offset.W ρ ∧
    (offset.W ρ).toNat ≤ (limit.W ρ).toNat := by
  simp only [checkLoadAccess, Bool.and_eq_true] at checked
  obtain ⟨⟨L, R⟩, bound⟩ := checked
  have left := eqUnder_sound sound _ _ _ _ L path
  have right := eqUnder_sound sound _ _ _ _ R path
  change addrL.W ρ = baseL.W ρ + offset.W ρ at left
  change addrR.W ρ = baseR.W ρ + offset.W ρ at right
  have within : (Tm.br .bgeu limit offset).B ρ = true := by
    rw [← norm_B]
    generalize norm (Tm.br .bgeu limit offset) = term at bound ⊢
    cases term
    case blit => exact bound
    all_goals exact sound _ _ _ _ (beq_iff_eq.mp bound) path
  change evalBr .bgeu (limit.W ρ) (offset.W ρ) = true at within
  simp [evalBr, BitVec.ult] at within
  exact ⟨left, right, within⟩

theorem checkLoadAccess_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {ρ : Env} {P : Path} {fuel : Nat}
    {leftMem rightMem leftAddr rightAddr leftBase rightBase offset limit : Tm} {capL capR : BytesCap}
    (path : P.Holds ρ)
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (baseL : leftBase.W ρ = (capL.region valL).base)
    (baseR : rightBase.W ρ = (capR.region valR).base)
    (op : LdOp) (limitFits : (limit.W ρ).toNat + op.width ≤ (capL.region valL).size)
    (checked : checkLoadAccess dec P fuel leftAddr rightAddr leftBase rightBase offset limit = true) :
    (pushLit (.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)) true P).Holds ρ := by
  obtain ⟨left, right, bound⟩ := checkAccess_sound sound path checked
  rw [baseL] at left
  rw [baseR] at right
  exact load_path path related leftCap rightCap op (by omega) left right

/-- Add a candidate load fact only after the existing path solver verifies
the two addresses and the offset bound. -/
def extendLoadPath (dec : Path → Tm → Option Bool) (P : Path) (fuel : Nat)
    (leftMem rightMem leftAddr rightAddr leftBase rightBase offset limit : Tm) (op : LdOp) :
    Option Path :=
  if checkLoadAccess dec P fuel leftAddr rightAddr leftBase rightBase offset limit then
    some (pushLit (.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)) true P)
  else none

theorem extendLoadPath_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {ρ : Env} {P newPath : Path} {fuel : Nat}
    {leftMem rightMem leftAddr rightAddr leftBase rightBase offset limit : Tm} {capL capR : BytesCap}
    (path : P.Holds ρ)
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (baseL : leftBase.W ρ = (capL.region valL).base)
    (baseR : rightBase.W ρ = (capR.region valR).base)
    (op : LdOp) (limitFits : (limit.W ρ).toNat + op.width ≤ (capL.region valL).size)
    (checked : extendLoadPath dec P fuel leftMem rightMem leftAddr rightAddr
      leftBase rightBase offset limit op = some newPath) : newPath.Holds ρ := by
  unfold extendLoadPath at checked
  split at checked
  · rename_i accepted
    cases checked
    exact checkLoadAccess_sound sound path related leftCap rightCap baseL baseR op limitFits accepted
  · cases checked

/-- Apply the store rule to existing symbolic store terms. Address and
value equalities are obligations of the symbolic path, not assumed from
the choice of capability pair. -/
theorem store_fact {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {ρ : Env} {mL mR addrL addrR valueL valueR : Tm} {capL capR : BytesCap}
    (related : pair.Holds sigL sigR valL valR (mL.M ρ) (mR.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    {offset : Nat} (width : Nat)
    (atLeft : addrL.W ρ = (capL.region valL).base + BitVec.ofNat 64 offset)
    (atRight : addrR.W ρ = (capR.region valR).base + BitVec.ofNat 64 offset)
    (value : valueL.W ρ = valueR.W ρ) :
    pair.Holds sigL sigR valL valR ((Tm.st width mL addrL valueL).M ρ)
      ((Tm.st width mR addrR valueR).M ρ) := by
  change pair.Holds sigL sigR valL valR
    (writeLE (mL.M ρ) (addrL.W ρ) (valueL.W ρ).toNat width)
    (writeLE (mR.M ρ) (addrR.W ρ) (valueR.W ρ).toNat width)
  rw [atLeft, atRight, ← value]
  exact store related leftCap rightCap offset (valueL.W ρ).toNat width

/-- Check a store pair at a common symbolic offset using the same
address decisions as for a load, then compare the values to be stored. -/
def checkStoreAccess (dec : Path → Tm → Option Bool) (P : Path) (fuel : Nat)
    (addrL addrR baseL baseR offset limit valueL valueR : Tm) : Bool :=
  checkLoadAccess dec P fuel addrL addrR baseL baseR offset limit &&
    eqUnder dec fuel P valueL valueR

/-- The accepted stores extend the agreed output prefix and preserve every
other paired region separated from the writable destination. Bounds and
write permissions come from the existing capability judgments. -/
theorem checkStoreAccess_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {dest : RegionPair} {sigL sigR : Sig} {valL valR : Val} {fpL fpR : TokFp}
    {ρ : Env} {P : Path} {fuel width : Nat}
    {mL mR addrL addrR baseL baseR offset limit valueL valueR : Tm} {bL bR : BytesCap}
    (path : P.Holds ρ)
    (left : byteCapAt sigL dest.left = some bL) (right : byteCapAt sigR dest.right = some bR)
    (ptrL : baseL.W ρ = (bL.region valL).base) (ptrR : baseR.W ρ = (bR.region valR).base)
    (modeL : bL.mode = .rw) (modeR : bR.mode = .rw)
    (sepL : Separated valL fpL sigL.entryCaps) (sepR : Separated valR fpR sigR.entryCaps)
    (fitsL : (limit.W ρ).toNat + width ≤ (bL.region valL).size)
    (fitsR : (limit.W ρ).toNat + width ≤ (bR.region valR).size)
    (addressable : width ≤ 2^64)
    (prior : dest.Prefix sigL sigR valL valR (mL.M ρ) (mR.M ρ) (offset.W ρ).toNat)
    (checked : checkStoreAccess dec P fuel addrL addrR baseL baseR offset limit valueL valueR = true) :
    let afterL := (Tm.st width mL addrL valueL).M ρ
    let afterR := (Tm.st width mR addrR valueR).M ρ
    dest.Prefix sigL sigR valL valR afterL afterR ((offset.W ρ).toNat + width) ∧
    ∀ other : RegionPair, dest.left ≠ other.left → dest.right ≠ other.right →
      other.Holds sigL sigR valL valR (mL.M ρ) (mR.M ρ) →
      other.Holds sigL sigR valL valR afterL afterR := by
  obtain ⟨access, values⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨addrLeft, addrRight, bound⟩ := checkAccess_sound sound path access
  have equal := eqUnder_sound sound _ _ _ _ values path
  have off : BitVec.ofNat 64 (offset.W ρ).toNat = offset.W ρ := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ptrL, ← off] at addrLeft
  rw [ptrR, ← off] at addrRight
  have inL : (offset.W ρ).toNat + width ≤ (bL.region valL).size := by omega
  have inR : (offset.W ρ).toNat + width ≤ (bR.region valR).size := by omega
  change _ ∧ ∀ other : RegionPair, dest.left ≠ other.left → dest.right ≠ other.right → _
  simp only [Tm.M, Tm.eval, V.M]
  rw [show (Tm.eval ρ addrL).W = _ from addrLeft, show (Tm.eval ρ addrR).W = _ from addrRight,
    show (Tm.eval ρ valueR).W = (Tm.eval ρ valueL).W from equal.symm]
  exact ⟨Prefix.store_extend prior left right inL inR addressable _,
    store_frame left right modeL modeR sepL sepR inL inR⟩

/-- A permanent relation on the two input-memory aliases and their entry
pointer variables. The bound names the last valid start of the load. -/
structure InputRead where
  memL : Nat
  memR : Nat
  baseL : Nat
  baseR : Nat
  limit : Nat
  op : LdOp
  count : Option Nat := none

def InputRead.enabled (rule : InputRead) (ρ : Env) : Prop :=
  ∀ i ∈ rule.count.toList, ρ.w i ≠ 0

def InputRead.Holds (rule : InputRead) (ρ : Env) : Prop :=
  rule.enabled ρ → BytesAgree (ρ.m rule.memL) (ρ.m rule.memR) (ρ.w rule.baseL) (ρ.w rule.baseR)
    ((ρ.w rule.limit).toNat + rule.op.width)

theorem InputRead.preserve {rule : InputRead} {ρ : Env} {θ μ : Nat → Option Tm}
    (memory : rule.Holds ρ) (baseL : θ rule.baseL = none) (baseR : θ rule.baseR = none)
    (limit : θ rule.limit = none) (memL : μ rule.memL = none) (memR : μ rule.memR = none)
    (count : ∀ i ∈ rule.count.toList, θ i = none) (h : Bool → Nat → Word) :
    rule.Holds { ρ.cutUsing θ μ with h } := by
  intro enabled
  have before : rule.enabled ρ := by
    intro i hi
    simpa only [Env.cutUsing, count i hi] using enabled i hi
  simpa only [Env.cutUsing, baseL, baseR, limit, memL, memR] using memory before

def InputRead.discover (rule : InputRead) (side : Side) (left : Bool) (roots : List Nat) : List Tm :=
  roots.flatMap fun r => collect (side.regs r)
where
  collect : Tm → List Tm
    | .ld op m a =>
      if op == rule.op && m == .mvar (if left then rule.memL else rule.memR) then [a] else []
    | .rop _ a b | .rwop _ a b | .br _ a b => collect a ++ collect b
    | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => collect a
    | .ite a b c | .uf _ a b c => collect a ++ collect b ++ collect c
    | _ => []

private def InputRead.checkEnabled (rule : InputRead) (dec : Path → Tm → Option Bool)
    (path : Path) : Bool :=
  rule.count.toList.all fun i => dec path (.bnot (.br .beq (.var i) (.lit 0))) == some true

private theorem InputRead.checkEnabled_sound {rule : InputRead} {dec : Path → Tm → Option Bool}
    (sound : DecSound dec) {ρ : Env} {path : Path} (holds : path.Holds ρ)
    (checked : rule.checkEnabled dec path = true) : rule.enabled ρ := by
  intro i member
  have ok := List.all_eq_true.mp checked i member
  have h := sound _ _ _ _ (beq_iff_eq.mp ok) holds
  simpa [Tm.B, Tm.eval, V.B, V.W, evalBr] using h

/-- Discover corresponding input reads in the symbolic path ends. Only
validated address pairs are added to the arithmetic path. -/
def InputRead.extend (rule : InputRead) (dec : Path → Tm → Option Bool)
    (left right : Side) (rootsL rootsR : List Nat) (path : Path) : Path :=
  if !rule.checkEnabled dec path then path else
  (rule.discover left true rootsL).foldl (fun path addrL =>
    (rule.discover right false rootsR).foldl (fun path addrR =>
      let baseL := Tm.var rule.baseL
      let baseR := Tm.var rule.baseR
      let offset := norm (.rop .sub addrL baseL)
      (extendLoadPath dec path 4 (.mvar rule.memL) (.mvar rule.memR)
        addrL addrR baseL baseR offset (.var rule.limit) rule.op).getD path) path) path

theorem InputRead.extend_sound {rule : InputRead} {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {ρ : Env} (memory : rule.Holds ρ) {left right : Side} {rootsL rootsR : List Nat} {path : Path}
    (holds : path.Holds ρ) : (rule.extend dec left right rootsL rootsR path).Holds ρ := by
  unfold InputRead.extend
  split
  · exact holds
  rename_i nonzero
  have bytes := memory (InputRead.checkEnabled_sound sound holds (by simpa using nonzero))
  clear nonzero
  have step (p : Path) (a b : Tm) (hp : p.Holds ρ) :
      ((extendLoadPath dec p 4 (.mvar rule.memL) (.mvar rule.memR) a b
        (.var rule.baseL) (.var rule.baseR) (norm (.rop .sub a (.var rule.baseL)))
        (.var rule.limit) rule.op).getD p).Holds ρ := by
    unfold extendLoadPath
    split
    · rename_i checked
      obtain ⟨addrL, addrR, bound⟩ := checkAccess_sound sound hp checked
      apply pushLit_holds hp
      change evalBr .beq (loadVal rule.op (ρ.m rule.memL) (a.W ρ))
        (loadVal rule.op (ρ.m rule.memR) (b.W ρ)) = true
      change a.W ρ = ρ.w rule.baseL + _ at addrL
      change b.W ρ = ρ.w rule.baseR + _ at addrR
      rw [addrL, addrR]
      have equality := load_agrees bytes rule.op (Nat.add_le_add_right bound rule.op.width)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at equality
      simp [evalBr, equality]
    · exact hp
  induction rule.discover left true rootsL generalizing path with
  | nil => exact holds
  | cons a rest ih =>
    apply ih
    induction rule.discover right false rootsR generalizing path with
    | nil => exact holds
    | cons b rest ihR => exact ihR (step path a b holds)

/-- Match a pair of symbolic memory updates. The progress arguments are
byte offsets in the selected destination capabilities. -/
def checkWriteStep (dec : Path → Tm → Option Bool) (P : Path)
    (beforeL beforeR afterL afterR baseL baseR progress next capacity : Tm) : Bool :=
  let eq := eqUnder dec 4 P
  if afterL == beforeL && afterR == beforeR then eq progress next
  else
    match afterL, afterR with
    | .st widthL mL addrL valueL, .st widthR mR addrR valueR =>
      let width : Tm := .lit (BitVec.ofNat 64 widthL)
      let limit := .rop .sub capacity width
      widthL == widthR && mL == beforeL && mR == beforeR &&
        decide (0 < widthL ∧ widthL < 2^64) &&
        (dec P (norm (.br .bgeu capacity width)) == some true) &&
        eq (.rop .add progress width) next &&
        checkStoreAccess dec P 4 addrL addrR baseL baseR progress limit valueL valueR
    | _, _ => false

/-- Every accepted memory update preserves previous bytes of the output
relation, initializes the next bytes and preserves the other capabilities. -/
theorem checkWriteStep_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {dest : RegionPair} {sigL sigR : Sig} {valL valR : Val} {fpL fpR : TokFp}
    {ρ : Env} {P : Path} {beforeL beforeR afterL afterR baseL baseR progress next capacity : Tm}
    {bL bR : BytesCap} (path : P.Holds ρ)
    (left : byteCapAt sigL dest.left = some bL) (right : byteCapAt sigR dest.right = some bR)
    (ptrL : baseL.W ρ = (bL.region valL).base) (ptrR : baseR.W ρ = (bR.region valR).base)
    (modeL : bL.mode = .rw) (modeR : bR.mode = .rw)
    (sepL : Separated valL fpL sigL.entryCaps) (sepR : Separated valR fpR sigR.entryCaps)
    (sizeL : (capacity.W ρ).toNat = (bL.region valL).size)
    (sizeR : (capacity.W ρ).toNat = (bR.region valR).size)
    (prior : dest.Prefix sigL sigR valL valR (beforeL.M ρ) (beforeR.M ρ) (progress.W ρ).toNat)
    (checked : checkWriteStep dec P beforeL beforeR afterL afterR baseL baseR progress next capacity = true) :
    dest.Prefix sigL sigR valL valR (afterL.M ρ) (afterR.M ρ) (next.W ρ).toNat ∧
    (∀ other : RegionPair, dest.left ≠ other.left → dest.right ≠ other.right →
      other.Holds sigL sigR valL valR (beforeL.M ρ) (beforeR.M ρ) →
      other.Holds sigL sigR valL valR (afterL.M ρ) (afterR.M ρ)) ∧
    (∀ x, ¬ (bL.region valL).mem x → afterL.M ρ x = beforeL.M ρ x) ∧
    (∀ x, ¬ (bR.region valR).mem x → afterR.M ρ x = beforeR.M ρ x) := by
  unfold checkWriteStep at checked
  split at checked
  · rename_i unchanged
    simp only [Bool.and_eq_true, beq_iff_eq] at unchanged
    obtain ⟨rfl, rfl⟩ := unchanged
    have same := eqUnder_sound sound _ _ _ _ checked path
    exact ⟨by simpa [same] using prior, fun _ _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩
  · split at checked
    · rename_i widthL mL addrL valueL widthR mR addrR valueR changed
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
      obtain ⟨⟨⟨⟨⟨⟨sameWidth, fromL⟩, fromR⟩, widthOk⟩, capacityOk⟩, advance⟩, accesses⟩ := checked
      subst widthR mL mR
      let width : Tm := .lit (BitVec.ofNat 64 widthL)
      let limit : Tm := .rop .sub capacity width
      have within := sound _ _ _ _ capacityOk path
      rw [norm_B] at within
      change evalBr .bgeu (capacity.W ρ) (BitVec.ofNat 64 widthL) = true at within
      simp [evalBr, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt widthOk.2] at within
      have limitNat : (limit.W ρ).toNat = (capacity.W ρ).toNat - widthL := by
        change ((capacity.W ρ) - BitVec.ofNat 64 widthL).toNat = _
        rw [BitVec.toNat_sub_of_le]
        · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt widthOk.2]
        · exact (by simpa [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt widthOk.2] using within)
      dsimp only [limit, width] at limitNat
      have step := checkStoreAccess_sound sound path left right ptrL ptrR modeL modeR sepL sepR
        (by omega) (by omega) (Nat.le_of_lt widthOk.2) prior accesses
      have bound := (checkAccess_sound sound path (Bool.and_eq_true_iff.mp accesses).1).2.2
      have advanceVal := eqUnder_sound sound _ _ _ _ advance path
      change progress.W ρ + BitVec.ofNat 64 widthL = next.W ρ at advanceVal
      have nextNat : (next.W ρ).toNat = (progress.W ρ).toNat + widthL := by
        rw [← advanceVal, BitVec.toNat_add]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt widthOk.2]
        apply Nat.mod_eq_of_lt
        have := (capacity.W ρ).isLt
        omega
      rw [nextNat]
      obtain ⟨atL, atR, _⟩ := checkAccess_sound sound path (Bool.and_eq_true_iff.mp accesses).1
      change addrL.W ρ = baseL.W ρ + progress.W ρ at atL
      change addrR.W ρ = baseR.W ρ + progress.W ρ at atR
      have offset : BitVec.ofNat 64 (progress.W ρ).toNat = progress.W ρ := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      refine ⟨step.1, step.2, ?_, ?_⟩
      · intro x outside
        change writeLE (beforeL.M ρ) (addrL.W ρ) (valueL.W ρ).toNat widthL x = _
        rw [atL, ptrL, ← offset]
        exact writeLE_of_not_mem (covers_at (by omega)) outside
      · intro x outside
        change writeLE (beforeR.M ρ) (addrR.W ρ) (valueR.W ρ).toNat widthL x = _
        rw [atR, ptrR, ← offset]
        exact writeLE_of_not_mem (covers_at (by omega)) outside
    · cases checked

/-- Typed source/destination contracts used by a relational memory loop. -/
structure CopyWindows where
  sigL : Sig
  sigR : Sig
  valL : Val
  valR : Val
  dst : RegionPair
  src : RegionPair
  dstL : BytesCap
  dstR : BytesCap
  srcL : BytesCap
  srcR : BytesCap
  dstCapL : byteCapAt sigL dst.left = some dstL
  dstCapR : byteCapAt sigR dst.right = some dstR
  srcCapL : byteCapAt sigL src.left = some srcL
  srcCapR : byteCapAt sigR src.right = some srcR
  writableL : dstL.mode = .rw
  writableR : dstR.mode = .rw
  separatedL : ∃ fp, Separated valL fp sigL.entryCaps
  separatedR : ∃ fp, Separated valR fp sigR.entryCaps
  distinctL : dst.left ≠ src.left
  distinctR : dst.right ≠ src.right
  srcSize : (srcL.region valL).size = (srcR.region valR).size
  dstSize : (dstL.region valL).size = (dstR.region valR).size
  srcDstSize : (srcL.region valL).size = (dstL.region valL).size

namespace CopyWindows

variable (W : CopyWindows)

def initialized (mL mR : Mem) (n : Nat) : Prop :=
  W.dst.Prefix W.sigL W.sigR W.valL W.valR mL mR n

def source (mL mR : Mem) : Prop :=
  W.src.Holds W.sigL W.sigR W.valL W.valR mL mR

def framedL (start stop : Mem) : Prop :=
  ∀ x, ¬ (W.dstL.region W.valL).mem x → stop x = start x

def framedR (start stop : Mem) : Prop :=
  ∀ x, ¬ (W.dstR.region W.valR).mem x → stop x = start x

theorem prefix_empty (l r : Mem) : W.initialized l r 0 :=
  Layout.emptyPrefix ⟨W.dstL, W.dstR, W.dstCapL, W.dstCapR, W.dstSize⟩

theorem source_bytes {l r : Mem} (source : W.source l r) :
    BytesAgree l r (W.srcL.region W.valL).base (W.srcR.region W.valR).base
      (W.srcL.region W.valL).size := by
  obtain ⟨a, b, left, right, _, data⟩ := source
  rw [W.srcCapL] at left
  rw [W.srcCapR] at right
  cases left
  cases right
  exact data

theorem prefix_bytes {l r : Mem} {n : Nat} (initialized : W.initialized l r n) :
    BytesAgree l r (W.dstL.region W.valL).base (W.dstR.region W.valR).base n := by
  obtain ⟨a, b, left, right, _, _, data⟩ := initialized
  rw [W.dstCapL] at left
  rw [W.dstCapR] at right
  cases left
  cases right
  exact data

theorem checked_transition {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {ρ : Env} {P : Path} (path : P.Holds ρ)
    {l r l' r' baseL baseR progress next capacity : Tm}
    (ptrL : baseL.W ρ = (W.dstL.region W.valL).base)
    (ptrR : baseR.W ρ = (W.dstR.region W.valR).base)
    (size : (capacity.W ρ).toNat = (W.dstL.region W.valL).size)
    {initialL initialR : Mem}
    (initialized : W.initialized (l.M ρ) (r.M ρ) (progress.W ρ).toNat)
    (source : W.source (l.M ρ) (r.M ρ))
    (keepL : W.framedL initialL (l.M ρ))
    (keepR : W.framedR initialR (r.M ρ))
    (check : checkWriteStep dec P l r l' r' baseL baseR progress next capacity = true) :
    W.initialized (l'.M ρ) (r'.M ρ) (next.W ρ).toNat ∧
    W.source (l'.M ρ) (r'.M ρ) ∧
    W.framedL initialL (l'.M ρ) ∧ W.framedR initialR (r'.M ρ) := by
  obtain ⟨fpL, sepL⟩ := W.separatedL
  obtain ⟨fpR, sepR⟩ := W.separatedR
  obtain ⟨output, frame, frameL, frameR⟩ := checkWriteStep_sound sound path
    W.dstCapL W.dstCapR ptrL ptrR W.writableL W.writableR sepL sepR
    size (size.trans W.dstSize) initialized check
  exact ⟨output, frame W.src W.distinctL W.distinctR source,
    fun x hx => (frameL x hx).trans (keepL x hx), fun x hx => (frameR x hx).trans (keepR x hx)⟩

end CopyWindows

/-- Symbolic names for a loop that initializes a destination initialized. The
entry memories stay available for the frame theorem across all cuts. -/
structure CopyLoop where
  dstL : Nat
  dstR : Nat
  srcL : Nat
  srcR : Nat
  count : Nat
  remaining : Nat
  maxOffset : Nat
  entryL : Nat
  entryR : Nat
  activeL : Nat
  activeR : Nat

namespace CopyLoop

variable (K : CopyLoop)

def progress : Tm := .rop .sub (.var K.count) (.var K.remaining)

def read : InputRead :=
  { memL := K.activeL, memR := K.activeR, baseL := K.srcL, baseR := K.srcR,
    limit := K.maxOffset, op := .lbu, count := some K.count }

structure Stable (W : CopyWindows) (ρ : Env) : Prop where
  dstL : ρ.w K.dstL = (W.dstL.region W.valL).base
  dstR : ρ.w K.dstR = (W.dstR.region W.valR).base
  srcL : ρ.w K.srcL = (W.srcL.region W.valL).base
  srcR : ρ.w K.srcR = (W.srcR.region W.valR).base
  size : (ρ.w K.count).toNat = (W.dstL.region W.valL).size
  last : ρ.w K.maxOffset = ρ.w K.count - 1

structure Inv (W : CopyWindows) (ρ : Env) : Prop where
  stable : K.Stable W ρ
  sourceEntry : W.source (ρ.m K.entryL) (ρ.m K.entryR)
  sourceActive : W.source (ρ.m K.activeL) (ρ.m K.activeR)
  initialized : W.initialized (ρ.m K.activeL) (ρ.m K.activeR) (K.progress.W ρ).toNat
  frameL : W.framedL (ρ.m K.entryL) (ρ.m K.activeL)
  frameR : W.framedR (ρ.m K.entryR) (ρ.m K.activeR)

theorem enter {W : CopyWindows} {ρ : Env} (stable : K.Stable W ρ)
    (source : W.source (ρ.m K.entryL) (ρ.m K.entryR))
    (left : ρ.m K.activeL = ρ.m K.entryL)
    (right : ρ.m K.activeR = ρ.m K.entryR)
    (count : ρ.w K.remaining = ρ.w K.count) : K.Inv W ρ := by
  have zero : (K.progress.W ρ).toNat = 0 := by
    change (ρ.w K.count - ρ.w K.remaining).toNat = 0
    rw [count, BitVec.sub_self]
    rfl
  exact ⟨stable, source, by rwa [left, right], by
      rw [zero]
      exact W.prefix_empty _ _, fun x _ => congrFun left x, fun x _ => congrFun right x⟩

theorem extend_sound {W : CopyWindows} {ρ : Env} {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {left right : Side} {regsL regsR : List Nat} {P : Path} (inv : K.Inv W ρ)
    (path : P.Holds ρ) : (K.read.extend dec left right regsL regsR P).Holds ρ := by
  apply InputRead.extend_sound sound _ path
  intro enabled
  have nz := enabled K.count (by simp [read])
  have positive : 1 ≤ (ρ.w K.count).toNat := by
    cases h : (ρ.w K.count).toNat
    · have zero : ρ.w K.count = 0 := BitVec.eq_of_toNat_eq h
      exact (nz zero).elim
    · omega
  have size : (ρ.w K.maxOffset).toNat + 1 = (W.srcL.region W.valL).size := by
    rw [inv.stable.last, BitVec.toNat_sub_of_le (show (1 : Word) ≤ ρ.w K.count from positive)]
    have := inv.stable.size
    have := W.srcDstSize
    change (ρ.w K.count).toNat - 1 + 1 = _
    omega
  change BytesAgree (ρ.m K.activeL) (ρ.m K.activeR) (ρ.w K.srcL) (ρ.w K.srcR)
    ((ρ.w K.maxOffset).toNat + 1)
  rw [inv.stable.srcL, inv.stable.srcR, size]
  exact W.source_bytes inv.sourceActive

def check (dec : Path → Tm → Option Bool) (l r : Side) (P : Path) (next : Tm) : Bool :=
  let step beforeL beforeR offset :=
    checkWriteStep dec P (.mvar beforeL) (.mvar beforeR) l.mem r.mem
      (.var K.dstL) (.var K.dstR) offset next (.var K.count)
  step K.entryL K.entryR (.lit 0) || step K.activeL K.activeR K.progress

theorem check_sound {W : CopyWindows} {ρ : Env} {dec : Path → Tm → Option Bool}
    (sound : DecSound dec) {l r : Side} {P : Path} {next : Tm}
    (inv : K.Inv W ρ) (path : P.Holds ρ) (checked : K.check dec l r P next = true) :
    W.initialized (l.mem.M ρ) (r.mem.M ρ) (next.W ρ).toNat ∧
    W.source (l.mem.M ρ) (r.mem.M ρ) ∧
    W.framedL (ρ.m K.entryL) (l.mem.M ρ) ∧ W.framedR (ρ.m K.entryR) (r.mem.M ρ) := by
  unfold check at checked
  rcases Bool.or_eq_true_iff.mp checked with entry | iterate
  · exact W.checked_transition sound path (baseL := .var K.dstL) (baseR := .var K.dstR)
      (capacity := .var K.count) (l := .mvar K.entryL) (r := .mvar K.entryR) (progress := .lit 0)
      inv.stable.dstL inv.stable.dstR inv.stable.size
      (W.prefix_empty _ _) inv.sourceEntry (fun _ _ => rfl) (fun _ _ => rfl) entry
  · exact W.checked_transition sound path (baseL := .var K.dstL) (baseR := .var K.dstR)
      (capacity := .var K.count) (l := .mvar K.activeL) (r := .mvar K.activeR) (progress := K.progress)
      inv.stable.dstL inv.stable.dstR inv.stable.size
      inv.initialized inv.sourceActive inv.frameL inv.frameR iterate

theorem advance {W : CopyWindows} {ρ ρ' : Env} {dec : Path → Tm → Option Bool}
    (sound : DecSound dec) {l r : Side} {P : Path} {next : Tm}
    (inv : K.Inv W ρ) (path : P.Holds ρ) (checked : K.check dec l r P next = true)
    (stable : K.Stable W ρ')
    (entryL : ρ'.m K.entryL = ρ.m K.entryL) (entryR : ρ'.m K.entryR = ρ.m K.entryR)
    (activeL : ρ'.m K.activeL = l.mem.M ρ) (activeR : ρ'.m K.activeR = r.mem.M ρ)
    (progress : K.progress.W ρ' = next.W ρ) : K.Inv W ρ' := by
  obtain ⟨initialized, source, frameL, frameR⟩ := K.check_sound sound inv path checked
  exact ⟨stable, by simpa [entryL, entryR] using inv.sourceEntry,
    by simpa [activeL, activeR] using source, by simpa [activeL, activeR, progress] using initialized,
    by simpa [entryL, activeL] using frameL, by simpa [entryR, activeR] using frameR⟩

theorem advanceCut {W : CopyWindows} {ρ : Env} {dec : Path → Tm → Option Bool}
    (sound : DecSound dec) {l r : Side} {P : Path} {nextRemaining : Tm}
    (inv : K.Inv W ρ) (path : P.Holds ρ)
    (checked : K.check dec l r P (.rop .sub (.var K.count) nextRemaining) = true)
    {θ μ : Nat → Option Tm} (h : Bool → Nat → Word)
    (unchanged : ∀ i ∈ [K.dstL, K.dstR, K.srcL, K.srcR, K.count, K.maxOffset], θ i = none)
    (remaining : θ K.remaining = some nextRemaining)
    (entryL : μ K.entryL = none) (entryR : μ K.entryR = none)
    (activeL : μ K.activeL = some l.mem) (activeR : μ K.activeR = some r.mem) :
    K.Inv W { ρ.cutUsing θ μ with h } := by
  have word {i : Nat} (member : i ∈ [K.dstL, K.dstR, K.srcL, K.srcR, K.count, K.maxOffset]) :
      (ρ.cutUsing θ μ).w i = ρ.w i := by
    simp [Env.cutUsing, unchanged i member]
  have dL := word (i := K.dstL) (by simp)
  have dR := word (i := K.dstR) (by simp)
  have sL := word (i := K.srcL) (by simp)
  have sR := word (i := K.srcR) (by simp)
  have n := word (i := K.count) (by simp)
  have last := word (i := K.maxOffset) (by simp)
  apply K.advance sound inv path checked
  · exact ⟨dL.trans inv.stable.dstL, dR.trans inv.stable.dstR,
      sL.trans inv.stable.srcL, sR.trans inv.stable.srcR,
      (congrArg BitVec.toNat n).trans inv.stable.size,
      by rw [show ({ ρ.cutUsing θ μ with h } : Env).w K.maxOffset = _ from last,
             show ({ ρ.cutUsing θ μ with h } : Env).w K.count = _ from n]
         exact inv.stable.last⟩
  · simp [Env.cutUsing, entryL]
  · simp [Env.cutUsing, entryR]
  · simp only [Env.cutUsing, activeL, Tm.M]
  · simp only [Env.cutUsing, activeR, Tm.M]
  · change (ρ.cutUsing θ μ).w K.count - (ρ.cutUsing θ μ).w K.remaining =
      ρ.w K.count - nextRemaining.W ρ
    rw [n, show (ρ.cutUsing θ μ).w K.remaining = nextRemaining.W ρ by simp only [Env.cutUsing, remaining, Tm.W]]

end CopyLoop

end RegionPair
end NoCompiler.Rel
