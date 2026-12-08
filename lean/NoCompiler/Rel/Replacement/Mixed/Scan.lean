import NoCompiler.Rel.Replacement.Mixed.Generic
import NoCompiler.Rel.Replacement.Mixed.Elf
import NoCompiler.Rel.Replacement.Mixed.Cfi
import NoCompiler.Rel.Replacement.Mixed.Entry

/-!
# ISA-generic whole-program scan combinators and soundness lemmas

Factors the ISA-independent scan logic and soundness proofs out of RV64-only
`Mixed/{Cfi,Entry,Sys,Miss,Elf}.lean` over `ReplaceMixedGeneric.MixedMach w`:

1. **CFI scan (`cfiOkG`, `DynHypG`, `cfiHyp_of_scanG`)**: reduces `CfiHyp` to `DynHypG` for any
   `MixedMach w` with a sound `staticSuccs` function.
2. **Entry invariant (`EntInvG`, `CallHypG`, `CallSpHypG`, `entInv_reachedG`)**: proves the entry
   ABI invariant (word-aligned PC, 16-aligned SP, 4-aligned return address outside `D`) from a
   region scan and a call-site list `S`, uniformly supporting **both** indirect call sites
   (e.g. RV64 `auipc+jalr ra`, AArch64 `blr`) and direct static call sites (e.g. AArch64 `bl`).
3. **H-sys locality (`EnvLocalG`, `SysMissHypG`, `sysHyp_of_localG`)**: reduces `SysHyp` to
   environment locality, syscall read-footprint separation (`SysMissHypG`), no handoffs in `D`,
   and equal fetches outside `D`.
4. **H-miss (`missHyp_of_nonSp`)**: reduces `MissHyp` when every memory read event either uses
   `sp` in a safe window above `Z` or is discharged by a non-`sp` miss hypothesis.
5. **Fixed-width 4-byte `PTree` fetch (`fetchW4`, `fetchW4_eq_outside_list`, `bindW4`,
   `wordLeaf`, `wordOk_of_walks`)**: reusable by any 4-byte fixed-width 64-bit ISA (AArch64,
   uncompressed RV64, etc.) with zero straddling-halfword cases.
-/
namespace NoCompiler.Rel.ReplaceMixedScan
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceMixedGeneric
open NoCompiler.Rel.ReplaceMixed (allFrom allFrom_sound walkT walkT_sound leafAt leafPair treeGet
  treePatchGet pairGet pairGet_some pairGet_eq steps_inv)
open NoCompiler.Rel.ReplaceMixedElf (PTree getP toByte)

/-! ## 1. Generic CFI scan over `MixedMach w` -/

/-- At `pc` (outside `D`), every static successor of the fetched instruction lies outside `D` or
    equals `e`. -/
def cfiOkG {w : Nat} (M : MixedMach w)
    (staticSuccs : BitVec w → M.L.Instr → Option (List (BitVec w)))
    (img : M.Image) (D : Shared.Dom w) (e pc : BitVec w) : Bool :=
  decide (D.mem pc) ||
    match M.fetch img pc with
    | none => true
    | some i =>
      match staticSuccs pc i with
      | none => true
      | some succs => succs.all fun t => !decide (D.mem t) || t == e

/-- **Generic H-dyn**: a step from a reached running state outside `D` whose instruction has no
    static successors (dynamic jump or handoff) lands at `AtEntry D e`. -/
def DynHypG {w : Nat} (M : MixedMach w)
    (staticSuccs : BitVec w → M.L.Instr → Option (List (BitVec w)))
    (E : M.Env) (img : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (D : Shared.Dom w) (e : BitVec w) : Prop :=
  ∀ l l', Reached M E img P s0 l → inP M P l → ¬ D.mem (Ctx.pcOf M.L l) →
    M.step E img l l' →
    (∀ i, M.fetch img (Ctx.pcOf M.L l) = some i → staticSuccs (Ctx.pcOf M.L l) i = none) →
    AtEntry M D e l'

/-- **Generic H-cfi from static successor scan and `DynHypG`.** -/
theorem cfiHyp_of_scanG {w : Nat} (M : MixedMach w)
    {staticSuccs : BitVec w → M.L.Instr → Option (List (BitVec w))}
    {E : M.Env} {img : M.Image} {P : Shared.Dom w} {s0 : M.L.State}
    {D : Shared.Dom w} {e : BitVec w}
    (hsucc : ∀ l l' i succs, M.step E img l l' → M.fetch img (Ctx.pcOf M.L l) = some i →
      staticSuccs (Ctx.pcOf M.L l) i = some succs → Ctx.pcOf M.L l' ∈ succs)
    (hscan : ∀ pc, cfiOkG M staticSuccs img D e pc = true)
    (h0 : AtEntry M D e s0)
    (hdyn : DynHypG M staticSuccs E img P s0 D e) :
    CfiHyp M E img P s0 D e := by
  refine ⟨h0, fun l l' reach hl hD st => ?_⟩
  by_cases hdy : ∀ i, M.fetch img (Ctx.pcOf M.L l) = some i →
      staticSuccs (Ctx.pcOf M.L l) i = none
  · exact hdyn l l' reach hl hD st hdy
  · have hex : ∃ i succs, M.fetch img (Ctx.pcOf M.L l) = some i ∧
        staticSuccs (Ctx.pcOf M.L l) i = some succs := by
      apply Classical.byContradiction; intro hn; apply hdy; intro i hf
      cases hs : staticSuccs (Ctx.pcOf M.L l) i with
      | none => rfl
      | some succs => exact False.elim (hn ⟨i, succs, hf, hs⟩)
    obtain ⟨i, succs, hf, hs⟩ := hex
    have hmem := hsucc l l' i succs st hf hs
    have hc := hscan (Ctx.pcOf M.L l)
    simp only [cfiOkG, hD, decide_false, Bool.false_or, hf, hs, List.all_eq_true] at hc
    intro _ hD'
    have hok := hc _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hok
    rcases hok with h | h
    · exact absurd hD' h
    · exact h

/-! ## 2. Generic Entry invariant over `MixedMach w` (supporting static + dynamic call sites) -/

/-- Generic entry ABI invariant inside region `D` (entry `e`):
    `pc` is 4-aligned from `e`, `sp` is 16-aligned, `ra` is 4-aligned and outside `D`. -/
def EntInvG {w : Nat} (M : MixedMach w) (raOf spOf : M.L.State → BitVec w)
    (D : Shared.Dom w) (e : BitVec w) (s : M.L.State) : Prop :=
  M.live s → D.mem (Ctx.pcOf M.L s) →
    (Ctx.pcOf M.L s - e).toNat % 4 = 0 ∧
    (spOf s).toNat % 16 = 0 ∧
    (raOf s).toNat % 4 = 0 ∧
    ¬ D.mem (raOf s)

theorem entInvG_of_out {w : Nat} (M : MixedMach w) {raOf spOf : M.L.State → BitVec w}
    {D : Shared.Dom w} {e : BitVec w} {s : M.L.State}
    (h : ¬ D.mem (Ctx.pcOf M.L s)) : EntInvG M raOf spOf D e s :=
  fun _ hD => absurd hD h

/-- **Generic H-call** (input contract): every dynamic step (no static successors) from outside
    `D` that lands at `e` comes from one of the listed call sites `S`. -/
def CallHypG {w : Nat} (M : MixedMach w)
    (staticSuccs : BitVec w → M.L.Instr → Option (List (BitVec w)))
    (E : M.Env) (img : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (D : Shared.Dom w) (e : BitVec w) (S : List (BitVec w)) : Prop :=
  ∀ l l', Reached M E img P s0 l → inP M P l → ¬ D.mem (Ctx.pcOf M.L l) →
    M.step E img l l' → M.live l' → Ctx.pcOf M.L l' = e →
    (∀ i, M.fetch img (Ctx.pcOf M.L l) = some i → staticSuccs (Ctx.pcOf M.L l) i = none) →
    Ctx.pcOf M.L l ∈ S

/-- **Generic H-callsp** (input contract): at every reached call site in `S`, `sp` is 16-aligned. -/
def CallSpHypG {w : Nat} (M : MixedMach w) (spOf : M.L.State → BitVec w)
    (E : M.Env) (img : M.Image) (P : Shared.Dom w) (s0 : M.L.State)
    (S : List (BitVec w)) : Prop :=
  ∀ l, Reached M E img P s0 l → inP M P l → Ctx.pcOf M.L l ∈ S →
    (spOf l).toNat % 16 = 0

/-- **Generic `EntInvG` on every reached state**, uniformly handling:
    - steps inside `D` (via `hregStep`),
    - static entries into `e` from outside `D` (via `hstaticEntry`: e.g. AArch64 `bl e` checked
      to be in `S`, or empty when `scan_strict` forbids static entries as in RV64),
    - dynamic entries into `e` from outside `D` (via `hcall` + `hcallStep`: e.g. RV64 `jalr ra`
      or AArch64 `blr`). -/
theorem entInv_reachedG {w : Nat} (M : MixedMach w)
    {staticSuccs : BitVec w → M.L.Instr → Option (List (BitVec w))}
    {raOf spOf : M.L.State → BitVec w}
    {E : M.Env} {img : M.Image} {P : Shared.Dom w} {s0 : M.L.State}
    {D : Shared.Dom w} {e : BitVec w} {S : List (BitVec w)}
    (hcfi : CfiHyp M E img P s0 D e)
    (hregStep : ∀ l l', inP M P l → D.mem (Ctx.pcOf M.L l) → M.step E img l l' →
      EntInvG M raOf spOf D e l → EntInvG M raOf spOf D e l')
    (hstaticEntry : ∀ l l' i succs, inP M P l → ¬ D.mem (Ctx.pcOf M.L l) →
      M.step E img l l' → M.live l' → Ctx.pcOf M.L l' = e →
      M.fetch img (Ctx.pcOf M.L l) = some i → staticSuccs (Ctx.pcOf M.L l) i = some succs →
      Ctx.pcOf M.L l ∈ S)
    (hcallStep : ∀ l l', inP M P l → Ctx.pcOf M.L l ∈ S → M.step E img l l' →
      M.live l' → Ctx.pcOf M.L l' = e → (spOf l).toNat % 16 = 0 →
      (spOf l').toNat % 16 = 0 ∧ (raOf l').toNat % 4 = 0 ∧ ¬ D.mem (raOf l'))
    (h0 : EntInvG M raOf spOf D e s0)
    (hcall : CallHypG M staticSuccs E img P s0 D e S)
    (hsp : CallSpHypG M spOf E img P s0 S)
    {l : M.L.State} (hr : Reached M E img P s0 l) :
    EntInvG M raOf spOf D e l := by
  have hcomb : ∀ s, Reached M E img P s0 s →
      (∀ u v, Reached M E img P s0 u → inP M P u → M.step E img u v →
        EntInvG M raOf spOf D e u → EntInvG M raOf spOf D e v) →
      EntInvG M raOf spOf D e s := by
    intro s hs hstep
    suffices ∀ a b, Core.Steps (M.step E img) (inP M P) a b →
        Reached M E img P s0 a → EntInvG M raOf spOf D e a → EntInvG M raOf spOf D e b from
      this s0 s hs (.refl _) h0
    intro a b hab
    induction hab with
    | refl => intro _ ha; exact ha
    | step hu st _ ih =>
      intro ra ha
      exact ih (ra.trans (.step hu st (.refl _))) (hstep _ _ ra hu st ha)
  exact hcomb l hr (fun u v ru hu st iu => by
    by_cases hD : D.mem (Ctx.pcOf M.L u)
    · exact hregStep u v hu hD st iu
    · intro hl' hD'
      have hpc : Ctx.pcOf M.L v = e := hcfi.2 u v ru hu hD st hl' hD'
      have hS : Ctx.pcOf M.L u ∈ S := by
        by_cases hdy : ∀ i, M.fetch img (Ctx.pcOf M.L u) = some i →
            staticSuccs (Ctx.pcOf M.L u) i = none
        · exact hcall u v ru hu hD st hl' hpc hdy
        · have hex : ∃ i succs, M.fetch img (Ctx.pcOf M.L u) = some i ∧
              staticSuccs (Ctx.pcOf M.L u) i = some succs := by
            apply Classical.byContradiction; intro hn; apply hdy; intro i hf
            cases hs' : staticSuccs (Ctx.pcOf M.L u) i with
            | none => rfl
            | some succs => exact False.elim (hn ⟨i, succs, hf, hs'⟩)
          obtain ⟨i, succs, hf, hs'⟩ := hex
          exact hstaticEntry u v i succs hu hD st hl' hpc hf hs'
      have hsp1 := hsp u ru hu hS
      obtain ⟨h1, h2, h3⟩ := hcallStep u v hu hS st hl' hpc hsp1
      exact ⟨by rw [hpc]; simp, h1, h2, h3⟩)

/-! ## 3. Generic H-sys locality over `MixedMach w` -/

/-- `x` lies in the `n`-byte interval `[a, a + n)` (wrapping in `w`-bit unsigned arithmetic). -/
def inBytesW {w : Nat} (a : BitVec w) (n : Nat) (x : BitVec w) : Prop :=
  (x - a).toNat < n

/-- **Generic environment locality**: for a read footprint `foot`, states agreeing outside `S`
    whose footprint misses `S` are answered by `envStep E` with states agreeing outside `S`. -/
def EnvLocalG {w : Nat} (M : MixedMach w) (envStep : M.Env → M.L.State → M.L.State)
    (E : M.Env) (foot : M.L.State → BitVec w → Prop) : Prop :=
  ∀ (S : BitVec w → Prop) (u v : M.L.State), AgM M.L S u v →
    (∀ x, foot u x → ¬ S x) → AgM M.L S (envStep E u) (envStep E v)

/-- **Generic H-sysmiss**: at every reached live handoff state, the call's footprint misses `Z`. -/
def SysMissHypG {w : Nat} (M : MixedMach w) (E : M.Env) (img : M.Image)
    (P : Shared.Dom w) (s0 : M.L.State) (foot : M.L.State → BitVec w → Prop)
    (Z : BitVec w → Prop) : Prop :=
  ∀ l, Reached M E img P s0 l → M.isHandoff img (Ctx.pcOf M.L l) → M.live l →
    ∀ x, foot l x → ¬ Z x

/-- **Generic `SysHyp` from `EnvLocalG`, `SysMissHypG`, no handoff in `D`, and equal fetches
    outside `D`** (for any `MixedMach.ofLowering` machine). -/
theorem sysHyp_of_localG {w : Nat} (M : MixedMach w)
    {envStep : M.Env → M.L.State → M.L.State}
    {E : M.Env} {imgL imgR : M.Image} {P : Shared.Dom w} {s0 : M.L.State}
    {foot : M.L.State → BitVec w → Prop} {Z : BitVec w → Prop} {D : Shared.Dom w}
    (hstepH : ∀ l l', M.isHandoff imgL (Ctx.pcOf M.L l) → M.step E imgL l l' →
      M.live l ∧ l' = envStep E l)
    (hmkH : ∀ r, M.isHandoff imgR (Ctx.pcOf M.L r) → M.live r →
      M.step E imgR r (envStep E r))
    (hloc : EnvLocalG M envStep E foot)
    (hmiss : SysMissHypG M E imgL P s0 foot Z)
    (hno : ∀ pc, D.mem pc → ¬ M.isHandoff imgL pc)
    (hhand : ∀ pc, ¬ D.mem pc → M.isHandoff imgL pc → M.isHandoff imgR pc) :
    SysHyp M E imgL imgR P s0 Z := by
  intro l r l' reach hh ag st
  obtain ⟨hl, rfl⟩ := hstepH l l' hh st
  have hD : ¬ D.mem (Ctx.pcOf M.L l) := fun hD => hno _ hD hh
  have hhR : M.isHandoff imgR (Ctx.pcOf M.L r) := (agm_pc ag) ▸ hhand _ hD hh
  have hlR : M.live r := (M.live_ag ag).mp hl
  exact ⟨envStep E r, hmkH r hhR hlR, hloc Z l r ag (hmiss l reach hh hl)⟩

/-! ## 4. Fixed-width 4-byte `PTree` fetch and word-stride scans (64-bit) -/

/-- Read a 4-byte little-endian word from a byte reader `g` at virtual address `pc` relative to
    `base` (requires 4-byte alignment of `pc - base`). -/
def fetchW4 (g : Nat → Option Byte) (base pc : Word) : Option (BitVec 32) :=
  let off := (pc - base).toNat
  if off % 4 ≠ 0 then none
  else match g off, g (off + 1), g (off + 2), g (off + 3) with
    | some b0, some b1, some b2, some b3 =>
      some (BitVec.ofNat 32 (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat))
    | _, _, _, _ => none

theorem fetchW4_congr {g h : Nat → Option Byte} {base pc : Word}
    (e0 : g (pc - base).toNat = h (pc - base).toNat)
    (e1 : g ((pc - base).toNat + 1) = h ((pc - base).toNat + 1))
    (e2 : g ((pc - base).toNat + 2) = h ((pc - base).toNat + 2))
    (e3 : g ((pc - base).toNat + 3) = h ((pc - base).toNat + 3)) :
    fetchW4 g base pc = fetchW4 h base pc := by
  unfold fetchW4; dsimp only; rw [e0, e1, e2, e3]

theorem fetchW4_eq_outside_list {g h : Nat → Option Byte} {base : Word} {D : Shared.Dom 64}
    (hbase : base.toNat % 4 = 0)
    (hwin : ∀ lo len, (lo, len) ∈ D → lo.toNat % 4 = 0 ∧ len % 4 = 0 ∧
      base.toNat ≤ lo.toNat ∧ lo.toNat + len < 2 ^ 64)
    (hag : ∀ j, (∀ lo len, (lo, len) ∈ D → ¬ (lo.toNat - base.toNat ≤ j ∧
      j < lo.toNat - base.toNat + len)) → g j = h j)
    (pc : Word) (hout : ¬ D.mem pc) :
    fetchW4 g base pc = fetchW4 h base pc := by
  unfold fetchW4
  dsimp only
  split
  · rfl
  · rename_i hmod
    have h4 : (pc - base).toNat % 4 = 0 := by omega
    have hbyte : ∀ k < 4, g ((pc - base).toNat + k) = h ((pc - base).toNat + k) := by
      intro k hk
      apply hag
      intro lo len hmem hrange
      obtain ⟨hlo4, hlen4, hge, hlt⟩ := hwin lo len hmem
      apply hout
      simp only [Shared.Dom.mem, List.any_eq_true]
      refine ⟨(lo, len), hmem, ?_⟩
      simp only [decide_eq_true_eq]
      have hpc_sub : (pc - base).toNat < 2 ^ 64 := (pc - base).isLt
      have hpc_ge : base.toNat ≤ pc.toNat := by
        have hlt2 := pc.isLt
        have hbase_lt := base.isLt
        rw [BitVec.toNat_sub] at hrange
        omega
      have hpc_nat : (pc - base).toNat = pc.toNat - base.toNat := by
        have hlt2 := pc.isLt
        rw [BitVec.toNat_sub]; omega
      rw [hpc_nat] at hrange h4
      have hpc_lo : lo.toNat ≤ pc.toNat := by omega
      have hpc_hi : pc.toNat < lo.toNat + len := by omega
      have hlt2 := pc.isLt
      rw [BitVec.toNat_sub]
      omega
    have hb0 := hbyte 0 (by omega); simp only [Nat.add_zero] at hb0
    rw [hb0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]

/-- Read a 32-bit little-endian word from an 8-byte `PTree` leaf at sub-offset `0` or `4`. -/
def leafWord (v : Nat) (k : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((v >>> (8 * k)) &&& 0xffffffff)

/-- Check predicate `P pc w` on both 4-byte words (`j = 0, 4`) of an 8-byte `PTree` leaf at file
    offset `off` inside text `[T0, T0 + TS)` (base `BASE`, text-start aligned to 4). -/
def wordLeaf (P : Word → BitVec 32 → Bool) (BASE T0 TS lo hi off v _nxt : Nat) : Bool :=
  let chk := fun k =>
    let x := off + k
    !(T0 ≤ x && x + 4 ≤ T0 + TS && lo ≤ x && x < hi) ||
      P (BitVec.ofNat 64 (BASE + (x - T0))) (leafWord v k)
  chk 0 && chk 4

private theorem leafWord_eq {d : Nat} {t : PTree d} {q k : Nat}
    (hk : k = 0 ∨ k = 4) (hbound : 8 * q + k + 4 ≤ 8 * 2 ^ d) :
    let off := 8 * q + k
    ((getP d t off).bind fun b0 =>
    (getP d t (off + 1)).bind fun b1 =>
    (getP d t (off + 2)).bind fun b2 =>
    (getP d t (off + 3)).map fun b3 =>
      BitVec.ofNat 32 (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)) =
    some (leafWord (leafAt d t q) k) := by
  have hlt : q < 2 ^ d := by omega
  have hb : ∀ j < 4, getP d t (8 * q + (k + j)) =
      some (UInt8.ofNat (leafAt d t q / 256 ^ (k + j) % 256)) := by
    intro j hj
    have hkj : k + j < 8 := by omega
    simpa [NoCompiler.Rel.ReplaceMixedElf.leafByte] using
      (NoCompiler.Rel.ReplaceMixed.getP_leaf d t q (k + j) hlt hkj)
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  simp only [Nat.add_zero] at h0
  dsimp only
  rw [show 8 * q + k + 1 = 8 * q + (k + 1) by omega,
      show 8 * q + k + 2 = 8 * q + (k + 2) by omega,
      show 8 * q + k + 3 = 8 * q + (k + 3) by omega]
  rw [h0, h1, h2, h3]
  simp only [Option.bind_some, Option.map_some, Option.some.injEq]
  unfold leafWord
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  let w := leafAt d t q / 256 ^ k
  have hsh : (leafAt d t q) >>> (8 * k) = w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  have hw1 : leafAt d t q / 256 ^ (k + 1) = w / 256 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hw2 : leafAt d t q / 256 ^ (k + 2) = w / 65536 := by
    rw [show 256 ^ (k + 2) = 256 ^ k * 65536 by rw [Nat.pow_add], Nat.div_div_eq_div_mul]
  have hw3 : leafAt d t q / 256 ^ (k + 3) = w / 16777216 := by
    rw [show 256 ^ (k + 3) = 256 ^ k * 16777216 by rw [Nat.pow_add], Nat.div_div_eq_div_mul]
  rw [hsh, hw1, hw2, hw3]
  have hm32 : (w &&& 0xffffffff) % 2 ^ 32 = w % 2 ^ 32 := by
    rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hu8 : ∀ n : Nat, (UInt8.ofNat (n % 256)).toNat = n % 256 := fun n => by
    simp [UInt8.toNat, UInt8.ofNat]
  rw [hm32, show leafAt d t q / 256 ^ k = w from rfl, hu8, hu8, hu8, hu8]
  omega

/-- Lift chunked `walkT (wordLeaf P ...)` proofs to every 4-aligned word fetched from
    `fetchW4 (treeGet d t T0 TS FS) (BitVec.ofNat 64 BASE)`. -/
theorem wordOk_of_walks {d T0 TS FS BASE : Nat} {t : PTree d}
    {P : Word → BitVec 32 → Bool}
    (hT0 : T0 % 4 = 0) (hTS : T0 + TS ≤ FS) (hFS : FS ≤ 8 * 2 ^ d)
    (_hBASE : BASE + TS < 2 ^ 64)
    (hwalks : ∀ x, T0 ≤ x → x < T0 + TS →
      ∃ lo hi, lo ≤ x ∧ x < hi ∧
        walkT (wordLeaf P BASE T0 TS lo hi) lo hi d t 0 0 = true)
    (pc : Word) {w : BitVec 32}
    (hf : fetchW4 (treeGet d t T0 TS FS) (BitVec.ofNat 64 BASE) pc = some w) :
    P pc w = true := by
  unfold fetchW4 at hf
  dsimp only at hf
  split at hf
  · cases hf
  · rename_i hmod
    have h4 : (pc - BitVec.ofNat 64 BASE).toNat % 4 = 0 := by omega
    let j := (pc - BitVec.ofNat 64 BASE).toNat
    cases hg0 : treeGet d t T0 TS FS j with
    | none => rw [hg0] at hf; cases hf
    | some b0 =>
      cases hg1 : treeGet d t T0 TS FS (j + 1) with
      | none => rw [hg0, hg1] at hf; cases hf
      | some b1 =>
        cases hg2 : treeGet d t T0 TS FS (j + 2) with
        | none => rw [hg0, hg1, hg2] at hf; cases hf
        | some b2 =>
          cases hg3 : treeGet d t T0 TS FS (j + 3) with
          | none => rw [hg0, hg1, hg2, hg3] at hf; cases hf
          | some b3 =>
            rw [hg0, hg1, hg2, hg3] at hf
            injection hf with hw
            have hj3 : j + 3 < TS := by
              unfold treeGet at hg3; split at hg3
              · assumption
              · cases hg3
            have hx_lo : T0 ≤ T0 + j := Nat.le_add_right T0 j
            have hx_hi : T0 + j < T0 + TS := by omega
            obtain ⟨lo, hi, hlo, hhi, hwk⟩ := hwalks (T0 + j) hx_lo hx_hi
            let x := T0 + j
            have hx4 : x % 4 = 0 := by omega
            let q := x / 8
            let k := x % 8
            have hk : k = 0 ∨ k = 4 := by omega
            have hq_lt : q < 2 ^ d := by omega
            have hxq : 8 * q + k = x := by omega
            have hleaf := walkT_sound d t 0 0 hwk q hq_lt (by omega) (by omega)
            simp only [Nat.zero_add, wordLeaf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              Bool.and_eq_false_iff, decide_eq_false_iff_not] at hleaf
            have hPleaf : P (BitVec.ofNat 64 (BASE + (x - T0))) (leafWord (leafAt d t q) k) = true := by
              rcases hk with hk0 | hk4
              · have h0 := hleaf.1
                rw [hk0, Nat.add_zero] at hxq
                rw [Nat.add_zero, hxq] at h0
                rcases h0 with hbad | hgood
                · exfalso; omega
                · rw [hk0]; exact hgood
              · have h4' := hleaf.2
                rw [hk4] at hxq
                rw [hxq] at h4'
                rcases h4' with hbad | hgood
                · exfalso; omega
                · rw [hk4]; exact hgood
            have hpc_eq : BitVec.ofNat 64 (BASE + (x - T0)) = pc := by
              rw [show x - T0 = j by omega]
              apply BitVec.eq_of_toNat_eq
              have hlt := pc.isLt
              simp only [BitVec.toNat_ofNat, j, BitVec.toNat_sub]
              omega
            have hword_eq : leafWord (leafAt d t q) k = w := by
              have hlw := leafWord_eq (d := d) (t := t) (q := q) hk (by omega)
              dsimp only at hlw
              rw [hxq] at hlw
              have get_eq : ∀ r < 4, treeGet d t T0 TS FS (j + r) = (getP d t (x + r)).map toByte := by
                intro r hr
                unfold treeGet
                simp only [show j + r < TS by omega, ↓reduceIte,
                  show T0 + (j + r) = x + r by omega, show x + r < FS by omega]
              have he0 := get_eq 0 (by omega); simp only [Nat.add_zero] at he0; rw [hg0] at he0
              have he1 := get_eq 1 (by omega); rw [hg1] at he1
              have he2 := get_eq 2 (by omega); rw [hg2] at he2
              have he3 := get_eq 3 (by omega); rw [hg3] at he3
              cases hp0 : getP d t x with
              | none => rw [hp0] at he0; cases he0
              | some u0 =>
                cases hp1 : getP d t (x + 1) with
                | none => rw [hp1] at he1; cases he1
                | some u1 =>
                  cases hp2 : getP d t (x + 2) with
                  | none => rw [hp2] at he2; cases he2
                  | some u2 =>
                    cases hp3 : getP d t (x + 3) with
                    | none => rw [hp3] at he3; cases he3
                    | some u3 =>
                      rw [hp0] at he0; rw [hp1] at he1; rw [hp2] at he2; rw [hp3] at he3
                      simp only [Option.map_some, Option.some.injEq] at he0 he1 he2 he3
                      rw [hp0, hp1, hp2, hp3] at hlw
                      simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hlw
                      rw [← hlw, ← hw, he0, he1, he2, he3]
                      simp [toByte]
            rw [← hpc_eq, ← hword_eq]
            exact hPleaf

end NoCompiler.Rel.ReplaceMixedScan
