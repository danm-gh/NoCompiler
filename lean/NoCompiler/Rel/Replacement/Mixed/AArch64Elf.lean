import NoCompiler.Rel.Replacement.Mixed.AArch64
import NoCompiler.Rel.Replacement.Mixed.Scan
import NoCompiler.Rel.Replacement.Mixed.L4
import NoCompiler.Deployment.CoupledA64

/-!
# AArch64 ELF code images, Linux handoff agreement, and `a64Mach` wrappers

Thin AArch64 counterpart to `Mixed/Elf.lean` + `Mixed/MultiElf.lean` built on the shared core:
- `Mixed/Elf.lean` (`PTree`, `file_tree`, `treeBytes`, `patchElf`, `patchOkB`, `byte_patch`,
  `codeLeBytes`, `toByte`, `textImage_byte`);
- `Mixed/L4.lean` (`segCovers`, `segmentAt_of_covers`);
- `Mixed/Scan.lean` (`fetchW4`, `fetchW4_eq_outside_list`, `wordLeaf`, `wordOk_of_walks`);
- `Mixed/AArch64.lean` (`a64Mach`, `live`) and `Mixed/Generic.lean` (`refineMM`, `Seg`, ...);
- `Deployment/LinuxA64.lean` + `Deployment/CoupledA64.lean` (`LinuxA64.initial`, `CoupledA64`).

Unlike RV64 (which has variable-width compressed instructions and straddling `lo - 2` fetches),
AArch64 instructions are fixed 4-byte little-endian words, so `fetchG` is a 1-line wrapper over
`ReplaceMixedScan.fetchW4` + `Arm64.decode` and `fetchG_eq_outside_list` needs no straddling checks.
-/
namespace NoCompiler.Rel.ReplaceMixedA64Elf
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Deployment NoCompiler.Rel
open NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceMixedGeneric NoCompiler.Rel.ReplaceMixedA64
open NoCompiler.Rel.ReplaceMixedScan
open NoCompiler.Rel.ReplaceMixed (treeGet treePatchGet)
open NoCompiler.Rel.ReplaceMixedElf (PTree getP toByte treeBytes treeBytes_get treeBytes_size
  patchElf patchBytes patch_size patch_get patchOkB byte_patch codeLeBytes)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)

/-! ## AArch64 text images cut from a static ELF -/

/-- A contiguous executable slice of an AArch64 ELF at virtual address `base`. -/
structure A64Image where
  base : Word
  bytes : Array Byte

/-- Fetch and decode an AArch64 instruction from a byte reader `g` relative to `base`. -/
def fetchG (g : Nat → Option Byte) (base pc : Word) : Option Arm64.Instr :=
  (fetchW4 g base pc).bind Arm64.decode

/-- Fetch and decode an AArch64 instruction from `img`. -/
def A64Image.fetch (img : A64Image) (pc : Word) : Option Arm64.Instr :=
  fetchG (fun j => img.bytes[j]?) img.base pc

theorem fetch_eq_fetchG (img : A64Image) :
    img.fetch = fetchG (fun j => img.bytes[j]?) img.base := rfl

/-- The `n` bytes at file offset `off`, as an AArch64 image at `base`. -/
def textImage (b : ByteArray) (base : Word) (off n : Nat) : A64Image :=
  ⟨base, (((b.data.toList.drop off).take n).map toByte).toArray⟩

theorem textImage_get (b : ByteArray) (base : Word) (off n i : Nat) :
    (textImage b base off n).bytes[i]? = if i < n then (b.data[off + i]?).map toByte else none :=
  ReplaceMixedElf.textImage_get b base off n i

theorem textImage_size (b : ByteArray) (base : Word) (off n : Nat) (h : off + n ≤ b.size) :
    (textImage b base off n).bytes.size = n :=
  ReplaceMixedElf.textImage_size b base off n h

theorem textImage_byte {elf : Elf} {base : Word} {off n : Nat} {s : Segment}
    (hseg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + n → elf.segmentAt x = some s)
    (hfm : s.fileSize = s.memorySize) (hf0 : s.fileSize ≠ 0)
    (hoff : s.fileOffset - s.address % elf.page.size + (base.toNat - s.pageStart elf.page) = off)
    (hbase : s.pageStart elf.page ≤ base.toNat) (hwrap : base.toNat + n ≤ 2 ^ 64)
    (hsz : off + n ≤ elf.bytes.size) {i : Nat} (hi : i < n) :
    elf.byte (base + BitVec.ofNat 64 i) = (textImage elf.bytes base off n).bytes[i]? :=
  ReplaceMixedElf.textImage_byte hseg hfm hf0 hoff hbase hwrap hsz hi

theorem textImage_tree_get (d FS : Nat) (t : PTree d) (base : Word) (T0 TS : Nat) :
    (fun j => (textImage (treeBytes d FS t) base T0 TS).bytes[j]?) = treeGet d t T0 TS FS := by
  funext j
  simp only [textImage_get, treeBytes_get, treeGet]

theorem textImage_patch_tree_get {d FS fo : Nat} {t : PTree d} {nb : List UInt8}
    (hs : fo + nb.length ≤ (treeBytes d FS t).size) (base : Word) (T0 TS : Nat) :
    (fun j => (textImage (patchBytes (treeBytes d FS t) fo nb) base T0 TS).bytes[j]?) =
      treePatchGet d t T0 TS FS fo nb := by
  funext j
  simp only [textImage_get, patch_get hs, treeBytes_get, treePatchGet]

theorem fetch_textImage_tree (d FS : Nat) (t : PTree d) (base : Word) (T0 TS : Nat) :
    (textImage (treeBytes d FS t) base T0 TS).fetch = fetchG (treeGet d t T0 TS FS) base := by
  rw [fetch_eq_fetchG, textImage_tree_get]; rfl

theorem fetch_textImage_patch_tree {d FS fo : Nat} {t : PTree d} {nb : List UInt8}
    (hs : fo + nb.length ≤ (treeBytes d FS t).size) (base : Word) (T0 TS : Nat) :
    (textImage (patchBytes (treeBytes d FS t) fo nb) base T0 TS).fetch =
      fetchG (treePatchGet d t T0 TS FS fo nb) base := by
  rw [fetch_eq_fetchG, textImage_patch_tree_get hs]; rfl

/-- Two AArch64 images whose text bytes agree outside a list of 4-aligned regions `D` fetch the
    exact same instruction at every `pc ∉ D` (zero straddling cases on fixed-width 4-byte AArch64). -/
theorem fetchG_eq_outside_list {g h : Nat → Option Byte} {base : Word} {D : Shared.Dom 64}
    (hbase : base.toNat % 4 = 0)
    (hwin : ∀ lo len, (lo, len) ∈ D → lo.toNat % 4 = 0 ∧ len % 4 = 0 ∧
      base.toNat ≤ lo.toNat ∧ lo.toNat + len < 2 ^ 64)
    (heq : ∀ j, (∀ lo len, (lo, len) ∈ D → ¬ (lo.toNat - base.toNat ≤ j ∧
      j < lo.toNat - base.toNat + len)) → g j = h j)
    (pc : Word) (hpc : ¬ Shared.Dom.mem D pc) :
    fetchG g base pc = fetchG h base pc := by
  unfold fetchG
  rw [fetchW4_eq_outside_list hbase hwin heq pc hpc]

/-- Single-region specialization of `fetchG_eq_outside_list`. -/
theorem fetchG_eq_outside {g h : Nat → Option Byte} {base lo : Word} {JLO len : Nat}
    (hlo : lo.toNat = base.toNat + JLO) (hjlo : JLO % 4 = 0) (hlen : len % 4 = 0)
    (hwrap : base.toNat + JLO + len < 2 ^ 64) (hbase : base.toNat % 4 = 0)
    (heq : ∀ j, ¬ (JLO ≤ j ∧ j < JLO + len) → g j = h j)
    (pc : Word) (hpc : ¬ Shared.Dom.mem [(lo, len)] pc) :
    fetchG g base pc = fetchG h base pc :=
  fetchG_eq_outside_list hbase
    (fun lo' len' hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      omega)
    (fun j hj => heq j (by
      have h0 := hj lo len (by simp)
      omega))
    pc hpc

/-! ## Code binding (`bindB`) -/

/-- Check that every word of `c` is fetched as the same decoded lowered AArch64 instruction
    (which automatically rules out `svc #0` and extension instructions). -/
def bindF (fetch : Word → Option Arm64.Instr) (c : Code) : Bool :=
  (List.range c.words.size).all fun k =>
    match c.words[k]? with
    | none => false
    | some w =>
      match Arm64.decode w with
      | none => false
      | some i => fetch (c.base + BitVec.ofNat 64 (4 * k)) == some i && lowerOk A64.Lower.isa i

def bindB (img : A64Image) (c : Code) : Bool := bindF img.fetch c

theorem bindB_eq (img : A64Image) (c : Code) : bindB img c = bindF img.fetch c := rfl

theorem bindB_at {img : A64Image} {c : Code} (h : bindB img c = true) {k : Nat}
    (hk : k < c.words.size) :
    ∃ w i, c.words[k]? = some w ∧ Arm64.decode w = some i ∧
      img.fetch (c.base + BitVec.ofNat 64 (4 * k)) = some i ∧
      lowerOk A64.Lower.isa i = true := by
  have hall := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  cases hw : c.words[k]? with
  | none => simp [hw] at hall
  | some w =>
    simp only [hw] at hall
    cases hd : Arm64.decode w with
    | none => simp [hd] at hall
    | some i =>
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at hall
      exact ⟨w, i, rfl, hd, hall.1, hall.2⟩

/-- On any PC in `[(c.base, 4 * c.words.size)]`, `bindB` equates `A64.instrAt c pc` with
    `img.fetch pc` (on 4-aligned PCs), rules out `extAt` and `svc #0`, and gives `lowerOk`. -/
theorem bindB_code {img : A64Image} {c : Code} (h : bindB img c = true) {pc : Word}
    (hmem : Shared.Dom.mem [(c.base, 4 * c.words.size)] pc)
    (hal : (pc - c.base).toNat % 4 = 0) :
    ∃ i, A64.instrAt c pc = some i ∧ img.fetch pc = some i ∧
      A64.extAt c pc = none ∧ i ≠ .system false 0#16 ∧ lowerOk A64.Lower.isa i = true := by
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hmem
  have hk : (pc - c.base).toNat / 4 < c.words.size := by omega
  obtain ⟨w, i, hw, hd, hf, hlow⟩ := bindB_at h hk
  have hpc : c.base + BitVec.ofNat 64 (4 * ((pc - c.base).toNat / 4)) = pc := by
    have h4 : 4 * ((pc - c.base).toNat / 4) = (pc - c.base).toNat := by omega
    rw [h4, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have hcf : c.fetch pc = some w := by
    unfold Code.fetch
    dsimp only
    rw [ite_eq_left_iff.mpr (fun hc => absurd hal hc)]
    exact hw
  have hne : i ≠ .system false 0#16 := by
    intro he; subst he
    simp [lowerOk, A64.Lower.isa, lower_svc_none] at hlow
  refine ⟨i, ?_, hpc ▸ hf, ?_, hne, hlow⟩
  · simp [A64.instrAt, hcf, hd]
  · simp [A64.extAt, hcf, A64.decodeAll, hd]

theorem bindB_aligned_of_fetch {img : A64Image} {c : Code}
    (hbase : c.base.toNat % 4 = 0) (hbaseI : img.base.toNat % 4 = 0)
    {pc : Word} (hnone : (pc - c.base).toNat % 4 ≠ 0) :
    A64.instrAt c pc = none ∧ img.fetch pc = none := by
  constructor
  · unfold A64.instrAt Code.fetch
    have hc : (pc - c.base).toNat % 4 ≠ 0 := hnone
    simp only [hc, ↓reduceIte, Option.bind_none]
  · unfold A64Image.fetch fetchG fetchW4
    have hoff : (pc - img.base).toNat % 4 ≠ 0 := by
      have h1 : (pc - c.base).toNat % 4 = (pc.toNat + 2 ^ 64 - c.base.toNat) % 4 := by
        rw [BitVec.toNat_sub]; omega
      have h2 : (pc - img.base).toNat % 4 = (pc.toNat + 2 ^ 64 - img.base.toNat) % 4 := by
        rw [BitVec.toNat_sub]; omega
      have hpc := pc.isLt
      have hcb := c.base.isLt
      have hib := img.base.isLt
      omega
    dsimp only
    rw [ite_eq_left_iff.mpr (fun hc => absurd hoff hc)]
    rfl

/-! ## Linux AArch64 processes and coupled initial states -/

/-- The AArch64 process started by the Linux loader. -/
def initM (elf : Elf) (input : Linux.Input) (ch : LinuxA64.Choice) : Arm64.State :=
  LinuxA64.initial elf input ch

/-- **The code image is loaded**: each byte of `img` is in the process's memory at `img.base + i`. -/
def ImageLoaded (img : A64Image) (s : Arm64.State) : Prop :=
  ∀ i (h : i < img.bytes.size), s.mem.read8 (img.base + BitVec.ofNat 64 i) = img.bytes[i]

/-- The Linux loader loads an image whose bytes are the ELF's at their addresses. -/
theorem imageLoaded_of {elf : Elf} {img : A64Image} {input : Linux.Input} {ch : LinuxA64.Choice}
    (hb : ∀ i, i < img.bytes.size → elf.byte (img.base + BitVec.ofNat 64 i) = img.bytes[i]?) :
    ImageLoaded img (initM elf input ch) := by
  intro i h
  change elf.overlay (Linux.initialBacking input ch.toLayout) (img.base + BitVec.ofNat 64 i) = img.bytes[i]
  unfold Elf.overlay
  rw [hb i h, Array.getElem?_eq_getElem h]
  rfl

/-- **Coupled Linux AArch64 handoffs agree outside `Z`** (`AgM A64.Lower.isa Z`), generalizing
    `LinuxA64.inPlaceAgreement` to arbitrary `patchElf` chains and arbitrary union zones `Z`. -/
theorem agm_initial {elfL elfR : Elf} {inL inR : Linux.Input} {chL chR : LinuxA64.Choice}
    {Z : Word → Prop}
    (h : Linux.CoupledA64 inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (hentry : elfL.entry = elfR.entry)
    (hpage : elfL.page = elfR.page)
    (hsegs : elfL.segments = elfR.segments)
    (hsame : ∀ x, ¬ Z x → elfL.byte x = elfR.byte x) :
    AgM A64.Lower.isa Z (initM elfL inL chL) (initM elfR inR chR) := by
  let s := initM elfL inL chL
  let t := initM elfR inR chR
  obtain ⟨nonmem, hpcL, hpcR, hmem, _⟩ := Linux.coupled_initial_a64 (elfL := elfL) (elfR := elfR) h
  have segmentAt (p : Word) : elfL.segmentAt p = elfR.segmentAt p := by
    simp only [Elf.segmentAt, hpage, hsegs]
  have erased : A64.Lower.eraseBytes s.mem = A64.Lower.eraseBytes t.mem := by
    simp only [s, t, initM, LinuxA64.initial, LinuxA64.memory, A64.Lower.eraseBytes, Arm64.Memory.ofFn]
    congr 1
    funext p
    have hp := Linux.bytePerm_coupled (elfL := elfL) (elfR := elfR) h.toLayoutCoupled (x := p)
      (by simp [Elf.readable, segmentAt p]) (by simp [Elf.writable, segmentAt p])
      (by simp [Elf.executable, segmentAt p])
    change some (LinuxA64.bytePerm elfL chL.toLayout p, (0 : BitVec 8)) =
      some (LinuxA64.bytePerm elfR chR.toLayout p, 0)
    rw [hp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro reg _
    cases reg with
    | sp => exact h.sp
    | _ => rfl
  · intro flag _
    rfl
  · intro p outside
    exact hmem p (hsame p outside) (by
      rintro ⟨j, r, _, hne, _⟩
      exact hne (by simp [Linux.auxEntries, aux]))
  · change s.pc = t.pc
    exact hpcL.trans (hentry.trans hpcR.symm)
  · let reset (q : Arm64.State) : Arm64.State :=
      { q with regs := Arm64.RegFile.empty, sp := 0, pstate := {}, pc := 0 }
    change reset { s with pc := 0, mem := A64.Lower.eraseBytes s.mem } =
      reset { t with pc := 0, mem := A64.Lower.eraseBytes t.mem }
    exact (congrArg (fun m => reset { s with pc := 0, mem := m }) erased).trans
      (congrArg reset (nonmem (A64.Lower.eraseBytes t.mem)))

/-! ## Thin `a64Mach` aliases matching the shared L4 template interface -/

abbrev SysEnv := Arm64.State → Arm64.State

abbrev stepM (E : SysEnv) (img : A64Image) : Arm64.State → Arm64.State → Prop :=
  a64Mach.step E img.fetch

abbrev inP (P : Dom) : Arm64.State → Prop := ReplaceMixedGeneric.inP a64Mach P

abbrev fullDom : Dom := ReplaceMixedGeneric.fullDom 64

theorem fullDom_mem (x : Word) : fullDom.mem x := ReplaceMixedGeneric.fullDom_mem x

abbrev ReachedM (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) : Arm64.State → Prop :=
  ReplaceMixedGeneric.Reached a64Mach E img.fetch P s0

abbrev AtEntry (D : Dom) (e : Word) (s : Arm64.State) : Prop :=
  ReplaceMixedGeneric.AtEntry a64Mach D e s

theorem atEntry_of_out {D : Dom} {e : Word} {s : Arm64.State} (h : ¬ D.mem s.pc) :
    AtEntry D e s := fun _ hD => absurd hD h

abbrev Seg (E : SysEnv) (imgL imgR : A64Image) (Z : Word → Prop) :=
  ReplaceMixedGeneric.Seg a64Mach E imgL.fetch imgR.fetch Z

abbrev Disjoint (E : SysEnv) (imgL imgR : A64Image) (Z : Word → Prop)
    (gs : List (Seg E imgL imgR Z)) : Prop :=
  ReplaceMixedGeneric.Disjoint a64Mach gs

abbrev unionD {E : SysEnv} {imgL imgR : A64Image} {Z : Word → Prop}
    (gs : List (Seg E imgL imgR Z)) : Dom :=
  ReplaceMixedGeneric.unionD a64Mach gs

abbrev CfiHyp (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) (D : Dom) (e : Word) :
    Prop :=
  ReplaceMixedGeneric.CfiHyp a64Mach E img.fetch P s0 D e

abbrev CfiHyps (E : SysEnv) (imgL imgR : A64Image) (P : Dom) (s0 : Arm64.State) (Z : Word → Prop)
    (gs : List (Seg E imgL imgR Z)) : Prop :=
  ReplaceMixedGeneric.CfiHyps a64Mach E imgL.fetch imgR.fetch P s0 Z gs

abbrev EntryHyps (E : SysEnv) (imgL imgR : A64Image) (P : Dom) (s0 : Arm64.State)
    (Z : Word → Prop) (gs : List (Seg E imgL imgR Z)) : Prop :=
  ReplaceMixedGeneric.EntryHyps a64Mach E imgL.fetch imgR.fetch P s0 Z gs

abbrev MissHypM (E : SysEnv) (img : A64Image) (P : Dom) (s0 : Arm64.State) (D : Dom)
    (Z : Word → Prop) : Prop :=
  ReplaceMixedGeneric.MissHyp a64Mach E img.fetch P s0 D Z

abbrev SysHypM (E : SysEnv) (imgL imgR : A64Image) (P : Dom) (s0 : Arm64.State)
    (Z : Word → Prop) : Prop :=
  ReplaceMixedGeneric.SysHyp a64Mach E imgL.fetch imgR.fetch P s0 Z

abbrev InvMM (E : SysEnv) (imgL imgR : A64Image) (P : Dom) (s0 : Arm64.State) (Z : Word → Prop)
    (gs : List (Seg E imgL imgR Z)) : Arm64.State → Arm64.State → Prop :=
  ReplaceMixedGeneric.InvMM a64Mach E imgL.fetch imgR.fetch P s0 Z gs

/-- **Multi-region whole-program refinement for AArch64** (specialization of `ReplaceMixedGeneric.refineMM`). -/
theorem refineMM {E : SysEnv} {imgL imgR : A64Image} {P : Dom} {s0 r0 : Arm64.State}
    {Z : Word → Prop} {gs : List (Seg E imgL imgR Z)}
    (hdisj : Disjoint E imgL imgR Z gs)
    (hfetch : ∀ pc, ¬ (unionD gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (ag0 : AgM A64.Lower.isa Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0)
    (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyps E imgL imgR P s0 Z gs)
    (hentry : EntryHyps E imgL imgR P s0 Z gs)
    (hmiss : MissHypM E imgL P s0 (unionD gs) Z)
    (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMM E imgL imgR P s0 Z gs) s0 r0 :=
  ReplaceMixedGeneric.refineMM a64Mach hdisj hfetch hsub ag0 hsafe hterm hcfi hentry hmiss hsys

end NoCompiler.Rel.ReplaceMixedA64Elf
