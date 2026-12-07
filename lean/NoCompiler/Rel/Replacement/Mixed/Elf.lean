import Lean
import NoCompiler.Rel.Replacement.Mixed
import NoCompiler.Deployment.Coupled
import NoCompiler.Deployment.InPlace

/-!
Large ELF files for the in-place replacement on the mixed machine (`Rel/ReplaceMixed`).

The kernel represents a `ByteArray` as a list, so evaluating anything that walks a 1 MB file
(its size, `parseElf`, `Elf.sameOutside`, a byte deep in it) exceeds the 8 GB a proof job may use
(v4/oom-log.md, 17:03–17:08). Here a file is embedded as a **perfect binary tree of 8-byte
leaves** (`PTree`, `tree_file`): the bytes are the tree's flattening, and a byte is read in
`depth` steps (`getElem?_flatten`). Facts about the whole file are proved by lemmas, not by
evaluation: a patched copy agrees with the original outside the patch (`byte_patch`), and a code
image cut from the file is what the Linux loader puts in memory (`textImage_loaded`). The kernel
evaluates only the bytes of and around the replaced region.
-/
namespace NoCompiler.Rel.ReplaceMixedElf
open NoCompiler NoCompiler.Deployment

/-! ## Perfect trees of 8-byte leaves -/

/-- A perfect binary tree with `2 ^ d` leaves, each 8 bytes (a little-endian number). -/
def PTree : Nat → Type
  | 0 => Nat
  | d + 1 => PTree d × PTree d

/-- The low `n` bytes of `c`, little-endian. -/
def natBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, c => UInt8.ofNat (c % 256) :: natBytes k (c / 256)

def flatten : (d : Nat) → PTree d → List UInt8
  | 0, c => natBytes 8 c
  | d + 1, t => flatten d t.1 ++ flatten d t.2

/-- Byte `i` of a leaf. -/
def leafByte (c i : Nat) : UInt8 := UInt8.ofNat (c / 256 ^ i % 256)

/-- Byte `i` of the tree in `d` steps. -/
def getP : (d : Nat) → PTree d → Nat → Option UInt8
  | 0, c, i => if i < 8 then some (leafByte c i) else none
  | d + 1, t, i => if i < 8 * 2 ^ d then getP d t.1 i else getP d t.2 (i - 8 * 2 ^ d)

theorem length_natBytes : ∀ (n c : Nat), (natBytes n c).length = n
  | 0, _ => rfl
  | n + 1, c => by simp [natBytes, length_natBytes n]

theorem length_flatten : ∀ (d : Nat) (t : PTree d), (flatten d t).length = 8 * 2 ^ d
  | 0, c => length_natBytes 8 (c : Nat)
  | d + 1, t => by
    simp only [flatten, List.length_append, length_flatten d, Nat.pow_succ]; omega

theorem getElem?_natBytes : ∀ (n c i : Nat), (natBytes n c)[i]? =
    if i < n then some (UInt8.ofNat (c / 256 ^ i % 256)) else none
  | 0, _, i => by simp [natBytes]
  | n + 1, c, 0 => by simp [natBytes]
  | n + 1, c, i + 1 => by
    rw [natBytes, List.getElem?_cons_succ, getElem?_natBytes n (c / 256) i]
    by_cases h : i < n
    · rw [if_pos h, if_pos (show i + 1 < n + 1 by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
    · rw [if_neg h, if_neg (show ¬ i + 1 < n + 1 by omega)]

/-- **Reading a byte of the flattened tree** is `getP` (`d` steps in the kernel). -/
theorem getElem?_flatten : ∀ (d : Nat) (t : PTree d) (i : Nat), (flatten d t)[i]? = getP d t i
  | 0, c, i => getElem?_natBytes 8 (c : Nat) i
  | d + 1, t, i => by
    rw [flatten, List.getElem?_append, length_flatten, getP]
    split
    · exact getElem?_flatten d t.1 i
    · exact getElem?_flatten d t.2 _

/-! ## Embedding a file -/

/-- The bytes of a file embedded as a tree: the flattening cut to the file's size. -/
def treeBytes (d size : Nat) (t : PTree d) : ByteArray := ⟨⟨(flatten d t).take size⟩⟩

/-- **Reading a byte of an embedded file** (`d` steps in the kernel). -/
theorem treeBytes_get (d size : Nat) (t : PTree d) (i : Nat) :
    (treeBytes d size t).data[i]? = if i < size then getP d t i else none := by
  show ((flatten d t).take size).toArray[i]? = _
  rw [List.getElem?_toArray, List.getElem?_take]
  split
  · exact getElem?_flatten d t i
  · rfl

section
open Lean Elab Term Meta

/-- The path of a file named relative to the Lean file. -/
def filePath (file : String) : TermElabM System.FilePath := do
  let given := System.FilePath.mk file
  let here := System.FilePath.mk (← getFileName)
  return if given.isAbsolute then given else (here.parent.getD ".") / given

/-- `file_tree "PATH" d`: the file's bytes as a `PTree d` of 8-byte leaves (a file of at most
    `8 * 2 ^ d` bytes; the rest of the last leaves is zero). A term of depth `d` whose leaves are
    Nat literals: cheap for the kernel. Declare it `noncomputable` (no code is generated). -/
elab "file_tree " file:str d:num : term => do
  let bytes ← IO.FS.readBinFile (← filePath file.getString)
  let depth := d.getNat
  if bytes.size > 8 * 2 ^ depth then throwError "file_tree: {bytes.size} bytes exceed 8 * 2^{depth}"
  let leaf (k : Nat) : Nat := Id.run do
    let mut v := 0
    for j in [0:8] do
      let i := 8 * k + (7 - j)
      v := v * 256 + (if i < bytes.size then (bytes.get! i).toNat else 0)
    return v
  let rec build : Nat → Nat → Expr
    | 0, k => mkRawNatLit (leaf k)
    | e + 1, k =>
      let ty := mkApp (mkConst ``PTree) (mkRawNatLit e)
      mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) ty ty (build e (2 * k)) (build e (2 * k + 1))
  return build depth 0

/-- `file_size "PATH"`: the file's size. -/
elab "file_size " file:str : term => do
  let bytes ← IO.FS.readBinFile (← filePath file.getString)
  return mkRawNatLit bytes.size

end


theorem treeBytes_size (d size : Nat) (t : PTree d) (h : size ≤ 8 * 2 ^ d) :
    (treeBytes d size t).size = size := by
  show ((flatten d t).take size).toArray.size = size
  simp [length_flatten, h]

/-! ## Patched files -/

/-- `b` with the bytes from file offset `fo` replaced by `nb`. -/
def patchBytes (b : ByteArray) (fo : Nat) (nb : List UInt8) : ByteArray :=
  ⟨(b.data.toList.take fo ++ nb ++ b.data.toList.drop (fo + nb.length)).toArray⟩

theorem patch_get {b : ByteArray} {fo : Nat} {nb : List UInt8} (hs : fo + nb.length ≤ b.size)
    (i : Nat) : (patchBytes b fo nb).data[i]? =
      if fo ≤ i ∧ i < fo + nb.length then nb[i - fo]? else b.data[i]? := by
  have hl : b.data.toList.length = b.size := (by simp : b.data.toList.length = b.data.size).trans rfl
  have hT : (b.data.toList.take fo).length = fo := by rw [List.length_take]; omega
  have hA : (b.data.toList.take fo ++ nb).length = fo + nb.length := by
    rw [List.length_append, hT]
  show (b.data.toList.take fo ++ nb ++ b.data.toList.drop (fo + nb.length)).toArray[i]? = _
  rw [List.getElem?_toArray, ← Array.getElem?_toList, List.getElem?_append, hA,
    List.getElem?_append, hT, List.getElem?_take, List.getElem?_drop]
  by_cases h1 : i < fo
  · rw [if_pos (by omega), if_pos h1, if_pos h1, if_neg (by omega)]
  · by_cases h2 : i < fo + nb.length
    · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩]
    · rw [if_neg h2, if_neg (by omega)]
      congr 1; omega

/-- A code's words as file bytes, little-endian (what the patch writes into the ELF). -/
def codeLeBytes (c : Code) : List UInt8 :=
  c.words.toList.flatMap fun w =>
    [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 65536),
      UInt8.ofNat (w.toNat / 16777216)]

/-- Patching inside the file keeps its size. -/
theorem patch_size {b : ByteArray} {fo : Nat} {nb : List UInt8} (hs : fo + nb.length ≤ b.size) :
    (patchBytes b fo nb).size = b.size := by
  show (b.data.toList.take fo ++ nb ++ b.data.toList.drop (fo + nb.length)).toArray.size = b.size
  have hl : b.data.toList.length = b.size :=
    (by simp : b.data.toList.length = b.data.size).trans rfl
  simp only [List.size_toArray, List.length_append, List.length_take, List.length_drop, hl]
  omega

/-- The ELF `elf` with its file bytes patched (segments, entry and headers unchanged). -/
def patchElf (elf : Elf) (fo : Nat) (nb : List UInt8) : Elf := { elf with bytes := patchBytes elf.bytes fo nb }

/-- Patching the file bytes keeps the segments' address mapping. -/
theorem patchElf_segmentAt (elf : Elf) (fo : Nat) (nb : List UInt8) (x : Word) :
    (patchElf elf fo nb).segmentAt x = elf.segmentAt x := rfl

theorem patchElf_entry (elf : Elf) (fo : Nat) (nb : List UInt8) :
    (patchElf elf fo nb).entry = elf.entry := rfl

/-- Each segment's pages read file bytes either away from the patch `[fo, fo + len)`, or with
    the patch exactly at the addresses `[lo, lo + len)`. -/
def patchOkB (elf : Elf) (fo len lo : Nat) : Bool :=
  elf.segments.all fun s =>
    let a := s.fileOffset - s.address % elf.page.size
    let span := s.pageEnd elf.page - s.pageStart elf.page
    (a + span ≤ fo || fo + len ≤ a) || (a + (lo - s.pageStart elf.page) == fo && s.pageStart elf.page ≤ lo)

/-- **A patched file has the same bytes outside the patched addresses.** -/
theorem byte_patch {elf : Elf} {fo lo : Nat} {nb : List UInt8} (hok : patchOkB elf fo nb.length lo = true)
    (hs : fo + nb.length ≤ elf.bytes.size) (x : Word)
    (hx : ¬ (lo ≤ x.toNat ∧ x.toNat < lo + nb.length)) : elf.byte x = (patchElf elf fo nb).byte x := by
  unfold Elf.byte
  have hseg : (patchElf elf fo nb).segmentAt x = elf.segmentAt x := rfl
  rw [hseg]
  cases hsx : elf.segmentAt x with
  | none => rfl
  | some s =>
    have hmem : s ∈ elf.segments := List.mem_reverse.mp (List.mem_of_find?_eq_some hsx)
    have hc := List.find?_some hsx
    simp only [Segment.pagesContain, decide_eq_true_eq] at hc
    have h1 := List.all_eq_true.mp hok s hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1
    have hpage : (patchElf elf fo nb).page = elf.page := rfl
    have hbytes : (patchElf elf fo nb).bytes = patchBytes elf.bytes fo nb := rfl
    have hno : ¬ (fo ≤ s.fileOffset - s.address % elf.page.size + (x.toNat - s.pageStart elf.page) ∧
        s.fileOffset - s.address % elf.page.size + (x.toNat - s.pageStart elf.page) < fo + nb.length) := by
      rintro ⟨hlo, hhi⟩
      simp only [Segment.pageEnd, Segment.pageStart, Segment.endAddress] at h1 hc hlo hhi
      rcases h1 with (h | h) | ⟨h, h'⟩ <;> omega
    simp only [hpage, hbytes, patch_get hs, hno, if_false]

/-! ## Code images cut from a file -/

def toByte (u : UInt8) : Byte := BitVec.ofNat 8 u.toNat

/-- The `n` bytes at file offset `off`, as a mixed-width image at `base`. -/
def textImage (b : ByteArray) (base : Word) (off n : Nat) : RV64Mixed.Image :=
  ⟨base, (((b.data.toList.drop off).take n).map toByte).toArray⟩

theorem textImage_get (b : ByteArray) (base : Word) (off n i : Nat) :
    (textImage b base off n).bytes[i]? = if i < n then (b.data[off + i]?).map toByte else none := by
  show ((((b.data.toList.drop off).take n).map toByte).toArray)[i]? = _
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_take]
  split
  · rw [List.getElem?_drop, Array.getElem?_toList]
  · rfl

theorem textImage_size (b : ByteArray) (base : Word) (off n : Nat) (h : off + n ≤ b.size) :
    (textImage b base off n).bytes.size = n := by
  show ((((b.data.toList.drop off).take n).map toByte).toArray).size = n
  simp only [List.size_toArray, List.length_map, List.length_take, List.length_drop,
    Array.length_toList]
  have : b.data.size = b.size := rfl
  omega

/-- **A code image cut from a file is what the ELF maps**: when every address of the image lies in
    a segment `s` whose file bytes cover its memory, at the file offset `off` of the image's
    base, each image byte is the ELF's byte at its address. -/
theorem textImage_byte {elf : Elf} {base : Word} {off n : Nat} {s : Segment}
    (hseg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + n → elf.segmentAt x = some s)
    (hfm : s.fileSize = s.memorySize) (hf0 : s.fileSize ≠ 0)
    (hoff : s.fileOffset - s.address % elf.page.size + (base.toNat - s.pageStart elf.page) = off)
    (hbase : s.pageStart elf.page ≤ base.toNat) (hwrap : base.toNat + n ≤ 2 ^ 64)
    (hsz : off + n ≤ elf.bytes.size) {i : Nat} (hi : i < n) :
    elf.byte (base + BitVec.ofNat 64 i) = (textImage elf.bytes base off n).bytes[i]? := by
  have hx : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  rw [textImage_get, if_pos hi]
  unfold Elf.byte
  rw [hseg _ (by omega) (by omega)]
  simp only [hx]
  have ho : s.fileOffset - s.address % elf.page.size + (base.toNat + i - s.pageStart elf.page) = off + i := by
    omega
  rw [ho, if_pos (by simp [hfm, show s.memorySize ≠ 0 from hfm ▸ hf0])]
  have hlt : off + i < elf.bytes.data.size := by
    have : elf.bytes.data.size = elf.bytes.size := rfl
    omega
  rw [Array.getElem?_eq_getElem hlt]
  rfl

/-! ## Fetching through a byte reader -/

/-- `Image.fetch` with the image's bytes read through `get`. -/
def fetchG (get : Nat → Option Byte) (base pc : Word) : Option (RV64Mixed.Width × BitVec 32) := do
  if !aligned pc 2 || pc < base then none else
    let i := (pc - base).toNat
    let a ← get i
    let b ← get (i+1)
    let low := a.toNat + 256 * b.toNat
    if low % 4 ≠ 3 then some (RV64Mixed.Width.compressed, BitVec.ofNat 32 low)
    else if low % 32 = 31 then none else
      let c ← get (i+2)
      let d ← get (i+3)
      some (RV64Mixed.Width.ordinary, BitVec.ofNat 32 (low + 65536 * c.toNat + 16777216 * d.toNat))

theorem fetch_eq_fetchG (img : RV64Mixed.Image) :
    img.fetch = fetchG (fun j => img.bytes[j]?) img.base := rfl

/-- Two readers that agree on the (up to) four bytes at the pc fetch the same. -/
theorem fetchG_congr {g h : Nat → Option Byte} {base pc : Word}
    (e : ∀ k < 4, g ((pc - base).toNat + k) = h ((pc - base).toNat + k)) :
    fetchG g base pc = fetchG h base pc := by
  unfold fetchG
  dsimp only
  have e0 := e 0 (by omega); have e1 := e 1 (by omega)
  have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3]

/-- `bindB` over any fetch function. -/
def bindF (fetch : Word → Option (RV64Mixed.Width × BitVec 32)) (c : Code) : Bool :=
  (List.range c.words.size).all fun k =>
    match c.words[k]? with
    | none => false
    | some w => fetch (c.base + BitVec.ofNat 64 (4 * k)) == some (.ordinary, w) &&
        RV64Mixed.decodeOrdinary w == (decode w).map .integer && decode w != some .ecall

theorem bindB_eq (img : RV64Mixed.Image) (c : Code) : ReplaceMixed.bindB img c = bindF img.fetch c := rfl

/-! ## Mixed processes started by the Linux loader -/

/-- The mixed-width process started by the Linux loader, the floating-point registers `fp`;
    `fcsr` is 0 and there is no reservation. -/
def initM (elf : Elf) (input : Linux.Input) (choice : LinuxRV64.Choice) (fp : NoCompiler.Reg → Word) :
    RV64Mixed.State :=
  { integer := LinuxRV64.initial elf input choice, fp := fp }

/-- **The code image is loaded**: each byte of `img` is in the process's memory at `img.base + i`
    (`Rel.LinkedData.LoadedBytes s.integer.mem img.base img.bytes`). -/
def ImageLoaded (img : RV64Mixed.Image) (s : RV64Mixed.State) : Prop :=
  ∀ i (h : i < img.bytes.size), s.integer.mem (img.base + BitVec.ofNat 64 i) = img.bytes[i]

/-- The Linux loader loads an image whose bytes are the ELF's at their addresses. -/
theorem imageLoaded_of {elf : Elf} {img : RV64Mixed.Image} {input : Linux.Input}
    {ch : LinuxRV64.Choice} {fp : NoCompiler.Reg → Word}
    (hb : ∀ i, i < img.bytes.size → elf.byte (img.base + BitVec.ofNat 64 i) = img.bytes[i]?) :
    ImageLoaded img (initM elf input ch fp) := by
  intro i h
  show (elf.byte _).getD _ = _
  rw [hb i h, Array.getElem?_eq_getElem h]
  rfl

/-- Coupled handoffs of two files with the same bytes outside the zone `Z`, the same entry and the
    same auxiliary vector start in mixed states equal but for memory in `Z`. -/
theorem agm_initial {elfL elfR : Elf} {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    {Z : Word → Prop} (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (he : elfL.entry = elfR.entry) (hb : ∀ x, ¬ Z x → elfL.byte x = elfR.byte x)
    (fp : NoCompiler.Reg → Word) :
    ReplaceMixed.AgM Z (initM elfL inL chL fp) (initM elfR inR chR fp) := by
  obtain ⟨hr, hpcL, hpcR, hmem⟩ := Linux.coupled_initial (elfL := elfL) (elfR := elfR) h
  refine ReplaceMixed.agm_iff.mpr ⟨⟨fun q _ => ?_, fun _ _ => rfl, fun x hx => hmem x (hb x hx) ?_,
    by show (LinuxRV64.initial elfL inL chL).pc = (LinuxRV64.initial elfR inR chR).pc
       rw [hpcL, hpcR, he], ?_⟩, rfl⟩
  · cases q with
    | none => rfl
    | some q =>
      show (LinuxRV64.initial elfL inL chL).reg q = (LinuxRV64.initial elfR inR chR).reg q
      simp only [State.reg, hr]
  · rintro ⟨j, r, -, hv, -⟩
    simp only [Linux.auxEntries, aux] at hv
    exact hv rfl
  · show ((LinuxRV64.initial elfL inL chL).regs 0, [], none) =
      ((LinuxRV64.initial elfR inR chR).regs 0, [], none)
    rw [hr]

end NoCompiler.Rel.ReplaceMixedElf
