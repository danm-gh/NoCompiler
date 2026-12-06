import RelTests.RequantRegion
import NoCompiler.Rel.ReplaceMixedElf

/-!
# person L4: requant replaced in place by candidate B2 (mixed-width RV64, Linux handoff)

The original is `examples/deploy/person-orig.elf` (TFLM person detection, static RV64GC
`ET_EXEC`, 1,000,336 bytes, sha256 `915a88eb…`). The candidate is the same file with the 140 bytes
of `tflite::micro::MultiplyByQuantizedMultiplier` at `0x8dbf4` (file offset `0x7cbf4`) replaced by
**candidate B2** (`examples/rel/requant_b2.s`, layout only; not the fast 76-byte candidate, whose
kernel route is pending). The B2 file outside Lean is made by the same patch (sha256 `e3437583…`,
49 bytes differ; qemu-riscv64 gives the same output as the original).

The file is embedded as a tree of 8-byte leaves (`file_tree`): the kernel reads only the bytes of
and around the region (`Rel/ReplaceMixedElf`). Composed, checked by the kernel:
- the region: `RequantRegion.region_ok` (both sides typed, rel certificate observing all 31
  registers, B2 memory-free);
- the region words bound in both code images (`bindB` through the fast reader);
- the two images fetch the same outside the region (bytes equal outside the patch, the one fetch
  that straddles the region's start decided);
- the two Linux processes start equal but for memory in the 140 bytes (`byte_patch`,
  `agm_initial`);
- both code images are what the ELF maps (`textImage_byte`, L2 of the mixed images).

The statement is conditional (docs/implementation/replacement-notes.md §10): H-total, H-cfi, H-entry, H-miss and
H-sys are hypotheses about the original's run. `elfL` is written from the file's program headers
(readelf); `RelTests.PersonParsed.elfL_parsed` kernel-checks `elfL.ParsedFor linux4K 243` through
the header-only parser (#154).
-/
set_option maxRecDepth 100000

namespace RelTests.PersonL4
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open RelTests.Requant.R
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)

/-! ## The files -/

noncomputable def origTree : PTree 17 := file_tree "../../examples/deploy/person-orig.elf" 17

def origSize : Nat := file_size "../../examples/deploy/person-orig.elf"

theorem origSize_eq : origSize = 1000336 := rfl

noncomputable def bytesL : ByteArray := treeBytes 17 origSize origTree

theorem bytesL_size : bytesL.size = 1000336 := treeBytes_size 17 origSize origTree (by decide)

/-- The LOAD segments of person-orig (readelf: R, R+X text, two RW). -/
def segs : List Segment :=
  [⟨0x10000, 0, 0x7241c, 0x7241c, 4⟩, ⟨0x8341c, 0x7241c, 0x5974c, 0x5974c, 5⟩,
    ⟨0xddb68, 0xcbb68, 0x4520, 0x4520, 6⟩, ⟨0xe3088, 0xd0088, 0x2188, 0x29698, 6⟩]

def textSeg : Segment := ⟨0x8341c, 0x7241c, 0x5974c, 0x5974c, 5⟩

noncomputable def elfL : Elf := ⟨bytesL, linux4K, 243, 0x8341c, 0x10040, 10, segs⟩

/-- Candidate B2's 140 bytes: `codeR`'s words, little-endian. -/
def b2Bytes : List UInt8 :=
  codeR.words.toList.flatMap fun w =>
    [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 65536),
      UInt8.ofNat (w.toNat / 16777216)]

theorem b2Bytes_length : b2Bytes.length = 140 := by decide

/-- File offset of the region. -/
abbrev fo : Nat := 0x7cbf4

noncomputable def elfR : Elf := patchElf elfL fo b2Bytes

/-- The executable bytes (the text segment) of each file as a mixed-width image. -/
noncomputable def imgL : RV64Mixed.Image := textImage elfL.bytes 0x8341c 0x7241c 0x5974c
noncomputable def imgR : RV64Mixed.Image := textImage elfR.bytes 0x8341c 0x7241c 0x5974c

/-! ## Reading the images through the tree -/

/-- Byte `j` of the original's text, read through the tree. -/
noncomputable def getL (j : Nat) : Option Byte :=
  if j < 0x5974c then (if 0x7241c + j < 1000336 then getP 17 origTree (0x7241c + j) else none).map toByte
  else none

/-- Byte `j` of the candidate's text. -/
noncomputable def getR (j : Nat) : Option Byte :=
  if j < 0x5974c then
    (if fo ≤ 0x7241c + j ∧ 0x7241c + j < fo + 140 then b2Bytes[0x7241c + j - fo]?
     else if 0x7241c + j < 1000336 then getP 17 origTree (0x7241c + j) else none).map toByte
  else none

theorem imgL_get : (fun j => imgL.bytes[j]?) = getL := by
  funext j
  simp only [imgL, textImage_get, elfL, bytesL, treeBytes_get, origSize_eq, getL]

theorem hs : fo + b2Bytes.length ≤ elfL.bytes.size := by
  rw [b2Bytes_length]; show _ ≤ bytesL.size; rw [bytesL_size]; decide

theorem imgR_get : (fun j => imgR.bytes[j]?) = getR := by
  funext j
  simp only [imgR, textImage_get, elfR, patchElf]
  rw [patch_get hs, b2Bytes_length]
  simp only [elfL, bytesL, treeBytes_get, origSize_eq, getR]

theorem fetchL : imgL.fetch = fetchG getL 0x8341c := by
  rw [fetch_eq_fetchG, imgL_get]; rfl

theorem fetchR : imgR.fetch = fetchG getR 0x8341c := by
  rw [fetch_eq_fetchG, imgR_get]; rfl

/-! ## The Bool checks -/

theorem bindL : bindB imgL codeL = true := by
  rw [bindB_eq, fetchL]; decide +kernel

theorem bindR : bindB imgR codeR = true := by
  rw [bindB_eq, fetchR]; decide +kernel

theorem outs_ok : outsAll cert = true := by decide +kernel
theorem zone_ok : cert.zone = 0 := by decide +kernel
theorem noFp_ok : noFpR fnR = true := by decide +kernel
theorem dom_ok : regionDR fnR [] = regionDL fnL [] := by decide +kernel
theorem entry_ok : fnR.entry = fnL.entry := by decide +kernel

/-- The fetch that straddles the region's start. -/
theorem fetch_before : fetchG getL 0x8341c 0x8dbf2 = fetchG getR 0x8341c 0x8dbf2 := by
  decide +kernel

theorem getL_getR {j : Nat} (h : ¬ (0xa7d8 ≤ j ∧ j < 0xa864)) : getL j = getR j := by
  unfold getL getR
  rw [if_neg (show ¬ (fo ≤ 0x7241c + j ∧ 0x7241c + j < fo + 140) by simp only [fo]; omega)]

theorem region_mem (pc : Word) :
    (regionDL fnL []).mem pc ↔ (pc - 0x8dbf4).toNat < 140 := by
  have : regionDL fnL [] = [(0x8dbf4, 140)] := by decide +kernel
  rw [this]; simp [Shared.Dom.mem]

/-- **The two images fetch the same outside the region.** -/
theorem hfetch (pc : Word) (h : ¬ (regionDL fnL []).mem pc) : imgL.fetch pc = imgR.fetch pc := by
  rw [region_mem] at h
  rw [fetchL, fetchR]
  by_cases he : pc = 0x8dbf2
  · subst he; exact fetch_before
  by_cases ha : aligned pc 2
  · apply fetchG_congr
    intro k hk
    apply getL_getR
    simp only [aligned] at ha
    intro ⟨h1, h2⟩
    have hb : ((pc - 0x8341c).toNat) + k < 0xa864 := h2
    apply h
    bv_omega
  · simp [fetchG, ha]


/-! ## The Linux processes -/

theorem seg_text (x : Word) (h1 : 0x8341c ≤ x.toNat) (h2 : x.toNat < 0x8341c + 0x5974c) :
    elfL.segmentAt x = some textSeg := by
  simp only [Elf.segmentAt, elfL, segs, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.find?, Segment.pagesContain, Segment.pageStart, Segment.pageEnd,
    Segment.endAddress, linux4K, textSeg]
  have a1 : ¬ (0xe3088 - 0xe3088 % 4096 ≤ x.toNat) := by omega
  have a2 : ¬ (0xddb68 - 0xddb68 % 4096 ≤ x.toNat) := by omega
  have a3 : 0x8341c - 0x8341c % 4096 ≤ x.toNat ∧
      x.toNat < 0x8341c + 0x5974c + (4096 - (0x8341c + 0x5974c) % 4096) % 4096 := by omega
  simp [a1, a2, a3]

theorem bytesR_size : elfR.bytes.size = 1000336 := by
  show (bytesL.data.toList.take fo ++ b2Bytes ++ bytesL.data.toList.drop (fo + b2Bytes.length)).toArray.size = _
  have := bytesL_size
  have hl : bytesL.data.toList.length = bytesL.size :=
    (by simp : bytesL.data.toList.length = bytesL.data.size).trans rfl
  simp only [List.size_toArray, List.length_append, List.length_take, List.length_drop, hl, this,
    b2Bytes_length]
  decide

theorem page_eq : elfL.page = linux4K := rfl

theorem byteL (i : Nat) (hi : i < 0x5974c) :
    elfL.byte (0x8341c + BitVec.ofNat 64 i) =
      (textImage elfL.bytes 0x8341c 0x7241c 0x5974c).bytes[i]? :=
  textImage_byte (elf := elfL) (base := 0x8341c) (off := 0x7241c) (n := 0x5974c) (s := textSeg)
    (fun x h1 h2 => seg_text x h1 h2) rfl (by decide)
    (by rw [page_eq]; decide) (by rw [page_eq]; decide) (by decide)
    (by show _ ≤ bytesL.size; rw [bytesL_size]; decide) hi

theorem seg_textR (x : Word) (h1 : 0x8341c ≤ x.toNat) (h2 : x.toNat < 0x8341c + 0x5974c) :
    elfR.segmentAt x = some textSeg := by
  have h := seg_text x h1 h2
  unfold Elf.segmentAt at h ⊢
  rw [show elfL.segments = segs from rfl, page_eq] at h
  rw [show elfR.segments = segs from rfl, show elfR.page = linux4K from rfl]
  exact h

theorem byteR (i : Nat) (hi : i < 0x5974c) :
    elfR.byte (0x8341c + BitVec.ofNat 64 i) =
      (textImage elfR.bytes 0x8341c 0x7241c 0x5974c).bytes[i]? :=
  textImage_byte (elf := elfR) (base := 0x8341c) (off := 0x7241c) (n := 0x5974c) (s := textSeg)
    (fun x h1 h2 => seg_textR x h1 h2) rfl (by decide)
    (by rw [show elfR.page = linux4K from rfl]; decide) (by rw [show elfR.page = linux4K from rfl]; decide)
    (by decide) (by rw [bytesR_size]; decide) hi

/-- The code image is loaded: each image byte is in the process's initial memory. -/
def Loaded (img : RV64Mixed.Image) (s : RV64Mixed.State) : Prop :=
  ∀ i (h : i < img.bytes.size), s.integer.mem (img.base + BitVec.ofNat 64 i) = img.bytes[i]

theorem loaded_of {elf : Elf} {img : RV64Mixed.Image} {input : Linux.Input} {ch : LinuxRV64.Choice}
    {fp : NoCompiler.Reg → Word}
    (hb : ∀ i, i < img.bytes.size → elf.byte (img.base + BitVec.ofNat 64 i) = img.bytes[i]?) :
    Loaded img (initM elf input ch fp) := by
  intro i h
  show (elf.byte _).getD _ = _
  rw [hb i h, Array.getElem?_eq_getElem h]
  rfl

theorem imgL_size : imgL.bytes.size = 0x5974c :=
  textImage_size _ _ _ _ (by show _ ≤ bytesL.size; rw [bytesL_size]; decide)

theorem imgR_size : imgR.bytes.size = 0x5974c :=
  textImage_size _ _ _ _ (by rw [bytesR_size]; decide)

theorem patch_ok : patchOkB elfL fo 140 0x8dbf4 = true := by decide +kernel

/-- The replaced code bytes. -/
abbrev Z (x : Word) : Prop := inRegion 0x8dbf4 0x8dc80 x.toNat = true

theorem entry_eq : elfL.entry = elfR.entry := rfl

theorem same_bytes (x : Word) (hx : ¬ Z x) : elfL.byte x = elfR.byte x := by
  refine byte_patch (b2Bytes_length ▸ patch_ok) hs x ?_
  rw [b2Bytes_length]
  intro h; apply hx
  simp only [Z, inRegion, decide_eq_true_eq]; omega

/-- **person L4, in place, candidate B2.** For coupled Linux handoffs of person-orig and
    person-B2 (person-orig with requant's 140 bytes replaced by B2) with the same auxiliary vector,
    the same floating-point registers and system calls answered by a fixed environment `E`: both
    code images are loaded, and every run of the original from its initial state `s0` is matched by
    the candidate's from its own, the results equal but for memory in the 140 replaced bytes.
    Hypotheses on the original's run from `s0` (input contract, docs/implementation/replacement-notes.md §14):
    H-safe, H-term, H-cfi, H-entry, H-miss and H-sys. The process domain is the whole address
    space (`fullDom`: running means not exited, `inP_full`). -/
theorem person_l4 (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hcfi : CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hsys : SysHypM E imgL imgR fullDom (initM elfL inL chL fp) Z) :
    Loaded imgL (initM elfL inL chL fp) ∧ Loaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  ⟨loaded_of (img := imgL) fun i hi => byteL i (imgL_size ▸ hi),
    loaded_of (img := imgR) fun i hi => byteR i (imgR_size ▸ hi),
    refineM T RelTests.RequantRegion.region_ok tab_ok outs_ok zone_ok noFp_ok bindL bindR dom_ok
      entry_ok hfetch (fun _ _ => fullDom_mem _) (agm_initial h aux entry_eq same_bytes fp)
      hsafe hterm hcfi hentry hmiss hsys⟩

/-- **person, prefixes, candidate B2** (no termination): under the hypotheses of `person_l4`
    without H-term, every running prefix of the candidate's run extends to a state equal but for
    memory in the 140 replaced bytes (trace and exit included) to a state the original reaches. -/
theorem person_prefix (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hcfi : CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hsys : SysHypM E imgL imgR fullDom (initM elfL inL chL fp) Z)
    {x : RV64Mixed.State} (hx : Core.Steps (stepM E imgR) (inP fullDom) (initM elfR inR chR fp) x) :
    ∃ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l ∧
      Core.Steps (stepM E imgR) (inP fullDom) x r ∧ AgM Z l r :=
  prefixM T RelTests.RequantRegion.region_ok tab_ok outs_ok zone_ok noFp_ok bindL bindR dom_ok
    entry_ok hfetch (fun _ _ => fullDom_mem _) (agm_initial h aux entry_eq same_bytes fp)
    hsafe hcfi hentry hmiss hsys hx

#print axioms person_prefix
#print axioms person_l4

/-! Negatives -/

/-- The original's image does not hold B2's words: binding the candidate's region to it fails. -/
example : bindB imgL codeR = false := by
  rw [bindB_eq, fetchL]; decide +kernel

/-- Inside the region the two images fetch differently (`hfetch` holds only outside it). -/
example : fetchG getL 0x8341c 0x8dc14 ≠ fetchG getR 0x8341c 0x8dc14 := by decide +kernel

/-- A patch reaching one byte past the region is not where `patchOkB` places it. -/
example : patchOkB elfL fo 140 0x8dbf5 = false := by decide +kernel

end RelTests.PersonL4
