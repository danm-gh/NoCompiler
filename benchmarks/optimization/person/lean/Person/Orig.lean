import NoCompiler.Rel.Replacement.Mixed.Elf

/-!
# person-orig: the file, its text image, read through the file's tree

The original is `examples/deploy/person-orig.elf` (TFLM person detection, static RV64GC
`ET_EXEC`, 1,000,336 bytes, sha256 `915a88eb…`). The file is embedded as a tree of 8-byte leaves
(`file_tree`): the kernel reads only the bytes a check needs (`Rel/ReplaceMixedElf`). Here: the
file, its LOAD segments (readelf; `Person.Parsed.elfL_parsed` kernel-checks them through the
header-only parser), the text segment as a mixed-width image, its fetch through the tree, the
image bytes as the ELF maps them, and the in-place patch site of requant
(`MultiplyByQuantizedMultiplier`, 140 bytes at `0x8dbf4`, file offset `0x7cbf4`). The candidate's
side is in `Person.L4FastImg`.
-/
set_option maxRecDepth 100000

namespace Person.Orig
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf

/-! ## The files -/

noncomputable def origTree : PTree 17 := file_tree "../../../../../examples/deploy/person-orig.elf" 17

def origSize : Nat := file_size "../../../../../examples/deploy/person-orig.elf"

theorem origSize_eq : origSize = 1000336 := rfl

noncomputable def bytesL : ByteArray := treeBytes 17 origSize origTree

theorem bytesL_size : bytesL.size = 1000336 := treeBytes_size 17 origSize origTree (by decide)

/-- The LOAD segments of person-orig (readelf: R, R+X text, two RW). -/
def segs : List Segment :=
  [⟨0x10000, 0, 0x7241c, 0x7241c, 4⟩, ⟨0x8341c, 0x7241c, 0x5974c, 0x5974c, 5⟩,
    ⟨0xddb68, 0xcbb68, 0x4520, 0x4520, 6⟩, ⟨0xe3088, 0xd0088, 0x2188, 0x29698, 6⟩]

def textSeg : Segment := ⟨0x8341c, 0x7241c, 0x5974c, 0x5974c, 5⟩

noncomputable def elfL : Elf := ⟨bytesL, linux4K, 243, 0x8341c, 0x10040, 10, segs⟩

/-- File offset of requant (address `0x8dbf4`). -/
abbrev fo : Nat := 0x7cbf4

/-- The executable bytes (the text segment) as a mixed-width image. -/
noncomputable def imgL : RV64Mixed.Image := textImage elfL.bytes 0x8341c 0x7241c 0x5974c

/-! ## Reading the image through the tree -/

/-- Byte `j` of the original's text, read through the tree. -/
noncomputable def getL (j : Nat) : Option Byte :=
  if j < 0x5974c then (if 0x7241c + j < 1000336 then getP 17 origTree (0x7241c + j) else none).map toByte
  else none

theorem imgL_get : (fun j => imgL.bytes[j]?) = getL := by
  funext j
  simp only [imgL, textImage_get, elfL, bytesL, treeBytes_get, origSize_eq, getL]

theorem fetchL : imgL.fetch = fetchG getL 0x8341c := by
  rw [fetch_eq_fetchG, imgL_get]; rfl

/-! ## The image in the Linux process -/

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

theorem page_eq : elfL.page = linux4K := rfl

theorem byteL (i : Nat) (hi : i < 0x5974c) :
    elfL.byte (0x8341c + BitVec.ofNat 64 i) =
      (textImage elfL.bytes 0x8341c 0x7241c 0x5974c).bytes[i]? :=
  textImage_byte (elf := elfL) (base := 0x8341c) (off := 0x7241c) (n := 0x5974c) (s := textSeg)
    (fun x h1 h2 => seg_text x h1 h2) rfl (by decide)
    (by rw [page_eq]; decide) (by rw [page_eq]; decide) (by decide)
    (by show _ ≤ bytesL.size; rw [bytesL_size]; decide) hi

theorem imgL_size : imgL.bytes.size = 0x5974c :=
  textImage_size _ _ _ _ (by show _ ≤ bytesL.size; rw [bytesL_size]; decide)

theorem patch_ok : patchOkB elfL fo 140 0x8dbf4 = true := by decide +kernel

/-! Negatives -/

/-- A patch reaching one byte past the region is not where `patchOkB` places it. -/
example : patchOkB elfL fo 140 0x8dbf5 = false := by decide +kernel

end Person.Orig
