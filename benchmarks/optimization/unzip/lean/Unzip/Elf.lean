import Unzip.ElfRead
import Unzip.Equiv

/-!
# The two linked ELF files

The original unzip (`build.sh`, generic) and the in-place patched one (`patch.py`), read by the
kernel from the files in `lean/elf/` (`elf.sh`; sha256 in the README). Each parses as an ELF image
(`Image.parse`, upstream's L2 reading) and holds the crc32 words the proof is about
(`Image.rvBind`), so memory holding the image holds the code (`Code.LoadedA`). A different file
fails these `decide`s.
-/
namespace NoCompiler.Unzip.Elf

open NoCompiler NoCompiler.Deployment NoCompiler.Rel.ReplaceMixedElf

namespace Orig
/-- The original unzip (`elf.sh` copies it to `lean/elf/`), as a tree of 8-byte leaves. -/
noncomputable def tree : PTree 15 := file_tree "../elf/unzip.orig" 15
theorem size_file : file_size "../elf/unzip.orig" = 178856 := rfl
noncomputable def bytes : ByteArray := treeBytes 15 178856 tree
theorem bytes_def : bytes = treeBytes 15 178856 tree := rfl
attribute [irreducible] tree bytes

theorem size_eq : bytes.size = 178856 := by
  rewrite [bytes_def]
  exact treeBytes_size 15 178856 tree (by decide)
theorem le_fun : Image.le bytes = ElfRead.leT 15 178856 tree := by
  funext o n
  rewrite [bytes_def]
  exact ElfRead.le_tree 15 178856 tree n o
theorem data_fun : (fun i => bytes.data[i]?) = fun i => if i < 178856 then getP 15 tree i else none := by
  funext i
  rewrite [bytes_def]
  exact treeBytes_get 15 178856 tree i

/-- The parsed image. -/
noncomputable def image : Image.Image := Image.decode bytes
theorem image_eq : image = ElfRead.decodeR (ElfRead.leT 15 178856 tree) bytes := by
  unfold image
  rewrite [ElfRead.decode_eq, le_fun]
  rfl

theorem valid : Image.valid image = true := by
  unfold image
  rewrite [ElfRead.valid_eq, size_eq, le_fun]
  decide +kernel

/-- **The file parses** (`Image.parse`, the L2 reading of an ELF file). -/
theorem parsed : Image.parse bytes = some image := by
  unfold Image.parse
  show (if Image.valid image then some image else none) = some image
  rewrite [valid]
  rfl

/-- **The binding**: the file's executable bytes at `0x21cb0c` are `NoCompiler.Unzip.Code.codeL`'s words. -/
theorem binding : Image.rvBind image 0x21cb0c NoCompiler.Unzip.Code.codeL = true := by
  unfold Image.rvBind
  rewrite [ElfRead.bindCheck_eq, image_eq, ElfRead.decodeR_bytes, data_fun]
  decide +kernel

/-- Memory holding the image (at load base 0: `ET_EXEC`) holds `NoCompiler.Unzip.Code.codeL`, executable. -/
theorem loaded {m : Arm64.Memory} (h : Image.Holds image 0 (A64.Rel.view m))
    (hx : Image.HoldsExec image 0 m) : NoCompiler.Unzip.Code.codeL.LoadedA m :=
  Image.a64Bind_loaded binding h hx rfl
end Orig

namespace Patched
/-- The patched unzip (`elf.sh` copies it to `lean/elf/`), as a tree of 8-byte leaves. -/
noncomputable def tree : PTree 15 := file_tree "../elf/unzip.patched" 15
theorem size_file : file_size "../elf/unzip.patched" = 178856 := rfl
noncomputable def bytes : ByteArray := treeBytes 15 178856 tree
theorem bytes_def : bytes = treeBytes 15 178856 tree := rfl
attribute [irreducible] tree bytes

theorem size_eq : bytes.size = 178856 := by
  rewrite [bytes_def]
  exact treeBytes_size 15 178856 tree (by decide)
theorem le_fun : Image.le bytes = ElfRead.leT 15 178856 tree := by
  funext o n
  rewrite [bytes_def]
  exact ElfRead.le_tree 15 178856 tree n o
theorem data_fun : (fun i => bytes.data[i]?) = fun i => if i < 178856 then getP 15 tree i else none := by
  funext i
  rewrite [bytes_def]
  exact treeBytes_get 15 178856 tree i

/-- The parsed image. -/
noncomputable def image : Image.Image := Image.decode bytes
theorem image_eq : image = ElfRead.decodeR (ElfRead.leT 15 178856 tree) bytes := by
  unfold image
  rewrite [ElfRead.decode_eq, le_fun]
  rfl

theorem valid : Image.valid image = true := by
  unfold image
  rewrite [ElfRead.valid_eq, size_eq, le_fun]
  decide +kernel

/-- **The file parses** (`Image.parse`, the L2 reading of an ELF file). -/
theorem parsed : Image.parse bytes = some image := by
  unfold Image.parse
  show (if Image.valid image then some image else none) = some image
  rewrite [valid]
  rfl

/-- **The binding**: the file's executable bytes at `0x21cb0c` are `NoCompiler.Unzip.Code.codeR`'s words. -/
theorem binding : Image.rvBind image 0x21cb0c NoCompiler.Unzip.Code.codeR = true := by
  unfold Image.rvBind
  rewrite [ElfRead.bindCheck_eq, image_eq, ElfRead.decodeR_bytes, data_fun]
  decide +kernel

/-- Memory holding the image (at load base 0: `ET_EXEC`) holds `NoCompiler.Unzip.Code.codeR`, executable. -/
theorem loaded {m : Arm64.Memory} (h : Image.Holds image 0 (A64.Rel.view m))
    (hx : Image.HoldsExec image 0 m) : NoCompiler.Unzip.Code.codeR.LoadedA m :=
  Image.a64Bind_loaded binding h hx rfl
end Patched

end NoCompiler.Unzip.Elf
