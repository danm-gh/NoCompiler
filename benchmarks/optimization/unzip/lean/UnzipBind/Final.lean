import UnzipBind.All
import Unzip.Prog.Proc

/-!
# The stronger option: H-bind discharged by the kernel

The default chain (`lake build Unzip.Prog.Proc`) takes the words of `.text` as given (H-bind,
`Unzip/Prog/Loaded.lean`). This target (`lake build UnzipBind`, ~30 min: the ten `Bind` modules
compare every byte of `.text` in both files) proves H-bind and gives the two theorems without it.
-/
namespace NoCompiler.Unzip.Prog

/-- `unzip_text_elf` without H-bind. -/
theorem unzip_text_elf_bound : type_of% (unzip_text_elf hbind) := unzip_text_elf hbind

/-- `unzip_proc_elf` without H-bind. -/
theorem unzip_proc_elf_bound : type_of% (unzip_proc_elf hbind) := unzip_proc_elf hbind

end NoCompiler.Unzip.Prog
