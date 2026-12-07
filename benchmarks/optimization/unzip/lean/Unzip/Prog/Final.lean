import Unzip.Prog.Main
import Unzip.Prog.Loaded

/-!
# unzip's `.text` in the two files

`unzip_text` with its programs tied to the files: both files parse, memory holding a file's image
holds the program's instruction at every pc of `.text` (`cWL_fetch`, `cWR_fetch`, given H-bind:
`Loaded.lean`), the files differ only in crc32's 292 bytes, and the patched
program simulates the original from `main`.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Deployment NoCompiler.Core NoCompiler.Unzip.Elf

theorem unzip_text_elf (hbd : HBind) :
    Image.parse Orig.bytes = some Orig.image ∧ Image.parse Patched.bytes = some Patched.image ∧
    (∀ m : Arm64.Memory, Image.Holds Orig.image 0 (A64.Rel.view m) → Image.HoldsExec Orig.image 0 m →
      ∀ p i, cWL p = some i → ∃ w, m.read32 p = w ∧ m.canExec p 4 = true ∧ Arm64.decode w = some i) ∧
    (∀ m : Arm64.Memory, Image.Holds Patched.image 0 (A64.Rel.view m) →
      Image.HoldsExec Patched.image 0 m →
      ∀ p i, cWR p = some i → ∃ w, m.read32 p = w ∧ m.canExec p 4 = true ∧ Arm64.decode w = some i) ∧
    (∀ i, (i < 0xcb0c ∨ 0xcc30 ≤ i) → Orig.bytes.data[i]? = Patched.bytes.data[i]?) ∧
    ∀ (l0 : Arm64.State) (m : Arm64.Memory), Hyps (Reached l0) → l0.pc = 0x21b404#64 → MemZ Zc l0.mem m →
      (∀ l', Run SW inL l0 l' → ∃ r', Run SWR inR { l0 with mem := m } r' ∧ Rel (Reached l0) l' r') ∧
        CondTotalRefine SW SWR inL inR (Rel (Reached l0)) l0 { l0 with mem := m } :=
  ⟨Orig.parsed, Patched.parsed, fun _ h hx _ _ hc => cWL_fetch hbd h hx hc,
   fun _ h hx _ _ hc => cWR_fetch hbd h hx hc, same_outside,
   fun l0 m h hpc hm => unzip_text l0 m h hpc hm⟩

end NoCompiler.Unzip.Prog
