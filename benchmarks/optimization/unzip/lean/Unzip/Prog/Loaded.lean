import Unzip.Prog.Cert
import Unzip.Prog.BindSeg

/-!
# `.text` is what the files hold

`cWL`/`cWR` (the two programs of `Rel.lean`) are decoded from words `gen/ctx.py` read from the
files (`W*.lean`). **H-bind** (`HBind`): every segment's words are the files' bytes at its base.
With it, a memory that holds a file's image (`Image.Holds`, `Image.HoldsExec`: what the loader
establishes) holds, at every pc of `.text`, the word whose instruction the program has there,
executable. By default H-bind is a hypothesis (class: tool / extraction; `check-gen.sh` pins the
files' and the words' hashes and compares the words with `llvm-objdump`). The kernel discharges
it in the opt-in target `UnzipBind` (`UnzipBind.All.hbind`, ~30 min).
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Deployment NoCompiler.Rel.Replace NoCompiler.Unzip.Elf

/-- **H-bind**: the words of every segment are the two files' bytes at its base. -/
def HBind : Prop := tree.All (fun s => BoundL s ∧ BoundR s)

theorem fetch_of {c : Code} {m : Arm64.Memory} (hl : c.LoadedA m) {p : Word} {i : Arm64.Instr}
    (h : A64.instrAt c p = some i) :
    ∃ w, m.read32 p = w ∧ m.canExec p 4 = true ∧ Arm64.decode w = some i := by
  unfold A64.instrAt at h
  cases hf : c.fetch p with
  | none => rw [hf] at h; cases h
  | some w =>
    rw [hf] at h
    exact ⟨w, (hl.2 p w hf).1, (hl.2 p w hf).2, h⟩

/-- **The original's `.text` is in memory**: where `cWL` has an instruction, memory holding the
    original file holds its word, executable. -/
theorem cWL_fetch (hbd : HBind) {m : Arm64.Memory} (h : Image.Holds Orig.image 0 (A64.Rel.view m))
    (hx : Image.HoldsExec Orig.image 0 m) {p : Word} {i : Arm64.Instr} (hc : cWL p = some i) :
    ∃ w, m.read32 p = w ∧ m.canExec p 4 = true ∧ Arm64.decode w = some i := by
  unfold cWL at hc
  split at hc
  · rename_i s k hf
    have ⟨⟨⟨ws, hcode, hb⟩, _⟩, _⟩ := STree.find_some hbd hf
    have hl := Image.a64Bind_loaded hb h hx (by simp)
    rw [hcode] at hc
    exact fetch_of hl hc
  · cases hc

/-- **The patched `.text` is in memory**: the same for `cWR` and the patched file. -/
theorem cWR_fetch (hbd : HBind) {m : Arm64.Memory} (h : Image.Holds Patched.image 0 (A64.Rel.view m))
    (hx : Image.HoldsExec Patched.image 0 m) {p : Word} {i : Arm64.Instr} (hc : cWR p = some i) :
    ∃ w, m.read32 p = w ∧ m.canExec p 4 = true ∧ Arm64.decode w = some i := by
  unfold cWR at hc
  split at hc
  · rename_i s k hf
    have ⟨⟨_, ⟨ws, hcode, hb⟩⟩, _⟩ := STree.find_some hbd hf
    have hl := Image.a64Bind_loaded hb h hx (by simp)
    rw [hcode] at hc
    exact fetch_of hl hc
  · cases hc

end NoCompiler.Unzip.Prog
