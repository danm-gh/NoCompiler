import Lean
import NoCompiler.Deployment.ChunkedBytes
import NoCompiler.Deployment.BindLinux
import NoCompiler.Deployment.InPlace

/-!
# Level-2 (deployed ELF) statements for `nocompiler verify`

`nocompiler verify LEFT.elf:REGION RIGHT.elf:REGION` proves equivalence of the two code images the
relational checker reads (`codeL`, `codeR`: the `.text` of each file) and adds, in the same module,
that these images are what the ELF files deliver (docs/deployment/elf-image.md):

* `elf_file "PATH"` embeds the file's bytes as a literal; the kernel checks everything about them
  (`parse`, `rvBind` by `decide +kernel`), the reader is not trusted. The tool records the file's
  SHA-256 next to the theorem.
* `ET_EXEC`: under the Linux loader model the code is loaded with no hypothesis
  (`rvLinux_loaded` / `a64Linux_loaded`).
* `ET_EXEC` or `ET_DYN`, any loader: `Holds img 0 m` is the hypothesis (statement-audit category
  `l2-relocation`): the image's executable bytes are at their link-time addresses, unchanged by
  relocation. A load base other than 0 is not covered (the code image has absolute addresses).
-/
namespace NoCompiler.Deployment.Image
open Lean Elab Term

private def readElfFixture (file : String) : TermElabM ByteArray := do
  let given := System.FilePath.mk file
  let here := System.FilePath.mk (← getFileName)
  let path := if given.isAbsolute then given else (here.parent.getD ".") / given
  IO.FS.readBinFile path

/-- The bytes of an ELF file, read during elaboration (the kernel then checks the literal). A
relative path is relative to the directory of the Lean file (checked-in instances). -/
elab "elf_file " file:str : term => do
  let bytes ← readElfFixture file.getString
  let literals : Array (TSyntax `term) := bytes.data.map fun b =>
    ⟨Syntax.mkNumLit (toString b.toNat)⟩
  elabTerm (← `(ByteArray.mk #[$[$literals],*])) none

private def packElfFixture (bytes : Array UInt8) (start len : Nat) : Nat := Id.run do
  let mut value := 0
  for i in [:len] do
    value := value ||| (bytes[start+i]!.toNat <<< (8*i))
  return value

private def joinChunks (chunks : Array (Nat × Expr)) : Nat → Nat → Nat × Expr
  | start, 0 => chunks[start]!
  | start, count+1 =>
    if count = 0 then chunks[start]!
    else
      let left := (count+1) / 2
      let (lSize, l) := joinChunks chunks start left
      let (rSize, r) := joinChunks chunks (start+left) (count+1-left)
      let lLit := mkNatLit lSize
      let rLit := mkNatLit rSize
      let refl := mkApp (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat)
      (lSize+rSize, mkAppN (mkConst ``ChunkedBytes.appendSized)
        #[lLit, rLit, l, r, mkApp refl lLit, mkApp refl rLit])
termination_by _ n => n
decreasing_by all_goals omega

/-- Read an ELF fixture into a balanced tree of compact, checked little-endian literals.
Project `ChunkedBytes.bytes` for the existing loader and use `size` and `at?` in
kernel-evaluated checks over individual ranges. -/
elab "elf_file_chunked " file:str : term => do
  let bytes ← readElfFixture file.getString
  let data := bytes.data
  let chunkSize := 256
  let mut chunks := #[]
  for start in [0:bytes.size:chunkSize] do
    let len := min chunkSize (bytes.size-start)
    chunks := chunks.push (len, mkApp2 (mkConst ``ChunkedBytes.packed) (mkNatLit len)
      (mkNatLit (packElfFixture data start len)))
  if chunks.isEmpty then
    return mkApp2 (mkConst ``ChunkedBytes.packed) (mkNatLit 0) (mkNatLit 0)
  return (joinChunks chunks 0 chunks.size).2

/-- A decided `isSome` names the value (for results without decidable equality, as `Elf`). -/
theorem eq_some_getD {α} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

theorem parse_getD {b : ByteArray} {d : Image} (h : (parse b).isSome = true) :
    parse b = some ((parse b).getD d) := by
  cases e : parse b <;> simp_all


end NoCompiler.Deployment.Image
