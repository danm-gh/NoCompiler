import Lean

open Lean Elab Term

-- Read the linked fixture during elaboration. The proof kernel subsequently
-- checks its embedded raw bytes and does not trust the filesystem reader.
elab "deployment_elf " file:str : term => do
  let path := System.FilePath.mk (← getFileName)
  let fixtures := (path.parent.getD ".") / "deployment-fixtures"
  let bytes ← IO.FS.readBinFile (fixtures / file.getString)
  let literals : Array (TSyntax `term) := bytes.data.map fun b =>
    ⟨Syntax.mkNumLit (toString b.toNat)⟩
  elabTerm (← `(ByteArray.mk #[$[$literals],*])) none
