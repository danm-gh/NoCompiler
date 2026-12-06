import RelTests.PersonL4

/-!
`elfL` (person-orig, written from readelf) is what the parser reads from the file, kernel-checked
through the header-only parser (`ElfHeaders.parsedFor`, #154): only the ELF header and the
program-header table are read, through the embedded file tree; the size is a number.
-/
namespace RelTests.PersonParsed
open NoCompiler NoCompiler.Deployment NoCompiler.Rel.ReplaceMixedElf RelTests.PersonL4

deriving instance DecidableEq for Segment
deriving instance DecidableEq for ElfHeaders

/-- The bytes of person-orig, through the tree. -/
noncomputable def getO (i : Nat) : Option UInt8 := if i < 1000336 then getP 17 origTree i else none

noncomputable def readO : Nat → Nat → Nat := readBytesLEFrom getO

theorem parsed_headers :
    parseElfHeaders linux4K 243 1000336 readO = some ⟨0x8341c, 0x10040, 10, segs⟩ := by
  decide +kernel

/-- **person-orig parses to `elfL`.** -/
theorem elfL_parsed : elfL.ParsedFor linux4K 243 :=
  ElfHeaders.parsedFor (headers := ⟨0x8341c, 0x10040, 10, segs⟩) bytesL_size
    (fun i n _ => readBytesLE_eq_of_get fun j _ _ => by
      simp only [bytesL, treeBytes_get, origSize_eq, getO])
    parsed_headers

#print axioms elfL_parsed

end RelTests.PersonParsed
