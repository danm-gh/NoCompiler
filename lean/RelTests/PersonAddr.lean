import RelTests.PersonHyps
import NoCompiler.Rel.ReplaceMixedAddr

/-!
# The address-taken scan for person (supporting H-call, docs/implementation/replacement-notes.md §16)

requant's entry `0x8dbf4` is not materialized anywhere in person-orig but at its 18 call sites:
- `data_free`: no 4-byte little-endian value in the file part of the LOAD segments outside
  requant's 140 bytes (file offsets `[0, 0x7cbf4)` and `[0x7cc80, 0xd2210)`) is `0x8dbf4`;
- `addr_scan`: at every 2-aligned pc of the text, an `auipc`/`lui` reaching `0x8dbf4` with a 12-bit
  immediate is followed by an instruction that overwrites its register with a sum other than
  `0x8dbf4`, or by a `jalr ra` at one of the call sites (`addrOk`);
- relocations: person-orig is `ET_EXEC` and has no `.rela`/`.rel` section (readelf -S).

Both scans walk the tree embedding leaf by leaf (`walkT`) in chunks, one kernel `decide` each.
-/
set_option maxRecDepth 100000

namespace RelTests.PersonAddr
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf RelTests.PersonL4
open RelTests.Requant.R RelTests.PersonHyps

/-! ## Immediate pairs, over the text -/

theorem text_0 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x7241c 0x80000) 0x7241c 0x80000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_1 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x80000 0x8c000) 0x80000 0x8c000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_2 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x8c000 0x98000) 0x8c000 0x98000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_3 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x98000 0xa4000) 0x98000 0xa4000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_4 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xa4000 0xb0000) 0xa4000 0xb0000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_5 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xb0000 0xbc000) 0xb0000 0xbc000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_6 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xbc000 0xc8000) 0xbc000 0xc8000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_7 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xc8000 0xcbb68) 0xc8000 0xcbb68 17 origTree 0 0 = true := by
  decide +kernel

theorem text_walks (x : Nat) (h1 : 0x7241c ≤ x) (h2 : x < 0x7241c + 0x5974c) : ∃ lo hi, lo ≤ x ∧ x < hi ∧
    walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites lo hi) lo hi 17 origTree 0 0 = true := by
  by_cases h0 : x < 0x80000
  · exact ⟨_, _, (by omega : 0x7241c ≤ x), h0, text_0⟩
  by_cases h1 : x < 0x8c000
  · exact ⟨_, _, (by omega : 0x80000 ≤ x), h1, text_1⟩
  by_cases h2 : x < 0x98000
  · exact ⟨_, _, (by omega : 0x8c000 ≤ x), h2, text_2⟩
  by_cases h3 : x < 0xa4000
  · exact ⟨_, _, (by omega : 0x98000 ≤ x), h3, text_3⟩
  by_cases h4 : x < 0xb0000
  · exact ⟨_, _, (by omega : 0xa4000 ≤ x), h4, text_4⟩
  by_cases h5 : x < 0xbc000
  · exact ⟨_, _, (by omega : 0xb0000 ≤ x), h5, text_5⟩
  by_cases h6 : x < 0xc8000
  · exact ⟨_, _, (by omega : 0xbc000 ≤ x), h6, text_6⟩
  · exact ⟨_, _, (by omega : 0xc8000 ≤ x), (by omega : x < 0xcbb68), text_7⟩

/-- **No `auipc`/`lui` pair in the text materializes requant's entry**, but the call sites. -/
theorem addr_scan (pc : Word) : addrOk imgL.fetch fnL.entry callSites pc = true := by
  rw [fetchL, RelTests.PersonCfi.getL_tree, fnL_entry]
  exact addrOk_of_walks (by decide) (by decide) (by decide) (by decide) (by decide) text_walks pc

/-! ## Data, over the file part of the LOAD segments -/

theorem data_0 : walkT (dataLeaf 0x8dbf4 0x0 0x20003) 0x0 0x20003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_1 : walkT (dataLeaf 0x8dbf4 0x20000 0x40003) 0x20000 0x40003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_2 : walkT (dataLeaf 0x8dbf4 0x40000 0x60003) 0x40000 0x60003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_3 : walkT (dataLeaf 0x8dbf4 0x60000 0x7cbf4) 0x60000 0x7cbf4 17 origTree 0 0 = true := by
  decide +kernel

theorem data_4 : walkT (dataLeaf 0x8dbf4 0x7cc80 0x80003) 0x7cc80 0x80003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_5 : walkT (dataLeaf 0x8dbf4 0x80000 0xa0003) 0x80000 0xa0003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_6 : walkT (dataLeaf 0x8dbf4 0xa0000 0xc0003) 0xa0000 0xc0003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_7 : walkT (dataLeaf 0x8dbf4 0xc0000 0xd2210) 0xc0000 0xd2210 17 origTree 0 0 = true := by
  decide +kernel

/-- **No 4-byte value of the loaded file bytes outside requant is its entry.** -/
theorem data_free (x : Nat) (hx : x + 4 ≤ 0x7cbf4 ∨ (0x7cc80 ≤ x ∧ x + 4 ≤ 0xd2210)) :
    le32At 17 origTree x ≠ some 0x8dbf4 := by
  by_cases c0 : 0x0 ≤ x ∧ x + 4 ≤ 0x20003
  · exact dataFree_of_walk (by decide) data_0 x c0.1 c0.2
  by_cases c1 : 0x20000 ≤ x ∧ x + 4 ≤ 0x40003
  · exact dataFree_of_walk (by decide) data_1 x c1.1 c1.2
  by_cases c2 : 0x40000 ≤ x ∧ x + 4 ≤ 0x60003
  · exact dataFree_of_walk (by decide) data_2 x c2.1 c2.2
  by_cases c3 : 0x60000 ≤ x ∧ x + 4 ≤ 0x7cbf4
  · exact dataFree_of_walk (by decide) data_3 x c3.1 c3.2
  by_cases c4 : 0x7cc80 ≤ x ∧ x + 4 ≤ 0x80003
  · exact dataFree_of_walk (by decide) data_4 x c4.1 c4.2
  by_cases c5 : 0x80000 ≤ x ∧ x + 4 ≤ 0xa0003
  · exact dataFree_of_walk (by decide) data_5 x c5.1 c5.2
  by_cases c6 : 0xa0000 ≤ x ∧ x + 4 ≤ 0xc0003
  · exact dataFree_of_walk (by decide) data_6 x c6.1 c6.2
  by_cases c7 : 0xc0000 ≤ x ∧ x + 4 ≤ 0xd2210
  · exact dataFree_of_walk (by decide) data_7 x c7.1 c7.2
  omega

#print axioms addr_scan
#print axioms data_free

/-! Negatives -/

/-- The `auipc ra` of the first call site, with the call site not listed, fails the pair check. -/
example : addrOk imgL.fetch fnL.entry [] 0x8c794 = false := by
  rw [fetchL, fnL_entry]; decide +kernel

end RelTests.PersonAddr
