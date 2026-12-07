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

Both scans walk the tree embedding leaf by leaf (`walkT`) in chunks, one kernel `decide` each
(0x3000 text bytes, 0x10000 file bytes: a kernel walk's memory grows with its chunk, 8.8 GB at
0xc000 text bytes; `nocompiler-rel l4`'s TEXT_CHUNK/DATA_CHUNK).
-/
set_option maxRecDepth 100000

namespace RelTests.PersonAddr
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf RelTests.PersonL4
open RelTests.PersonRqFastL4 (fnL)
open RelTests.PersonHyps

/-! ## Immediate pairs, over the text -/

theorem text_0 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x7241c 0x75000) 0x7241c 0x75000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_1 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x75000 0x78000) 0x75000 0x78000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_2 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x78000 0x7b000) 0x78000 0x7b000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_3 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x7b000 0x7e000) 0x7b000 0x7e000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_4 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x7e000 0x81000) 0x7e000 0x81000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_5 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x81000 0x84000) 0x81000 0x84000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_6 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x84000 0x87000) 0x84000 0x87000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_7 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x87000 0x8a000) 0x87000 0x8a000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_8 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x8a000 0x8d000) 0x8a000 0x8d000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_9 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x8d000 0x90000) 0x8d000 0x90000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_10 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x90000 0x93000) 0x90000 0x93000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_11 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x93000 0x96000) 0x93000 0x96000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_12 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x96000 0x99000) 0x96000 0x99000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_13 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x99000 0x9c000) 0x99000 0x9c000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_14 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x9c000 0x9f000) 0x9c000 0x9f000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_15 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0x9f000 0xa2000) 0x9f000 0xa2000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_16 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xa2000 0xa5000) 0xa2000 0xa5000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_17 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xa5000 0xa8000) 0xa5000 0xa8000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_18 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xa8000 0xab000) 0xa8000 0xab000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_19 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xab000 0xae000) 0xab000 0xae000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_20 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xae000 0xb1000) 0xae000 0xb1000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_21 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xb1000 0xb4000) 0xb1000 0xb4000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_22 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xb4000 0xb7000) 0xb4000 0xb7000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_23 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xb7000 0xba000) 0xb7000 0xba000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_24 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xba000 0xbd000) 0xba000 0xbd000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_25 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xbd000 0xc0000) 0xbd000 0xc0000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_26 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xc0000 0xc3000) 0xc0000 0xc3000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_27 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xc3000 0xc6000) 0xc3000 0xc6000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_28 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xc6000 0xc9000) 0xc6000 0xc9000 17 origTree 0 0 = true := by
  decide +kernel

theorem text_29 : walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites 0xc9000 0xcbb68) 0xc9000 0xcbb68 17 origTree 0 0 = true := by
  decide +kernel

theorem text_walks (x : Nat) (h1 : 0x7241c ≤ x) (h2 : x < 0x7241c + 0x5974c) : ∃ lo hi, lo ≤ x ∧ x < hi ∧
    walkT (addrLeaf 0x8341c 0x7241c 0x5974c 1000336 0x8dbf4 callSites lo hi) lo hi 17 origTree 0 0 = true := by
  by_cases h0 : x < 0x75000
  · exact ⟨_, _, (by omega : 0x7241c ≤ x), h0, text_0⟩
  by_cases h1 : x < 0x78000
  · exact ⟨_, _, (by omega : 0x75000 ≤ x), h1, text_1⟩
  by_cases h2 : x < 0x7b000
  · exact ⟨_, _, (by omega : 0x78000 ≤ x), h2, text_2⟩
  by_cases h3 : x < 0x7e000
  · exact ⟨_, _, (by omega : 0x7b000 ≤ x), h3, text_3⟩
  by_cases h4 : x < 0x81000
  · exact ⟨_, _, (by omega : 0x7e000 ≤ x), h4, text_4⟩
  by_cases h5 : x < 0x84000
  · exact ⟨_, _, (by omega : 0x81000 ≤ x), h5, text_5⟩
  by_cases h6 : x < 0x87000
  · exact ⟨_, _, (by omega : 0x84000 ≤ x), h6, text_6⟩
  by_cases h7 : x < 0x8a000
  · exact ⟨_, _, (by omega : 0x87000 ≤ x), h7, text_7⟩
  by_cases h8 : x < 0x8d000
  · exact ⟨_, _, (by omega : 0x8a000 ≤ x), h8, text_8⟩
  by_cases h9 : x < 0x90000
  · exact ⟨_, _, (by omega : 0x8d000 ≤ x), h9, text_9⟩
  by_cases h10 : x < 0x93000
  · exact ⟨_, _, (by omega : 0x90000 ≤ x), h10, text_10⟩
  by_cases h11 : x < 0x96000
  · exact ⟨_, _, (by omega : 0x93000 ≤ x), h11, text_11⟩
  by_cases h12 : x < 0x99000
  · exact ⟨_, _, (by omega : 0x96000 ≤ x), h12, text_12⟩
  by_cases h13 : x < 0x9c000
  · exact ⟨_, _, (by omega : 0x99000 ≤ x), h13, text_13⟩
  by_cases h14 : x < 0x9f000
  · exact ⟨_, _, (by omega : 0x9c000 ≤ x), h14, text_14⟩
  by_cases h15 : x < 0xa2000
  · exact ⟨_, _, (by omega : 0x9f000 ≤ x), h15, text_15⟩
  by_cases h16 : x < 0xa5000
  · exact ⟨_, _, (by omega : 0xa2000 ≤ x), h16, text_16⟩
  by_cases h17 : x < 0xa8000
  · exact ⟨_, _, (by omega : 0xa5000 ≤ x), h17, text_17⟩
  by_cases h18 : x < 0xab000
  · exact ⟨_, _, (by omega : 0xa8000 ≤ x), h18, text_18⟩
  by_cases h19 : x < 0xae000
  · exact ⟨_, _, (by omega : 0xab000 ≤ x), h19, text_19⟩
  by_cases h20 : x < 0xb1000
  · exact ⟨_, _, (by omega : 0xae000 ≤ x), h20, text_20⟩
  by_cases h21 : x < 0xb4000
  · exact ⟨_, _, (by omega : 0xb1000 ≤ x), h21, text_21⟩
  by_cases h22 : x < 0xb7000
  · exact ⟨_, _, (by omega : 0xb4000 ≤ x), h22, text_22⟩
  by_cases h23 : x < 0xba000
  · exact ⟨_, _, (by omega : 0xb7000 ≤ x), h23, text_23⟩
  by_cases h24 : x < 0xbd000
  · exact ⟨_, _, (by omega : 0xba000 ≤ x), h24, text_24⟩
  by_cases h25 : x < 0xc0000
  · exact ⟨_, _, (by omega : 0xbd000 ≤ x), h25, text_25⟩
  by_cases h26 : x < 0xc3000
  · exact ⟨_, _, (by omega : 0xc0000 ≤ x), h26, text_26⟩
  by_cases h27 : x < 0xc6000
  · exact ⟨_, _, (by omega : 0xc3000 ≤ x), h27, text_27⟩
  by_cases h28 : x < 0xc9000
  · exact ⟨_, _, (by omega : 0xc6000 ≤ x), h28, text_28⟩
  · exact ⟨_, _, (by omega : 0xc9000 ≤ x), (by omega : x < 0xcbb68), text_29⟩

/-- **No `auipc`/`lui` pair in the text materializes requant's entry**, but the call sites. -/
theorem addr_scan (pc : Word) : addrOk imgL.fetch fnL.entry callSites pc = true := by
  rw [fetchL, RelTests.PersonCfi.getL_tree, fnL_entry]
  exact addrOk_of_walks (by decide) (by decide) (by decide) (by decide) (by decide) text_walks pc

/-! ## Data, over the file part of the LOAD segments -/

theorem data_0 : walkT (dataLeaf 0x8dbf4 0x0 0x10003) 0x0 0x10003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_1 : walkT (dataLeaf 0x8dbf4 0x10000 0x20003) 0x10000 0x20003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_2 : walkT (dataLeaf 0x8dbf4 0x20000 0x30003) 0x20000 0x30003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_3 : walkT (dataLeaf 0x8dbf4 0x30000 0x40003) 0x30000 0x40003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_4 : walkT (dataLeaf 0x8dbf4 0x40000 0x50003) 0x40000 0x50003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_5 : walkT (dataLeaf 0x8dbf4 0x50000 0x60003) 0x50000 0x60003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_6 : walkT (dataLeaf 0x8dbf4 0x60000 0x70003) 0x60000 0x70003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_7 : walkT (dataLeaf 0x8dbf4 0x70000 0x7cbf4) 0x70000 0x7cbf4 17 origTree 0 0 = true := by
  decide +kernel

theorem data_8 : walkT (dataLeaf 0x8dbf4 0x7cc80 0x80003) 0x7cc80 0x80003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_9 : walkT (dataLeaf 0x8dbf4 0x80000 0x90003) 0x80000 0x90003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_10 : walkT (dataLeaf 0x8dbf4 0x90000 0xa0003) 0x90000 0xa0003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_11 : walkT (dataLeaf 0x8dbf4 0xa0000 0xb0003) 0xa0000 0xb0003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_12 : walkT (dataLeaf 0x8dbf4 0xb0000 0xc0003) 0xb0000 0xc0003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_13 : walkT (dataLeaf 0x8dbf4 0xc0000 0xd0003) 0xc0000 0xd0003 17 origTree 0 0 = true := by
  decide +kernel

theorem data_14 : walkT (dataLeaf 0x8dbf4 0xd0000 0xd2210) 0xd0000 0xd2210 17 origTree 0 0 = true := by
  decide +kernel


/-- **No 4-byte value of the loaded file bytes outside requant is its entry.** -/
theorem data_free (x : Nat) (hx : x + 4 ≤ 0x7cbf4 ∨ (0x7cc80 ≤ x ∧ x + 4 ≤ 0xd2210)) :
    le32At 17 origTree x ≠ some 0x8dbf4 := by
  by_cases c0 : 0x0 ≤ x ∧ x + 4 ≤ 0x10003
  · exact dataFree_of_walk (by decide) data_0 x c0.1 c0.2
  by_cases c1 : 0x10000 ≤ x ∧ x + 4 ≤ 0x20003
  · exact dataFree_of_walk (by decide) data_1 x c1.1 c1.2
  by_cases c2 : 0x20000 ≤ x ∧ x + 4 ≤ 0x30003
  · exact dataFree_of_walk (by decide) data_2 x c2.1 c2.2
  by_cases c3 : 0x30000 ≤ x ∧ x + 4 ≤ 0x40003
  · exact dataFree_of_walk (by decide) data_3 x c3.1 c3.2
  by_cases c4 : 0x40000 ≤ x ∧ x + 4 ≤ 0x50003
  · exact dataFree_of_walk (by decide) data_4 x c4.1 c4.2
  by_cases c5 : 0x50000 ≤ x ∧ x + 4 ≤ 0x60003
  · exact dataFree_of_walk (by decide) data_5 x c5.1 c5.2
  by_cases c6 : 0x60000 ≤ x ∧ x + 4 ≤ 0x70003
  · exact dataFree_of_walk (by decide) data_6 x c6.1 c6.2
  by_cases c7 : 0x70000 ≤ x ∧ x + 4 ≤ 0x7cbf4
  · exact dataFree_of_walk (by decide) data_7 x c7.1 c7.2
  by_cases c8 : 0x7cc80 ≤ x ∧ x + 4 ≤ 0x80003
  · exact dataFree_of_walk (by decide) data_8 x c8.1 c8.2
  by_cases c9 : 0x80000 ≤ x ∧ x + 4 ≤ 0x90003
  · exact dataFree_of_walk (by decide) data_9 x c9.1 c9.2
  by_cases c10 : 0x90000 ≤ x ∧ x + 4 ≤ 0xa0003
  · exact dataFree_of_walk (by decide) data_10 x c10.1 c10.2
  by_cases c11 : 0xa0000 ≤ x ∧ x + 4 ≤ 0xb0003
  · exact dataFree_of_walk (by decide) data_11 x c11.1 c11.2
  by_cases c12 : 0xb0000 ≤ x ∧ x + 4 ≤ 0xc0003
  · exact dataFree_of_walk (by decide) data_12 x c12.1 c12.2
  by_cases c13 : 0xc0000 ≤ x ∧ x + 4 ≤ 0xd0003
  · exact dataFree_of_walk (by decide) data_13 x c13.1 c13.2
  by_cases c14 : 0xd0000 ≤ x ∧ x + 4 ≤ 0xd2210
  · exact dataFree_of_walk (by decide) data_14 x c14.1 c14.2
  omega

#print axioms addr_scan
#print axioms data_free

/-! Negatives -/

/-- The `auipc ra` of the first call site, with the call site not listed, fails the pair check. -/
example : addrOk imgL.fetch fnL.entry [] 0x8c794 = false := by
  rw [fetchL, fnL_entry]; decide +kernel

end RelTests.PersonAddr
