# AArch64 lowering survey

Baseline: main `3f9e0b10`. Count constructors, including the extension sum arm:
typed 58, relational 47, union 59. A constructor can have narrower accepted
forms in either checker. For example, typed returns use X30, typed system calls
use SVC #0, and relational EXTR uses W64. The inventory comes from
`A64.Check.Fn.ruleAt` and its successors (including `dpDest`, `simdDst` and
`extRule`), and `A64.Rel.step1` plus `sym`.

In the table, **T/R** means both checkers have a case, **T** means typed only,
and **R** means relational only. Ordinary data and memory rows finish with
`setPc (pc + 4)`. Register writes respect SP versus XZR and discard writes to
XZR. W32 destinations are truncated and zero-extended. Temporary registers
are cleared before ordinary completion.

| Constructor | Checker | Planned shared micro-operations |
|---|---|---|
| `nop` | T/R | Advance PC |
| `adr` | T/R | `setReg` with PC or page-masked PC plus displacement |
| `moveWide` | T/R | `setReg` with shifted immediate, complement, or merge into old destination |
| `logicalImm`, `logicalShift` | T/R | Compute masked or shifted logical expression, set NZCV for ANDS/BICS, write result. ORR with XZR supplies register MOV |
| `addSubImm`, `addSubShift`, `addSubExt`, `addSubCarry` | T/R | Form immediate, shifted, extended or carry-dependent operands, set NZCV for ADDS/SUBS, write result. Flags use original operands |
| `bitfield`, `extr` | T/R | Shift, mask and merge in `setReg`, using exact width-specific rotation or extraction |
| `condCompareImm`, `condCompareReg` | T/R | `ite` on NZCV, then arithmetic flags or immediate NZCV |
| `condSelect` | T/R | `ite` on NZCV, then write selected or transformed value |
| `dataProc1`, `crc32` | T | Exact ISA value op with explicit register inputs and destination |
| `dataProc2`, `dataProc3` | T/R | Word expressions for shifts and multiply-add/subtract where expressible, exact ISA value op for division, rotation or high multiplication |
| `b`, `bl` | T/R | `setPc (pc + off)`, with prior X30 write of PC+4 for BL |
| `bCond`, `cbz`, `tbz` | T/R | `ite` of NZCV predicate, width-specific zero test, or bit test, selecting target or fallthrough |
| `blr`, `ret` | T/R | Save BLR target before writing X30, then `setPc`. RET reads its register directly |
| `br` | R | `setPc` from source register |
| `system` | T | `sys` for SVC #0, under the existing environment contract |
| `ldr`, `str` | T/R | Guard SP base alignment and physical access, explicit load/store, then commit destination/writeback in ISA order |
| `ldp`, `stp` | T/R | Guard SP and both physical ranges, two explicit accesses at saved EA and EA+size, then commit load destinations/writeback in ISA order |
| `ldrSimd`, `strSimd`, `ldpSimd`, `stpSimd` | T/R | Same address and guard scheme as scalar memory, split 128-bit data into 64-bit halves for transfer and reassembly |
| `simdLd1r` | T/R | Guard and load one element, exact replication into vector destination, optional base update |
| `simdLdSt1Multi` | T/R | Guard span, ordered register-width memory chunks, pack/unpack vectors, optional base update |
| `fmovGprVec`, `fpDataProc1`, `fpDataProc2`, `fpDataProc3`, `fpImm`, `fpCondSelect` | T/R | Exact ISA FP or copy op on explicit inputs, vector/GPR result and FPSR as required |
| `fpCompare` | T/R | Exact ISA compare op producing NZCV and FPSR |
| `fpCondCompare`, `fpFixedConv` | T | Conditional compare or conversion with exact NZCV, FPSR and destination effects |
| `simdAcrossLanes`, `simdImmShift`, `simdInsDup`, `simdThreeDiff`, `simdThreeSame` | T/R | Exact lane ops with vector halves and any GPR inputs, explicit vector/GPR destinations and FPSR effects |
| `simdAddpScalar`, `simdDupScalar`, `simdExt`, `simdPermute`, `simdPmull`, `simdTbl`, `simdTwoRegMisc` | T | Exact lane ops with explicit inputs and vector outputs |
| extension `dot` | T/R | Exact lane op on old accumulator and vector source halves |

Scalar and SIMD load/store address forms are offset and unscaled offset
(EA = base + offset), pre-index (same EA and saved new base), post-index
(EA = old base, saved new base = base + offset), and register offset
(EA = base + extended and shifted index). Save address and writeback before
any aliasing destination changes. GPR loads apply writeback before destination
writes. Stores read source operands before writeback. SP alignment checks the
old SP for an SP base. Ordinary unaligned data addresses have their own ISA
behavior and do not imply an SP fault.

The concrete byte-map view needs a bridge for physical permissions and
Arm64.Memory cell metadata. Raw memory distinguishes absent cells from
present cells with zero bytes, and a store clears `lazyFree` while retaining
the other permission bits. Carrying that metadata in `aux` preserves
injectivity but current shared stores only update the byte map.
Additional shared work includes width-aware flags and sign/zero extension
for useful transfer precision. AArch64's existing pair permission checks
cover a contiguous combined range. The correspondence must account for
modular wrap before equating that range with split access events.
