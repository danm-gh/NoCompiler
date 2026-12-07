# Whole-program replacement

Design notes, derivations of the discharged hypotheses and the scans are in
[replacement-notes.md](../implementation/replacement-notes.md) (section numbers cited from code comments refer to it).

Replacement is a composition method, not a property. The property is equivalence or
refinement of two programs (`equiv prove ORIG.elf CAND --function FUNC`, at `program` or
`deployment` scope); replacement is how the checker establishes it when the programs differ in a
few functions: a region theorem for each replaced function, composed with the unchanged context.
This page specifies those theorems: a function of a linked program is replaced by new code, and
the whole program with the replacement refines the original. The theorem names below are the Lean names; every theorem is checked by the Lean kernel
with the standard axioms only.

## 1. What is replaced

- The **original** process runs image `WL`, built from `ORIG.elf`. The **candidate** process
  runs `WR`.
- `WR` equals `WL` except in one or more **replaced regions** `[START, END)` (layout-preserving
  replacement). The candidate code of a region has the same size as the region.
- The **zone** `Z` is the union of the replaced byte ranges. Outside `Z` both images hold the same
  bytes at the same addresses.
- Each region has one entry (`fnL.entry`) and a domain `D` (`regionDL`) on both sides.

Not in scope: candidates that move code, change program headers, or add code outside the region.

## 2. Behavioural relations (`Core/Refine.lean`)

```lean
def PartialRefine (obs) (l0 r0)   := ∀ r, Run stepR inR r0 r → ∃ l, Run stepL inL l0 l ∧ obs l r
def TermPres (l0 r0)              := Exec stepL inL ⊤ l0 → Exec stepR inR ⊤ r0
def TotalRefine (obs) (l0 r0)     := PartialRefine obs l0 r0 ∧ TermPres l0 r0
def CondTotalRefine (obs) (l0 r0) := Exec stepL inL ⊤ l0 → Exec stepR inR (fun r => ∃ l, Run stepL inL l0 l ∧ obs l r) r0
```

- `TotalRefine`: every finished run of the candidate is matched by a finished run of the
  original with related end states, and the candidate terminates when the original does.
- `CondTotalRefine` holds vacuously when the original diverges; public theorems that conclude
  `TotalRefine` state the original's termination as a hypothesis (`CondTotalRefine.totalRefine`).
- For a deterministic original that is total on the precondition, `TotalRefine` at every entry
  coincides with functional equivalence (`totalRefine_iff_funEquiv`).

`RelTests/ReplaceCore` checks the definitions on a toy machine: a diverging original against a
candidate returning 42 satisfies `CondTotalRefine` (`loop42_cond`) but not `TotalRefine`
(`loop42_not_total`); a wrong result, a non-terminating, a faulting, and a clobbering candidate are
each proved to violate it.

## 3. The region theorem

A region is accepted through one statement about its code, independent of the rest of the
program. On the RV64 machine with compressed instructions it is

```lean
RegionEqV cL cR D e P V   -- Rel/ReplaceMixedDead
```

From an entry state at `e` satisfying `P Z`, with the two states equal except for memory in `Z`:
the original's run inside `D` terminates, and each of its finished runs is matched by a run of the
candidate whose end state agrees on the observed registers `V` and on memory outside `Z`.

Sources of a region theorem:
- the checkers: `regionEqV_typed` (typed certificates of both sides plus the relational
  certificate; `P = sigPreRdV`, `V = outsV X`: the signature's results and `ra, sp, gp, tp,
  s0–s11`);
- a hand-written Lean proof of the same type (`--region-proof FUNC=Module.theorem`). The
  statement is generated; only its proof is user-supplied.

The abstract form used by the composition theorems is `RegionRefines` (`Core/RelComposition`):
`PartialEquiv` with both entries fixed, plus `TermPres`. Checker adapters produce it:
`regionRefines_of_typedZ` (RV64, `Rel/ReplaceAdapter`) and `Rel.Gen.regionRefines_of_gen`
(ISA-generic, instantiated for AArch64 in `Rel/ReplaceGenA64`).

## 4. Whole-program composition

`Core/RelComposition.lean` composes segments with an arbitrary invariant `Inv`:

- `RelSim stepL stepR inL inR Inv obs`: from related states, the domains agree; outside the
  domain `obs` holds; inside, a left segment in a sub-domain `DL` is matched by a right run
  re-establishing `Inv`. A segment is one shared instruction or a whole replaced region.
- `RelSim.totalRefine`: `RelSim` + determinism of the candidate + `Inv l0 r0` + the original's
  termination ⇒ `TotalRefine`. Coverage of every path is proved (`Run.N.split`), not assumed.

The RV64 process instance (`Rel/ReplaceMixed`, `Rel/ReplaceMixedDead`):
- `stepM E img`: a hardware step of `RV64Mixed`, or at `ecall` the answer of a system
  environment `E`. The theorem is quantified over every `E`.
- `step_congrM`: one step from equal fetches preserves equality outside `Z`.
- `refineM` / `prefixM` (all registers observed), `refineMR` / `prefixMR` (memory-reading
  candidates), `refineVE` (registers outside `V` may differ while dead, checked by the dead map
  `deadOk`), `refineWS` (`Replacement/Mixed/DeadStackScan`: in addition, the region's stack zone,
  `N` bytes below the entry `sp`, may differ until the original overwrites it, checked by the
  stack map `stackOk`).
- Several regions of one program: `refineMM` / `prefixMM` (`Rel/ReplaceMixedMulti`,
  [multi-region.md](../implementation/multi-region.md)).
- `prefix*` variants drop termination: every running prefix of the candidate is matched.

The generated **whole-program theorem** is `L4Gen.<NAME>.Main.l4_contracts`. Both processes start
from `LinuxRV64` initial states for the same input and coupled layout choices (`Linux.Coupled`),
and the conclusion is

```lean
ImageLoaded imgL s0L ∧ ImageLoaded imgR s0R ∧
  Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom) (InvV …) s0L s0R
```

i.e. both ELF files load, and the candidate process refines the original process (trace and exit
agree at the end) — **whole-program refinement proved under explicit assumptions** (§5).

## 5. Residual assumptions

Every hypothesis of `l4_contracts` is in one of these classes. Hypotheses that a check discharges
(region theorems, CFI scans, address-taken scan, dead map, `SameOutside`, code binding) never
appear in the public theorem.

| Class | Hypotheses | Meaning |
|---|---|---|
| input-precondition | `PreHyp` (H-pre, only for signatures that are not free) | the region's precondition holds at each reached entry |
| deployment | `Linux.Coupled`, equal `auxiliary` | both processes are launched from the same input with coupled layout choices |
| environment | `EnvRegs E linuxFoot linuxRegs` (or `EnvLocal`) | the kernel's answer to a system call depends only on its registers, the trace and the memory it reads |
| original-program-obligation | H-safe `FaultFreeS`, H-term `TermS`, H-miss-rest `MissRestM`, H-dyn `DynHyp`, `CallHyp`, `CallSpHyp`, `SysMissHyp`, H-sysdead `SysDeadHyp`, H-sp `SpHypM`; with a stack zone, H-retsp `RetSpHyp` and H-deadstack (`SysStackHyp`, `DeadStackReadHyp`, `DeadStackJumpHyp`) | properties of the original program's own run |
| candidate-obligation | `RdHyp` (H-rdz, memory-reading candidates) | the bytes the candidate may read miss `Z` |

The original-program obligations, in words:
- H-safe: the original never faults. H-term: the original terminates (absent from `prefix*`).
- H-dyn: an indirect jump or system call never enters the region except at its entry.
- `CallHyp`: dynamic entries into the region come from the listed call sites (supported by the
  address-taken scan `Addr`); `CallSpHyp`: `sp` is 16-aligned there.
- H-sp: the stack stays above the region's code. H-miss-rest: other loads never read the
  region's code as data. `SysMissHyp`: no system call reads the region's bytes.
  `SysDeadHyp`: no system call reads a register the dead map lets differ.
- With a stack zone (`nocompiler-rel l4 … --stack-zone N`): H-retsp: the region returns to a
  return site with `sp` restored. H-deadstack: no system call reads a byte of the zone the stack
  map still lets differ (`SysStackHyp`); at the pcs the map lists as exceptions, a read not
  through `sp` misses those bytes (`DeadStackReadHyp`, `Elf.stackXr`) and a `ret` or an
  `auipc ra; jalr ra` call lands where the map's window covers them (`DeadStackJumpHyp`,
  `Elf.stackXj`). Without exceptions the last two are discharged.

For a typed original, H-safe and H-term follow from its typed certificate
(`Rel/ReplaceSafe`); for an untyped original (e.g. one linked against glibc) they remain
obligations. The report lists each remaining hypothesis with its class and Lean statement.

## 6. CLI

    nocompiler equiv prove ORIG.elf CAND.s[:FN] --function FUNC [--name NAME] [--keep DIR]
    nocompiler equiv prove ORIG.elf CAND.s[:FN] --function 0xSTART:0xEND
    nocompiler equiv prove ORIG.elf C1.s,C2.s --function F1,F2 [--region-proof F=Module.theorem]
    nocompiler equiv prove ORIG.elf CAND.elf --function FUNC [--in-place]
    nocompiler equiv prove ORIG.elf CAND.elf --certificate MODULE
    nocompiler equiv export …        # the same modules, not built

Options and the report are in [reference/cli.md](../reference/cli.md#equivalence-scopes).

The ISA comes from the ELF. For one RV64 function the generator
(`crates/nocompiler-rel/src/l4gen.rs`, templates `l4gen/*.lean.in`):
- checks the file: ELF64 little-endian RISC-V `ET_EXEC`, no `PT_DYNAMIC`/`PT_INTERP`, no
  relocation section, one executable LOAD segment holding the region;
- disassembles the region and proves the pair with the relational checker, both sides linked at
  `START`;
- finds the call sites and prechecks the kernel scans before running Lean;
- writes `lean/L4Gen/NAME/{Region, RegionOk, Elf, Parsed, Cfi, Hyps, Addr, Main}.lean` and the
  patched candidate ELF, then builds them (`equiv export` stops before the build).

For use from Lean, `nocompiler export ORIG.elf:FUNC [CAND.s] -o OUT.lean [--namespace NS]` writes
one file of definitions whatever the checkers say: `NS.codeL` (the region's words), `NS.dom`, with a
candidate `NS.codeR`, the typed functions `NS.fnL`/`NS.fnR`, the certificate `NS.cert` when the
relational checker produced one, and `NS.region_obligation`; and the binding to the ELF file — a
first line `-- nocompiler-export: {…}` recording the files' sha256 and `theorem NS.binding : bindB
NS.imgL NS.codeL = true` over the file's bytes (read when OUT.lean elaborates, decoded by the
kernel). `nocompiler proof check OUT.lean --theorem NS.binding` re-checks both.

Without the CLI, the Lean command `def_binary NAME from "F.elf"` (or `… at ADDR size BYTES`;
`import NoCompiler.Rel.Replacement.Mixed.DefBinary`) gives the same binding for one RV64
function: `NAME.code`, `NAME.entry`, `NAME.dom`, the image `NAME.img`, and `theorem NAME.binding :
bindB NAME.img NAME.code = true`. For AArch64 the binding is the deployment one:
`NAME.parsed : Image.parse NAME.elfBytes = some NAME.image` and `NAME.binding : Image.rvBind
NAME.image ADDR NAME.code = true`. For ARMv7E-M (Thumb-2, ELF32) it is the same with
halfwords: `NAME.code : Armv7em.Code` and `NAME.binding : Image.thumbBind NAME.image ADDR
NAME.code = true` (a symbol's Thumb bit is dropped from the address). The kernel parses the whole
file, so keep the ELF small (a 130 KB firmware image exceeds 7 GB; the test files are under 1 KB).
The file is read when the command elaborates. The ELF reader,
the symbol lookup and `NAME.elfSha256` are untrusted; `binding` is the kernel check.

The JSON report has `status` (`proved`, `generated`, `not-established`, …), `scope`
(`region`, `program`, `deployment`), `property` (`equivalence`, `refinement`), `route`, and
`assumptions` (`{name, kind, statement}`). `generated` (`equiv export`) means no theorem was
checked. Exit status: 0 success, 1 not established,
3 invalid input, 4 unsupported, 5 resource limit, 6 tool error.

## 7. Supported cases and limits

| Input | Theorem | Status |
|---|---|---|
| RV64 static `ET_EXEC`, one function, typed candidate | `l4_contracts` (whole process) | `verified-l4` |
| RV64, several functions, optional hand region proofs | multi-region `l4_contracts` | `verified-l4` |
| AArch64 ELF pair with a certificate module | `RelCheck.deployed_l4` | `verified-l4` |
| Thumb-2 firmware pair | `RelCheck.deployed_l4` | `verified-l4` |
| two RV64 ELF files, `--in-place` | `RelCheck.deployed_equiv` | `verified-l2` |
| two assembly functions | region theorem only | `verified-replacement` |

Limits:
- Layout-preserving only; the candidate has the region's size.
- RV64 whole-program theorems need a static executable (no dynamic linking, no relocations).
- The strict CFI scan quantifies over every 2-aligned pc of the text; a function whose bytes,
  read from a halfword inside a 4-byte instruction, decode to a compressed jump into the region is
  rejected.
- Non-terminating programs: only the prefix (`prefix*`) form; trace refinement of infinite runs
  is not covered.
- F/D arithmetic, `fcsr` accesses and `fence` run as one deterministic but unspecified step
  (`unmodeledStep`), the same on both sides.
- A stack zone (`--stack-zone`) is followed only while `sp` moves by `addi sp, sp, imm`; an
  instruction writing `sp` otherwise, an unmodelled instruction, or a dynamic jump other than a
  `ret` or an `auipc ra` call met with zone bytes still different makes the generator give up.

**Person Detection** (`Person.L4FastFull.person_l4_fast_full`, requant replaced by the fast
candidate; benchmarks/optimization/person, library `PersonProof`) is a
whole-program refinement proved under explicit assumptions: the original-program obligations and
the environment assumption of §5, and the input precondition H-pre (requant's argument
ranges). A run of the original under qemu-riscv64 checked every one of
those hypotheses on that single run; that run is evidence that the hypotheses are not vacuous, not
a proof of them.
