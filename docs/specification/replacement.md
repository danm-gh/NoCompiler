# Whole-program replacement

Replacement is a composition method, not a property. The property is refinement (or equivalence) of two whole programs; replacement is how it is proved when the programs differ in a few functions: one theorem per replaced region, composed with the unchanged rest of the program. The command is `nocompiler equiv prove ORIG.elf CAND --function FUNC` ([cli.md](../reference/cli.md)); the start-up and ELF loading models it builds on are in [deployment.md](../deployment.md).

```mermaid
flowchart TD
  region["region theorem per replaced function (checkers or hand proof)"] --> sim["RelSim: segment-by-segment simulation"]
  scans["checks on the original image: CFI scan, entry checks, address-taken scan, dead and stack maps"] --> sim
  bind["ELF binding: candidate = original patched in the regions"] --> sim
  sim -->|RelSim.totalRefine| tr["TotalRefine of the two processes"]
  hyps["residual hypotheses: original-program obligations, environment, deployment, ..."] --> tr
```

## What is replaced

- The original process runs the image built from `ORIG.elf`; the candidate process runs an image that equals it except in one or more replaced regions `[START, END)`. Each region's new code has the region's size (layout-preserving replacement).
- The zone `Z` is the union of the replaced bytes. Outside `Z` both images hold the same bytes at the same addresses.
- Each region has one entry and a domain `D`, the same on both sides.

Not in scope: candidates that move code, change program headers, or add code outside the regions.

## Behavioural relations

```lean
def PartialRefine (obs) (l0 r0)   := ∀ r, Run stepR inR r0 r → ∃ l, Run stepL inL l0 l ∧ obs l r
def TermPres (l0 r0)              := Exec stepL inL ⊤ l0 → Exec stepR inR ⊤ r0
def TotalRefine (obs) (l0 r0)     := PartialRefine obs l0 r0 ∧ TermPres l0 r0
def CondTotalRefine (obs) (l0 r0) := Exec stepL inL ⊤ l0 → Exec stepR inR (fun r => ∃ l, Run stepL inL l0 l ∧ obs l r) r0
```

- `TotalRefine`: every finished run of the candidate is matched by a finished run of the original with related end states, and the candidate terminates (without faulting) whenever the original does.
- `CondTotalRefine` holds vacuously when the original diverges: a looping original and a candidate that returns 42 satisfy it, but not `TotalRefine`. Public theorems therefore conclude `TotalRefine` and state the original's termination as a hypothesis.
- For a deterministic original that is total on the precondition, `TotalRefine` at every entry coincides with functional equivalence (`totalRefine_iff_funEquiv`); `PartialEquiv.partialRefine` and `PartialEquiv.of_partialRefine` relate it to [equivalence](equivalence.md).
- The `prefix*` theorems drop termination: every running prefix of the candidate is matched by a reached state of the original with the same trace so far. They cover programs that never stop.

## The region theorem

A region is accepted through one statement about its code alone, independent of the rest of the program. On the RV64 machine with compressed instructions it is `RegionEqV cL cR D e P V`: from an entry state at `e` satisfying `P Z`, with the two states equal except for memory in `Z`, the original's run inside `D` terminates, and each of its finished runs is matched by a run of the candidate whose end state agrees on the observed registers `V` and on memory outside `Z`.

A region theorem comes from:

- the checkers: `regionEqV_typed` combines typed certificates of both sides with a relational certificate; `P` is the original's signature precondition plus "the candidate's readable bytes miss `Z`", and `V` is the signature's results and the callee-saved registers (`ra, sp, gp, tp, s0–s11`);
- a hand-written Lean proof of the same statement (`--region-proof FUNC=Module.theorem`). The statement is generated; only its proof is supplied. For straight-line regions `RegionHand.regionEq_straight` reduces it to computing both runs symbolically.

The ISA-independent form is `RegionRefines` (`PartialEquiv` with both entries fixed, plus `TermPres`). Checker adapters produce it: `regionRefines_of_typedZ` for RV64 and `Rel.Gen.regionRefines_of_gen` for every ISA on the generic relational checker, where each ISA supplies only the candidate's termination from its typed theorem.

## Composition

`RelSim stepL stepR inL inR Inv obs` is a simulation by segments under an arbitrary invariant `Inv`: from related states the domains agree; outside the domain `obs` holds; inside, a left segment in a sub-domain is matched by a right run that re-establishes `Inv`. A segment is either one shared instruction or a whole replaced region; a right segment may take zero steps. `RelSim.totalRefine`: `RelSim` + a deterministic candidate + `Inv l0 r0` + termination of the original ⇒ `TotalRefine`. Coverage of every path is a theorem (`Run.N.split` cuts every run at the first state leaving a segment), not an assumption, so region-to-region exits, shared helpers and unexpected exits are all covered.

The concrete invariant is agreement: the two states are equal except for memory in `Z` (and, where the checks allow it, some dead registers and dead stack bytes). One step of the same instruction from agreeing states gives agreeing states (`run_congr`, proved once for every ISA through the shared lowering of instructions to memory operations), provided the step reads no byte of `Z`.

For the RV64 process (`stepM E img`: a hardware step of the compressed-instruction machine, or at `ecall` the answer of a system environment `E`; every theorem is quantified over all `E`):

- `refineM`/`prefixM`: all registers observed; `refineMR`/`prefixMR`: the candidate may read memory.
- `refineVE`: registers outside `V` may differ while they are dead, checked by a dead map (`deadOk`: no instruction reads a register while the map lets it differ, and no system call keeps it).
- `refineWS`: in addition, the region's stack zone (bytes below the entry `sp`) may differ until the original overwrites them, checked by a stack map.
- `refineMM`/`prefixMM`: several regions. Each region contributes a segment certificate `Seg` (domain, entry, entry condition, matching property); the simulation never looks inside a region, so a region may come from the checkers or from a hand proof. Regions must be pairwise equal or disjoint; a run of one region may end at another's entry. The multi-region core is ISA-generic (`MixedMach`) and instantiated for RV64, AArch64 and Thumb-2.

F/D arithmetic, `fcsr` accesses and `fence` run as one deterministic but unspecified step (`unmodeledStep`), the same on both sides, so the theorems hold for every such step.

## The whole-program theorem

The generated theorem `L4Gen.<NAME>.Main.l4_contracts` (also `wholeProgramRefinement`) starts both processes from Linux initial states for the same input with coupled layout choices (`Linux.Coupled`) and concludes

```lean
ImageLoaded imgL s0L ∧ ImageLoaded imgR s0R ∧
  Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom) (InvV …) s0L s0R
```

that is, both ELF files load and the candidate process refines the original process (same trace and exit status at the end).

## Discharged and residual hypotheses

Termination and safety of the original are split: `Exec step inD ⊤ s0 ↔ FaultFreeS ∧ TermS` (`exec_iff_safe_term`). For a typed original both follow from its typed certificate; for an untyped one (e.g. linked against glibc) they stay hypotheses.

Discharged in Lean, so they never appear in the public theorem: the region theorems, the binding of the region words to the ELF bytes and `SameOutside`. The whole-binary image scans are Boolean checks over the ELF bytes: the strict CFI scan (every 2-aligned pc outside a region has no static successor inside it, which with H-dyn gives "regions are entered only at their entry", `cfiHyp_of_scan`); the region checks (region words keep `ra` and `sp`, return only by `ret`, make no `ecall`; the region's exits and return sites keep the observed registers); the call sites; the dead and stack maps; and the address-taken scan (no data word, relocation or immediate pair computes a region's entry except the listed call sites), which supports H-call. By default the Rust tool runs these scans and the theorem keeps them as hypotheses `hscan_*` of kind `checked-by-tool`: they trust the tool, like a checker-accepted verdict. With `--kernel-scans` they are also generated as Lean modules and decided in Lean, and the theorem is instantiated without them. Checks run in the configured proof mode ([trust.md](../trust.md)).

Every remaining hypothesis is reported with its Lean statement and one of six kinds:

| Kind | Hypotheses | Meaning |
|---|---|---|
| `input-precondition` | entry states, return address, the signature precondition (deployment routes) | what the caller of the code guarantees |
| `deployment` | `Linux.Coupled`, equal auxiliary vector; for deployment routes, mapped memory and code protection | how the two processes are launched and loaded |
| `environment` | `EnvRegs E linuxFoot linuxRegs` (implies `EnvLocal`) | the kernel's answer to a system call depends only on its argument registers, the trace and the memory the call reads |
| `original-program-obligation` | H-safe `FaultFreeS`, H-term `TermS`, H-dyn `DynHyp`, H-call `CallHyp`, H-callsp `CallSpHyp`, H-pre `PreHyp`, H-sp `SpHypM`, H-miss-rest `MissRestM`, H-sysmiss `SysMissHyp`, H-sysdead `SysDeadHyp`; with a stack zone also `RetSpHyp`, `SysStackHyp`, `DeadStackReadHyp`, `DeadStackJumpHyp` | properties of the original program's own run |
| `candidate-obligation` | H-rdz `RdHyp`; a missing hand region proof | properties of the candidate not proved here |
| `checked-by-tool` | `hscan_cfi`, `hscan_reg`, `hscan_calls`, `hscan_nosys`, and with dead or stack maps `hscan_exits`, `hscan_ret`, `hscan_dead`, `hscan_deadx`, `hscan_stack` | image scans the Rust tool checked; re-checked in Lean with `--kernel-scans` |

The original-program obligations in words:

- H-safe: the original never faults. H-term: it terminates (absent from `prefix*`).
- H-dyn: an indirect jump or system call never enters a region except at its entry. H-call: dynamic entries come from the listed call sites. H-callsp: `sp` is 16-aligned there.
- H-pre: the region's precondition holds at every entry the original reaches (discharged for a signature without facts, capabilities or stack).
- H-sp: the stack stays above the replaced code. H-miss-rest: other loads never read the replaced code as data. H-sysmiss: no system call reads the replaced bytes. H-sysdead: no system call reads a register the dead map lets differ.
- With a stack zone: the region returns to a return site with `sp` restored, and no system call, non-`sp` read or jump observes a stack byte the map still lets differ.

H-rdz says the bytes the candidate may read miss `Z`; it is discharged when the candidate reads no memory.

## Supported cases

| Input | Theorem | Status |
|---|---|---|
| RV64 static `ET_EXEC`, one or several functions, typed candidates, optional hand region proofs | `l4_contracts` (whole process) | `verified-l4` |
| AArch64 ELF pair with a certificate module | `RelCheck.deployed_l4` | `verified-l4` |
| Thumb-2 firmware pair | `RelCheck.deployed_l4` | `verified-l4` |
| two RV64 ELF files, `--in-place` | `RelCheck.deployed_equiv` | `verified-l2` |
| two assembly functions | region theorem only | `verified-replacement` |

```
nocompiler equiv prove ORIG.elf CAND.s[:FN] --function FUNC [--name NAME] [--keep DIR]
nocompiler equiv prove ORIG.elf CAND.s[:FN] --function 0xSTART:0xEND
nocompiler equiv prove ORIG.elf C1.s,C2.s --function F1,F2 [--region-proof F1=Module.theorem]
nocompiler equiv prove ORIG.elf CAND.elf --function FUNC [--in-place]
nocompiler equiv prove ORIG.elf CAND.elf --certificate MODULE
nocompiler equiv export …        # the same modules, not built: no theorem
```

The report's `scope` (`region`, `program`, `deployment`), `property` (`equivalence`, `refinement`) and `assumptions` (`{name, kind, statement}`) say what was proved under what.

Limits:

- Layout-preserving only; the candidate has the region's size.
- RV64 whole-program theorems need a static executable without dynamic linking or relocation sections.
- The strict CFI scan reads every 2-aligned pc, including the middle of 4-byte instructions; a function whose bytes there decode to a compressed jump into the region is rejected.
- Trace refinement of infinite runs is not covered; only the prefix form.
- A stack zone is followed only while `sp` moves by `addi sp, sp, imm`; otherwise the generator gives up.

## Binding an ELF function from Lean

`nocompiler export ORIG.elf:FUNC [CAND.s] -o OUT.lean [--namespace NS]` writes the region's words, domain, typed functions, the relational certificate if any, the region obligation, and `theorem NS.binding : bindB NS.imgL NS.codeL = true` over the file's bytes; `nocompiler proof check OUT.lean --theorem NS.binding` re-checks it. In Lean, `def_binary NAME from "F.elf"` gives the same binding for one function (RV64 `bindB`; AArch64 `Image.rvBind`; Thumb-2 `Image.thumbBind` over halfwords). The ELF reader, the symbol lookup and the recorded hash are untrusted; only the binding theorem counts. Lean parses the whole file, so keep it small.

## Evidence for residual hypotheses

Residual hypotheses are not proved, but they can be tested: for the Person Detection benchmark (`Person.L4FastFull.person_l4_fast_full`), a run of the original under qemu-riscv64 checked every original-program obligation on that run. That shows the hypotheses are not vacuous; it is not a proof of them.
