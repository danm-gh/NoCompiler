# F1: audit of the equivalence (rel) checker

Plan v4, stream P1-F, milestone F1. State of `main` at `1717c3ae` (2026-12-06). No code changes.
This document records what the relational checker proves, how, on which instructions, with
which limits, and on which existing corpora. It is the baseline for the F2 corpus and the F3
measurements. Paths are relative to the repository root; `Rel/…` means `lean/NoCompiler/Rel/…`,
`A64/Rel/…` means `lean/NoCompiler/A64/Rel/…`, `rel/src/…` means `crates/nocompiler-rel/src/…`.

Sources read: `docs/paper/nocompiler-equivalence-paper.tex` (pinned to `a5e2f9b`),
`docs/specification/equivalence.md`, `docs/implementation/isa/armv7em.md`, the Lean checkers and soundness theorems
(`Rel/*`, `Rel/Gen/*`, `A64/Rel/*`, `Armv7em/Rel/*`), the Rust crate `crates/nocompiler-rel`,
and its test scripts. "Read" means stated in code or docs; "inferred" marks a conclusion drawn
from reading code.

Contents: 1 summary · 2 statements · 3 checkers and routes · 4 instructions per ISA ·
5 theories · 6 loops · 7 inference · 8 calls · 9 solvers · 10 certificates and trust ·
11 limits · 12 corpora and numbers · 13 related work · 14 inputs to F2/F3.

## 1. Summary

- **What is proved.** Partial equivalence of two functions' machine code (`PartialEquiv`):
  if both runs from one entry state finish, they agree on pc, exit status, trace (RV64),
  chosen result registers, callee-saved registers (AArch64, ARMv7E-M only) and memory outside a
  dead stack zone. Termination and safety come from the unary type checker (`equiv_of_typed*`,
  `equiv_of_sig*`), only for typed leaf functions.
- **Four trusted checkers**, each a Boolean function proved to imply `PartialEquiv`:
  the path checker with cut certificates (loops), two shared-graph (DAG) checkers for
  straight-line code, and path-pair enumeration with `bv_decide` (`--bv`, RV64, loop-free,
  no memory). AArch64 and ARMv7E-M use a generic path checker `Rel.Gen`; RV64 still has its own
  copy (moving it onto Gen is milestone M8).
- **Untrusted parts**: certificate inference (Rust on RV64, Lean on AArch64), the Rust checker
  `equiv check` with SMT sweeping (z3 and Bitwuzla raced), cvc5 in Lean inference, lemma
  matching. The Rust checker is not used by `prove` or `verify` at all.
- **Trust mode.** The default `equiv prove` proof is `native_decide`, i.e. `Lean.ofReduceBool`
  (trusts the Lean compiler). Only `--kernel` and `nocompiler verify` meet the v4 soundness bar
  (standard axioms only). DagN (rewrite lemmas) and `--bv` cannot run in kernel mode, and
  `bv_decide` itself uses `ofReduceBool`. So every Fiat-Crypto pre-shift theorem, every TFLM
  `bv_equiv` theorem and every paper result ("all other results use native evaluation", paper
  §4) is below the current bar.
- **Main capability limits** (details in §11): no calls out of the region, no system calls, no
  indirect jumps; loops only at visit ratios 1:1, 2:1, 1:2 with affine invariants, and both sides
  must have the same number of loops (one-sided loops are expressible in the checker but never
  inferred); unrolled loop + remainder loop not expressible; vector registers and flags are not
  carried across cuts; a wide load is not related to the narrow loads it replaces; AArch64
  `crc32`, `clz`/`rev`/`rbit`, `ld2`–`ld4`, `tbl` are rejected; no Rust checker for loops
  or for AArch64.
- **Corpora.** About 160 checked cases in scripts, all clang-generated or hand/LLM-written;
  no GCC, no musl or Rust-crate functions, no RV64 compiler-pair suite in the repository (the
  paper's 42-pair C suite, ESP-DSP and libfixmath `sadd`/`lerp16` pairs are not in the tree).
  Rerun today (§12.2): Rust-only suites 46/46 (one load-dependent solver timeout in a first run);
  AArch64 Lean suites 101/101 native, 98/99 kernel (one kernel timeout at 300 s); CI suites 17/17
  and 18/18.

## 2. Statements

### 2.1 RV64 (`Rel/Spec.lean`)

```lean
inductive Run (c : Code) (D : Dom) : State → State → Prop      -- Spec.lean:28
  | done {s} : Final D s → Run c D s s
  | step {s s₁ s'} : D.mem s.pc → Step c Perm.top s s₁ → Run c D s₁ s' → Run c D s s'

def Obs.Eq (o : Obs) (s0 sL sR : State) : Prop :=              -- Spec.lean:40
  sL.pc = sR.pc ∧ sL.exit = sR.exit ∧ sL.trace = sR.trace ∧
  (∀ r ∈ o.outs, sL.reg r = sR.reg r) ∧
  (∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x → sL.mem x = sR.mem x)

def PartialEquiv cL DL eL cR DR eR (pre : State → Prop) (o : Obs) : Prop :=   -- Spec.lean:55
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR
```

- Both sides start in one state (same registers, same memory); only the pc differs.
  `RelEntry`: live, return address 4-aligned and outside both domains.
- `Run` uses `Perm.top`: memory safety is not part of the statement. A stuck or diverging run
  has no `Run`, so `PartialEquiv` says nothing about it (inferred from the definition).
- Callee-saved registers are not observed on RV64; the total theorems cover them through each
  side's `Done`.
- `ObsFrom` (`Rel/Sound.lean:597`) is the weaker form for a right entry memory that differs in an
  entry zone below sp (`Cert.entryZone`, #91): memory is compared only where the two entry
  memories agree.

### 2.2 AArch64 (`A64/Rel/Spec.lean`) and ARMv7E-M (`Armv7em/Rel/Spec.lean`)

- A64 `Obs.Eq` (Spec.lean:44-47): pc, status, `outs ++ [x19..x29, sp]`, memory outside the zone.
  **Not observed**: NZCV, FPSR, all vector registers (including the result register v0/d0 and
  the callee-saved low halves of v8–v15). The total theorems recover v8–v15 through each side's
  `Preserved`; `check_sound` alone gives nothing about vector registers. The comment at
  Spec.lean:19-20 ("no instruction of the profile writes them") is stale since NEON/FP entered
  the symbolic step; `examples/rel/a64/neon/fp.c` works around it by storing results to memory.
- ARMv7E-M `Obs.Eq`: pc, halted, ITSTATE = 0, `outs ++ [r4..r11, sp]`, memory outside the zone.
  APSR (N, Z, C, V, Q, GE) is not observed. `RelEntry` adds Thumb bit, no EXC_RETURN, and
  `zone ≤ sp`. `obsOf` silently drops `outs` ≥ 15.

### 2.3 Public theorems and their hypotheses

Categories follow plan v4 §1 rule 6: IC = public input contract, ENV = environment
assumption, CHK = discharged by running a checker, RS = restatement/plumbing.

| Theorem | Where | Hypotheses (category) | Conclusion |
|---|---|---|---|
| `checkWith_soundZ` (RV64) | `Rel/Main.lean:220` | `DecSound dec` (CHK), `checkWith … = true` (CHK), `RelEntry` (ENV), `X.Pre s` (**certificate field**), `X.UniFrom` (unary facts at cuts, assumed), `ZoneEntry` (ENV) | `ObsFrom` |
| `check_sound` / `checkV_soundU` / `checkV_soundZ` | `Rel/Main.lean:297-337` | check true; `checkV` also `TableOk` (CHK, one `decide +kernel` per entry); `check_sound` adds `X.noUni` | `PartialEquiv … X.Pre X.obs` |
| `equiv_of_typed` / `_left` / `_leftZ` | `Rel/Point.lean:381,401,493` | both `Fn.check` (CHK), `callees = []` (**leaf only**), not partial, `sigPreOk2` (CHK), `uniOkWith` (CHK), `sigWeaker` (left), `memFree` (leftZ), `Entry` (ENV), `sig.Pre` (IC) | runs exist, both `Done`, `Obs.Eq` |
| `verified_replacement` | generated, `rel/src/prove.rs:2056-2094` | `Entry DL eL s`, `fnL.sig.Pre` only; derives `DR.sub DL`, `sigWeaker`, contract equality; observation pinned to `a0 ++ sig.outRegs`, zone = `sig.stack` | kernel only |
| `dag_sound` | `Rel/DagSound.lean:654` | `dagCheck = true` (CHK) | `PartialEquiv … (RegionsOk C.regions)` |
| `dag_equiv_of_typed` | `Rel/DagSig.lean:356` | adds `sigRegionsOk` (CHK), typed leaves | total |
| `dagN_sound` | `Rel/DagNRun.lean:586` | **`∀ r ∈ C.rules, r.Valid`** (each rewrite lemma; proved per rule by a Lean proof, `bv_decide` or `omega`), `dagCheckN = true` | `PartialEquiv … (RegionsOk ∧ InputsOk)` |
| `bv_equiv` | `Rel/BvEquiv.lean:131` | `exploreOut` both sides (CHK, native), **`PairsAgree pre SL SR`** (one `bv_decide` goal per path pair) | `PartialEquiv … pre (outs, zone 0)` |
| A64 `check_sound` | `A64/Rel/Main.lean:152` | check true only | `PartialEquiv` |
| A64 `equiv_of_sig` / `_left` | `A64/Rel/SigPre.lean:215,331` | `Meets` both (CHK), `sigPreOk2` (CHK), `Entry`, `Mapped`, `Protected` (ENV), `sig.pre` (IC); `_hout : outsOk` is **unused in the proof** (it only shapes what the conclusion means) | total |
| A64 `dagA_sound` | `A64/Rel/DagRun.lean:366` | `dagCheckA = true` | `PartialEquiv … RegionsOk`; no signature lift for A64 |
| Gen `checkWith_sound` | `Rel/Gen/Sound.lean:770` | ISA obligation `Sym M I`, `DecSound`, check, entry facts, `X.Pre` | `Final` |
| Armv7em `check_sound`, `equiv_of_meets` | `Armv7em/Rel/Main.lean:187,229` | as A64; no `equiv_of_sig` analogue | partial / total |

Points for the statement audit (B's file) and for F3 records:

1. **Untyped partial theorems carry an untrusted precondition.** `X.Pre` is a certificate field.
   For untyped RV64 pairs, Rust inference adds buffer facts found by sampling (extents ≤ 64 KiB,
   disjointness of written buffers, `rel/src/infer.rs:272-327`); they become the theorem's
   precondition. The theorem is still true, but a reader must check the precondition. F3 must
   record the precondition of every accepted pair and where it came from.
2. **The observation comes from CLI flags** (`--outs`, default `a0`; `--zone`, default the larger
   signature stack). A wrong `--outs ''` or a large `--zone` weakens the conclusion silently.
   Only `verified_replacement` pins it to the signature. AArch64 typed pairs add signature
   outputs to `outs`; RV64 does so on the typed path (`prove.rs:2695-2700`).
3. **Rewrite-lemma validity and `PairsAgree`** are discharged by `bv_decide`/`omega`/user Lean
   proofs; with an unproved lemma the result is `accept (checker)` with `sorry` slots and no
   theorem.
4. **Total theorems are leaf-only** (`callees = []`).

## 3. Checkers and routes (`nocompiler equiv prove`, `rel/src/prove.rs`)

| Route | Selected when | Trusted checker | Theorem | Kernel mode |
|---|---|---|---|---|
| verify | `nocompiler verify` | path checker | `RelCheck.verified_replacement` | always |
| A64 DAG | A64, untyped, no `--cert`, not `--no-dag` | `A64/Rel/Dag*` | `dagA_sound` (partial) | yes |
| A64 path | otherwise on A64 | `Rel.Gen` + `A64.Rel` step | `check_sound`, `equiv_of_sig(_left)` | yes |
| RV64 `--bv` | flag | `BvEquiv` | `bv_equiv` | **no** (`prove.rs:1656`) |
| RV64 DAG | straight-line both sides (no branch/`jal`/`jalr` but `ret`), no `--cert`, no entry zone | `Rel/Dag*` | `dag_sound`, `dag_equiv_of_typed` | yes |
| RV64 DagN | DAG with `--lemmas` or normal forms needed | `Rel/DagN*` | `dagN_sound` | **no** (`prove.rs:1366`) |
| RV64 path | otherwise | `Rel/Check` | `check_sound*`, `equiv_of_typed*` | yes |

There is no instruction-count threshold for the DAG route (the doc's "above 64 instructions"
is not in the code); the Refine block split is chosen in Lean when the two sides have six or
more conditional branches (`Rel/InferTyped.lean:112`) or a segment has more than 8 product paths
(`Rel/Refine.lean:297`).

Status values (`rel/src/cli.rs:842-874`): `proved` (a theorem; `mode` native or kernel),
`checker-accepted` (no theorem: stage-1 `#eval` of the Lean checker, or DagN with an unproved
lemma, or the Rust `equiv check`), `unknown`, `invalid-input`, `resource-limit`, `tool-error`.
F3 must count only `proved` with `mode: kernel` as meeting the bar, and report native and
`checker-accepted` separately.

## 4. Supported instructions per ISA

### 4.1 RV64 (RV64IM + Zba + Zbb, no C)

| | Path checker | DAG / DagN | `--bv` | Rust `check` |
|---|---|---|---|---|
| integer ALU, M, Zba, Zbb (incl. W forms, `clz`/`ctz`/`cpop`/`rev8`/`orc.b` as congruent atoms) | yes | yes | yes | yes |
| loads / stores (all widths) | yes | yes (load hits only a same-address, 8-byte store) | **no** (no `ld`/`st` terms) | yes |
| conditional branches | yes (fork) | **no** | yes | yes (fork + merge into `ite`) |
| `jal` in region / `jal ra` into region | yes / inline | no | yes | in function only |
| `jalr` | constant target or entry `ra` | return only | as path | return only |
| loops | cuts | no | no (fuel) | **no** (revisited pc = stuck) |
| `ecall`, calls out of region, other indirect jumps | rejected | rejected | rejected | stuck |
| C extension, F/D, A, V, CSR, FENCE | not decoded (`isa/rv64/NoCompiler/Isa.lean`) | | | |

`Rel/RV64Mixed*` decodes a subset of RVC and FP moves but is not connected to any relational
checker (used by deployment and composition lemmas only).

### 4.2 AArch64 (`A64/Rel/Exec.lean` `step1`, 595-766)

Covered: `adr/adrp`; add/sub imm/shifted/extended (+S); logical imm/shifted (+S); `movz/movn/movk`;
bitfield (UBFM/BFM, SBFM `asr` and `sxt*`); `csel/csinc/csinv/csneg`; `ccmp/ccmn`; `adc/sbc(s)`;
64-bit `extr`; `udiv/sdiv`, variable shifts; `madd/msub/smaddl/umaddl/smulh/umulh`; `ldr/str`
all widths and addressing modes, `ldp/stp` (`ldpsw`); `b`, `b.cond`, `cbz/cbnz`, `tbz/tbnz`,
`ret`/`br x30`; `bl` into the image (inlined), `blr` to a literal.
Flags N, Z, C, V plus derived LT, HI, GT are conditions; `adds/cmn` know V only for small
constants; reading an unknown flag rejects the pair.
NEON: d/q loads and stores, `ld1/st1` multiple, `ld1r`; bitwise, `add/sub/mul/mla/mls`; widening
`saddl/smull/smlal…` and unsigned forms; `addv`, `saddlv/uaddlv`; `dup`, `ins`, `umov`, `smov`;
`shl`, `ushr`, `sshr`, `ushll/sshll`; one `movi` form; `fmov`; `SDOT/UDOT`.
FP (scalar s/d): arithmetic, `fmadd` family, `fabs/fneg/fsqrt/fcvt`, `fcmp/fcmpe`, `fcsel`,
int conversions, as uninterpreted functions of operand bits (FPCR 0).

Rejected (stuck): **`crc32*`** (no case in `step1`; the `Crc/` library from #90 is used by
`TypedTests/CrcAudit` only); one-operand ops `clz/cls/rbit/rev*` (the doc says only the DAG lacks
them; the path checker lacks them too); 32-bit `extr`; SBFM other than `asr`/`sxt*`; `svc`,
system, barriers; `ldr` literal; `ldnp/stnp`; exclusives and atomics; `ld2`–`ld4`, single-lane
`ld1/st1`, `tbl`, permutes, `ext`, two-reg-misc, pairwise, saturating, rounding, narrowing,
`pmull`, crypto; `fccmp`, fixed-point conversions, half precision, vector FP; `blr`/`br` to a
non-literal.
A64 DAG: straight-line, only the carry flag, no SIMD/FP/`dataProc1`/`crc32`; stores only 64-bit
and byte.

### 4.3 ARMv7E-M (Thumb-2; Lean only)

Covered: `mov/movt/mvn`, `adr`, add/sub/rsb, cmp/cmn/tst, logical, immediate shifts,
`mul/mla/mls`, all `ldr/str` forms, `ldrLit`, `ldrd/strd`, push/pop, `ldm/stm`, `b`, `b.cond`,
`cbz`, `bx`, IT blocks (forked). Rejected: `adc/sbc` reg, register shifts, extends, bitfield,
saturating, `clz`, `rev`, long multiplies, division, **`bl`/`blx`** (no inline calls, unlike A64),
DSP multiplies, parallel add/sub. No Rust route, no `equiv_of_sig`.

## 5. Theories

- **Terms** (`Rel/Term.lean:83-113`): entry/cut variables, segment-start registers `hv`,
  literals, register ops, shifts, loads from a memory term, stores into one, uninterpreted
  `uf` (A64 FP), conditions, `ite`, memory variables.
- **Normalisation** (`Rel/Norm.lean`, proofs `NormSound.lean`): linear forms mod 2^64 over sorted
  atoms (add, sub, constant multiples, `slli`, `shNadd`); congruence for all other ops;
  `min/max` to `ite`; comparisons to conditions; 32-bit ops as `sext32` of the 64-bit form; loads
  through stores at a constant distance (full containment becomes an extract).
- **Decision** (`Rel/Arith.lean:302-316`, `DecSound`): path lookup; equalities by Gaussian
  elimination over Z/2^64 with a re-checked span certificate; Presburger refutation over atoms in
  [0, 2^64) with `sext32` and low-mask (k ≤ 32) side constraints, decided by Fourier–Motzkin
  with cutting-plane certificates (`Typed/Search.lean`) recorded beforehand and re-checked
  (`withTable`, `refutesV`). Nonlinear atoms are opaque; unknown literals give no constraint.
  `eqUnder` adds `ite` case splits to depth 4.
- **Memory**: byte-addressed. Path checker: one store chain per side over a common `mvar`;
  memory equality byte by byte over both sides' stored addresses, except the stack zone (constant
  offset from the entry sp). Symbolic-distance store/load separation is resolved when the path
  proves non-overlap (`resolveP`/`disjP`, Check.lean:298-307; the doc still says it is
  rejected). No region model: aliasing facts must come from entry facts (signature separation
  `sigSeps`, capability facts `uniCands`) or the path. Stack slots at cuts relate `-O0` frames to
  registers. DAG: per-side store lists; a load reads only a same-address, same-width store or
  skips a provably missed one, else the check fails; stores outside the zone must be identical
  lists in the same order (inferred: reordered stores are rejected).
- **Bit-vectors**: only in `--bv` (`bv_decide` per path pair, after rewriting shifts by
  `y mod 64`) and in rewrite-lemma proofs.
- **Bit-split arithmetic** (DagN): overflow atoms `ovf` (carries as telescoping sums), column
  split for `>> k` and `mod 2^k`, low-part folds, disjoint `or` as `+`, bound folds; every table
  entry carries a checked bound. What the normal forms cannot reach enters as rewrite lemmas.
- **Vector lanes** (A64): 17 slots per register, lanes of 8/16/32/64 bits recombined to the
  arrangement read.
- **FP** (A64): uninterpreted functions; equal operations on equal operands only (no
  reassociation, contraction or swaps). FPSR not modelled.

## 6. Loops

- **Cuts** (`Rel/Check.lean:22-65`): a pc pair, visit counts `kL`, `kR` (default 1), cut
  variables, a term per register of each side over entry and cut variables, stack slots,
  relational facts, memory naming, unary facts `uniL/uniR` (justified by the type checker), and
  one-sided flags `stepL/stepR` (one side waits) and `retL` (left has returned).
- **Checking**: every left path from the entry or a cut to a return or cut, then every right path
  under its conditions; paired ends must both return with equal observations or reach one cut
  and establish its invariant. Soundness by strong induction on `nL + nR`.
- **Ratios**: inference tries 1:1, 2:1, 1:2 only (RV64 Rust `infer.rs:901`, Lean
  `Infer.lean:470`, A64 `Infer.lean:~281`).
- **One-sided steps** are supported by the checker and the soundness proof, but no inference
  proposes them for loops; Refine uses them only for block-level nodes inside segments. A
  certificate written by hand or by a rewriter can use them (not exercised by any test found).
- **Different loop structures**: Rust inference returns no candidate when loop counts differ
  (`infer.rs:816-821`); Lean inference zips the loop lists by position (unequal counts silently
  truncated). AArch64 Rust inference reports `different_loop_structures`.
- **Not expressible** (doc): an unrolled loop with a remainder loop; a loop whose vector
  accumulator or flags cross a cut (cuts carry only general registers and slots).
- **Path explosion**: segments enumerate all paths (product of both sides); `Cert.fuel` 4096
  per path, Gen `pathCap` 4096 path ends. Mitigation: Refine block-level certificates.
- `exec_of_loop` (`Rel/Compose.lean:170`) is a separate lemma for hand-structured paired-loop
  proofs (can relate vector lanes); it is not used by the checker.

## 7. Invariant inference (untrusted)

| | RV64 Rust (default) | RV64/A64 Lean (`Infer.lean`, A64 default) | A64 Rust (`--infer rust`) |
|---|---|---|---|
| sampling | 48 runs, fixed seed, emulator RV64IM+Zba+Zbb, fuel 200 000 | symbolic arrivals, 3 rounds, ≤ 24 samples | lifted IR, ≤ 256 insns/function, fuel 1024, leaf only, no vector regs |
| cut points | loop heads + body block leaders; loop-free: a cut every 48 instructions | loop heads + block leaders, ≤ 32 choices | as RV64 |
| invariants | affine over Z/2^64 of entry regs and earlier vars (2-adic elimination), coefficients ≤ 2^20; stack slots | affine (`solveMod`), constants | as RV64 |
| facts | `≠ 0`, `≤u`, `<u` true in all samples; buffer facts (untyped) | `≠ 0`, unsigned orders; Houdini ≤ 8 rounds via cvc5 (`REL_SMT`) | |
| output | ≤ 6 candidates; Lean `pickCert` prunes (Houdini) and takes the first accepted | ≤ 24 tries; `minimize`; refutation table | failure codes (6) |

Sampled discrepancies are reported as diagnostics (`# differs on …`); AArch64 Rust inference
drops mismatched samples silently. Inference failure and checker rejection are reported through
the same `unknown` status with different `why` texts; F3 needs the stage separated.

## 8. Calls

- Path checker: calls into the region are inlined (RV64 `jal ra`, A64 `bl`); calls out of the
  region, `ecall`/`svc`, and indirect calls are rejected. ARMv7E-M rejects `bl`.
- No relational callee contracts yet (P1-D 4 / A's milestone). `Core.CallProof`,
  `reach_of_call`, `CallEntry`, `FactTransfer` are unary or composition lemmas, not used by the
  checker.
- Typed total theorems require leaf functions.

## 9. Solver use

- Trusted path: no SMT solver. Lean decides by normalisation, linear algebra and recorded
  Presburger certificates; `bv_decide` (SAT + LRAT checked by native evaluation) for `--bv` and
  lemmas.
- Rust `equiv check` (`rel/src/check.rs`, RV64 only): hash-consed linear forms with carry atoms,
  branches merged into `ite`; 48 random samples (any mismatch = immediate "not equal" with the
  sample); then SAT sweeping: candidate pairs by signature, QF_UFBV queries on the differing cone
  (products as 128-bit uninterpreted functions), timeout 2 s doubling to `REL_SMT_MAX` 16 s, final
  frontier queries 8 s.
- Solvers (`rel/src/smt.rs`): z3 (`REL_Z3_BIN` or PATH) and Bitwuzla (`REL_BITWUZLA` or PATH)
  raced, first definite answer wins. `REL_Z3` still exists and overrides the race
  (`smt.rs:11,39`).
- Lemma files: each lemma is first checked by the SMT race (filter only).
- Lean inference: cvc5 (`Rel/Smt.lean`, `implemented_by`) for Houdini; inference only.
- **Verdict ambiguity**: the Rust checker prints `not shown equal` both for a sampled
  counterexample and for solver timeouts. See §12.2: the result depends on machine load.

## 10. Certificates and trust

- Format: `rel/src/relcert.rs` text notation (`cut`, `k`, `vars`, register terms, `free`,
  `fact`, `slot`, `uni`, `pre`, `outs`, `zone`, `entry-zone`, `flags`, `carry`), converted to a
  Lean `Cert`. `equiv cert to-text|to-lean|explain`.
- Production: Rust or Lean inference, `--cert FILE`, or a rewriter. Lean stage 1 (`#eval`)
  searches and records refutation certificates; stage 2 states the theorem.
- Native mode (default): `check … = true := by native_decide`; axioms include
  `Lean.ofReduceBool`. Kernel mode (`--kernel`): each table entry is a separate
  `decide +kernel` theorem, then `checkV … := by decide +kernel`. The JSON lists the axioms;
  kernel acceptance requires exactly propext, Classical.choice, Quot.sound.
- Kernel mode costs: the paper reports ESP-DSP `split8` partial 40.7 s kernel vs 25–28 s native,
  kernel total proof out of 8 GB; the doc warns A64 kernel proofs can exceed 12 GB.
- `implemented_by` appears only in inference (`refutesSMT`, `refutations`, `tableUse`); the
  checked functions do not reach them (inferred from the call graph).
- No `sorry` or `axiom` in `Rel`, `Rel/Gen`, `A64/Rel`, `Armv7em/Rel`, `Crc`.

## 11. Known limits

From docs and code (value and location where hard-coded):

| Limit | Value / location |
|---|---|
| calls out of the region, syscalls, indirect jumps | rejected (all ISAs) |
| loop ratios | 1:1, 2:1, 1:2 (inference); others need a certificate |
| loop counts must match | Rust `infer.rs:816`; Lean zips by position |
| one-sided loops | checker yes, inference no |
| unrolled + remainder | not expressible (doc) |
| invariants | affine in registers and slots; facts `≠0`, unsigned order |
| `-O0` loops reading an array between their own stack stores | rejected (doc) |
| wide load vs narrow loads | not related (paper: ESP-DSP packed variant) |
| DAG memory | same-address same-width hits; identical store order outside the zone |
| `--bv` | RV64, loop-free, no loads/stores, native only |
| DagN | native only |
| Rust checker | RV64 only, no loops, step budget 200 000 |
| vector registers / flags across cuts | not carried |
| AArch64 rejected | `crc32`, `clz/rev/rbit`, 32-bit `extr`, `ld2`–`ld4`, `tbl`, atomics, half FP, vector FP |
| ARMv7E-M | Lean only, no `bl`, no signature theorem |
| path enumeration | `Cert.fuel` 4096, `pathCap` 4096, `eqUnder` depth 4, `provesCases` depth 3 |
| Presburger search | FM fuel 40/400 then 200/4000; DNF ≤ 256 |
| inference | Rust: 48 runs, ≥ 3 samples per cut, ≤ 6 candidates; Lean: ≤ 24 tries, Houdini 8 |
| resources | `REL_MEM` 4G via CLI (8G in `prove.rs` usage text and fallback: the docs disagree), `REL_TIMEOUT` 3600 s, `REL_SAT_SECS` 300, `REL_BV_SECS` 1200 |

Documentation drift found (to fix with a later doc PR, not here): relational.md says loads at a
symbolic distance are rejected (now resolved when provable); says the DAG route needs > 64
instructions for typed pairs (no threshold in code); lists `clz`/`rev` as a DAG-only gap (also
missing from the path checker); A64 `Spec.lean:19-20` comment on SIMD registers; `REL_MEM`
default (4G vs 8G); `check.rs:9-11` says distinct bases are assumed disjoint (only with `--sig`).

## 12. Existing corpora and numbers

### 12.1 Test suites in the repository

| Suite | Checker | Cases | Kind of pairs | In CI |
|---|---|---|---|---|
| `crates/nocompiler-rel/tests/fiat.sh` | Rust `check` (+2 Lean with `FIAT_LEAN=1`) | 13 equal, 4 reject | Fiat-Crypto `mul25519` (clang 15 `-O3` vs `-mtune`, hand and LLM pre-shifted rewrites with `preshift13.lem`), P-256 `mulp256` | no (local `rust-checks.sh`) |
| `tflm.sh` | Rust `check` (+Lean `--bv` with `TFLM_LEAN=1`) | 8 equal, 5 reject | TFLM requantization, `RoundingDivideByPOT`, libfixmath `fix16_mul`; LLM rewrites | no |
| `relcert.sh` | certificate format round trips | 16 | | no |
| `a64.sh` | Lean path / DAG (native or `--kernel`) | 53 accept, 11 reject (one accept native only) | clang 15 `-O0/-O1/-O2/-Os`, `-mcpu` a53/n1 of `pairs.c` (12 functions), in-image calls, NEON vs scalar, SDOT/UDOT, scalar FP | no |
| `a64-fiat.sh` | Lean DAG | 20 accept (one native only), 3 reject | Fiat `mul25519` variants, `-O0..-O2`, a53/n1 | no |
| `a64-tflm.sh` | Lean path | 11 accept, 3 reject | TFLM/libfixmath across `-O0`, `-O2`, `-Os`, a53, n1 | no |
| `a64-rust-infer.sh` | A64 Rust inference + Lean kernel | 17 route/diagnostic cases (9 proved, 7 expected `unknown`, 1 RV64 typed total) | small loops, spill, inference failure codes | **yes** |
| `verify.sh` | `nocompiler verify` (kernel) | 4 `verified-replacement`; 12 `not-established` (contract, size, partiality, nontermination, wrong result, audit-file failures), 1 `unsupported` (AArch64), 1 `tool-error` (ELF changed) | RV64 identity variants, `sum` vs end pointer, signature/contract changes, audit failures | **yes** |
| `lean/RelTests/*` | Lean, `decide +kernel` | Basic: 9 groups (10 accepted checks, 6 rejected), Sum, SumTotal, EntryZone, A64Basic, Armv7em*, RegionSlice, … | hand-written small pairs | **yes** (default Lake targets) |
| `examples/rel/*.s` | RV64 path checker | sum / end pointer / spill / wrong, copysum (certificate), diamonds, alias, sumalign, zone | hand-written | via verify/RelTests partly |

Not in the repository, cited only by the paper (§Evaluation, Table "What is proved"):
the 42-pair C suite (clang `-O1/-O2/-Os/-O3` of seven functions, all accepted with inferred
certificates, 0.4–20 s), ESP-DSP `dsps_dp_s8_ansi` (`split8/split4/burst8` total 25–28 s native;
Sonnet rescheduled body partial 53 s; two restructured loops and a halfword-load variant not
proved), libfixmath `fix16_sadd` and `fix16_lerp16` (Lean proofs scripted by the models, not the
production checker), the `requant_branchless_x60` route ("`chk` + facts by `bv_decide`", proof
script by the model). These cannot be rerun from `main`. `examples/rel/tflm/rdpot_Proof.lean` is a
hand-written per-benchmark proof; under plan v4 rule 4 it is an independent reference proof and
must stay out of benchmark results.

### 12.2 Rerun on 2026-12-06 (this audit)

Machine shared with three other agents (load average between 1 and 12 during the runs), z3 and Bitwuzla from
`~/.local/bin`, release build of this commit. Rust-only suites:

| Suite | Result | Wall | Peak RSS |
|---|---|---|---|
| `fiat.sh` | 17/17 as expected, twice; each case 0.01–0.04 s | 1.6 s | 65 MB |
| `tflm.sh`, first run | 12/13; `requant_O3` vs `requant_branchless` expected `equal`, got `not shown equal` after 76 s | 106 s | 74 MB |
| `tflm.sh`, second run (after a clean rebuild) | 13/13; `requant_branchless` `equal` in 51.5 s, the other cases 0.0–6.8 s | 70 s | 70 MB |
| `relcert.sh` | 16/16, twice | 3.1–3.8 s | 450–590 MB |

The `requant_branchless` case rerun alone, twice: `equal by the Rust checker (119 atoms, 164
values)` in 51.6 s both times. The suite failure is a solver timeout under load reported as
`not shown equal`, the same text as a refutation. This is a measurement hazard for F3 (verdicts
must separate refuted, timed out, unsupported) and a CI-stability hazard if the suite enters CI.

Lean suites, run one at a time under `nc-lean` (8 GB cap), `REL_MEM=8G` (4G for the CI suite):

| Suite | Mode | Result | Wall (suite) | Slowest case | Peak RSS |
|---|---|---|---|---|---|
| `a64-rust-infer.sh` (CI) | kernel | 17/17 | 38 s | RV64 typed `total` 15.5 s; A64 cases 1.5–5.3 s | 2.9 GB |
| `a64.sh` | native | 64/64 | 232 s | `pairs_O0:copy` vs `-O2` 58 s | 1.9 GB |
| `a64.sh` | kernel | 63/63 (`add16` native only) | 449 s | `pairs_O0:copy` 125 s | 5.1 GB |
| `a64-fiat.sh` | native | 23/23 | 39 s | 2 s | 1.9 GB |
| `a64-fiat.sh` | kernel | 21/22 (`sh13_O0` native only) | 769 s | `w25519_O0` vs `-O2` 232 s; **`fast25519_O0` vs `-O2` timed out at 300 s** (`not-proved`) | 9.0 GB (process tree) |
| `a64-tflm.sh` | native | 14/14 | 27 s | 3 s | 1.9 GB |
| `a64-tflm.sh` | kernel | 14/14 | 30 s | 3 s | 2.0 GB |
| `verify.sh` (CI) | kernel | 18/18 as expected | 58 s | | 2.3 GB |

So all AArch64 cases that pass natively pass in kernel mode except three: `add16` and
`sh13_O0` (excluded by the scripts for budget) and `fast25519_O0` vs `-O2` (kernel timeout today).
The kernel cost concentrates on `-O0` pairs (inferred: their stack traffic needs one recorded
refutation per load past a store, as `a64.sh` notes for `add16`). A first run of the CI suite timed out at 120 s on its first case (Lean stage 1 took
162 s on a machine with other agents' builds; the same Stage 1 took 0.6 s afterwards); the times
above are from the rerun.

Not run: `FIAT_LEAN=1`, `TFLM_LEAN=1` (native DagN and `--bv` theorems), `lean/RelTests` (built by
CI). Their last numbers are the paper's (Table "What is proved"): Fiat DAG theorems 0.8 s after
start-up, TFLM `bv_equiv` 1.6–24 s, about 10 s Lean start-up per pair.

### 12.3 Coverage of the v4 corpus classes by the existing suites

| Class | Present | Missing |
|---|---|---|
| C0 identity | `fix16_mul` vs itself, `const1` vs itself, `verify same` | systematic identity on every corpus function |
| C1 controlled | RelTests/Basic (constant folding, strength reduction, spill, if-conversion, store merging, clamping, int32 extension), `sum` variants, NEON vs scalar, FP reordering negatives | unrolling with remainder, loop fusion/fission, vectorized loops, stack-slot changes in loops, scheduling across stores, table vs instruction, CRC, calls |
| C2 compiler pairs | A64 clang 15 `-O0..-Os`, `-mcpu` a53/n1 (12 + 3 + 3 functions); RV64 Fiat `-mtune` | GCC; clang vs GCC; RV64 `-O` levels in the repo; musl, TFLM beyond 3 kernels, Rust crates |
| C3 AI-generated | Fiat pre-shift (RV64), TFLM/libfixmath rewrites (RV64) | AArch64 AI rewrites; loops (ESP-DSP not in tree) |
| semantic negatives | 4 + 5 + 11 + 3 + 3 + verify 15 | negatives per transformation (wrong unroll remainder, wrong alias assumption, off-by-one bounds) |

## 13. Related work

Full survey with citations: [F1-related-work.md](F1-related-work.md). Position in short:

| System | Level | Statement | Loops | Trust base |
|---|---|---|---|---|
| NoCompiler rel | RV64, AArch64 machine code | partial equivalence; total with the type checker | cuts, affine invariants from samples, ratios 1:1/2:1/1:2 | Lean checker proved sound; SMT search only; `native_decide`/`bv_decide` unless `--kernel` |
| Sewell, Myreen, Klein (PLDI'13) | C vs ARM binary (seL4) | refinement | loop splits i:k found by search | proof-producing decompiler; SMT and checker trusted |
| DDEC (OOPSLA'13), Churchill et al. (PLDI'19) | x86-64 | equivalence | cut points from traces, linear invariants from data; learned alignment for unbalanced loops | SMT trusted |
| Dahiya & Bansal (APLAS'17), Gupta et al. (OOPSLA'20), Rose & Bansal (OOPSLA'24) | C IR vs x86 | refinement with UB | product CFG, guess-and-check invariants, counterexample-guided correlation; stack locals | SMT trusted |
| Alive2 (PLDI'21) | LLVM IR | refinement with undef/poison | bounded unrolling | Z3 trusted |
| Keq (ASPLOS'21) | LLVM IR vs x86-64 | cut-bisimulation | sync points from the compiler | K semantics + Z3 |
| Crellvm (PLDI'18), CompCert validators | IR passes | per-pass preservation | invariants from the compiler / dataflow | Coq-verified checker |
| LLVM-MD (PLDI'11) | LLVM IR | value-graph equality | gated SSA | unverified |
| CryptOpt (PLDI'23) | Fiat IR vs x86-64 | straight-line equivalence | none | Coq-verified checker |
| s2n-bignum RHL (CAV'25) | x86-64, AArch64 | relational Hoare triples | manual / tactic invariants | HOL Light kernel |

Distinctive here: a checker proved sound in a proof assistant, inferred loop invariants and
alignments, two real ISAs, and no SMT in the trust base. Gaps relative to prior work: general
i:k and learned alignments (Sewell, Churchill, PDSC), UB-aware refinement (Alive2, Bansal),
calls through contracts (SymDiff mutual summaries), vectorized-loop alignment (Churchill).

## 14. Inputs to F2 and F3

Measurement requirements found by this audit:

1. **Record stage and trust level separately**: inference failed / checker rejected / Lean
   checker accepted without theorem (`checker-accepted`) / theorem native / theorem kernel; and
   for the Rust checker: refuted with a sample / solver timeout / unsupported instruction.
2. **Record the precondition and observation** of every accepted pair (certificate `pre`,
   sampled buffer facts, `--outs`, `--zone`), so that a weak precondition or observation is
   visible.
3. **Load-independent timeouts**: run measurements with a fixed solver budget and report
   timeouts as such; rerun timed-out cases once.
4. **Target `main` binaries built from this tree** (the worktree's `target/` held artifacts of
   another checkout; rebuilt before the reruns).

Candidate improvement areas visible already (to be ranked by F3 data, not here): kernel-mode
coverage of DagN and `--bv`; one-sided and non-1:1/2:1/1:2 loop inference; remainder loops;
vector/flag state at cuts; AArch64 `crc32` and one-operand ops in the step (P1-D 1);
constant tables and lookup = instruction (P1-D 2, 3); out-of-region calls with contracts
(A's milestone); Rust checker verdict classes; documentation drift.
