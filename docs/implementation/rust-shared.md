# Shared Rust typed checker

The Rust checker should mirror the point type, instruction transfer and call
boundary of [the Lean checker](../implementation/isa-adapters.md). Rust still proposes
certificates. A successful Rust verdict becomes a machine-code safety theorem
only through the existing Lean checks.

## Boundary

| Shared Rust component | Lean counterpart | ISA inputs |
|---|---|---|
| Program-point record over register bindings, ordered facts, typed slots and held capabilities | `Generic.Typed.Ty`, slot operations and `Shared.Cap` | Register keys and architectural width, slot coordinate system, static versus dynamically held capabilities, extension state |
| Symbolic transfer over lowered operations | `Shared.MOp`, `Generic.Transfer` | Decode and lower instructions, address and writeback calculation, zero and SP register policies, unsupported instructions, width and condition tests |
| Point scheduling, edge/loop checks and call boundary | Shared point closure and `Core.CallProof` | Instruction length and PC offsets, ABI parameters and clobbers, call targets and signature visibility, exit and exception handoffs |
| Entailment, signatures and certificate data | `Constr`, signatures and checked point tables | Existing hypothesis filtering, solver budgets, certificate query order, variable numbering and encoding where these differ |

Keep flags, IT state, SIMD state, RV64 frame depth and ISA-specific operations
behind a point extension. Keep the two existing parser and dispatch entry
points while migrating their internals. Thumb-2 uses 32-bit arithmetic at
the architectural boundary and real mixed-width offsets at control-flow
edges. Its parser and ABI supply the same transfer interface.

## Migration order

1. Move both checkers to a common point record. Keep RV64's dense register
   array and identified facts, AArch64's sparse register map and formula
   order, their capability payloads, and current slot coordinates. Migrate
   certificate projection with the representation change.
2. Move the common operations on facts, slots and capabilities, retaining
   each width's overflow and alignment rules. Consolidate entailment
   plumbing using the existing `Lin`, `Formula` and `presburger`
   modules. Keep each existing early return, budget and query ordering.
3. Lower and share instruction families in small groups. Use a common
   form for register value, arithmetic, memory, guard and control-flow
   effects. ISA adapters preserve operation order, errors and side effects.
   Move loop, edge and ABI-independent call checks onto shared functions
   as the relevant instructions adopt the common form.
4. Route Thumb-2 through the shared point, transfer and certificate paths
   with its own parser, lowering, ABI and architectural extensions.

## Verdicts and certificates

Freeze the baseline commit and fixtures, compare per-function acceptance
and rejection rules using the release typed corpus, and replay accepted
records in the corresponding Lean checker. Preserve existing export
layouts, point ordering, freshness, stack slots, capability identity and
rejection diagnostics during the migration. Compare Lean replay failures
separately from export gaps and infrastructure timeouts. Keep Thumb-2
positives and negatives separate from the fixed RV64/AArch64 baseline.

## Line-count checkpoints

The baseline for `check.rs` plus `a64/check.rs` is 8,582 lines. The first
checkpoint target was at most 8,000 lines across those files. The end state keeps
reading, instruction lowering, ABI and architectural state in the ISA
modules. Shared-module counts below cover `point.rs`, `transfer.rs`,
`cfg.rs`, `diagnostic.rs` and `program.rs`. The existing `sig.rs`,
`formula.rs` and `presburger.rs` are tracked separately.

| Checkpoint | RV64 | AArch64 | Combined | Shared modules |
|---|---:|---:|---:|---:|
| Loop layout and signature preparation | 4,104 | 4,264 | 8,368 | 800 |
| Call inputs and preconditions | 4,104 | 4,253 | 8,357 | 833 |
| Entry and capability facts | 4,063 | 4,243 | 8,306 | 865 |
| Edge bindings and connected facts | 4,062 | 4,202 | 8,264 | 865 |
| Register joins, loop spans and annotation constraints | 4,032 | 4,177 | 8,209 | 947 |
| Declared-function driver and loan checks | 4,023 | 4,149 | 8,172 | 986 |
| Affine edge bindings and word representatives | 4,010 | 4,110 | 8,120 | 1,045 |
| Query dispatch, affine bounds and signature scopes | 3,913 | 4,059 | 7,972 | 1,106 |
| Edge obligations and guarded memory access | 3,908 | 4,054 | 7,962 | 1,154 |
| Arithmetic transfers and backwards requirements | 3,881 | 3,942 | 7,823 | 1,232 |
| Loan pairing and independent certificate rendering | 3,873 | 3,931 | 7,804 | 1,253 |
| Register-demand lowering, address updates and loop measures | 3,869 | 3,769 | 7,638 | 1,388 |
| Held capability representation and validity constraints | 3,840 | 3,722 | 7,562 | 1,429 |
| Point annotations and certificate ordering after formatting | 3,885 | 3,824 | 7,709 | 1,517 |

Shared certificate serialization is measured separately in `certificate.rs`
(154 lines).

The intermediate counts reflect each checkpoint's source. The final row
uses the formatted tree. The existing signature, formula and Presburger
modules total 1,991 lines there.

The next checkpoints use the 7,709-line formatted tree as their baseline.
Intermediate counts reflect source before the final formatting pass.

| Checkpoint | RV64 | AArch64 | Combined | Shared modules | Certificate rendering |
|---|---:|---:|---:|---:|---:|
| Body edge routing, call obligations and point tables | 3,889 | 3,792 | 7,681 | 1,600 | 172 |
| Return dispatch, exit constraints and instantiated ranges | 3,884 | 3,781 | 7,665 | 1,643 | 172 |
| Shared field retention after stores and calls | 3,867 | 3,781 | 7,648 | 1,669 | 172 |

| Checkpoint after 8226ae55 | RV64 | AArch64 | Combined | Shared modules | Certificate rendering |
|---|---:|---:|---:|---:|---:|
| Formatted baseline | 3,892 | 3,811 | 7,703 | 1,680 | 175 |
| Call contracts and state joins (intermediate) | 3,814 | 3,755 | 7,569 | 1,788 | 175 |
| Call result states and the first Thumb adapter (intermediate) | 3,771 | 3,726 | 7,497 | 1,895 | 175 |

The Thumb assembly route uses the shared point walker, sparse joins, affine
transfer, capability bounds, and return obligations. The initial profile
checks leaf functions with supported scalar arithmetic, borrowed byte
ranges for scalar loads and stores, forward `b` and `cbz/cbnz`, and
`bx lr`. It rejects unsupported operations at reachable points. Existing
Thumb Lean input continues to go through the Lean checker. For assembly
with a linked `--image`, the generated point table also goes through that
checker before acceptance or proof. The Rust adapter is 247 lines at this
checkpoint, plus 119 lines for the CLI and the reused 921-line parser.

After formatting the follow-up, the checkers total 7,542 lines
(3,790 RV64 and 3,752 AArch64), down 161 from the 7,703-line
formatted baseline. The shared checker modules total 1,991 lines.
The Thumb adapter is 595 lines, plus 201 lines for CLI and certificate
integration and 926 lines for the reused parser. The adapter also
supports aligned stack slots and conditional forward edges following
a comparison. This checkpoint has passed the targeted release compile.

Thumb direct calls use the shared callee ordering, signature instantiation,
register obligations, and result-register transfer. Annotated Thumb loops
use the common interval layout, edge substitutions, and decrease checks.
The linked export uses the existing Lean program checker for call graphs.
At this checkpoint, the RV64 and AArch64 checkers total 7,533 lines.
Thumb adds corpus fixtures for a direct call, a countdown, and a loop
whose measure fails to decrease.

Thumb source checking now reuses the shared capability representation and
join, permission comparison, range and field invalidation checks, and
call ownership transfer. Its linked certificate path uses the existing
Thumb Lean signature profile. The Rust extensions use an explicit
source-only profile while the Lean checker is extended.

| Formatted checkpoint | RV64 checker | AArch64 checker | Combined | Thumb checker | Shared core | Certificate helpers |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Thumb capability checking | 3,798 | 3,750 | 7,548 | 1,607 | 1,820 | 175 |

The common-core count here covers `cfg.rs`, `point.rs`, `transfer.rs` and
`program.rs`. Thumb's checker count includes its ARM-specific address,
stack and subword field transfers. Current restrictions include
fieldless heap ownership and field updates that can be represented as
a known low or high 32-bit word of an existing 64-bit field.
