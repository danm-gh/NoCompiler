# Shared Rust typed checker

The Rust checker should mirror the point type, instruction transfer and call
boundary of [the Lean checker](../isa/typed-shared.md). Rust still proposes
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

## Thumb-2

Use an explicit `#! target thumb` directive or `--target thumb`. The adapter
uses AAPCS32, 32-bit word expressions and a separate IT/flags extension. A
linked ELF32 enables exact mixed-width offsets and kernel replay. Closed
direct calls are ordered callee-first and checked as a Lean program.

```sh
nocompiler safe check input.s --target thumb --image input.elf \
  --export-lean Checked.lean --prove
```

The current Thumb signature profile allows unconditional, fieldless byte
borrows and checked total code. The checker rejects unsupported
instructions, unresolved callees, and loops without a checked invariant and
decreasing measure. It shares the point scheduler, solver, scalar datapath,
branch and access rules. The ISA adapter supplies AAPCS32 preservation,
Thumb addressing, stack layout and predication.

The Lean corpus runner selects the correct assembler for each ISA. It
links Thumb fixtures to obtain the actual instruction widths, then
rechecks the exported records. The load-without-borrow case reuses the
accepted twin's types with the identical code and no borrow grant to test
that Lean independently rejects the access.
