# Shared typed program-point invariants

The Lean checkers should store one parameterized point type and establish one
interpretation of it over the ISA lowering view. The relational checker should
consume the same checked facts through a common interface. See
[Type-guided relational checking](../rel/type-guided.md) for how those facts
enter Gen cuts and assume points.

## Existing representations

| ISA | Stored point type | Semantic obligations at a point |
|---|---|---|
| RV64 | `Typed.STy` records register expressions, facts, held capabilities, natural frame-slot offsets, depth and certificate hints. | `Typed.Inv` relates SP to entry SP and depth. Saved words are relative to the lowered SP. It checks capability validity, separation, frame exclusion, permissions and unique IDs, with a current footprint witness. |
| AArch64 | `A64.Ty` records registers, facts, flags, certificate hints, signed entry-SP offsets for 8- and 4-byte slots, dirty vector registers and dynamically held capabilities. | `A64.Holds` protects entry variables, checks static memory obligations and current ownership, and preserves the low halves of undirtied callee-saved vectors. Its slots have width-specific interpretations. |
| Thumb-2 | `Armv7em.Ty` records 32-bit registers, facts, NZCV/Q information, IT state and signed entry-SP offsets for aligned 4-byte slots. | `Armv7em.Holds` checks IT state and liveness, preserves protected entry variables, and frames memory outside signature permission. It has no point-varying capability list. Instruction positions use checked mixed-width offsets. |

All three encode register values with `HasIntW` at the architectural width,
and interpret `Constr` under an existential valuation shared across the point.
Their entry bindings and protected parameters relate this valuation to the
original entry state. RV64 already packages a per-point theorem in
`Rel/Point.lean`. AArch64's type-guided adapter establishes the corresponding
leaf result from `point_step` in `A64/Rel/TypedInv.lean`. Thumb's
`point_sound` proves a ranked `Reach` result. That result alone gives no
invariant for intermediate states of arbitrary finite prefixes.

## Representation and proof boundary

Start with a generic register key type and existing `IExpr`, `Constr` and
`Val`. Parameterize the meaning by the word width and a register projection
to `MState`. Use a common `Ty` for ordered register bindings and facts,
parameterized stack slots and held capabilities, and an extension payload.
Parameterize the corresponding `Holds` by the entry environment and a
predicate interpreting the payload. Keep the current type hints in check
inputs; they contribute no semantic premise. Use type aliases at existing
module boundaries and migrate constructors and projections as callers move.

Share the following in order.

1. Register interpretation by `HasIntW`, facts, lookup/update, and
   preservation under valuations that agree on the relevant variable support.
   Preserve zero-register reads, rejected writes and the distinction between
   architectural keys and lowering temporaries.
2. Slot value interpretation by byte width and an address relative to entry
   state. Compute RV64's address with its existing depth and offset; use the
   signed entry-SP offsets for AArch64 and Thumb. Keep separate proof
   obligations for frame bounds, reserved ranges and alignment until their
   common predicates can be stated without changing acceptance. Preserve
   list order, duplicate-key behavior, byte overlap and width-specific
   invalidation while moving executable representations.
3. Use shared capability validity, footprint and separation via `Shared.Cap`.
   Keep ownership policies explicit. RV64's point list includes the
   capabilities it uses to derive permissions. AArch64 combines static
   signature capabilities with dynamic ownership. Thumb supplies its
   signature frame policy and an empty dynamic list. Keep capability IDs and
   valuation/footprint witnesses correlated with the same point.
4. Reuse `Generic.Transfer` for instruction transfer and `Core.CallProof`
   for call boundaries. ISA instances provide lowering/view correspondence,
   register and PC decoding, flag and special-state facts (IT, SIMD and
   ownership operations), and ABI requirements. These obligations can stay
   behind an extension while the common transfer rules migrate. Proving
   them is required before eliminating an existing ISA soundness lemma.

The common interface should expose a computable PC lookup for the existing
checked point table and a `PtInv` over a reached state. At a live in-domain
state it gives a typed point, its valuation (and the policy's footprint
witness where needed), and `Holds` for that point and entry. Outside the
domain it imposes no type. Preserve each existing statement's liveness and
lookup premises when deriving it as a wrapper. In particular, use the
checked Thumb offsets instead of arithmetic on a fixed instruction width.

The shared `reach_inv` is induction on `Core.Steps`, given entry validity
and closure under one concrete in-domain step. Initially use exactly the
leaf step relation whose prefixes Gen consumes. A checker theorem for a
whole callee invocation does not establish facts for hardware steps within
the callee. Extending to calls requires either a step relation with checked
call summaries and a correspondence proof, or an invariant carrying the
active frame and its point table. Keep termination, external handoffs and
memory safety as separate obligations.

## Interface to type-guided checking

Use G's `PointsHold` and `view : Word → Option TyView` boundary during
migration. A single projection of the shared point type and shared entry
bindings will supply that view. A generic consequence of `Holds` and
`reach_inv` will supply its semantic premise. The ISA's register-numbering
and width facts belong to its lower view. Thumb's 32-bit values are
zero-extended in Gen, so current register hypotheses use congruence modulo
2³². Entry-register bindings remain exact. Keep the existing decision query
order, signature-precondition filtering and capability selection per ISA
until a separate checked change deliberately extends guidance. Preserve the
same valuation across register, fact and capability hypotheses. This lets
G retain its cut/assume checking while removing the per-ISA translation and
reachability plumbing at the end.

## Migration and verdict comparison

1. Extract shared reachability induction and adopt it first on AArch64,
   which already exposes a one-step closure proof. Move its register/fact
   interpretation, then slots and ownership, and discharge the existing
   type-guided premise from the common invariant.
2. Move Thumb next. Extract the one-step conclusion from the existing
   `point_sound` edge/return cases in place, and derive ranked reachability
   from those same cases. Then migrate the type representation, keeping IT
   and the mixed-width offset table in the ISA instance. The intermediate
   type-guided interface can use explicit premises until this lands.
3. Move RV64 last. Use its existing per-point result to validate the common
   theorem interface, migrate its depth-relative slots and capability facts,
   and preserve the public checker and proof names used by generated code.
4. Remove obsolete adapters once each ISA's callers use the common
   projection and invariant. Keep the typed-to-Gen bridge in shared code.

For each ISA freeze the baseline commit, input corpus, profiles, flags and
generated certificate inputs. Run the existing positive and negative typed
fixtures through the same release CLI, compare verdicts per function, and
replay their Lean checks. Add coverage for register width, stack slots and
overlapping writes, loop headers, calls and guarded control flow where the
migration touches them. For type-guided mode compare the same fixed facts
and certificates, including each entailment result, then compare the
inference pipeline separately. Compare timeouts separately from checker
rejections. Where definitions change, prove the translation preserves lookup,
local check booleans and semantic interpretation; retain the original
certificate order and fixed witness choices. Verify a changed module and
its dependents under `nc-lean` first, then run the required whole-tree build
once for each PR-ready milestone. Record counts, any verdict delta and
standard-axiom checks alongside the comparison.

## Stored scalar type checkpoint

AArch64 and Thumb-2 store the ordered register bindings and facts in
`Generic.Typed.Ty`. Each checker extends that record with its existing slot,
flag and ISA-specific payload. Named certificate fields, defaults, and
checker entry points keep their existing layout at the source interface.
The capability/slot interpretation and the per-ISA type-guided bridges still
follow the migration plan above.

- **AArch64.** Against `d478f2ef` (the design branch integrated with main
  `8ae26874`), replayed the same frozen `tests/typed/corpus/a64` and
  `musl-a64` exports. All 111 Lean function and program verdicts matched
  (110 true, one false). The false verdict was the same for `o2_crc32` in
  both runs. The release Rust typed corpus test also passed, including the
  negative expectations.
- **Thumb-2.** Compared with AArch64 migration commit `e72a8617`, using the
  same linked Cortex-M4/M7 proof inputs. All 33 boolean verdicts across loop,
  typed memory safety, equivalence-side types, returns and calls matched.
