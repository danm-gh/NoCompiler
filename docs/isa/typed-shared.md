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
leaf result from `point_step` in `A64/Sound/Point.lean`. Thumb's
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

- **RV64.** `Typed.STy` extends `Generic.Typed.Ty Reg`; its slots are
  `Generic.Typed.Slots Nat` (offsets from the lowered SP, RV64's own
  invalidation). `Typed.Inv` states registers and facts with `RegsHold` and
  `FactsHold`. The register and fact layer lives in shared files:
  - `Generic/TypedScalar.lean`: variable bounds and congruence of `Ty`, the
    `List.lookup` facts, and `RegsHold`/`FactsHold.congr`;
  - `Generic/TypedBindings.lean`: `setBinding`/`dropBinding` and
    `RegsHold.set`/`drop`.

  `STy.setReg`, `framePush`/`framePop`, `Inv.write` and `Inv.congr` use them.
  `Rel.Steps` is `Core.Steps`. `Rel/Point.lean`'s `reach_inv` goes through
  `Generic.reach_inv`. RV64 keeps its single-entailment byte-range queries
  (`byteAccessCheck` would split them and change the certificate lookups).
  Verdicts are checked once at the end of the migration.

## Point invariants across calls

The leaf prefix theorem and the ranked function theorem answer different
questions. The ranked theorem may compose a complete callee run using
`CallTarget.callOfHolds`. Gen's prefix premise quantifies over machine
instructions, so it includes the state at the callee's first instruction
and states inside the callee. Use one proof of each instruction rule and
derive both the summarized theorem and the machine-prefix theorem from it.

### Decision

Use **call summaries** for a theorem whose observation points are the
caller's checked instruction boundaries and continuations. This permits
an imported callee with an entry/exit contract. Keep its internal PCs out
of the typed view. Use an **active-frame invariant** for type-guided facts
at every reached machine PC in a linked checked component. It preserves the
callee activation's entry valuation through its own concrete steps. The
same checked ABI and loan evidence serve both proofs.

The two interfaces have separate acceptance conditions. A caller proof
using a valid external summary remains valid even when the prefix view has
no entry for that callee. A callee must have a checked body, with point
lookup tied to the loaded image, before Gen can use facts inside it.

### Checked call edges and active frames

For a linked component, use the checked function table to resolve an
instruction PC to an owner and point. The proof needs in-bounds and
uniqueness facts for table lookup. A call instruction additionally resolves
the callee and the caller's continuation. Do not model a call by jumping
directly from the caller point to the continuation in the machine-prefix
theorem.

Use a proof-only stack of activation records. The active frame supplies the
function and current point, the callee entry state, entry valuation and
borrowed footprints, the delegated permission and the point's `Holds`
witness. A suspended frame retains its own entry environment, return site,
and the continuation evidence produced by the checked call rule. Keep the
continuation relation over the callee entry and actual return state. The
suspended frame need not satisfy its old `Holds` while the callee is changing
delegated memory. The proof uses the loan containment and the return frame
condition to reconstruct the caller's new `Holds`.

| Transition | Required evidence |
|---|---|
| Ordinary instruction | The checked micro-operation transfer and the checked successor yield the next point under the same activation. |
| Call | The concrete link/transfer reaches the resolved checked callee entry. Its `CallContract.Holds`, the typed callee precondition and executable code agreement justify constructing the active callee frame. The caller's return link and checked continuation are recorded in the suspended frame. |
| Return | The concrete result meets the callee postcondition and frame, goes to the suspended continuation, and restores the caller's permission context. Check the ABI preservation facts and apply the existing checked call-resumption rule to reconstruct the caller type. The outermost return instead exits the component. |
| External or opaque callee | The existing summary can still justify caller-to-return checking where the checker supports it. A per-instruction typed claim inside the opaque callee requires a checked body and point table. Keep those PCs outside the typed view unless such evidence is supplied. |

For the first rollout, use an already checked linked component with resolved
ordinary calls and returns. Use its fixed image, domain and root permission.
The step-preservation premise compares a permitted checked step to the actual
step in Gen by the target's `step_restrict` or equivalent determinism. An
opaque frame, if later admitted, needs a proof that every reachable interior
step preserves the suspended continuation and that a checked return is its
only route back to typed points. An entry/exit summary alone cannot give that
prefix property.

### Common theorem and relational use

State the invariant as an existential active frame and suspended stack over
a concrete state. The existing entry rule establishes it initially. One
generic `reach_inv` proves preservation on concrete `Core.Steps` from
the ordinary/push/pop proof. The induction does not need termination. Keep
any acyclicity or rank restriction of the current typed checker when proving
the entry and step lemmas, and use ranked soundness separately to establish
totality. Directly reusing `Core.CallProof` requires exposing the entry and
return evidence currently consumed by its summarized composition. Hardware
ABI facts, instruction decode, and mapped-memory or code-protection
requirements stay with the target.

Gen's `var r` names the root entry register. A callee's signature variables
describe *its* entry, so a callee view cannot expose them as root `var r`.
First expose only facts about current registers at reached callee PCs, using
the local typed valuation as an existential witness. Keep root entry
bindings wherever the root frame is active. Later a symbolic call-entry
snapshot can expose the local entry bindings if the Gen `Rep` proof relates
them to the actual activation. A recursive activation or the same callee
called at two sites still needs a separate entry witness per dynamic
activation.

Validate first with a checked leaf (existing theorem), then with a caller
that reaches an interior callee point and resumes at its continuation.
Include two call sites to the same callee with different argument values
to catch accidental reuse of an entry environment. Include a delegated
write and a return that clobbers caller-saved registers. Preserve the
caller and callee checker booleans and replay each checked certificate.

### AArch64 proof interface

`Generic.reach_frames` applies the existing `reach_inv` to an active point and
suspended stack. Each concrete transition carries a `FrameMove` witness.
A return consumes exactly the top frame and supplies its continuation
relation at the actual destination. A tail call replaces the activation and
keeps the suspended stack.

AArch64's `PointFrame` selects the point table through its checked function
and interprets that table with the activation's own entry state, parameters
and loans. `local_point_step` handles ordinary instructions in a function
that can also contain calls. `CalleeRun.pointFrame` opens the shared ABI
contract and initializes a resolved callee at its checked entry. It exposes
the continuation under the callee's actual exit, postcondition and frame
evidence. For a resolved ordinary call, `PointFrame.directCall` or
`PointFrame.registerCall` matches the
actual instruction successor and constructs the callee point and suspended
continuation. `PointFrame.returnStep` produces the exit and frame evidence
from the actual return. `PointFrame.resumeAt` applies the checked caller
edge to recover its point type. `reach_linked_points` then gives the active point on concrete
machine prefixes, including prefixes ending before a call returns.

The proof resolves each call to a body checked against the same code,
retains continuation and permission evidence across nested steps, and
matches actual returns to the top frame. `Prog.closed_frameTable_sound`
retains each checked body with its library domain. `checkedStackStep` uses
those links to push and pop and composes the exit evidence on tail
replacement. `points_of_closed_program` combines these proofs with
code-extent coverage and disjointness to discharge Gen's point premise.
The linked view currently omits entry-register bindings at all points.

### RV64 linked points

The RV64 point runner exposes a concrete instruction or SVC step and a
call's entry and resumption evidence. The closed program checker keeps
the selected domain with the callee's body and signature in
`Typed.Prog.frameTable`. Each active frame also tracks memory outside its
permission from entry to the current state. On return, the proof uses
loan containment and the actual call instruction's memory frame to
recover the caller's memory frame. A tail-call resumption can establish
another return at the same machine state. The stack proof consumes those
continuations before choosing an active point, without inserting extra
machine steps. SVC preservation quantifies over the actual environment
result.

`Typed.reach_closed_points` applies the shared `Generic.reach_inv` to
machine prefixes. `Rel.points_of_closed_program` checks the supplied PC
owner against the active frame and provides Gen's `PointsHold`. The
linked view drops entry bindings and retains register facts and
capability facts. Ordinary RV64 and Thumb point lookups use the common
`TyView.atPc` and `TyView.atIndex` helpers with their respective
fixed-width and mixed-width index rules.

## 残り

The inventory below is measured at `071b6383` using physical lines
(`wc -l`, including comments and blanks). A count labels the containing
files or file group. It includes the machine-specific obligations that share
those files with reusable code, so it is an inspection budget rather than a
count of removable lines. `Lower`, machine semantics, and ABI-only modules
are outside the inventory except where a file also hosts a typed transfer.

| Order | Remaining layer | RV64 | AArch64 | Thumb-2 |
|---|---|---|---|---|
| 1 | Program linking, point dispatch, and checked continuations | `Typed/Prog` (54), `Sound/{LinkedPoint,PointStep,Runner,Main,Prog,Rank,Edge}` (1,373). Prefix induction and return stack are shared; program table construction and checked edge evidence are local. | `Sound/{Main,Point,Prog,Rules,Succs}` (1,588). Prefix induction and return stack are shared; library construction, entry/edge proofs and instruction-rule dispatch are local. | Program checking in `Check` (936) and `Sound/Main` (730). H owns the prefix proof. Compare the checked table fold and domain evidence with RV64/AArch64 once the call-frame branch is available. |
| 2 | Point record, bindings, facts, slots, and capability policy | `CheckBase` (995) and `Check` (792) plus the remaining `Sound` files. The scalar record, binding operations, and slot storage are shared. Depth-relative slot invalidation, ownership and the single-entailment access certificate are local. | `Check` (1,555), `Sound/{Basic,Entry,Ret,Stack}` (1,728). Scalar point storage, slots and byte checks share definitions. Stack writeback, register preservation and vector extensions are local. | `Check` (936), `Sound/Core` (1,166). Shared records, slots and byte checks already apply. IT/flag validity, low-register policy, stack-slot geometry and their proofs remain local. |
| 3 | Abstract transfer and its soundness | `CtlFlow` (262), `Link` (103), and their proofs (899) use `Generic.Transfer` to interpret lowered operations and establish checked execution. `Sound/Arith*` and `Sound/Word*` (2,656) still implement local symbolic arithmetic facts, modular bounds, and consequent proofs. Other memory, frame and ecall procedures sit in `Check` and their matching soundness files. | `Lower/Flow` (132) instantiates the common driver. `Sound/{Cond,Load,Mem,Pair,PairMem,Sel,Simd,SimdMem,SimdStep,Step,Store,Svc,Val,Values}` (5,735) retains symbolic value, memory, condition, and permission obligations. | `Check` (936), `BranchTransfer` (323), `Sound/{Step,Transfer}` (2,308). The shared driver checks lowered operations. Transfer-domain operations, IT-conditioned branch facts and concrete register/slot preservation still live here. |
| 4 | Calls, signature pre/post evidence, and loan restoration | `Sound/Call*` (1,654). Execution composition uses `Core.CallProof`. Callee substitution, token footprints, preservation and resumption proofs remain in the typed call files. | `Sound/Call*` (1,828). Execution composition uses the same shared boundary; scalar/owned-capability call cases still perform local checks and reconstruct the resumed point. | `CallProof` (159) contains the boundary adapter and ABI facts; `Sound/Step` (1,321) contains checked substitution, loan inclusion and caller resumption. H owns `Sound`. |
| 5 | Relational typed view and inference | `Rel/Point` (535). Shared typed views and point lookup are in use; capability interpretation and Gen projection are local. | `Rel/SigPre` (731). Signature facts, active-frame projection, and checker integration remain. Cut-candidate search and pruning use the shared inference driver. | `Rel/Main` (506). Shared view and mixed-width point lookup are in use; the non-PC register proof and Gen integration remain. |

The whole proof directories contain 11,743 RV64, 10,879 AArch64, and
4,204 Thumb-2 lines. The RV64 directory also contains ISA-neutral solver
and certificate infrastructure under the legacy `Typed` namespace. In
particular the 2,720 lines in `Typed/{Bytes,BytesMul,Lin,Presburger,Search,
ArithDefs,ArithExt,Lang,Sem,SemPartial,SigCompare,Track,TrackFill,TrackTwo,Ecall}`
are mixed support, not a second implementation of `Generic.Transfer`.
Reuse semantic lemmas when their premises coincide. Preserve ordered
queries, modular widths, capability identity and the certificate layout
when consolidating checkers. An apparent duplicate that differs in any
of those properties needs a parameterized interface and a checker
comparison before replacement.

### Cleanup checkpoint

1. RV64 and AArch64 share the callee-first checker traversal, the linked
   frame-table fold, the library projection and lookup proof, and the
   proof that a resolved callee domain lies inside its caller. The
   target still supplies the code extent and its callee checks.
2. AArch64 register writes and fact extension use the shared binding
   and fact-preservation proofs. The local lookup and variable-bound
   copies were removed. Subtyping still uses each ISA's slot and
   capability invariants.
3. AArch64 uses the shared known-or-affine operand evaluation proof.
   The fallback literal policy remains an input so a signed offset
   need not be treated as an unsigned value. RV64 retains the
   instruction-family proofs that justify the transfer-domain
   operations passed to the common driver.
4. Thumb-2 now retains the checked call's selected domain, callee
   entry environment and continuation. Its linked theorem applies
   `Generic.reach_frames` and maintains point types through both
   direct and register calls. The linked fixtures cover Cortex-M4
   and Cortex-M7 call/resume boundaries.
5. The three targets use the shared linked view projection, which
   drops entry-register bindings and keeps facts witnessed by the
   active point's local valuation.
