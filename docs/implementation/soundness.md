# One soundness proof for every ISA

The typed and relational checkers run on three instruction sets (RV64, AArch64, ARMv7E-M / Thumb-2). Their soundness is proved once, over a shared micro-operation language; what each ISA proves is only that its instructions *are* sequences of micro-operations. The per-ISA obligation states what an instruction does (addresses, widths, alignment, register, flag and pc updates, faults), never why a checker is right. This page explains the layers and how they depend on each other; the machine models themselves are in [isa.md](isa.md).

```mermaid
flowchart TD
  subgraph L1["Layer 1: shared primitives (proved once)"]
    Mem["Region, Perm, Dom, readLE/writeLE"]
    Acc["access safety"]
    BV["HasIntW, AddWithCarry / NZCV(Q)"]
    Cap["capability meaning CapW / SigW"]
    MOp["micro-operations MOp, MState, MOp.run"]
  end
  subgraph L2["Layer 2: per ISA"]
    Low["IsaLowering: view, lower, lower_exact, lower_access, lower_sys"]
    Abi["Abi: sp, link register, callee-saved, alignment"]
    Adq["fetch / decode adequacy"]
  end
  subgraph L3["Layer 3: generic checkers (proved once)"]
    Tr["Generic.Transfer (typed)"]
    Sym["Generic.Rel.sym_sound (relational)"]
    Drv["Core.Reach / Core.Rank point driver"]
    Call["Core.CallProof calls and returns"]
    Pt["Generic.reach_inv / reach_frames point invariants"]
  end
  L1 --> L2
  L2 --> L3
  L3 --> Th["Fn.check_sound, Prog.check_sound, Rel check_sound per ISA"]
```

## Layer 1: shared primitives

Memory is little-endian bytes addressed modulo `2^w`: regions, byte-wise permissions, code domains and `readLE`/`writeLE` with their frame lemmas are defined once for width `w`. One access-safety lemma says that an access covered by a capability or the stack frame, with the required alignment, is allowed and does not fault. Bit-vector facts (`HasIntW`: a word represents an integer modulo `2^w`) and the Arm `AddWithCarry` flag facts are proved once. The meaning of capabilities and signatures (validity, separation, pools, tokens) is one definition parameterized by the address width and field word size (`w = 64, k = 8` for RV64 and AArch64; `w = 32, k = 4` for ARMv7E-M). A valid capability's region does not wrap past `2^w` (`Region.NoWrap`), while region membership stays modular as on the machine. These definitions are part of the trusted base ([trust.md](../trust.md)).

## The micro-operation language

An instruction is lowered to a list of `MOp w R X`: set a register to a pure bit-vector expression, `load`, `store`, set flags, set the pc, conditional branch, `guard` (the ISA faults unless a condition holds), `opaque` (an ISA-supplied exact operation such as DSP, SIMD or floating point), `sys` (hand the state to the environment) and `ite` (state-dependent execution such as an IT block). `MOp.run` is deterministic and exact: it ends `ok`, `fault` or `trap` (at `sys`), and returns the access trace, one read or write event per `load`/`store`. There is no "unknown value" in the concrete semantics; unknowns exist only in the abstract and symbolic transfers, where they over-approximate `opaque`.

## Layer 2: the per-ISA obligation

`IsaLowering w` packages an injective view of the ISA state as a shared `MState` and three theorems for every lowered instruction:

1. `lower_exact`: the ISA step is the lowered run, in both directions, success and failure;
2. `lower_access`: when the run does not fault, the ISA's permission judgement for the instruction holds exactly when every event of the trace is allowed (plus what the environment needs at a handoff);
3. `lower_sys`: a trap reached by the run hands exactly the ISA's state to the environment.

From these follow, once: a successful lowered run means the ISA step exists (so "the lowered run does not fault" proves the machine is not stuck), a fault means the ISA has no step, and a trap is the ISA's environment handoff. Multi-access instructions (`ldm`/`stm`, `push`/`pop`, `ldp`/`stp`, `ldrd`/`strd`) lower to one access per transfer from the initial base, with the writeback last and guards for the ISA's own fault conditions; a partially executed one is not a state of the model. The states between micro-operations are proof artefacts: an instruction is atomic (one thread, no interrupts, no other writer of memory). The obligations are proved per opcode class by unfolding both sides.

Each ISA also supplies its ABI (stack pointer and its alignment, link register and how a return address is formed, callee-saved registers) and its fetch/decode adequacy, which is ISA-specific.

## Layer 3: generic checkers

- **Typed transfer.** `Generic.Transfer` interprets micro-operations over the abstract state and is proved sound once against `MOp.run`; an ISA may add value facts about its opaque operations. ISA-local abstract extensions (RV64 byte tracking, AArch64 SIMD and owned capabilities, ARMv7E-M IT state and flags) plug in as extra components with their own lemmas, so they do not reintroduce a whole-checker proof per ISA.
- **Points and termination.** The program-point driver turns "from every point the run reaches the goal or a point of smaller rank" into "every point reaches the goal" (`Core.Reach.points`); loops are ranked by their measures. Without termination (`partial`), every finite prefix is safe (`Core.ReachP.points`).
- **Calls.** `Core.CallProof` proves once the checked call entry, the ABI and loan contract, composition with the callee's guarantee, and return and resumption. Each ISA gives a thin `CallTarget` adapter.
- **Relational step.** The relational checker's symbolic step is obtained from the lowering, and its soundness is `Generic.Rel.sym_sound` for any `IsaLowering`; an `opaque` operation becomes an uninterpreted function, equal on both sides for equal arguments ([relational-checker.md](relational-checker.md)).

The public theorems (`Fn.check_sound`, `Prog.check_sound`, the relational `check_sound`) are instances, stated over each ISA's own step relation.

## Point invariants on every prefix

The ranked theorem says that a whole function run is safe. The type-guided relational checker needs more: a typed fact at every machine state reached by any finite prefix, including states inside a callee. `Generic.reach_inv` lifts an entry fact and one-step preservation to every prefix. Across calls, `Generic.reach_frames` keeps a proof-only stack of activations: the active frame carries its function, current point, entry valuation and delegated permission; a suspended frame keeps its return site and the continuation evidence of the checked call. A call pushes a frame at the checked callee entry, a return pops exactly the top frame and rebuilds the caller's type from loan containment and the callee's frame condition, and a tail call replaces the active frame. For a closed linked program this gives the checker's point facts on concrete prefixes; the linked view drops entry-register bindings and keeps the facts witnessed by the active frame's valuation. A callee known only by its signature has no points inside it.

## The relational API

`PartialEquiv` relates only runs that finish on both sides, and the model has no step where the hardware may still do something (an undefined encoding, a fault). The public result of an optimisation check is therefore the conjunction under one precondition: both sides are safe (`Core.Exec` of the permission-restricted step: terminate, never stuck, accesses within the contract) and they are partially equivalent (`Core.equiv_of_exec`). See [equivalence.md](../specification/equivalence.md).

## The Rust checker mirrors the layers

The Rust typed checker has the same split: a shared point record (register bindings, ordered facts, typed slots, held capabilities), a shared transfer over lowered operations, a shared point scheduler with edge, loop and call-boundary checks, and shared entailment and certificate code; each ISA supplies its parser, lowering, ABI and architectural extensions. Its verdict is only ever `checked`; it becomes a theorem through the Lean checker ([checker.md](checker.md)).
