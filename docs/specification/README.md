# Specification: what is proved

Every guarantee is a Lean statement over the machine model of one ISA (RV64, AArch64,
Armv7E-M / Thumb-2). These pages define those statements; how the checkers establish them is in
[implementation/](../implementation/README.md), and what they rest on in [trust.md](../trust.md).

| Page | What |
| --- | --- |
| [execution.md](execution.md) | the machine state, step relations, `Reach`, `Exec` |
| [memory-safety.md](memory-safety.md) | `Spec`, `VerifiedImg`, what a signature means (⟦σ⟧), adequacy to the hardware step |
| [equivalence.md](equivalence.md) | functional equivalence of two functions (`PartialEquiv`), per ISA |
| [replacement.md](replacement.md) | whole-program replacement (`TotalRefine`) and its residual assumptions |
| [environment.md](environment.md) | the Linux system-call model |

The annotation language a signature is written in is in [reference/syntax.md](../reference/syntax.md).
