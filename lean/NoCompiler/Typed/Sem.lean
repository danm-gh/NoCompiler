import NoCompiler.Typed.Capability
import NoCompiler.Typed.Signature
import NoCompiler.ISA.RV64.Typed.Sem

/-
The meaning ⟦σ⟧ of a signature, in three parts:

* `Typed/Capability`: tokens, capability regions, validity and separation (no machine);
* `Typed/Signature`: the read/write regions and the Pool of a signature (no machine);
* `ISA/RV64/Typed/Sem`: entry and exit conditions on the RV64 state, `Sig.spec`, `Meets`.

AArch64 and ARMv7E-M read the first two through their own `ISA/<target>/Typed/Sem`.
This module keeps the old single import.
-/
