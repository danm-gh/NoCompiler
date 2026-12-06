# The machine model

What every nocompiler guarantee is stated over: RV64IM + Zba + Zbb and AArch64, in
user mode, with Linux syscalls.

- [specification/execution.md](../specification/execution.md) and [specification/memory-safety.md](../specification/memory-safety.md): the step relations, `Reach`/`Exec`, `Spec` and `VerifiedImg`, what
  they say about the hardware, and how a signature's meaning ⟦σ⟧ is a `Spec`.
- [trust.md](../trust.md): what a result depends on, by where it comes from (Rust checker,
  Lean checker, hand proof, assumed contract).
- [environment.md](environment.md): the syscall model and its assumptions (RISC-V and AArch64).
- [armv7em.md](armv7em.md): the experimental ARMv7E-M / Thumb-2 (Cortex-M4/M7) back end:
  what is proved, what is not supported, and how the model is tested against qemu.
- [a64-extensions.md](a64-extensions.md): AArch64 instructions added beside the vendored
  semantics (dot product).
