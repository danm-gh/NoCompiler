# `fix16_mul` contract

The RV64 LP64 entry takes two signed 32-bit Q16.16 values in `a0` and
`a1`, each sign-extended to 64 bits. Each argument may be any
`int32_t` value, including `INT32_MIN`. The result is a sign-extended
`fix16_t` in `a0`. There are no pointer arguments or memory effects.

The pinned upstream 64-bit path forms the exact signed product `p = a * b`.
It returns the overflow sentinel `0x80000000` for
`p < -2^47` or `p >= 2^47`. In range, it decrements negative products
before rounding, so half-way cases round away from zero. The sentinel has
the same bit pattern as the valid result `-32768.0` in Q16.16.

At the boundary, the extracted C first converts the shifted product to
`int32_t`, then adds the rounding bit. With Clang's signed right shift and
narrowing, the signed addition overflows for `p = -2^47`
(for example, `-2147483648 * 65536`) and positive
`2^47 - 2^15 <= p < 2^47` (for example, `65537 * 2147450880`).
The Clang 15 RV64 baseline uses a wrapping `addw`, giving the sentinel
in these cases. Equivalence is to the emitted baseline on the full ABI
domain, including these inputs.
