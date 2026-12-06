# Scalar int32 contract

`int32_t rounding_divide_by_pot(int32_t x, int exponent)` accepts every
`x` in [−2³¹, 2³¹ − 1] and every integer `exponent` in [0, 31]. The
original template asserts both exponent bounds. Release builds define
`NDEBUG` and rely on callers to meet those bounds. The function has no
quantized multiplier argument.

The result is `x / 2^exponent` rounded to nearest, with exact ties rounded
away from zero. At exponent zero the result is `x`. For positive exponents
the mask is representable as an `int32_t`, the signed right shift on the
target computes the floor quotient, and the conditional increment fits in
`int32_t`. The kernel performs no saturation and has no signed overflow on
this domain. The wrapper retains the original arithmetic right shift for
negative inputs on the specified Clang/RV64 toolchain.

For RV64 LP64 calls, both arguments arrive sign-extended to XLEN in `a0`
and `a1`. The result is sign-extended to XLEN in `a0`. The source contract
and the equivalence checker’s actual assumptions are recorded separately (see
[README.md](README.md)).
