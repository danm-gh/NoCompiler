# Input contract

`MultiplyByQuantizedMultiplier(int32_t x, int32_t quantized_multiplier, int shift)` is the generic double-rounding int32 overload from TFLite Micro `57bd10c0305c00b8d2a7df3d6c84bb6bf5fd5703`, with release assertions disabled. RV64 LP64 passes all three arguments sign-extended from 32 bits and requires a sign-extended `int32_t` result.

- `shift` is in `[-31, 31]`. The right-shift helper asserts an exponent in `[0, 31]`. For positive shifts the int32 pre-scale must exist and fit. The scale is positive for shifts from 1 through 30. At `shift == 31`, Clang C++ gives `1 << 31` the value `INT32_MIN`, so the signed multiply is defined only for `x == 0` or `x == 1`. The C extraction uses an unsigned shift and an explicit cast to preserve that case under Clang.
- For `L = max(shift, 0)`, the mathematical signed product `x * (int32_t)(1u << L)` must be representable in `int32_t`. The upstream multiplication uses signed arithmetic. At `shift <= 0`, all int32 values of `x` are allowed.
- `quantized_multiplier` may be any signed int32, including zero and `INT32_MIN`. The double-rounding overload has no sign assertion. The first stage saturates `INT32_MIN * INT32_MIN` to `INT32_MAX` and otherwise rounds the Q31 product to nearest with ties toward positive infinity. The second stage rounds division by `2^max(-shift, 0)` to nearest with ties away from zero.

The C translation relies on Clang's arithmetic right shift for signed values and low-bit-preserving signed narrowing, matching the pinned C++ source on this RV64 target. The scalar mask operations expand to C comparisons that give exactly 0 or 1 where the upstream code masks comparison results with `one`.
