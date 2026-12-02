/* requant.c with the nudge of a negative product taken as positive (wrong on purpose). */
/*
 * Derived from TFLite Micro commit 57bd10c0305c00b8d2a7df3d6c84bb6bf5fd5703.
 * Copyright 2023, 2026 The TensorFlow Authors. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0
 *
 * tensorflow/lite/micro/kernels/internal/common.cc:80 (int32 overload)
 * tensorflow/lite/micro/kernels/internal/fixedpoint.h:328,356 (scalar helpers)
 * Generic double rounding, with release assertions disabled as by NDEBUG.
 */

#include <stdint.h>

static inline int32_t saturating_rounding_doubling_high_mul(int32_t a,
                                                            int32_t b) {
  _Bool overflow = a == b && a == INT32_MIN;
  int64_t a_64 = a;
  int64_t b_64 = b;
  int64_t ab_64 = a_64 * b_64;
  int32_t nudge = (1 << 30);
  int32_t ab_x2_high32 = (int32_t)((ab_64 + nudge) / (INT64_C(1) << 31));
  return overflow ? INT32_MAX : ab_x2_high32;
}

static inline int32_t rounding_divide_by_pot(int32_t x, int exponent) {
  const int32_t mask = (int32_t)((INT64_C(1) << exponent) - 1);
  const int32_t remainder = x & mask;
  const int32_t threshold = (mask >> 1) + (x < 0);
  return (x >> exponent) + (remainder > threshold);
}

__attribute__((noinline))
int32_t MultiplyByQuantizedMultiplier(int32_t x, int32_t quantized_multiplier,
                                      int shift) {
  int left_shift = shift > 0 ? shift : 0;
  int right_shift = shift > 0 ? 0 : -shift;
  // Preserve the C++ signed sign-bit shift under Clang's C rules as well.
  int32_t scale = (int32_t)(UINT32_C(1) << left_shift);
  return rounding_divide_by_pot(
      saturating_rounding_doubling_high_mul(x * scale, quantized_multiplier),
      right_shift);
}
