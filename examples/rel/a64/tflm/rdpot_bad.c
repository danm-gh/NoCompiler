/* rdpot.c with `>=` for `>` in the rounding step (wrong on purpose). */
/* Copyright 2026 The TensorFlow Authors. All Rights Reserved.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

/*
 * TFLite Micro commit 57bd10c0305c00b8d2a7df3d6c84bb6bf5fd5703
 * tensorflow/lite/micro/kernels/internal/fixedpoint.h
 * tflite::micro::RoundingDivideByPOT<int32_t>, with its scalar helpers inlined.
 */
#include <stdint.h>
#ifndef NDEBUG
#include <assert.h>
#endif

__attribute__((noinline))
int32_t rounding_divide_by_pot(int32_t x, int exponent) {
#ifndef NDEBUG
  assert(exponent >= 0);
  assert(exponent <= 31);
#endif
  const int32_t mask = (int32_t)((1ll << exponent) - 1);
  const int32_t remainder = x & mask;
  const int32_t threshold = (mask >> 1) + (x < 0);
  return (x >> exponent) + (remainder >= threshold);
}
