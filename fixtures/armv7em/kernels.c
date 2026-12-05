/* Leaf kernels for the ARMv7E-M (Cortex-M4/M7) Lean checks. Freestanding, no libc. */
#include <stdint.h>

/* Saturating 32-bit add (Q31 style). */
int32_t sat_add(int32_t a, int32_t b) {
  int64_t s = (int64_t)a + (int64_t)b;
  if (s > INT32_MAX) return INT32_MAX;
  if (s < INT32_MIN) return INT32_MIN;
  return (int32_t)s;
}

/* Multiply-accumulate of the low signed halfwords. */
int32_t mac16(int32_t acc, int32_t x, int32_t y) {
  return acc + (int32_t)(int16_t)x * (int32_t)(int16_t)y;
}

/* Copy two words: two loads and two stores through caller-provided buffers. */
__attribute__((noinline)) void copy_pair(uint32_t *dst, const uint32_t *src) {
  uint32_t a = src[0], b = src[1];
  dst[0] = a;
  dst[1] = b;
}

/* Global buffers; `init_pair` is scheduled differently for Cortex-M4 and Cortex-M7. */
uint32_t buf_src[2] = {0x11223344u, 0x55667788u};
uint32_t buf_dst[2];
void init_pair(void) {
  buf_dst[0] = buf_src[0];
  buf_dst[1] = buf_src[1];
}

/* Entry: a real BL to `copy_pair`, then return 15. */
int32_t reset(void) {
  copy_pair(buf_dst, buf_src);
  return 15;
}

/* Loops (unrolling disabled so the loop is one block): sum and fill `n` words. */
uint32_t sum_words(const uint32_t *p, uint32_t n) {
  uint32_t s = 0;
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < n; i++) s += p[i];
  return s;
}

void fill_words(uint32_t *p, uint32_t n, uint32_t v) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < n; i++) p[i] = v;
}
