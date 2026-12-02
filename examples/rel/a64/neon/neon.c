// Small integer kernels for the AArch64 vector equivalence tests (crates/nocompiler-rel/tests/a64.sh):
// clang vectorizes them at -O2; the scalar side is the same C with general registers only.
#include <stdint.h>

void add4(int32_t *restrict a, const int32_t *restrict b, const int32_t *restrict c) {
  for (int i = 0; i < 4; i++) a[i] = b[i] + c[i];
}

void add16(uint8_t *restrict a, const uint8_t *restrict b, const uint8_t *restrict c) {
  for (int i = 0; i < 16; i++) a[i] = b[i] + c[i];
}

void mla4(int32_t *restrict a, const int32_t *restrict b, const int32_t *restrict c) {
  for (int i = 0; i < 4; i++) a[i] += b[i] * c[i];
}

void sub8h(int16_t *restrict a, const int16_t *restrict b, const int16_t *restrict c) {
  for (int i = 0; i < 8; i++) a[i] = b[i] - c[i];
}

int32_t dot16(const int16_t *a, const int16_t *b) {
  int32_t s = 0;
  for (int i = 0; i < 8; i++) s += a[i] * b[i];
  return s;
}

int32_t sum8(const int32_t *a) {
  int32_t s = 0;
  for (int i = 0; i < 8; i++) s += a[i];
  return s;
}

int32_t dot8(const int8_t *a, const int8_t *b) {
  int32_t s = 0;
  for (int i = 0; i < 16; i++) s += a[i] * b[i];
  return s;
}

uint32_t udot8(const uint8_t *a, const uint8_t *b) {
  uint32_t s = 0;
  for (int i = 0; i < 16; i++) s += a[i] * b[i];
  return s;
}

void scale(int32_t *restrict r, const int16_t *restrict a, int32_t k) {
  for (int i = 0; i < 8; i++) r[i] = a[i] * k;
}

void sra4(int32_t *restrict r, const int32_t *restrict a) {
  for (int i = 0; i < 4; i++) r[i] = a[i] >> 3;
}

void splat(int32_t *restrict r, int32_t k) {
  for (int i = 0; i < 4; i++) r[i] = k;
}
