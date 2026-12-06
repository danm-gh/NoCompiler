/*
 * Representative CMSIS-DSP and CMSIS-NN kernels for ARMv7E-M (Cortex-M4 / Cortex-M7)
 * evaluation with the NoCompiler CLI (`nocompiler safe check` and `nocompiler equiv prove`).
 *
 * Freestanding C99, no libc, soft-float ABI (`clang --target=thumbv7em-none-eabi`).
 * Follows upstream ARM CMSIS-DSP / CMSIS-NN signatures and algorithms (`q7_t`, `q15_t`, `q31_t`).
 */
#include <stdint.h>

typedef int8_t  q7_t;
typedef int16_t q15_t;
typedef int32_t q31_t;
typedef int64_t q63_t;

static inline q31_t clip_q63_to_q31(q63_t x) {
  if (x > (q63_t)INT32_MAX) return INT32_MAX;
  if (x < (q63_t)INT32_MIN) return INT32_MIN;
  return (q31_t)x;
}

/* 1. CMSIS-DSP arm_copy_q31 (scalar loop, unroll disabled for 1:1 cut alignment). */
void arm_copy_q31(const q31_t *pSrc, q31_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    pDst[i] = pSrc[i];
  }
}

/* 2. CMSIS-DSP arm_fill_q31 (scalar loop, unroll disabled). */
void arm_fill_q31(q31_t value, q31_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    pDst[i] = value;
  }
}

/* 3. CMSIS-DSP arm_offset_q31 (wrapping 32-bit variant, unroll disabled). */
void arm_offset_q31_wrap(const q31_t *pSrc, q31_t offset, q31_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    pDst[i] = (q31_t)((uint32_t)pSrc[i] + (uint32_t)offset);
  }
}

/* 4. CMSIS-DSP arm_add_q31 (saturating Q31 addition loop -> QADD on Cortex-M4/M7). */
void arm_add_q31(const q31_t *pSrcA, const q31_t *pSrcB, q31_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    pDst[i] = clip_q63_to_q31((q63_t)pSrcA[i] + (q63_t)pSrcB[i]);
  }
}

/* 5. CMSIS-DSP arm_sub_q31 (saturating Q31 subtraction loop -> QSUB on Cortex-M4/M7). */
void arm_sub_q31(const q31_t *pSrcA, const q31_t *pSrcB, q31_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    pDst[i] = clip_q63_to_q31((q63_t)pSrcA[i] - (q63_t)pSrcB[i]);
  }
}

/* 6. CMSIS-DSP arm_negate_q31 (saturating Q31 negation). */
void arm_negate_q31(const q31_t *pSrc, q31_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    q31_t in = pSrc[i];
    pDst[i] = (in == INT32_MIN) ? INT32_MAX : -in;
  }
}

/* 7. CMSIS-DSP arm_abs_q31 (saturating Q31 absolute value). */
void arm_abs_q31(const q31_t *pSrc, q31_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    q31_t in = pSrc[i];
    if (in > 0) {
      pDst[i] = in;
    } else {
      pDst[i] = (in == INT32_MIN) ? INT32_MAX : -in;
    }
  }
}

/* 8. CMSIS-DSP arm_dot_prod_q15 (32-bit accumulated Q15 dot product, unroll disabled). */
q31_t arm_dot_prod_q15_32(const q15_t *pSrcA, const q15_t *pSrcB, uint32_t blockSize) {
  q31_t sum = 0;
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    sum += (q31_t)pSrcA[i] * (q31_t)pSrcB[i];
  }
  return sum;
}

/* 9. CMSIS-NN arm_relu_q7 (in-place ReLU on signed bytes). */
void arm_relu_q7(q7_t *data, uint32_t size) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < size; i++) {
    if (data[i] < 0) data[i] = 0;
  }
}

/* 10. CMSIS-NN arm_relu_q15 (in-place ReLU on signed 16-bit values). */
void arm_relu_q15(q15_t *data, uint32_t size) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < size; i++) {
    if (data[i] < 0) data[i] = 0;
  }
}

/* 11. CMSIS-DSP / CMSIS-NN arm_q7_to_q15 (widen Q7 to Q15 with << 8). */
void arm_q7_to_q15(const q7_t *pSrc, q15_t *pDst, uint32_t blockSize) {
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    pDst[i] = (q15_t)((uint16_t)(q15_t)pSrc[i] << 8);
  }
}

/* 12. CMSIS-DSP arm_max_q31_val (maximum element over non-empty Q31 vector). */
q31_t arm_max_q31_val(const q31_t *pSrc, uint32_t blockSize) {
  q31_t maxVal = pSrc[0];
#pragma clang loop unroll(disable)
  for (uint32_t i = 1; i < blockSize; i++) {
    q31_t v = pSrc[i];
    if (v > maxVal) maxVal = v;
  }
  return maxVal;
}

/* 13. Scalar saturating Q31 add (single-element CMSIS __QADD helper). */
q31_t cmsis_qadd(q31_t a, q31_t b) {
  return clip_q63_to_q31((q63_t)a + (q63_t)b);
}

/* 14. Scalar Q15 MAC (single-element CMSIS __SMLABB helper). */
q31_t cmsis_smlabb(q31_t acc, q15_t a, q15_t b) {
  return acc + (q31_t)a * (q31_t)b;
}

/* 15. Upstream CMSIS-DSP style 4x-unrolled arm_copy_q31 (tests k:1 / unrolling gap). */
void arm_copy_q31_unroll4(const q31_t *pSrc, q31_t *pDst, uint32_t blockSize) {
  uint32_t blkCnt = blockSize >> 2U;
  while (blkCnt > 0U) {
    *pDst++ = *pSrc++;
    *pDst++ = *pSrc++;
    *pDst++ = *pSrc++;
    *pDst++ = *pSrc++;
    blkCnt--;
  }
  blkCnt = blockSize & 3U;
  while (blkCnt > 0U) {
    *pDst++ = *pSrc++;
    blkCnt--;
  }
}

/* 16. Upstream CMSIS-DSP arm_dot_prod_q15 with 64-bit accumulator (tests SMLAL / 64-bit). */
q63_t arm_dot_prod_q15_64(const q15_t *pSrcA, const q15_t *pSrcB, uint32_t blockSize) {
  q63_t sum = 0;
#pragma clang loop unroll(disable)
  for (uint32_t i = 0; i < blockSize; i++) {
    sum += (q63_t)((q31_t)pSrcA[i] * (q31_t)pSrcB[i]);
  }
  return sum;
}
