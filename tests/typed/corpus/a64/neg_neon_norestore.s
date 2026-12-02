# Negative: o3_neon_save.s mix24 returning without restoring d8 (the restore replaced by add sp).
# clang 15 -O3 -mcpu=cortex-a53 -fno-unroll-loops --target=aarch64-unknown-elf -ffreestanding of
# the C below with N = 24 and N = 26, annotated (audit A-11): with 24 or 26 coefficient vectors
# held in registers clang uses v8 to v10, saving their low halves in the stack (`str d8, [sp,
# #-16]!`; `str d10, [sp, #-32]!` and `stp d9, d8, [sp, #16]`) and restoring them before the
# return (`ldr d8, [sp], #16`; `ldp d9, d8`, `ldr d10, [sp], #32`).
# #include <arm_neon.h>
# void mixN(uint32x4_t *restrict d, const uint32x4_t *restrict a, const uint32x4_t *restrict c, long n) {
#   uint32x4_t k0 = c[0], …, k(N-1) = c[N-1];
#   for (long i = 0; i < n; i++) { uint32x4_t y = a[i];
#     y = veorq_u32(vmulq_u32(y, k0), k1); … y = veorq_u32(vmulq_u32(y, k(N-2)), k(N-1));
#     d[i] = y; } }
#! expect mix24: reject ret-preserved
#: fn mix24 [d, a, c, n]
#:   in     x0: int(d), x1: int(a), x2: int(c), x3: int(n)
#:   borrow d ↦ bytes[16n] rw, a ↦ bytes[16n] ro, c ↦ bytes[384] ro
#:   where  0 ≤ n < 2^50
#:   stack  16
	.text
	.globl	mix24
	.p2align	4
	.type	mix24,@function
mix24:
	str	d8, [sp, #-16]!
	cmp	x3, #1
	b.lt	.LBB0_3
	ldp	q0, q1, [x2]
	ldp	q2, q3, [x2, #32]
	ldp	q4, q5, [x2, #64]
	ldp	q6, q7, [x2, #96]
	ldp	q16, q17, [x2, #128]
	ldp	q18, q19, [x2, #160]
	ldp	q20, q21, [x2, #192]
	ldp	q22, q23, [x2, #224]
	ldp	q24, q25, [x2, #256]
	ldp	q26, q27, [x2, #288]
	ldp	q28, q29, [x2, #320]
	ldp	q30, q31, [x2, #352]
	.p2align	4, 0x0, 8
.LBB0_2:
	#: inv [j] x3: int(j), x1: int(a + 16n - 16j), x0: int(d + 16n - 16j) where 1 ≤ j ≤ n decreases j
	ldr	q8, [x1], #16
	subs	x3, x3, #1
	mul	v8.4s, v8.4s, v0.4s
	eor	v8.16b, v8.16b, v1.16b
	mul	v8.4s, v8.4s, v2.4s
	eor	v8.16b, v8.16b, v3.16b
	mul	v8.4s, v8.4s, v4.4s
	eor	v8.16b, v8.16b, v5.16b
	mul	v8.4s, v8.4s, v6.4s
	eor	v8.16b, v8.16b, v7.16b
	mul	v8.4s, v8.4s, v16.4s
	eor	v8.16b, v8.16b, v17.16b
	mul	v8.4s, v8.4s, v18.4s
	eor	v8.16b, v8.16b, v19.16b
	mul	v8.4s, v8.4s, v20.4s
	eor	v8.16b, v8.16b, v21.16b
	mul	v8.4s, v8.4s, v22.4s
	eor	v8.16b, v8.16b, v23.16b
	mul	v8.4s, v8.4s, v24.4s
	eor	v8.16b, v8.16b, v25.16b
	mul	v8.4s, v8.4s, v26.4s
	eor	v8.16b, v8.16b, v27.16b
	mul	v8.4s, v8.4s, v28.4s
	eor	v8.16b, v8.16b, v29.16b
	mul	v8.4s, v8.4s, v30.4s
	eor	v8.16b, v8.16b, v31.16b
	str	q8, [x0], #16
	b.ne	.LBB0_2
.LBB0_3:
	add	sp, sp, #16
	ret
.Lfunc_end0:
	.size	mix24, .Lfunc_end0-mix24

