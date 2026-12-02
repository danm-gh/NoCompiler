# clang 15 -O3 -march=armv8.2-a+dotprod -mcpu=cortex-a55 -fno-unroll-loops
# --target=aarch64-unknown-elf -ffreestanding of the C below, annotated: the dot product
# instructions (FEAT_DotProd, nocompiler's extension layer A64/Ext) in int8 kernels. clang
# turns the by-element udot of udot_rows into dup + the vector form.
# #include <arm_neon.h>
# int32_t sdot16(const int8_t *a, const int8_t *b, long n) {
#   int32x4_t acc = vdupq_n_s32(0);
#   for (long i = 0; i < n; i++) acc = vdotq_s32(acc, vld1q_s8(a + 16 * i), vld1q_s8(b + 16 * i));
#   return vaddvq_s32(acc); }
# void udot_rows(uint32_t *restrict d, const uint8_t *restrict a, const uint8_t *restrict w, long n) {
#   uint8x8_t wv = vld1_u8(w);
#   for (long i = 0; i < n; i++) { uint32x4_t acc = vdupq_n_u32(0); uint8x16_t x = vld1q_u8(a + 16 * i);
#     acc = vdotq_lane_u32(acc, x, wv, 0); acc = vdotq_lane_u32(acc, x, wv, 1); vst1q_u32(d + 4 * i, acc); } }
#! expect sdot16: accept
#! expect udot_rows: accept
#: fn sdot16 [a, b, n]
#:   in     x0: int(a), x1: int(b), x2: int(n)
#:   borrow a ↦ bytes[16n] ro, b ↦ bytes[16n] ro
#:   where  0 ≤ n < 2^50
#:   out    x0: int
#:   stack  0
#: fn udot_rows [d, a, w, n]
#:   in     x0: int(d), x1: int(a), x2: int(w), x3: int(n)
#:   borrow d ↦ bytes[16n] rw, a ↦ bytes[16n] ro, w ↦ bytes[8] ro
#:   where  0 ≤ n < 2^50
#:   stack  0
	.text
	.globl	sdot16
	.p2align	4
	.type	sdot16,@function
sdot16:
	movi	v0.2d, #0000000000000000
	cmp	x2, #1
	b.lt	.LBB0_2
	.p2align	4, 0x0, 8
.LBB0_1:
	#: inv [j] x2: int(j), x0: int(a + 16n - 16j), x1: int(b + 16n - 16j) where 1 ≤ j ≤ n decreases j
	ldr	q1, [x0], #16
	ldr	q2, [x1], #16
	subs	x2, x2, #1
	sdot	v0.4s, v1.16b, v2.16b
	b.ne	.LBB0_1
.LBB0_2:
	addv	s0, v0.4s
	fmov	w0, s0
	ret
.Lfunc_end0:
	.size	sdot16, .Lfunc_end0-sdot16

	.globl	udot_rows
	.p2align	4
	.type	udot_rows,@function
udot_rows:
	cmp	x3, #1
	b.lt	.LBB1_3
	ldr	d1, [x2]
	dup	v0.4s, v1.s[0]
	dup	v1.4s, v1.s[1]
	.p2align	4, 0x0, 8
.LBB1_2:
	#: inv [j] x3: int(j), x1: int(a + 16n - 16j), x0: int(d + 16n - 16j) where 1 ≤ j ≤ n decreases j
	movi	v2.2d, #0000000000000000
	subs	x3, x3, #1
	ldr	q3, [x1], #16
	udot	v2.4s, v3.16b, v0.16b
	udot	v2.4s, v3.16b, v1.16b
	str	q2, [x0], #16
	b.ne	.LBB1_2
.LBB1_3:
	ret
.Lfunc_end1:
	.size	udot_rows, .Lfunc_end1-udot_rows

