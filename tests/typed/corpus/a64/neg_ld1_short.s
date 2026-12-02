# Negative: o3_neon_ld1.s with a borrowed 16 bytes short.
# clang 15 -O3 -mcpu=cortex-a53 -fno-unroll-loops --target=aarch64-unknown-elf -ffreestanding
# of the C in the comment, annotated (audit A-11): ld1/st1 of two q registers through the
# borrowed pointers, post-indexed by 32. Vector registers are not typed.
# #include <arm_neon.h>
# void xor32(uint8_t *restrict d, const uint8_t *restrict a, long n) {
#   for (long i = 0; i < n; i++) {
#     uint8x16x2_t x = vld1q_u8_x2(a + 32 * i), y = vld1q_u8_x2(d + 32 * i);
#     y.val[0] = veorq_u8(x.val[0], y.val[0]); y.val[1] = veorq_u8(x.val[1], y.val[1]);
#     vst1q_u8_x2(d + 32 * i, y); } }
#! expect xor32: reject mem-bounds
#: fn xor32 [d, a, n]
#:   in     x0: int(d), x1: int(a), x2: int(n)
#:   borrow d ↦ bytes[32n] rw, a ↦ bytes[32n - 16] ro
#:   where  0 ≤ n < 2^50
#:   stack  0
	.text
	.globl	xor32
	.p2align	4
	.type	xor32,@function
xor32:
	cmp	x2, #1
	b.lt	.LBB0_2
	.p2align	4, 0x0, 8
.LBB0_1:
	#: inv [j] x2: int(j), x1: int(a + 32n - 32j), x0: int(d + 32n - 32j) where 1 ≤ j ≤ n decreases j
	ld1	{ v0.16b, v1.16b }, [x1], #32
	subs	x2, x2, #1
	ld1	{ v2.16b, v3.16b }, [x0]
	eor	v4.16b, v2.16b, v0.16b
	eor	v5.16b, v3.16b, v1.16b
	st1	{ v4.16b, v5.16b }, [x0], #32
	b.ne	.LBB0_1
.LBB0_2:
	ret
.Lfunc_end0:
	.size	xor32, .Lfunc_end0-xor32
