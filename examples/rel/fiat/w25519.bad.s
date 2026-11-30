# out = arg1 · arg2 in GF(2^255 − 19), five 51-bit limbs (Fiat-Crypto carry_mul). The signature
# states the buffers (out writable, so it misses both inputs) and the input range: each limb
# at most 0x1a666666666664 (Fiat's loose bound). The equivalence checker takes its regions and
# input bounds from here; the memory-safety checker assumes the ranges at entry.
#: fn mul25519 [o, a, b, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4]
#:   in     a0: int(o), a1: int(a), a2: int(b)
#:   borrow o ↦ bytes[40] rw
#:   borrow a ↦ bytes[40] ro {0: int(x0), 8: int(x1), 16: int(x2), 24: int(x3), 32: int(x4)}
#:   borrow b ↦ bytes[40] ro {0: int(y0), 8: int(y1), 16: int(y2), 24: int(y3), 32: int(y4)}
#:   where  8 ∣ o, 8 ∣ a, 8 ∣ b,
#:          0 ≤ x0 ≤ 0x1a666666666664, 0 ≤ x1 ≤ 0x1a666666666664, 0 ≤ x2 ≤ 0x1a666666666664, 0 ≤ x3 ≤ 0x1a666666666664, 0 ≤ x4 ≤ 0x1a666666666664,
#:          0 ≤ y0 ≤ 0x1a666666666664, 0 ≤ y1 ≤ 0x1a666666666664, 0 ≤ y2 ≤ 0x1a666666666664, 0 ≤ y3 ≤ 0x1a666666666664, 0 ≤ y4 ≤ 0x1a666666666664
#:   stack  80
#:   frame  80 slots 0, 8, 16, 24, 32, 40, 48, 56, 64, 72
	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"w25519.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	addi	sp, sp, -80
	sd	s0, 72(sp)
	sd	s1, 64(sp)
	sd	s2, 56(sp)
	sd	s3, 48(sp)
	sd	s4, 40(sp)
	sd	s5, 32(sp)
	sd	s6, 24(sp)
	sd	s7, 16(sp)
	sd	s8, 8(sp)
	sd	s9, 0(sp)
	li	a3, 19
	ld	t0, 8(a2)
	ld	a7, 16(a2)
	ld	a4, 32(a2)
	ld	a5, 32(a1)
	mul	t2, t0, a3
	mul	t5, a7, a3
	ld	t1, 24(a1)
	mul	t4, a4, a3
	ld	a6, 24(a2)
	mul	t3, t2, a5
	mul	s0, t1, t5
	mul	t6, a6, a3
	mulhu	s1, t2, a5
	ld	t2, 16(a1)
	mulhu	s2, t1, t5
	sub	s3, s0, t3
	mul	s4, t6, a5
	mul	s5, t2, t6
	add	s1, s2, s1
	sltu	s0, s3, s0
	mul	s2, t5, a5
	mulhu	s6, t2, t6
	ld	t3, 8(a1)
	add	s0, s1, s0
	add	s1, s3, s5
	mulhu	t5, t5, a5
	mul	s5, t3, t4
	sltu	s3, s1, s3
	add	s0, s0, s6
	mul	s6, t1, t6
	mulhu	s7, t3, t4
	ld	a2, 0(a2)
	add	s0, s0, s3
	add	s3, s1, s5
	mulhu	s5, t1, t6
	ld	a1, 0(a1)
	mul	s8, t2, t4
	add	s2, s6, s2
	add	s0, s0, s7
	sltu	s1, s3, s1
	mul	s7, a1, a2
	add	s5, s5, t5
	sltu	s6, s2, s6
	mulhu	s9, t2, t4
	add	s0, s0, s1
	mulhu	s1, a1, a2
	add	t5, s3, s7
	add	s5, s5, s6
	add	s6, s2, s8
	mulhu	t6, t6, a5
	add	s0, s0, s1
	sltu	s1, t5, s3
	sltu	s2, s6, s2
	add	s3, s5, s9
	mul	s5, a2, t3
	mul	s7, t1, t4
	add	s0, s0, s1
	mulhu	s1, a2, t3
	add	s2, s3, s2
	mulhu	s3, t1, t4
	add	s5, s6, s5
	slli	s0, s0, 13
	srli	s8, t5, 51
	add	s4, s7, s4
	add	s1, s2, s1
	mul	s2, t4, a5
	sltu	s6, s5, s6
	or	s0, s8, s0
	mul	s8, a1, t0
	add	t6, s3, t6
	sltu	s3, s4, s7
	mul	s7, t3, t0
	add	s1, s1, s6
	mulhu	s6, a1, t0
	add	s8, s5, s8
	mulhu	s9, t4, a5
	add	t6, t6, s3
	mulhu	s3, t3, t0
	add	s7, s4, s7
	add	s1, s1, s6
	sltu	s5, s8, s5
	mul	s6, a2, t2
	add	t4, s8, s0
	sltu	s0, s7, s4
	add	t6, t6, s3
	mul	s3, t2, t0
	add	s1, s1, s5
	mulhu	s4, a2, t2
	sltu	s5, t4, s8
	add	t6, t6, s0
	add	s0, s7, s6
	mulhu	s6, t2, t0
	add	s2, s3, s2
	add	s1, s1, s5
	mul	s5, t3, a7
	add	t6, t6, s4
	sltu	s4, s0, s7
	add	s6, s6, s9
	sltu	s3, s2, s3
	mul	s7, a1, a7
	slli	s1, s1, 13
	srli	s8, t4, 51
	add	t6, t6, s4
	mulhu	s4, a1, a7
	add	s3, s6, s3
	mulhu	s6, t3, a7
	add	s7, s0, s7
	or	s1, s8, s1
	add	t6, t6, s4
	add	s4, s2, s5
	sltu	s0, s7, s0
	add	s3, s3, s6
	mul	s5, t1, t0
	add	s1, s7, s1
	mulhu	t0, t1, t0
	sltu	s2, s4, s2
	add	t6, t6, s0
	mul	s0, a2, t1
	mulhu	t1, a2, t1
	sltu	s6, s1, s7
	add	s2, s3, s2
	mul	s3, t2, a7
	mulhu	a7, t2, a7
	add	t2, s4, s0
	add	t6, t6, s6
	mul	s0, a1, a6
	add	t1, s2, t1
	add	s2, s3, s5
	srli	s5, s1, 51
	sltu	s4, t2, s4
	slli	t6, t6, 13
	add	a7, a7, t0
	mul	t0, t3, a6
	sltu	s3, s2, s3
	add	t1, t1, s4
	mulhu	s4, a1, a6
	or	t6, s5, t6
	add	s0, t2, s0
	mulhu	a6, t3, a6
	add	a7, a7, s3
	add	t1, t1, s4
	add	t0, s2, t0
	sltu	t2, s0, t2
	add	t3, s0, t6
	add	a6, a7, a6
	mul	a7, a2, a5
	sltu	t6, t0, s2
	add	t1, t1, t2
	sltu	t2, t3, s0
	mulhu	a2, a2, a5
	add	a5, a6, t6
	add	a6, t0, a7
	add	a7, t1, t2
	mul	t1, a1, a4
	add	a2, a5, a2
	sltu	a5, a6, t0
	srli	t0, t3, 51
	slli	a7, a7, 13
	mulhu	a1, a1, a4
	add	a2, a2, a5
	or	a4, t0, a7
	add	a5, a6, t1
	add	a1, a2, a1
	sltu	a2, a5, a6
	add	a4, a5, a4
	add	a1, a1, a2
	sltu	a2, a4, a5
	add	a1, a1, a2
	li	a2, -1
	srli	a5, a4, 51
	slli	a1, a1, 13
	or	a1, a5, a1
	srli	a2, a2, 13
	mul	a1, a1, a3
	and	a3, t5, a2
	add	a1, a1, a3
	and	a3, t4, a2
	srli	a5, a1, 51
	add	a3, a5, a3
	and	a5, s1, a2
	srli	a6, a3, 51
	and	a1, a1, a2
	and	a3, a3, a2
	add	a5, a6, a5
	sd	a1, 0(a0)
	and	a1, t3, a2
	and	a2, a4, a2
	sd	a3, 8(a0)
	sd	a5, 16(a0)
	sd	a1, 24(a0)
	sd	a2, 32(a0)
	ld	s0, 72(sp)
	ld	s1, 64(sp)
	ld	s2, 56(sp)
	ld	s3, 48(sp)
	ld	s4, 40(sp)
	ld	s5, 32(sp)
	ld	s6, 24(sp)
	ld	s7, 16(sp)
	ld	s8, 8(sp)
	ld	s9, 0(sp)
	addi	sp, sp, 80
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.globl	sq25519
	.p2align	2
	.type	sq25519,@function
sq25519:
	addi	sp, sp, -16
	sd	s0, 8(sp)
	sd	s1, 0(sp)
	li	a4, 38
	ld	a5, 24(a1)
	ld	a2, 32(a1)
	mul	a7, a5, a4
	ld	a3, 16(a1)
	mul	a6, a2, a4
	ld	a4, 8(a1)
	mul	t0, a3, a7
	mul	t1, a4, a6
	mulhu	t2, a3, a7
	ld	a1, 0(a1)
	mulhu	t3, a4, a6
	add	t4, t1, t0
	li	a7, 19
	mul	t0, a1, a1
	add	t2, t3, t2
	sltu	t1, t4, t1
	mul	t3, a5, a7
	mulhu	t5, a1, a1
	add	t1, t2, t1
	add	t0, t4, t0
	mul	t2, t3, a5
	sltu	t4, t0, t4
	add	t1, t1, t5
	mul	t5, a3, a6
	slli	t6, a4, 1
	mulhu	t3, t3, a5
	add	t1, t1, t4
	mulhu	t4, a3, a6
	add	t2, t5, t2
	mul	s0, a1, t6
	slli	t1, t1, 13
	srli	s1, t0, 51
	add	t3, t4, t3
	sltu	t4, t2, t5
	mulhu	t5, a1, t6
	add	t6, t2, s0
	or	t1, s1, t1
	add	t3, t3, t4
	sltu	t2, t6, t2
	add	t3, t3, t5
	add	t1, t6, t1
	mul	t4, a5, a6
	mul	t5, a4, a4
	add	t2, t3, t2
	sltu	t3, t1, t6
	slli	t6, a3, 1
	mulhu	a6, a5, a6
	mulhu	s0, a4, a4
	add	t4, t5, t4
	add	t2, t2, t3
	mul	t3, a1, t6
	add	a6, s0, a6
	sltu	t5, t4, t5
	slli	t2, t2, 13
	srli	s0, t1, 51
	mulhu	s1, a1, t6
	add	t3, t4, t3
	add	a6, a6, t5
	or	t2, s0, t2
	mul	t5, a2, a7
	sltu	t4, t3, t4
	add	a6, a6, s1
	add	t2, t3, t2
	mul	s0, t5, a2
	mul	s1, a4, t6
	add	a6, a6, t4
	sltu	t3, t2, t3
	slli	a5, a5, 1
	mulhu	t4, t5, a2
	mulhu	t5, a4, t6
	add	t6, s1, s0
	add	a6, a6, t3
	mul	t3, a1, a5
	add	t4, t5, t4
	sltu	t5, t6, s1
	srli	s0, t2, 51
	slli	a6, a6, 13
	add	t4, t4, t5
	add	t3, t6, t3
	mulhu	t5, a1, a5
	or	a6, s0, a6
	sltu	t6, t3, t6
	add	t4, t4, t5
	add	a6, t3, a6
	mul	t5, a3, a3
	mul	s0, a4, a5
	add	t4, t4, t6
	sltu	t3, a6, t3
	mulhu	a4, a4, a5
	slli	a2, a2, 1
	mulhu	a3, a3, a3
	add	a5, s0, t5
	add	t3, t4, t3
	mul	t4, a1, a2
	sltu	t5, a5, s0
	add	a3, a4, a3
	srli	a4, a6, 51
	slli	t3, t3, 13
	mulhu	a1, a1, a2
	add	a2, a3, t5
	or	a3, a4, t3
	add	a4, a5, t4
	add	a1, a2, a1
	sltu	a2, a4, a5
	add	a3, a4, a3
	add	a1, a1, a2
	sltu	a2, a3, a4
	add	a1, a1, a2
	li	a2, -1
	srli	a4, a3, 51
	slli	a1, a1, 13
	or	a1, a4, a1
	srli	a2, a2, 13
	mul	a1, a1, a7
	and	a4, t0, a2
	add	a1, a1, a4
	and	a4, t1, a2
	srli	a5, a1, 51
	add	a4, a5, a4
	and	a5, t2, a2
	srli	a7, a4, 51
	and	a1, a1, a2
	and	a4, a4, a2
	add	a5, a7, a5
	sd	a1, 0(a0)
	and	a1, a6, a2
	and	a2, a3, a2
	sd	a4, 8(a0)
	sd	a5, 16(a0)
	sd	a1, 24(a0)
	sd	a2, 32(a0)
	ld	s0, 8(sp)
	ld	s1, 0(sp)
	addi	sp, sp, 16
	ret
.Lfunc_end1:
	.size	sq25519, .Lfunc_end1-sq25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
