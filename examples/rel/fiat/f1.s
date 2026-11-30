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
#:   stack  128
#:   frame  128 slots 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120
	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"fast25519.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	addi	sp, sp, -128
	sd	ra, 120(sp)
	sd	s0, 112(sp)
	sd	s1, 104(sp)
	sd	s2, 96(sp)
	sd	s3, 88(sp)
	sd	s4, 80(sp)
	sd	s5, 72(sp)
	sd	s6, 64(sp)
	sd	s7, 56(sp)
	sd	s8, 48(sp)
	sd	s9, 40(sp)
	sd	s10, 32(sp)
	sd	s11, 24(sp)
	ld	a4, 32(a2)
	sd	a4, 16(sp)
	li	a3, 19
	ld	a7, 8(a2)
	ld	a6, 16(a2)
	ld	t0, 32(a1)
	mul	t3, a4, a3
	mul	t2, a7, a3
	mul	s2, a6, a3
	ld	t1, 24(a1)
	mul	a4, t3, t0
	ld	a5, 24(a2)
	mul	t6, t2, t0
	mul	s0, t1, s2
	mul	t5, a5, a3
	mulhu	s1, t2, t0
	ld	t2, 16(a1)
	mulhu	s3, t1, s2
	add	s4, s0, t6
	mulhu	s6, t3, t0
	mul	s5, t2, t5
	add	s3, s3, s1
	sltu	s0, s4, s0
	mul	s1, t5, t0
	mulhu	s7, t2, t5
	ld	t6, 8(a1)
	add	s0, s3, s0
	add	s8, s4, s5
	mulhu	s9, t5, t0
	mul	s5, t6, t3
	sltu	s4, s8, s4
	add	s7, s0, s7
	mul	s3, s2, t0
	ld	s0, 0(a2)
	mulhu	s10, t6, t3
	ld	a2, 0(a1)
	add	a1, s7, s4
	add	s4, s8, s5
	mulhu	s5, s2, t0
	mul	s2, a2, s0
	add	a1, a1, s10
	sltu	s7, s4, s8
	mul	s8, t1, a7
	mulhu	s10, a2, s0
	add	s7, a1, s7
	add	a1, s4, s2
	mul	s11, t2, a6
	mulhu	ra, t1, a7
	add	s7, s7, s10
	sltu	s4, a1, s4
	mulhu	s10, t2, a6
	add	s2, s11, s8
	mul	s8, t1, t3
	add	s4, s7, s4
	mul	s7, t1, t5
	add	s10, s10, ra
	sltu	s11, s2, s11
	mulhu	ra, t1, t5
	slli	t5, s4, 13
	srli	s4, a1, 51
	add	s10, s10, s11
	mulhu	s11, t6, a5
	mulhu	a3, t2, a7
	or	t4, s4, t5
	sd	t4, 8(sp)
	mulhu	t4, t1, t3
	add	s4, s10, s11
	mul	s10, t2, a7
	add	a3, a3, s6
	mulhu	s6, t2, t3
	add	t4, t4, s9
	mul	t3, t2, t3
	add	s9, s10, a4
	add	s5, ra, s5
	mul	s11, s0, t0
	add	s3, s7, s3
	mulhu	t0, s0, t0
	add	s1, s8, s1
	sltu	s10, s9, s10
	mul	ra, s0, t1
	mulhu	t1, s0, t1
	sltu	s7, s3, s7
	sltu	s8, s1, s8
	mul	t5, s0, t2
	add	a3, a3, s10
	mulhu	t2, s0, t2
	add	s5, s5, s7
	mul	s7, t6, a7
	add	t4, t4, s8
	mul	s8, s0, t6
	mulhu	s0, s0, t6
	add	t3, s3, t3
	add	s5, s5, s6
	mulhu	s6, t6, a7
	add	s7, s1, s7
	mul	s10, t6, a5
	sltu	s3, t3, s3
	mul	a4, t6, a6
	add	t4, t4, s6
	mulhu	t6, t6, a6
	add	s6, s2, s10
	ld	s10, 32(sp)
	sltu	s1, s7, s1
	add	s3, s5, s3
	ld	s5, 72(sp)
	add	a4, s9, a4
	add	a3, a3, t6
	add	t6, t3, s8
	ld	s8, 48(sp)
	add	t4, t4, s1
	sltu	s1, s6, s2
	add	s0, s3, s0
	sltu	s2, a4, s9
	ld	s9, 40(sp)
	add	t5, s7, t5
	sltu	t3, t6, t3
	add	s1, s4, s1
	ld	s4, 80(sp)
	mul	s3, a2, a7
	add	a3, a3, s2
	ld	s2, 96(sp)
	add	t2, t4, t2
	add	t3, s0, t3
	sltu	t4, t5, s7
	ld	s7, 56(sp)
	mulhu	a7, a2, a7
	add	s0, t6, s3
	ld	s3, 88(sp)
	add	t0, s1, t0
	ld	s1, 104(sp)
	add	a3, a3, t1
	add	t1, t2, t4
	mul	t2, a2, a6
	add	a7, t3, a7
	sltu	t3, s0, t6
	li	t4, -1
	add	t6, a4, ra
	mulhu	a6, a2, a6
	add	t2, t5, t2
	add	a7, a7, t3
	mul	t3, a2, a5
	srli	t4, t4, 13
	sltu	a4, t6, a4
	add	a6, t1, a6
	sltu	t1, t2, t5
	slli	a7, a7, 13
	srli	t5, s0, 51
	add	a3, a3, a4
	and	a4, s0, t4
	mulhu	a5, a2, a5
	add	t3, t6, t3
	add	a6, a6, t1
	or	a7, t5, a7
	ld	t1, 8(sp)
	add	a4, a4, t1
	and	t1, t2, t4
	add	a3, a3, a5
	sltu	a5, t3, t6
	slli	a6, a6, 13
	srli	t2, t2, 51
	srli	t5, a4, 51
	add	a7, t1, a7
	ld	s0, 16(sp)
	mul	t1, a2, s0
	add	t6, s6, s11
	ld	s11, 24(sp)
	add	a3, a3, a5
	or	a5, t2, a6
	add	a6, a7, t5
	and	a7, t3, t4
	sltu	t2, t6, s6
	ld	s6, 64(sp)
	add	t1, t6, t1
	slli	a3, a3, 13
	srli	t3, t3, 51
	add	a5, a7, a5
	srli	a7, a6, 51
	mulhu	a2, a2, s0
	ld	s0, 112(sp)
	add	t0, t0, t2
	or	a3, t3, a3
	add	a5, a5, a7
	and	a7, t1, t4
	add	a2, t0, a2
	sltu	t0, t1, t6
	add	a3, a7, a3
	srli	a7, a5, 51
	add	a2, a2, t0
	add	a3, a3, a7
	slli	a2, a2, 13
	srli	a7, t1, 51
	or	a2, a7, a2
	srli	a7, a3, 51
	add	a2, a7, a2
	li	a7, 19
	mul	a2, a2, a7
	and	a1, a1, t4
	add	a1, a2, a1
	and	a2, a4, t4
	srli	a4, a1, 51
	add	a2, a4, a2
	and	a4, a6, t4
	srli	a6, a2, 51
	and	a1, a1, t4
	and	a2, a2, t4
	add	a4, a6, a4
	sd	a1, 0(a0)
	and	a1, a5, t4
	and	a3, a3, t4
	sd	a2, 8(a0)
	sd	a4, 16(a0)
	sd	a1, 24(a0)
	sd	a3, 32(a0)
	ld	ra, 120(sp)
	addi	sp, sp, 128
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
