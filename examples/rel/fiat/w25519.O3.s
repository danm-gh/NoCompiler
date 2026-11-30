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
#:   stack  304
#:   frame  304 slots 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 288, 296
	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"w25519.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	addi	sp, sp, -304
	sd	ra, 296(sp)
	sd	s0, 288(sp)
	sd	s1, 280(sp)
	sd	s2, 272(sp)
	sd	s3, 264(sp)
	sd	s4, 256(sp)
	sd	s5, 248(sp)
	sd	s6, 240(sp)
	sd	s7, 232(sp)
	sd	s8, 224(sp)
	sd	s9, 216(sp)
	sd	s10, 208(sp)
	sd	s11, 200(sp)
	mv	s3, a2
	ld	s4, 32(a2)
	mv	a4, a1
	mv	s7, a0
	ld	t0, 32(a1)
	li	a0, 19
	mul	t2, s4, a0
	ld	s1, 24(a2)
	mul	a1, t2, t0
	sd	a1, 184(sp)
	mulhu	a1, t2, t0
	sd	a1, 168(sp)
	ld	a2, 16(a2)
	mul	a7, s1, a0
	mul	a1, a7, t0
	sd	a1, 40(sp)
	mulhu	a1, a7, t0
	sd	a1, 24(sp)
	mul	t1, a2, a0
	ld	a5, 8(s3)
	mul	a1, t1, t0
	sd	a1, 48(sp)
	mulhu	a1, t1, t0
	sd	a1, 32(sp)
	ld	t4, 24(a4)
	mul	a3, a5, a0
	mul	s8, a3, t0
	mulhu	s6, a3, t0
	mul	t3, t4, t2
	mul	t6, t4, a7
	ld	s5, 16(a4)
	mulhu	s11, t4, a7
	mul	a6, t4, t1
	mulhu	t1, t4, t1
	mulhu	s2, s5, a7
	mul	s0, s5, a7
	ld	a1, 8(a4)
	ld	a3, 0(s3)
	mulhu	s3, t4, t2
	mulhu	s10, s5, t2
	mul	s9, s5, t2
	mul	t5, a1, t2
	mulhu	a7, a1, t2
	mul	a0, a3, t0
	sd	a0, 192(sp)
	mulhu	a0, a3, t0
	sd	a0, 176(sp)
	mul	a0, t4, a5
	sd	a0, 160(sp)
	mulhu	a0, t4, a5
	sd	a0, 152(sp)
	mul	a0, a3, t4
	sd	a0, 104(sp)
	mulhu	a0, a3, t4
	sd	a0, 96(sp)
	mul	ra, s5, a2
	mulhu	a0, s5, a2
	sd	a0, 144(sp)
	mul	t0, s5, a5
	mulhu	a0, s5, a5
	sd	a0, 88(sp)
	mul	a0, a3, s5
	sd	a0, 16(sp)
	mulhu	a0, a3, s5
	sd	a0, 8(sp)
	ld	a0, 0(a4)
	mulhu	a4, a1, s1
	sd	a4, 120(sp)
	mul	a4, a1, s1
	sd	a4, 112(sp)
	mulhu	a4, a1, a2
	sd	a4, 64(sp)
	mul	a4, a1, a2
	sd	a4, 56(sp)
	mulhu	t2, a1, a5
	mul	a4, a1, a5
	mul	t4, a3, a1
	mulhu	a1, a3, a1
	mul	s5, a0, s4
	sd	s5, 136(sp)
	mulhu	s4, a0, s4
	sd	s4, 128(sp)
	mul	s4, a0, s1
	sd	s4, 80(sp)
	mulhu	s1, a0, s1
	sd	s1, 72(sp)
	mul	s5, a0, a2
	mulhu	s4, a0, a2
	mul	a2, a0, a5
	mulhu	a5, a0, a5
	mul	s1, a0, a3
	mulhu	a0, a0, a3
	add	a3, t1, s6
	add	t1, a6, s8
	sltu	a6, t1, a6
	add	a3, a3, a6
	add	a3, a3, s2
	add	a6, t1, s0
	sltu	t1, a6, t1
	add	a3, a3, t1
	add	a3, a3, a7
	add	a7, a6, t5
	sltu	a6, a7, a6
	add	a3, a3, a6
	add	a0, a3, a0
	add	s1, a7, s1
	sltu	a3, s1, a7
	add	a0, a0, a3
	slli	a0, a0, 13
	srli	a3, s1, 51
	or	a0, a3, a0
	ld	a3, 24(sp)
	add	a3, s3, a3
	ld	a6, 40(sp)
	add	a6, t3, a6
	sltu	a7, a6, t3
	add	a3, a3, a7
	ld	a7, 32(sp)
	add	a7, s11, a7
	ld	t1, 48(sp)
	add	t1, t6, t1
	sltu	t3, t1, t6
	add	a7, a7, t3
	add	a7, a7, s10
	add	t3, t1, s9
	sltu	t1, t3, t1
	add	a7, a7, t1
	add	a1, a7, a1
	add	a7, t3, t4
	sltu	t1, a7, t3
	add	a1, a1, t1
	add	a1, a1, a5
	add	a2, a7, a2
	sltu	a5, a2, a7
	add	a1, a1, a5
	add	s8, a2, a0
	sltu	a0, s8, a2
	add	a0, a1, a0
	slli	a0, a0, 13
	srli	a1, s8, 51
	or	a0, a1, a0
	add	a1, a3, t2
	add	a2, a6, a4
	sltu	a3, a2, a6
	add	a1, a1, a3
	ld	a3, 8(sp)
	add	a1, a1, a3
	ld	a3, 16(sp)
	add	a3, a2, a3
	sltu	a2, a3, a2
	add	a1, a1, a2
	add	a1, a1, s4
	add	a2, a3, s5
	sltu	a3, a2, a3
	add	a1, a1, a3
	add	a0, a2, a0
	sltu	a2, a0, a2
	add	a1, a1, a2
	srli	a2, a0, 51
	slli	a1, a1, 13
	or	a1, a2, a1
	ld	a2, 168(sp)
	ld	a3, 88(sp)
	add	a2, a3, a2
	ld	a3, 184(sp)
	add	a3, t0, a3
	sltu	a4, a3, t0
	add	a2, a2, a4
	ld	a4, 64(sp)
	add	a2, a2, a4
	ld	a4, 56(sp)
	add	a4, a3, a4
	sltu	a3, a4, a3
	add	a2, a2, a3
	ld	a3, 96(sp)
	add	a2, a2, a3
	ld	a3, 104(sp)
	add	a3, a4, a3
	sltu	a4, a3, a4
	add	a2, a2, a4
	ld	a4, 72(sp)
	add	a2, a2, a4
	ld	a4, 80(sp)
	add	a4, a3, a4
	sltu	a3, a4, a3
	add	a2, a2, a3
	add	a1, a4, a1
	sltu	a3, a1, a4
	add	a2, a2, a3
	srli	a3, a1, 51
	slli	a2, a2, 13
	or	a2, a3, a2
	ld	a3, 152(sp)
	ld	a4, 144(sp)
	add	a3, a4, a3
	ld	a4, 160(sp)
	add	a4, ra, a4
	sltu	a5, a4, ra
	add	a3, a3, a5
	ld	a5, 120(sp)
	add	a3, a3, a5
	ld	a5, 112(sp)
	add	a5, a4, a5
	sltu	a4, a5, a4
	add	a3, a3, a4
	ld	a4, 176(sp)
	add	a3, a3, a4
	ld	a4, 192(sp)
	add	a4, a5, a4
	sltu	a5, a4, a5
	add	a3, a3, a5
	ld	a5, 128(sp)
	add	a3, a3, a5
	ld	a5, 136(sp)
	add	a5, a4, a5
	sltu	a4, a5, a4
	add	a3, a3, a4
	add	a2, a5, a2
	sltu	a4, a2, a5
	add	a3, a3, a4
	srli	a4, a2, 51
	slli	a3, a3, 13
	or	a3, a4, a3
	li	a4, 19
	mul	a3, a3, a4
	li	a4, -1
	srli	a4, a4, 13
	and	a5, s1, a4
	and	a6, s8, a4
	add	a3, a3, a5
	srli	a5, a3, 51
	add	a5, a5, a6
	and	a0, a0, a4
	and	a1, a1, a4
	and	a2, a2, a4
	and	a3, a3, a4
	and	a4, a5, a4
	srli	a5, a5, 51
	add	a0, a5, a0
	sd	a3, 0(s7)
	sd	a4, 8(s7)
	sd	a0, 16(s7)
	sd	a1, 24(s7)
	sd	a2, 32(s7)
	ld	ra, 296(sp)
	ld	s0, 288(sp)
	ld	s1, 280(sp)
	ld	s2, 272(sp)
	ld	s3, 264(sp)
	ld	s4, 256(sp)
	ld	s5, 248(sp)
	ld	s6, 240(sp)
	ld	s7, 232(sp)
	ld	s8, 224(sp)
	ld	s9, 216(sp)
	ld	s10, 208(sp)
	ld	s11, 200(sp)
	addi	sp, sp, 304
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.globl	sq25519
	.p2align	2
	.type	sq25519,@function
sq25519:
	addi	sp, sp, -64
	sd	s0, 56(sp)
	sd	s1, 48(sp)
	sd	s2, 40(sp)
	sd	s3, 32(sp)
	sd	s4, 24(sp)
	sd	s5, 16(sp)
	sd	s6, 8(sp)
	sd	s7, 0(sp)
	ld	a3, 32(a1)
	li	a2, 19
	mul	a5, a3, a2
	ld	a6, 24(a1)
	li	a7, 38
	mul	t4, a3, a7
	slli	t5, a3, 1
	mul	t6, a6, a2
	ld	s0, 16(a1)
	ld	a4, 8(a1)
	mul	s1, a6, a7
	slli	s2, a6, 1
	slli	t2, s0, 1
	slli	s3, a4, 1
	mul	t3, a5, a3
	mulhu	s4, a5, a3
	mul	t0, a6, t4
	mulhu	t1, a6, t4
	mul	a3, t6, a6
	mulhu	a6, t6, a6
	mul	a5, s0, t4
	mulhu	a7, s0, t4
	mul	t6, s0, s1
	mulhu	s1, s0, s1
	mulhu	s5, s0, s0
	mul	s0, s0, s0
	mul	s6, a4, t4
	mulhu	t4, a4, t4
	add	t4, t4, s1
	mulhu	s1, a4, s2
	ld	s7, 0(a1)
	add	t6, s6, t6
	sltu	a1, t6, s6
	add	a1, t4, a1
	mulhu	t4, s7, s7
	add	t4, a1, t4
	mul	a1, s7, s7
	add	a1, t6, a1
	sltu	t6, a1, t6
	add	t4, t4, t6
	slli	t4, t4, 13
	srli	t6, a1, 51
	or	t4, t6, t4
	mul	t6, a4, s2
	add	s1, s1, s5
	mulhu	s5, a4, t2
	add	s0, t6, s0
	sltu	t6, s0, t6
	add	t6, s1, t6
	mulhu	s1, s7, t5
	mul	t5, s7, t5
	add	t6, t6, s1
	mulhu	s1, s7, s2
	mul	s2, s7, s2
	add	t5, s0, t5
	sltu	s0, t5, s0
	add	t6, t6, s0
	mulhu	s0, s7, t2
	add	s4, s5, s4
	mulhu	s5, s7, s3
	mul	s3, s7, s3
	mul	s6, s7, t2
	mul	t2, a4, t2
	add	t3, t2, t3
	sltu	t2, t3, t2
	add	t2, s4, t2
	add	t2, t2, s1
	add	s1, t3, s2
	sltu	t3, s1, t3
	add	t2, t2, t3
	mulhu	t3, a4, a4
	add	t1, t3, t1
	mul	a4, a4, a4
	add	t0, a4, t0
	sltu	a4, t0, a4
	add	a4, t1, a4
	add	a4, a4, s0
	add	t1, t0, s6
	sltu	t0, t1, t0
	add	a4, a4, t0
	add	a6, a7, a6
	add	a3, a5, a3
	sltu	a5, a3, a5
	add	a5, a6, a5
	add	a5, a5, s5
	add	a6, a3, s3
	sltu	a3, a6, a3
	add	a3, a5, a3
	add	a5, a6, t4
	sltu	a6, a5, a6
	add	a3, a3, a6
	slli	a3, a3, 13
	srli	a6, a5, 51
	or	a3, a6, a3
	add	a3, t1, a3
	sltu	a6, a3, t1
	add	a4, a4, a6
	srli	a6, a3, 51
	slli	a4, a4, 13
	or	a4, a6, a4
	add	a4, s1, a4
	sltu	a6, a4, s1
	add	a6, t2, a6
	srli	a7, a4, 51
	slli	a6, a6, 13
	or	a6, a7, a6
	add	a6, t5, a6
	sltu	a7, a6, t5
	add	a7, t6, a7
	srli	t0, a6, 51
	slli	a7, a7, 13
	or	a7, t0, a7
	mul	a2, a7, a2
	li	a7, -1
	srli	a7, a7, 13
	and	a1, a1, a7
	and	a5, a5, a7
	add	a1, a2, a1
	srli	a2, a1, 51
	add	a2, a2, a5
	and	a3, a3, a7
	and	a4, a4, a7
	and	a5, a6, a7
	and	a1, a1, a7
	and	a6, a2, a7
	srli	a2, a2, 51
	add	a2, a2, a3
	sd	a1, 0(a0)
	sd	a6, 8(a0)
	sd	a2, 16(a0)
	sd	a4, 24(a0)
	sd	a5, 32(a0)
	ld	s0, 56(sp)
	ld	s1, 48(sp)
	ld	s2, 40(sp)
	ld	s3, 32(sp)
	ld	s4, 24(sp)
	ld	s5, 16(sp)
	ld	s6, 8(sp)
	ld	s7, 0(sp)
	addi	sp, sp, 64
	ret
.Lfunc_end1:
	.size	sq25519, .Lfunc_end1-sq25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
