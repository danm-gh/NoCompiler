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
#:   frame  80 slots 8, 16, 24, 32, 40, 48, 56, 64, 72
	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"sh13.c"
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
	ld	a3, 0(a1)
	ld	a4, 8(a1)
	lui	a5, 1
	ld	a6, 16(a1)
	ld	a7, 0(a2)
	ld	t2, 8(a2)
	addiw	t3, a5, -1664
	ld	s4, 16(a2)
	slli	a3, a3, 6
	ld	t5, 24(a2)
	ld	t0, 32(a2)
	mul	s0, t2, t3
	slli	a5, a7, 7
	mul	t4, s4, t3
	slli	a2, a4, 6
	mul	t1, t5, t3
	slli	a4, a6, 6
	mul	a6, t0, t3
	ld	t3, 32(a1)
	mul	s1, a5, a3
	slli	a7, t2, 7
	mul	t2, a5, a2
	ld	t6, 24(a1)
	mulhu	s3, a5, a3
	slli	a1, t3, 6
	mul	s2, a6, a2
	mul	s7, a7, a3
	srli	s6, t2, 13
	slli	t3, t6, 6
	mulhu	t6, a6, a2
	slli	t2, s4, 7
	mul	s5, s0, a1
	srli	s4, s7, 13
	add	s3, s6, s3
	srli	s1, s1, 13
	mul	s6, t4, t3
	mulhu	s0, s0, a1
	srli	s5, s5, 13
	mul	s7, t4, a1
	add	s3, s3, s4
	slli	t5, t5, 7
	mul	s4, t1, a4
	srli	s6, s6, 13
	add	s1, s5, s1
	srli	s5, s7, 13
	add	s0, s3, s0
	mulhu	s3, t1, a4
	srli	s4, s4, 13
	mulhu	s7, t4, t3
	add	s1, s1, s6
	mul	s6, t1, t3
	add	s0, s0, s5
	srli	s2, s2, 13
	mul	s5, a5, a4
	add	s1, s1, s4
	mulhu	s4, a5, a2
	srli	s6, s6, 13
	add	s7, s0, s7
	mul	s8, a7, a2
	srli	s5, s5, 13
	add	s0, s1, s2
	mul	s1, a6, a4
	add	s2, s7, s6
	mulhu	s6, a7, a3
	srli	s7, s8, 13
	add	s4, s5, s4
	srli	s1, s1, 13
	mul	s5, a5, t3
	mulhu	t4, t4, a1
	add	s2, s2, s3
	mul	s3, t2, a3
	add	s4, s4, s7
	mulhu	s7, a5, a4
	srli	s5, s5, 13
	add	s1, s2, s1
	mul	s2, a7, a4
	srli	s3, s3, 13
	add	s4, s4, s6
	mulhu	s6, a7, a2
	add	s5, s5, s7
	mul	s7, t1, a1
	srli	s2, s2, 13
	add	t6, s1, t6
	srli	s1, s0, 51
	add	s3, s4, s3
	mul	s4, a5, a1
	add	s2, s5, s2
	mulhu	s5, a5, t3
	add	t6, t6, s1
	mul	s1, a7, t3
	srli	s4, s4, 13
	add	t4, s3, t4
	mul	s3, t2, a2
	add	s2, s2, s6
	mulhu	s6, t1, t3
	srli	s7, s7, 13
	srli	s1, s1, 13
	add	s4, s4, s5
	mulhu	s5, t2, a3
	srli	s3, s3, 13
	add	t4, t4, s7
	mulhu	s7, a7, a4
	add	s1, s4, s1
	mul	s4, t2, a4
	add	s2, s2, s3
	mul	s3, a6, t3
	add	t4, t4, s6
	mul	s6, t5, a3
	add	s1, s1, s7
	srli	s4, s4, 13
	srli	s3, s3, 13
	add	s2, s2, s5
	mulhu	s5, a6, a4
	srli	s6, s6, 13
	add	s1, s1, s4
	mulhu	s4, t2, a2
	add	t4, t4, s3
	mul	s3, t5, a2
	add	s2, s2, s6
	mulhu	t1, t1, a1
	add	s1, s1, s4
	mul	s4, a6, a1
	slli	t0, t0, 7
	srli	s3, s3, 13
	add	t4, t4, s5
	srli	s5, t6, 51
	add	t1, s2, t1
	srli	s2, s4, 13
	add	s1, s1, s3
	mulhu	s3, t5, a3
	add	t4, t4, s5
	mul	s4, t0, a3
	add	t1, t1, s2
	mulhu	s2, a6, t3
	mulhu	a7, a7, t3
	add	t3, s1, s3
	srli	s1, s4, 13
	mulhu	a5, a5, a1
	add	t1, t1, s2
	srli	s2, t4, 51
	mulhu	a1, a6, a1
	mulhu	a4, t2, a4
	add	a6, t3, s1
	add	t1, t1, s2
	add	a5, a7, a5
	mulhu	a2, t5, a2
	add	a1, a6, a1
	add	a4, a5, a4
	srli	a5, t1, 51
	mulhu	a3, t0, a3
	add	a1, a1, a5
	add	a2, a4, a2
	li	a4, -1
	add	a2, a2, a3
	srli	a3, a1, 51
	srli	a4, a4, 13
	add	a2, a2, a3
	and	a3, s0, a4
	sh3add	a5, a2, a2
	sh1add	a2, a5, a2
	add	a2, a2, a3
	and	a3, t6, a4
	srli	a5, a2, 51
	add	a3, a5, a3
	and	a5, t4, a4
	srli	a6, a3, 51
	and	a2, a2, a4
	and	a3, a3, a4
	add	a5, a6, a5
	sd	a2, 0(a0)
	and	a2, t1, a4
	and	a1, a1, a4
	sd	a3, 8(a0)
	sd	a5, 16(a0)
	sd	a2, 24(a0)
	sd	a1, 32(a0)
	ld	s0, 72(sp)
	ld	s1, 64(sp)
	ld	s2, 56(sp)
	ld	s3, 48(sp)
	ld	s4, 40(sp)
	ld	s5, 32(sp)
	ld	s6, 24(sp)
	ld	s7, 16(sp)
	ld	s8, 8(sp)
	addi	sp, sp, 80
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
