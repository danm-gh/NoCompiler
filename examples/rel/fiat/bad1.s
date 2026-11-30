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
	.file	"bad1.c"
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
	ld	a3, 0(a1)
	lui	a4, 1
	ld	a5, 8(a1)
	ld	a6, 0(a2)
	ld	a7, 8(a2)
	addiw	t1, a4, -1664
	slli	a3, a3, 6
	ld	t5, 16(a2)
	slli	a4, a5, 6
	slli	a5, a6, 7
	ld	t4, 24(a2)
	mul	a6, a7, t1
	ld	t6, 16(a1)
	mul	t0, t5, t1
	slli	a7, a7, 7
	mul	s1, a5, a4
	ld	t2, 32(a2)
	mul	t3, t4, t1
	ld	a2, 32(a1)
	mulhu	s0, a5, a3
	mul	s2, a7, a3
	srli	s3, s1, 13
	ld	s1, 24(a1)
	mul	a1, t2, t1
	slli	a2, a2, 6
	mul	t1, a5, a3
	srli	s2, s2, 13
	add	s3, s3, s0
	slli	s4, t6, 6
	mulhu	s5, a1, a4
	slli	s0, s1, 6
	mulhu	s1, a6, a2
	mul	s6, t0, a2
	add	s2, s3, s2
	mul	t6, t3, s4
	mulhu	s3, t0, s0
	srli	s6, s6, 13
	add	s1, s2, s1
	mul	s2, a5, s4
	mulhu	s7, a5, a4
	mul	s8, t3, s0
	add	s1, s1, s6
	mul	s6, a7, a4
	srli	s2, s2, 13
	slli	t5, t5, 7
	mulhu	s9, t3, s4
	srli	s8, s8, 13
	add	s1, s1, s3
	srli	s3, s6, 13
	add	s2, s2, s7
	mulhu	s6, a7, a3
	mul	s7, a1, s4
	add	s1, s1, s8
	mul	s8, t5, a3
	add	s2, s2, s3
	slli	t4, t4, 7
	mul	s3, a5, s0
	srli	s7, s7, 13
	add	s1, s1, s9
	srli	s8, s8, 13
	add	s2, s2, s6
	mulhu	s6, a5, s4
	srli	s3, s3, 13
	mul	s9, a7, s4
	add	s1, s1, s7
	mulhu	s7, t0, a2
	add	s2, s2, s8
	mul	s8, t3, a2
	add	s3, s3, s6
	mulhu	s6, a7, a4
	srli	s9, s9, 13
	add	s1, s1, s5
	mul	s5, a5, a2
	srli	s8, s8, 13
	add	s2, s2, s7
	mul	s7, t5, a4
	add	s3, s3, s9
	mulhu	s9, a5, s0
	srli	s5, s5, 13
	add	s2, s2, s8
	mul	s8, a7, s0
	srli	s7, s7, 13
	add	s3, s3, s6
	mulhu	s6, t3, s0
	add	s5, s5, s9
	mulhu	s9, t5, a3
	srli	s8, s8, 13
	add	s3, s3, s7
	mul	s7, a1, s0
	add	s2, s2, s6
	mul	s6, t4, a3
	add	s5, s5, s8
	mulhu	s8, a7, s4
	add	s3, s3, s9
	mul	s9, t5, s4
	mul	t0, t0, s0
	srli	s7, s7, 13
	srli	s6, s6, 13
	add	s5, s5, s8
	mulhu	s8, a1, s4
	srli	s9, s9, 13
	add	s2, s2, s7
	mulhu	s4, t5, s4
	add	s3, s3, s6
	mulhu	t5, t5, a4
	add	s5, s5, s9
	mul	s6, t4, a4
	slli	t2, t2, 7
	mulhu	t3, t3, a2
	add	s2, s2, s8
	mul	s7, a1, a2
	srli	s6, s6, 13
	add	t5, s5, t5
	srli	s5, s1, 51
	add	t3, s3, t3
	mulhu	s3, t4, a3
	srli	s7, s7, 13
	add	t5, t5, s6
	mul	s6, t2, a3
	add	s2, s2, s5
	mulhu	a7, a7, s0
	add	t3, t3, s7
	mulhu	s0, a1, s0
	add	t5, t5, s3
	mul	a6, a6, a2
	srli	s3, s6, 13
	mulhu	a5, a5, a2
	add	t3, t3, s0
	srli	s0, s2, 51
	srli	t1, t1, 13
	srli	a6, a6, 13
	add	t5, t5, s3
	mulhu	a2, a1, a2
	add	t3, t3, s0
	add	a5, a7, a5
	add	a6, a6, t1
	srli	a7, t0, 13
	add	a2, t5, a2
	mulhu	t0, t4, a4
	add	a5, a5, s4
	srli	t1, t3, 51
	mul	a1, a1, a4
	add	a4, a6, a7
	mulhu	a3, t2, a3
	srli	a6, t6, 13
	add	a2, a2, t1
	add	a5, a5, t0
	srli	a1, a1, 13
	add	a4, a4, a6
	li	a6, -1
	add	a3, a5, a3
	srli	a5, a2, 51
	add	a1, a4, a1
	srli	a4, a6, 13
	add	a3, a3, a5
	and	a1, a1, a4
	sh3add	a5, a3, a3
	sh1add	a3, a5, a3
	add	a1, a3, a1
	and	a3, s1, a4
	srli	a5, a1, 51
	add	a3, a5, a3
	and	a5, s2, a4
	srli	a6, a3, 51
	and	a1, a1, a4
	and	a3, a3, a4
	add	a5, a6, a5
	sd	a1, 0(a0)
	and	a1, t3, a4
	and	a2, a2, a4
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

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
