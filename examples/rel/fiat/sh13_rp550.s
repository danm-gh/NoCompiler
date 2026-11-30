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
	sd	s9, 0(sp)
	ld	t0, 8(a1)
	ld	t1, 0(a2)
	lui	t2, 1
	ld	t3, 0(a1)
	ld	t4, 8(a2)
	addiw	t2, t2, -1664
	ld	t5, 16(a2)
	ld	t6, 16(a1)
	li	a7, -1
	ld	a6, 24(a2)
	ld	a5, 32(a1)
	srli	a7, a7, 13
	slli	t1, t1, 7
	slli	t0, t0, 6
	ld	a4, 24(a1)
	slli	t3, t3, 6
	ld	a3, 32(a2)
	mul	a2, t4, t2
	mul	a1, t5, t2
	slli	t4, t4, 7
	slli	t6, t6, 6
	mul	s0, t1, t0
	slli	a5, a5, 6
	slli	t5, t5, 7
	mulhu	s1, t1, t3
	slli	a4, a4, 6
	slli	s2, a6, 7
	mul	s3, t4, t3
	slli	s4, a3, 7
	mul	a6, a6, t2
	srli	s0, s0, 13
	mul	s5, t1, t6
	add	s0, s0, s1
	mulhu	s1, a2, a5
	srli	s3, s3, 13
	mul	s6, a1, a5
	add	s0, s0, s3
	mulhu	s3, t1, t0
	srli	s5, s5, 13
	mul	s7, t4, t0
	add	s0, s0, s1
	mul	t2, a3, t2
	srli	a3, s6, 13
	mul	s1, t1, t3
	add	s3, s5, s3
	add	a3, s0, a3
	mul	a2, a2, a5
	srli	s0, s7, 13
	mul	s5, t1, a4
	add	s0, s3, s0
	mul	s3, a1, a4
	srli	s1, s1, 13
	mulhu	s6, a1, a4
	srli	a2, a2, 13
	mul	s7, a6, a4
	srli	s5, s5, 13
	add	a2, a2, s1
	mulhu	s1, t4, t3
	srli	s3, s3, 13
	mul	s8, t5, t3
	add	a3, a3, s6
	add	a2, a2, s3
	mulhu	s3, t1, t6
	srli	s6, s7, 13
	mul	s7, t4, t6
	add	s0, s0, s1
	add	a3, a3, s6
	mul	s1, a6, t6
	srli	s6, s8, 13
	mul	s8, t1, a5
	add	s3, s5, s3
	add	s0, s0, s6
	mul	s5, t2, t0
	srli	s6, s7, 13
	mulhu	s7, a6, t6
	srli	s1, s1, 13
	add	s3, s3, s6
	mul	s6, t2, t6
	srli	s8, s8, 13
	add	a2, a2, s1
	mulhu	a1, a1, a5
	srli	s1, s5, 13
	mulhu	s5, t4, t0
	add	a3, a3, s7
	add	a2, a2, s1
	mul	s1, a6, a5
	srli	s6, s6, 13
	srli	s7, a2, 51
	mulhu	s9, t1, a4
	add	a1, s0, a1
	add	a3, a3, s6
	mul	s0, t4, a4
	add	s3, s3, s5
	and	a2, a2, a7
	mul	s5, t5, t0
	srli	s1, s1, 13
	mulhu	s6, t2, t0
	add	s8, s8, s9
	add	a1, a1, s1
	mulhu	s1, a6, a4
	srli	s0, s0, 13
	mulhu	s9, t5, t3
	srli	s5, s5, 13
	add	s0, s8, s0
	mulhu	s8, t4, t6
	add	s3, s3, s5
	add	a3, a3, s6
	mul	s5, t5, t6
	add	a1, a1, s1
	add	a3, a3, s7
	mul	s1, t2, a4
	add	s3, s3, s9
	srli	s6, a3, 51
	mul	s7, s2, t3
	add	s0, s0, s8
	and	a3, a3, a7
	mulhu	s8, t2, t6
	srli	s5, s5, 13
	mulhu	s9, t5, t0
	srli	s1, s1, 13
	add	s0, s0, s5
	mul	s5, s2, t0
	srli	s7, s7, 13
	add	a1, a1, s1
	mulhu	a6, a6, a5
	add	s1, s3, s7
	add	a1, a1, s8
	mul	s3, t2, a5
	add	s0, s0, s9
	ld	s9, 0(sp)
	add	a1, a1, s6
	mulhu	s6, s2, t3
	srli	s5, s5, 13
	srli	s7, a1, 51
	mul	s8, s4, t3
	add	a6, s1, a6
	add	s0, s0, s5
	ld	s5, 32(sp)
	mulhu	s1, t2, a4
	srli	s3, s3, 13
	and	a1, a1, a7
	mulhu	t4, t4, a4
	add	a6, a6, s3
	ld	s3, 48(sp)
	add	a4, s0, s6
	ld	s6, 24(sp)
	mulhu	t1, t1, a5
	srli	s0, s8, 13
	ld	s8, 8(sp)
	mulhu	t2, t2, a5
	add	a6, a6, s1
	ld	s1, 64(sp)
	add	a5, a4, s0
	ld	s0, 72(sp)
	mulhu	t5, t5, t6
	add	t6, a6, s7
	ld	s7, 16(sp)
	mulhu	t0, s2, t0
	ld	s2, 56(sp)
	add	t1, t4, t1
	srli	t4, t6, 51
	mulhu	t3, s4, t3
	ld	s4, 40(sp)
	add	t2, a5, t2
	and	t6, t6, a7
	add	t1, t1, t5
	add	t2, t2, t4
	add	t0, t1, t0
	srli	t1, t2, 51
	and	t2, t2, a7
	add	t0, t0, t3
	add	t0, t0, t1
	sh3add	t1, t0, t0
	sh1add	t0, t1, t0
	add	t0, t0, a2
	srli	t1, t0, 51
	and	t0, t0, a7
	add	t1, t1, a3
	sd	t0, 0(a0)
	srli	t0, t1, 51
	and	t1, t1, a7
	add	t0, t0, a1
	sd	t1, 8(a0)
	sd	t0, 16(a0)
	sd	t6, 24(a0)
	sd	t2, 32(a0)
	addi	sp, sp, 80
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
