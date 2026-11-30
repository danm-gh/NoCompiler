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
	li	t2, -1
	ld	t3, 0(a1)
	ld	t4, 8(a2)
	srli	t2, t2, 13
	ld	t5, 16(a2)
	ld	t6, 16(a1)
	ld	a7, 24(a2)
	ld	a6, 32(a1)
	slli	t1, t1, 7
	slli	t0, t0, 6
	ld	a5, 24(a1)
	slli	t3, t3, 6
	ld	a4, 32(a2)
	sh3add	a3, t4, t4
	sh3add	a2, t5, t5
	slli	a1, t4, 7
	mul	s0, t1, t0
	sh1add	t4, a3, t4
	sh1add	a3, a2, t5
	slli	t6, t6, 6
	mulhu	a2, t1, t3
	slli	t4, t4, 7
	slli	a3, a3, 7
	mul	s1, a1, t3
	sh3add	s2, a7, a7
	slli	a6, a6, 6
	mul	s3, t1, t6
	sh1add	s2, s2, a7
	srli	s0, s0, 13
	slli	a5, a5, 6
	mulhu	s4, t4, a6
	slli	s2, s2, 7
	mul	s5, a3, a6
	sh3add	s6, a4, a4
	slli	t5, t5, 7
	mulhu	s7, t1, t0
	srli	s1, s1, 13
	add	a2, s0, a2
	mul	s0, a1, t0
	sh1add	s6, s6, a4
	add	a2, a2, s1
	mul	s1, t1, t3
	srli	s3, s3, 13
	slli	s6, s6, 7
	mul	t4, t4, a6
	srli	s5, s5, 13
	add	a2, a2, s4
	mul	s4, t1, a5
	srli	s0, s0, 13
	add	s3, s3, s7
	mul	s7, a3, a5
	srli	s1, s1, 13
	add	a2, a2, s5
	mulhu	s5, a3, a5
	srli	t4, t4, 13
	add	s0, s3, s0
	mul	s3, s2, a5
	srli	s4, s4, 13
	slli	a7, a7, 7
	mulhu	s8, a1, t3
	srli	s7, s7, 13
	add	t4, t4, s1
	mul	s1, t5, t3
	add	a2, a2, s5
	add	t4, t4, s7
	mulhu	s5, t1, t6
	srli	s3, s3, 13
	slli	a4, a4, 7
	mul	s7, a1, t6
	add	s0, s0, s8
	add	a2, a2, s3
	mul	s3, s2, t6
	srli	s1, s1, 13
	mul	s8, t1, a6
	add	s4, s4, s5
	add	s0, s0, s1
	mul	s1, s6, t0
	srli	s5, s7, 13
	mulhu	s7, s2, t6
	srli	s3, s3, 13
	add	s4, s4, s5
	mul	s5, s6, t6
	srli	s8, s8, 13
	add	t4, t4, s3
	mulhu	a3, a3, a6
	srli	s1, s1, 13
	mulhu	s3, a1, t0
	add	a2, a2, s7
	add	t4, t4, s1
	mul	s1, s2, a6
	srli	s5, s5, 13
	srli	s7, t4, 51
	mulhu	s9, t1, a5
	add	a3, s0, a3
	add	a2, a2, s5
	mul	s0, a1, a5
	add	s3, s4, s3
	and	t4, t4, t2
	mul	s4, t5, t0
	srli	s1, s1, 13
	mulhu	s5, s6, t0
	add	s8, s8, s9
	add	a3, a3, s1
	mulhu	s1, s2, a5
	srli	s0, s0, 13
	mulhu	s9, t5, t3
	srli	s4, s4, 13
	add	s0, s8, s0
	mulhu	s8, a1, t6
	add	s3, s3, s4
	add	a2, a2, s5
	mul	s4, t5, t6
	add	a3, a3, s1
	add	a2, a2, s7
	mul	s1, s6, a5
	add	s3, s3, s9
	srli	s5, a2, 51
	mul	s7, a7, t3
	add	s0, s0, s8
	and	a2, a2, t2
	mulhu	s8, s6, t6
	srli	s4, s4, 13
	mulhu	s9, t5, t0
	srli	s1, s1, 13
	add	s0, s0, s4
	mul	s4, a7, t0
	srli	s7, s7, 13
	add	a3, a3, s1
	mulhu	s1, s2, a6
	add	s2, s3, s7
	add	a3, a3, s8
	mul	s3, s6, a6
	add	s0, s0, s9
	ld	s9, 0(sp)
	add	a3, a3, s5
	mulhu	s5, a7, t3
	srli	s4, s4, 13
	srli	s7, a3, 51
	mul	s8, a4, t3
	add	s1, s2, s1
	add	s0, s0, s4
	ld	s4, 40(sp)
	mulhu	s2, s6, a5
	srli	s3, s3, 13
	and	a3, a3, t2
	mulhu	a5, a1, a5
	add	a1, s1, s3
	ld	s3, 48(sp)
	add	s0, s0, s5
	ld	s5, 32(sp)
	mulhu	t1, t1, a6
	srli	s1, s8, 13
	ld	s8, 8(sp)
	mulhu	a6, s6, a6
	ld	s6, 24(sp)
	add	a1, a1, s2
	ld	s2, 56(sp)
	add	s0, s0, s1
	ld	s1, 64(sp)
	mulhu	t5, t5, t6
	add	t6, a1, s7
	ld	s7, 16(sp)
	mulhu	t0, a7, t0
	add	t1, a5, t1
	srli	a7, t6, 51
	mulhu	t3, a4, t3
	add	a6, s0, a6
	ld	s0, 72(sp)
	and	t6, t6, t2
	add	t1, t1, t5
	add	t5, a6, a7
	add	t0, t1, t0
	srli	t1, t5, 51
	and	t5, t5, t2
	add	t0, t0, t3
	add	t0, t0, t1
	sh3add	t1, t0, t0
	sh1add	t0, t1, t0
	add	t0, t0, t4
	srli	t1, t0, 51
	and	t0, t0, t2
	add	t1, t1, a2
	sd	t0, 0(a0)
	srli	t0, t1, 51
	and	t1, t1, t2
	add	t0, t0, a3
	sd	t1, 8(a0)
	sd	t0, 16(a0)
	sd	t6, 24(a0)
	sd	t5, 32(a0)
	addi	sp, sp, 80
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
