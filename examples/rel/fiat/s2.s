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
	ld	a6, 16(a1)
	ld	a7, 0(a2)
	ld	t2, 8(a2)
	ld	s4, 16(a2)
	slli	a3, a3, 6
	ld	t5, 24(a2)
	ld	t0, 32(a2)
	sh3add	s0, t2, t2
	sh1add	s0, s0, t2
	slli	s0, s0, 7
	slli	a5, a7, 7
	sh3add	t4, s4, s4
	sh1add	t4, t4, s4
	slli	t4, t4, 7
	slli	a2, a4, 6
	sh3add	t1, t5, t5
	sh1add	t1, t1, t5
	slli	t1, t1, 7
	slli	a4, a6, 6
	sh3add	a6, t0, t0
	sh1add	a6, a6, t0
	slli	a6, a6, 7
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
	ld	s8, 8(sp)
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
	ld	s7, 16(sp)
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
	ld	s6, 24(sp)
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
	ld	s5, 32(sp)
	mul	s4, t0, a3
	add	t1, t1, s2
	mulhu	s2, a6, t3
	mulhu	a7, a7, t3
	add	t3, s1, s3
	ld	s3, 48(sp)
	srli	s1, s4, 13
	ld	s4, 40(sp)
	mulhu	a5, a5, a1
	add	t1, t1, s2
	srli	s2, t4, 51
	mulhu	a1, a6, a1
	mulhu	a4, t2, a4
	add	a6, t3, s1
	ld	s1, 64(sp)
	add	t1, t1, s2
	ld	s2, 56(sp)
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
	ld	s0, 72(sp)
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
	addi	sp, sp, 80
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
