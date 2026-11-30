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
	ld	t0, 8(a1)
	ld	t1, 0(a2)
	lui	t2, 1
	li	t3, -1
	ld	t4, 0(a1)
	ld	t5, 8(a2)
	addiw	t2, t2, -1664
	srli	t3, t3, 13
	ld	t6, 16(a1)
	ld	a7, 16(a2)
	ld	a6, 32(a1)
	ld	a5, 24(a2)
	slli	t1, t1, 7
	slli	t0, t0, 6
	ld	a4, 24(a1)
	ld	a3, 32(a2)
	slli	t4, t4, 6
	slli	a2, t5, 7
	mul	a1, t1, t0
	mul	t5, t5, t2
	slli	t6, t6, 6
	slli	s0, a7, 7
	mul	a7, a7, t2
	slli	a6, a6, 6
	srli	a1, a1, 13
	slli	s1, a5, 7
	mulhu	s2, t1, t4
	slli	a4, a4, 6
	slli	s3, a3, 7
	mul	s4, a2, t4
	mul	s5, t1, t6
	add	a1, a1, s2
	mul	a5, a5, t2
	srli	s2, s4, 13
	mulhu	s4, t5, a6
	add	a1, a1, s2
	srli	s2, s5, 13
	mul	s5, a7, a6
	mulhu	s6, t1, t0
	add	a1, a1, s4
	mul	s4, a2, t0
	srli	s5, s5, 13
	mul	s7, t1, t4
	add	s2, s2, s6
	add	a1, a1, s5
	mul	t5, t5, a6
	srli	s4, s4, 13
	mul	s5, t1, a4
	srli	s6, s7, 13
	add	s2, s2, s4
	mul	t2, a3, t2
	srli	t5, t5, 13
	mul	a3, a7, a4
	srli	s4, s5, 13
	add	t5, t5, s6
	mulhu	s5, a7, a4
	mul	s6, a5, a4
	srli	a3, a3, 13
	mulhu	s7, a2, t4
	add	a1, a1, s5
	add	t5, t5, a3
	mul	a3, s0, t4
	srli	s5, s6, 13
	mulhu	s6, t1, t6
	add	s2, s2, s7
	add	a1, a1, s5
	mul	s5, a2, t6
	srli	a3, a3, 13
	mul	s7, a5, t6
	add	s4, s4, s6
	add	a3, s2, a3
	mul	s2, t1, a6
	srli	s5, s5, 13
	mul	s6, t2, t0
	srli	s7, s7, 13
	add	s4, s4, s5
	mulhu	s5, a5, t6
	srli	s2, s2, 13
	add	t5, t5, s7
	mul	s7, t2, t6
	srli	s6, s6, 13
	mulhu	a7, a7, a6
	add	a1, a1, s5
	add	t5, t5, s6
	mulhu	s5, a2, t0
	srli	s6, s7, 13
	srli	s7, t5, 51
	and	t5, t5, t3
	mul	s8, a5, a6
	add	a7, a3, a7
	add	a3, a1, s6
	mulhu	a1, t1, a4
	add	s4, s4, s5
	mul	s5, a2, a4
	srli	s6, s8, 13
	mul	s8, s0, t0
	add	a1, s2, a1
	add	a7, a7, s6
	mulhu	s2, t2, t0
	srli	s5, s5, 13
	mulhu	s6, a5, a4
	srli	s8, s8, 13
	add	a1, a1, s5
	mulhu	s5, s0, t4
	add	s4, s4, s8
	add	a3, a3, s2
	mulhu	s2, a2, t6
	add	a7, a7, s6
	add	a3, a3, s7
	mul	s6, s0, t6
	add	s4, s4, s5
	srli	s5, a3, 51
	and	a3, a3, t3
	mul	s7, t2, a4
	add	a1, a1, s2
	mul	s2, s1, t4
	srli	s6, s6, 13
	srli	s7, s7, 13
	mulhu	s8, t2, t6
	add	a1, a1, s6
	srli	s2, s2, 13
	mulhu	s6, s0, t0
	add	a7, a7, s7
	mul	s7, s1, t0
	add	s2, s4, s2
	add	a7, a7, s8
	ld	s8, 8(sp)
	mulhu	a5, a5, a6
	add	a1, a1, s6
	add	a7, a7, s5
	mul	s4, t2, a6
	srli	s5, s7, 13
	srli	s6, a7, 51
	and	a7, a7, t3
	add	a5, s2, a5
	mulhu	s2, s1, t4
	add	a1, a1, s5
	srli	s4, s4, 13
	mul	s5, s3, t4
	mulhu	s7, t2, a4
	add	a5, a5, s4
	ld	s4, 40(sp)
	add	a1, a1, s2
	ld	s2, 56(sp)
	mulhu	a4, a2, a4
	srli	a2, s5, 13
	ld	s5, 32(sp)
	mulhu	t1, t1, a6
	add	a5, a5, s7
	ld	s7, 16(sp)
	add	a2, a1, a2
	mulhu	t2, t2, a6
	add	a6, a5, s6
	ld	s6, 24(sp)
	mulhu	t6, s0, t6
	ld	s0, 72(sp)
	add	t1, a4, t1
	srli	a5, a6, 51
	and	a6, a6, t3
	mulhu	t0, s1, t0
	ld	s1, 64(sp)
	add	t2, a2, t2
	add	t1, t1, t6
	mulhu	t4, s3, t4
	ld	s3, 48(sp)
	add	t2, t2, a5
	add	t0, t1, t0
	srli	t1, t2, 51
	and	t2, t2, t3
	add	t0, t0, t4
	add	t0, t0, t1
	sh3add	t1, t0, t0
	sh1add	t0, t1, t0
	add	t0, t0, t5
	srli	t1, t0, 51
	and	t0, t0, t3
	add	t1, t1, a3
	sd	t0, 0(a0)
	srli	t0, t1, 51
	and	t1, t1, t3
	add	t0, t0, a7
	sd	t1, 8(a0)
	sd	t0, 16(a0)
	sd	a6, 24(a0)
	sd	t2, 32(a0)
	addi	sp, sp, 80
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
