	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"sh13.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	addi	sp, sp, -96
	sd	s0, 88(sp)
	sd	s1, 80(sp)
	sd	s2, 72(sp)
	sd	s3, 64(sp)
	sd	s4, 56(sp)
	sd	s5, 48(sp)
	sd	s6, 40(sp)
	sd	s7, 32(sp)
	sd	s8, 24(sp)
	sd	s9, 16(sp)
	sd	s10, 8(sp)
	sd	s11, 0(sp)
	ld	t0, 8(a2)
	ld	t1, 16(a2)
	ld	t2, 8(a1)
	ld	t3, 0(a2)
	ld	t4, 24(a2)
	ld	t5, 0(a1)
	ld	t6, 16(a1)
	ld	a7, 32(a2)
	ld	a6, 32(a1)
	ld	a5, 24(a1)
	lui	a4, 1
	slli	t3, t3, 7
	addiw	a4, a4, -1664
	slli	t2, t2, 6
	mul	a3, t0, a4
	mul	a2, t1, a4
	mul	a1, t4, a4
	mul	s0, t3, t2
	mul	a4, a7, a4
	mulhu	s1, t3, t2
	slli	t5, t5, 6
	slli	t0, t0, 7
	slli	t6, t6, 6
	mulhu	s2, t3, t5
	mul	s3, t0, t5
	mul	s4, t3, t6
	mul	s5, t0, t2
	mul	s6, t3, t5
	mulhu	s7, t0, t5
	mulhu	s8, t3, t6
	mul	s9, t0, t6
	mul	s10, a1, t6
	mul	s11, a4, t2
	slli	a6, a6, 6
	slli	a5, a5, 6
	slli	t1, t1, 7
	srli	s0, s0, 13
	srli	s3, s3, 13
	add	s0, s0, s2
	mulhu	s2, a3, a6
	mul	a3, a3, a6
	add	s0, s0, s3
	slli	t4, t4, 7
	mul	s3, a2, a6
	srli	s4, s4, 13
	add	s0, s0, s2
	mul	s2, t3, a5
	srli	s3, s3, 13
	srli	s5, s5, 13
	add	s1, s4, s1
	mulhu	s4, a1, a5
	srli	s6, s6, 13
	srli	a3, a3, 13
	add	s0, s0, s3
	add	s1, s1, s5
	mul	s3, a2, a5
	mulhu	s5, a2, a5
	mulhu	a2, a2, a6
	srli	s2, s2, 13
	srli	s3, s3, 13
	add	a3, a3, s6
	add	s0, s0, s5
	mul	s5, a1, a5
	mul	s6, t1, t5
	add	s1, s1, s7
	add	s2, s2, s8
	mul	s7, t3, a6
	mulhu	s8, a1, t6
	srli	s5, s5, 13
	srli	s6, s6, 13
	srli	s9, s9, 13
	srli	s10, s10, 13
	add	a3, a3, s3
	add	s0, s0, s5
	mul	s3, a4, t6
	mulhu	s5, t0, t2
	add	s1, s1, s6
	add	s2, s2, s9
	mul	s6, a1, a6
	mulhu	s9, t3, a5
	mulhu	a1, a1, a6
	mulhu	t3, t3, a6
	srli	s7, s7, 13
	slli	a7, a7, 7
	srli	s11, s11, 13
	add	a3, a3, s10
	mul	s10, t0, a5
	srli	s3, s3, 13
	add	s0, s0, s8
	mul	s8, t1, t2
	add	a2, s1, a2
	add	s1, s2, s5
	mulhu	s2, a4, t2
	mulhu	s5, t1, t5
	srli	s6, s6, 13
	srli	s10, s10, 13
	add	s7, s7, s9
	srli	s8, s8, 13
	mulhu	s9, t0, t6
	mulhu	t0, t0, a5
	add	a3, a3, s11
	add	s0, s0, s3
	mul	s3, t1, t6
	mul	s11, a4, a5
	mulhu	a5, a4, a5
	add	a2, a2, s6
	add	s6, s7, s10
	mul	s7, t4, t5
	mulhu	s10, a4, t6
	mulhu	t6, t1, t6
	mulhu	t1, t1, t2
	add	s1, s1, s8
	add	s0, s0, s2
	mul	s2, t4, t2
	mul	s8, a4, a6
	mulhu	a6, a4, a6
	mulhu	t2, t4, t2
	mulhu	t4, t4, t5
	mul	a4, a7, t5
	mulhu	t5, a7, t5
	srli	a7, a3, 51
	add	a2, a2, s4
	add	s4, s6, s9
	ld	s9, 16(sp)
	srli	s3, s3, 13
	srli	s6, s11, 13
	ld	s11, 0(sp)
	add	s1, s1, s5
	srli	s5, s7, 13
	ld	s7, 32(sp)
	add	a7, s0, a7
	add	s0, s4, s3
	ld	s3, 64(sp)
	ld	s4, 56(sp)
	add	a2, a2, s6
	ld	s6, 40(sp)
	add	s1, s1, s5
	ld	s5, 48(sp)
	add	t1, s0, t1
	srli	s0, s2, 13
	add	a2, a2, s10
	ld	s10, 8(sp)
	srli	s2, a7, 51
	add	a1, s1, a1
	srli	s1, s8, 13
	ld	s8, 24(sp)
	add	t1, t1, s0
	ld	s0, 88(sp)
	add	a2, a2, s2
	ld	s2, 72(sp)
	add	a1, a1, s1
	ld	s1, 80(sp)
	add	t1, t1, t4
	srli	t4, a4, 13
	add	a5, a1, a5
	srli	a4, a2, 51
	add	t1, t1, t4
	add	t4, a5, a4
	add	t0, t0, t3
	add	t1, t1, a6
	add	t0, t0, t6
	srli	t3, t4, 51
	add	t1, t1, t3
	add	t0, t0, t2
	add	t0, t0, t5
	srli	t2, t1, 51
	add	t0, t0, t2
	li	t2, -1
	sh3add	t3, t0, t0
	srli	t2, t2, 13
	sh1add	t0, t3, t0
	and	t3, a3, t2
	and	t5, a7, t2
	add	t0, t0, t3
	and	t3, a2, t2
	srli	t6, t0, 51
	and	t0, t0, t2
	add	t5, t6, t5
	sd	t0, 0(a0)
	srli	t0, t5, 51
	and	t5, t5, t2
	add	t0, t0, t3
	sd	t5, 8(a0)
	and	t3, t4, t2
	sd	t0, 16(a0)
	and	t0, t1, t2
	sd	t3, 24(a0)
	sd	t0, 32(a0)
	addi	sp, sp, 96
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
