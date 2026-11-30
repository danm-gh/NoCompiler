# out = arg1 · arg2 · R^-1 mod p256, four 64-bit limbs in Montgomery form (Fiat-Crypto).
# The signature states the buffers: out is writable, so it misses both inputs.
#: fn mulp256 [o, a, b]
#:   in     a0: int(o), a1: int(a), a2: int(b)
#:   borrow o ↦ bytes[32] rw
#:   borrow a ↦ bytes[32] ro
#:   borrow b ↦ bytes[32] ro
#:   where  8 ∣ o, 8 ∣ a, 8 ∣ b
#:   stack  96
#:   frame  96 slots 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"wp256.c"
	.globl	mulp256
	.p2align	2
	.type	mulp256,@function
mulp256:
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
	ld	a7, 0(a1)
	ld	t0, 0(a2)
	ld	a6, 8(a2)
	mul	t2, t0, a7
	mul	a3, a6, a7
	mulhu	t1, t0, a7
	slli	a4, t2, 32
	li	a5, -1
	add	a3, t1, a3
	sub	t3, a4, t2
	mulhu	t4, t2, a5
	snez	t5, t2
	ld	a4, 16(a2)
	add	t6, t4, t3
	add	s0, t5, a3
	mul	s1, a4, a7
	mulhu	s2, a6, a7
	add	s3, s0, t6
	sltu	t1, a3, t1
	add	s1, s2, s1
	srli	a3, a5, 32
	sltu	t5, s0, t5
	sltu	s0, s3, s0
	ld	a2, 24(a2)
	add	t1, s1, t1
	mulhu	s4, t2, a3
	sltu	t4, t6, t4
	add	t5, t5, s0
	mul	t6, a2, a7
	mulhu	s0, a4, a7
	add	t4, t4, s4
	add	s4, t5, t1
	sltu	s2, s1, s2
	sltu	t1, t1, s1
	add	s1, s4, t4
	add	t1, s2, t1
	add	t6, s0, t6
	ld	t4, 8(a1)
	sltu	t5, s4, t5
	sltu	s2, s1, s4
	add	s4, t6, t1
	ld	t1, 16(a1)
	mul	s5, t0, t4
	sltu	s0, t6, s0
	add	t5, t5, s2
	sub	s2, s4, t3
	mul	s6, a6, t4
	mulhu	s7, t0, t4
	add	t3, s3, s5
	sltu	t6, s4, t6
	slli	s5, a5, 32
	mulhu	s8, a2, a7
	add	t5, s2, t5
	add	s6, s7, s6
	sltu	s3, t3, s3
	add	t6, s0, t6
	addi	a7, s5, 1
	sltu	s0, s2, s4
	sltu	s2, t5, s2
	mul	s4, a4, t4
	add	s5, s3, s6
	add	t6, t6, s8
	mulhu	s8, a6, t4
	mulhu	t2, t2, a7
	add	s0, s0, s2
	sltu	s2, s6, s7
	add	s1, s5, s1
	add	s4, s8, s4
	slli	s6, t3, 32
	add	t6, t2, t6
	mul	s7, a2, t4
	sltu	s3, s5, s3
	sltu	s5, s1, s5
	add	s2, s4, s2
	sub	s6, s6, t3
	mulhu	s9, t3, a5
	snez	s10, t3
	mulhu	s11, a4, t4
	add	s3, s3, s5
	sltu	s5, s4, s8
	sltu	s4, s2, s4
	add	s8, s9, s6
	add	s1, s10, s1
	add	s0, t6, s0
	add	s2, s3, s2
	add	s4, s5, s4
	add	s5, s11, s7
	sltu	t2, t6, t2
	add	s7, s1, s8
	sltu	t6, s0, t6
	add	t5, s2, t5
	sltu	s11, s5, s11
	add	s4, s5, s4
	sltu	s10, s1, s10
	sltu	s1, s7, s1
	sltu	s3, s2, s3
	sltu	s2, t5, s2
	sltu	s5, s4, s5
	sltu	s8, s8, s9
	mulhu	s9, t3, a3
	add	s1, s10, s1
	add	s2, s3, s2
	add	s3, s0, s4
	mulhu	t4, a2, t4
	add	s4, s11, s5
	add	s5, s8, s9
	add	t5, s1, t5
	add	t6, t2, t6
	add	s2, s3, s2
	add	t4, s4, t4
	mul	t2, t0, t1
	sltu	s0, s3, s0
	add	s4, t5, s5
	sltu	s3, s2, s3
	mul	s5, a6, t1
	mulhu	s8, t0, t1
	add	t2, s7, t2
	sltu	s1, t5, s1
	sltu	t5, s4, t5
	add	s0, s0, s3
	add	t4, t6, t4
	add	s3, s8, s5
	sltu	s5, t2, s7
	add	t5, s1, t5
	sub	s1, s2, s6
	add	s0, t4, s0
	mulhu	t3, t3, a7
	add	s6, s5, s3
	add	t5, s1, t5
	mul	s7, a4, t1
	mulhu	s9, a6, t1
	sltu	s2, s1, s2
	add	s4, s6, s4
	sltu	s1, t5, s1
	add	t3, s0, t3
	sltu	s3, s3, s8
	add	s7, s9, s7
	sltu	s5, s6, s5
	sltu	s6, s4, s6
	sltu	t6, t4, t6
	sltu	t4, s0, t4
	add	s1, s2, s1
	sltu	s0, t3, s0
	add	s2, s7, s3
	add	s3, s5, s6
	mul	s5, a2, t1
	slli	s6, t2, 32
	add	s1, t3, s1
	mulhu	s8, a4, t1
	sltu	s9, s7, s9
	add	s10, s3, s2
	sltu	s2, s2, s7
	sub	s6, s6, t2
	mulhu	s7, t2, a5
	snez	s11, t2
	sltu	t3, s1, t3
	add	t5, s10, t5
	add	s2, s9, s2
	add	s5, s8, s5
	add	s9, s7, s6
	add	s4, s11, s4
	sltu	s3, s10, s3
	sltu	s10, t5, s10
	add	t4, t6, t4
	add	t3, s0, t3
	add	t6, s4, s9
	add	s0, s3, s10
	ld	s10, 8(sp)
	add	s2, s5, s2
	sltu	s3, s9, s7
	sltu	s7, s5, s8
	sltu	s8, s4, s11
	ld	s11, 0(sp)
	sltu	s4, t6, s4
	sltu	s5, s2, s5
	add	s2, s0, s2
	ld	a1, 24(a1)
	mulhu	t1, a2, t1
	add	s4, s8, s4
	mulhu	s8, t2, a3
	add	s5, s7, s5
	add	s1, s2, s1
	sltu	s0, s2, s0
	mul	s7, t0, a1
	add	s3, s3, s8
	add	t5, s4, t5
	sltu	s2, s1, s2
	mul	s8, a6, a1
	mulhu	s9, t0, a1
	add	t0, t6, s7
	add	t1, s5, t1
	add	s3, t5, s3
	add	s0, s0, s2
	sltu	s2, t5, s4
	add	s4, s9, s8
	ld	s8, 24(sp)
	sltu	t6, t0, t6
	sltu	t5, s3, t5
	mul	s5, a4, a1
	add	t3, t3, t4
	mulhu	a6, a6, a1
	add	t1, s0, t1
	add	t4, t6, s4
	add	t5, s2, t5
	sub	s2, s1, s6
	sltu	s4, s4, s9
	ld	s9, 16(sp)
	add	s5, a6, s5
	add	s3, t4, s3
	slli	s6, t0, 32
	sltu	s1, s2, s1
	add	t5, s2, t5
	add	s4, s5, s4
	sltu	t6, t4, t6
	sltu	t4, s3, t4
	sub	s6, s6, t0
	mulhu	a5, t0, a5
	snez	s7, t0
	sltu	s2, t5, s2
	sltu	a6, s5, a6
	sltu	s5, s4, s5
	add	t4, t6, t4
	add	t6, a5, s6
	add	s3, s7, s3
	sltu	s0, t1, s0
	add	s1, s1, s2
	mul	s2, a2, a1
	add	s4, t4, s4
	add	a6, a6, s5
	add	s5, s3, t6
	add	t3, t1, t3
	mulhu	a4, a4, a1
	mulhu	t2, t2, a7
	add	t5, s4, t5
	sltu	s7, s3, s7
	sltu	s3, s5, s3
	add	s2, a4, s2
	sltu	t4, s4, t4
	sltu	s4, t5, s4
	sltu	a5, t6, a5
	mulhu	t6, t0, a3
	add	s3, s7, s3
	add	t2, s1, t2
	addi	s7, s5, 1
	add	a6, s2, a6
	add	t4, t4, s4
	add	a5, a5, t6
	add	t5, s3, t5
	sltu	t1, t3, t1
	sltu	t6, s7, s5
	add	t3, t2, t3
	add	s4, t4, a6
	add	a5, t5, a5
	add	t1, s0, t1
	xori	t6, t6, 1
	sltu	s0, t2, s1
	add	s1, s4, t3
	sltu	s3, t5, s3
	sltu	t5, a5, t5
	sltu	t2, t3, t2
	sub	t3, a5, t6
	sltu	a4, s2, a4
	sltu	a6, a6, s2
	add	t5, s3, t5
	ld	s3, 64(sp)
	sub	s2, s1, s6
	ld	s6, 40(sp)
	mulhu	a1, a2, a1
	add	a2, t3, a7
	add	a4, a4, a6
	sltu	a6, s4, t4
	sltu	t4, s1, s4
	ld	s4, 56(sp)
	add	t5, s2, t5
	sltu	t3, a2, t3
	sltu	t6, a5, t6
	add	t2, s0, t2
	ld	s0, 88(sp)
	add	a1, a4, a1
	add	a4, a6, t4
	sltu	a6, s2, s1
	ld	s1, 80(sp)
	sltu	t4, t5, s2
	ld	s2, 72(sp)
	subw	t3, t6, t3
	add	t1, t2, t1
	add	a1, a4, a1
	mulhu	a7, t0, a7
	add	a6, a6, t4
	addiw	t0, t3, 1
	add	t1, a1, t1
	add	a7, a6, a7
	andi	t0, t0, 255
	add	t2, a7, t1
	sltu	t3, t5, t0
	sub	t4, t2, t3
	add	a3, t4, a3
	sltu	t4, a3, t4
	sltu	t3, t2, t3
	sltu	a4, a1, a4
	sltu	a1, t1, a1
	sltu	a6, a7, a6
	sltu	a7, t2, a7
	subw	t1, t3, t4
	add	a1, a4, a1
	add	a4, a6, a7
	addiw	a6, t1, 1
	add	a1, a4, a1
	andi	a4, a6, 255
	sltu	a1, a1, a4
	negw	a1, a1
	andi	a1, a1, 255
	snez	a1, a1
	neg	a4, a1
	addi	a1, a1, -1
	and	a6, a4, s5
	ld	s5, 48(sp)
	and	a7, a1, s7
	ld	s7, 32(sp)
	sub	t0, t5, t0
	or	a6, a7, a6
	and	a5, a4, a5
	and	a2, a1, a2
	and	a7, a4, t5
	and	t0, a1, t0
	and	a4, a4, t2
	and	a1, a1, a3
	or	a2, a2, a5
	or	a3, t0, a7
	or	a1, a1, a4
	sd	a6, 0(a0)
	sd	a2, 8(a0)
	sd	a3, 16(a0)
	sd	a1, 24(a0)
	addi	sp, sp, 96
	ret
.Lfunc_end0:
	.size	mulp256, .Lfunc_end0-mulp256

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
