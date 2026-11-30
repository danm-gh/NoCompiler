# out = arg1 · arg2 · R^-1 mod p256, four 64-bit limbs in Montgomery form (Fiat-Crypto).
# The signature states the buffers: out is writable, so it misses both inputs.
#: fn mulp256 [o, a, b]
#:   in     a0: int(o), a1: int(a), a2: int(b)
#:   borrow o ↦ bytes[32] rw
#:   borrow a ↦ bytes[32] ro
#:   borrow b ↦ bytes[32] ro
#:   where  8 ∣ o, 8 ∣ a, 8 ∣ b
#:   stack  64
#:   frame  64 slots 0, 8, 16, 24, 32, 40, 48, 56
	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"wp256.c"
	.globl	mulp256
	.p2align	2
	.type	mulp256,@function
mulp256:
	addi	sp, sp, -64
	sd	s0, 56(sp)
	sd	s1, 48(sp)
	sd	s2, 40(sp)
	sd	s3, 32(sp)
	sd	s4, 24(sp)
	sd	s5, 16(sp)
	sd	s6, 8(sp)
	sd	s7, 0(sp)
	ld	t2, 8(a1)
	ld	a3, 0(a1)
	ld	a5, 24(a2)
	ld	t1, 16(a1)
	ld	a4, 24(a1)
	ld	a6, 16(a2)
	mul	a1, a5, a3
	mulhu	t3, a5, a3
	ld	a7, 8(a2)
	mul	t4, a6, a3
	ld	t0, 0(a2)
	mulhu	a2, a6, a3
	mul	t5, a7, a3
	mulhu	t6, a7, a3
	mul	s0, t0, a3
	mulhu	a3, t0, a3
	add	t5, a3, t5
	sltu	a3, t5, a3
	add	t4, t6, t4
	sltu	t6, t4, t6
	add	s1, t4, a3
	sltu	a3, s1, t4
	add	a3, t6, a3
	add	a1, a2, a1
	sltu	a2, a1, a2
	add	t4, a1, a3
	sltu	a1, t4, a1
	add	a1, a2, a1
	add	t3, a1, t3
	li	a3, -1
	slli	a1, a3, 32
	addi	a2, a1, 1
	mulhu	t6, s0, a2
	slli	a1, s0, 32
	sub	s2, a1, s0
	srli	a1, a3, 32
	mulhu	s3, s0, a1
	mulhu	s4, s0, a3
	add	s5, s4, s2
	sltu	s4, s5, s4
	add	s3, s4, s3
	snez	s0, s0
	add	t5, s0, t5
	sltu	s0, t5, s0
	add	s4, t5, s5
	sltu	t5, s4, t5
	add	t5, s0, t5
	add	s0, t5, s1
	sltu	t5, s0, t5
	add	s1, s0, s3
	sltu	s0, s1, s0
	add	t5, t5, s0
	sub	s0, t4, s2
	sltu	t4, s0, t4
	add	t5, s0, t5
	sltu	s0, t5, s0
	add	t4, t4, s0
	add	t3, t6, t3
	sltu	t6, t3, t6
	add	t4, t3, t4
	sltu	t3, t4, t3
	add	t3, t6, t3
	mul	t6, a5, t2
	mulhu	s0, a5, t2
	mul	s2, a6, t2
	mulhu	s3, a6, t2
	mul	s5, a7, t2
	mulhu	s6, a7, t2
	mul	s7, t0, t2
	mulhu	t2, t0, t2
	add	s5, t2, s5
	sltu	t2, s5, t2
	add	s2, s6, s2
	sltu	s6, s2, s6
	add	t2, s2, t2
	sltu	s2, t2, s2
	add	s2, s6, s2
	add	t6, s3, t6
	sltu	s3, t6, s3
	add	s2, t6, s2
	sltu	t6, s2, t6
	add	t6, s3, t6
	add	t6, t6, s0
	add	s0, s4, s7
	sltu	s3, s0, s4
	add	s4, s3, s5
	sltu	s3, s4, s3
	add	s1, s4, s1
	sltu	s4, s1, s4
	add	s3, s3, s4
	add	t2, s3, t2
	sltu	s3, t2, s3
	add	t5, t2, t5
	sltu	t2, t5, t2
	add	t2, s3, t2
	add	s2, t4, s2
	sltu	t4, s2, t4
	add	t2, s2, t2
	sltu	s2, t2, s2
	add	t4, t4, s2
	add	t6, t3, t6
	sltu	t3, t6, t3
	add	t4, t6, t4
	sltu	t6, t4, t6
	add	t3, t3, t6
	mulhu	t6, s0, a2
	slli	s2, s0, 32
	sub	s2, s2, s0
	mulhu	s3, s0, a1
	mulhu	s4, s0, a3
	add	s5, s4, s2
	sltu	s4, s5, s4
	add	s3, s4, s3
	snez	s0, s0
	add	s1, s0, s1
	sltu	s0, s1, s0
	add	s4, s1, s5
	sltu	s1, s4, s1
	add	s0, s0, s1
	add	t5, s0, t5
	sltu	s0, t5, s0
	add	s1, t5, s3
	sltu	t5, s1, t5
	add	t5, s0, t5
	sub	s0, t2, s2
	sltu	t2, s0, t2
	add	t5, s0, t5
	sltu	s0, t5, s0
	add	t2, t2, s0
	add	t6, t4, t6
	sltu	t4, t6, t4
	add	t2, t6, t2
	sltu	t6, t2, t6
	add	t4, t4, t6
	add	t3, t4, t3
	mul	t4, a5, t1
	mulhu	t6, a5, t1
	mul	s0, a6, t1
	mulhu	s2, a6, t1
	mul	s3, a7, t1
	mulhu	s5, a7, t1
	mul	s6, t0, t1
	mulhu	t1, t0, t1
	add	s3, t1, s3
	sltu	t1, s3, t1
	add	s0, s5, s0
	sltu	s5, s0, s5
	add	t1, s0, t1
	sltu	s0, t1, s0
	add	s0, s5, s0
	add	t4, s2, t4
	sltu	s2, t4, s2
	add	s0, t4, s0
	sltu	t4, s0, t4
	add	t4, s2, t4
	add	t4, t4, t6
	add	t6, s4, s6
	sltu	s2, t6, s4
	add	s3, s2, s3
	sltu	s2, s3, s2
	add	s1, s3, s1
	sltu	s3, s1, s3
	add	s2, s2, s3
	add	t1, s2, t1
	sltu	s2, t1, s2
	add	t5, t1, t5
	sltu	t1, t5, t1
	add	t1, s2, t1
	add	s0, t1, s0
	sltu	t1, s0, t1
	add	t2, s0, t2
	sltu	s0, t2, s0
	add	t1, t1, s0
	add	t4, t1, t4
	sltu	t1, t4, t1
	add	t3, t4, t3
	sltu	t4, t3, t4
	add	t1, t1, t4
	mulhu	t4, t6, a2
	slli	s0, t6, 32
	sub	s0, s0, t6
	mulhu	s2, t6, a1
	mulhu	s3, t6, a3
	add	s4, s3, s0
	sltu	s3, s4, s3
	add	s2, s3, s2
	snez	t6, t6
	add	s1, t6, s1
	sltu	t6, s1, t6
	add	s3, s1, s4
	sltu	s1, s3, s1
	add	t6, t6, s1
	add	t5, t6, t5
	sltu	t6, t5, t6
	add	s1, t5, s2
	sltu	t5, s1, t5
	add	t5, t6, t5
	sub	t6, t2, s0
	sltu	t2, t6, t2
	add	t5, t6, t5
	sltu	t6, t5, t6
	add	t2, t2, t6
	add	t4, t2, t4
	sltu	t2, t4, t2
	add	t3, t4, t3
	sltu	t4, t3, t4
	add	t2, t2, t4
	add	t1, t2, t1
	mul	t2, a5, a4
	mulhu	a5, a5, a4
	mul	t4, a6, a4
	mulhu	a6, a6, a4
	mul	t6, a7, a4
	mulhu	a7, a7, a4
	mul	s0, t0, a4
	mulhu	a4, t0, a4
	add	t0, a4, t6
	sltu	a4, t0, a4
	add	t4, a7, t4
	sltu	a7, t4, a7
	add	a4, t4, a4
	sltu	t4, a4, t4
	add	a7, a7, t4
	add	t2, a6, t2
	sltu	a6, t2, a6
	add	a7, t2, a7
	sltu	t2, a7, t2
	add	a6, a6, t2
	add	a5, a6, a5
	add	a6, s3, s0
	sltu	t2, a6, s3
	add	t0, t2, t0
	sltu	t2, t0, t2
	add	t4, t0, s1
	sltu	t0, t4, t0
	add	t0, t2, t0
	add	a4, t0, a4
	sltu	t0, a4, t0
	add	t2, a4, t5
	sltu	a4, t2, a4
	add	a4, t0, a4
	add	a7, a4, a7
	sltu	a4, a7, a4
	add	t0, a7, t3
	sltu	a7, t0, a7
	add	a4, a4, a7
	add	a5, a4, a5
	sltu	a4, a5, a4
	add	a7, a5, t1
	sltu	a5, a7, a5
	add	a4, a4, a5
	mulhu	a5, a6, a2
	slli	t1, a6, 32
	sub	t1, t1, a6
	mulhu	t3, a6, a1
	mulhu	a3, a6, a3
	add	t5, a3, t1
	sltu	a3, t5, a3
	add	a3, a3, t3
	snez	a6, a6
	add	t3, a6, t4
	sltu	a6, t3, a6
	add	t4, t3, t5
	sltu	t3, t4, t3
	add	a6, a6, t3
	add	t2, a6, t2
	sltu	a6, t2, a6
	add	a3, t2, a3
	sltu	t2, a3, t2
	add	a6, a6, t2
	sub	t1, t0, t1
	sltu	t0, t1, t0
	add	a6, t1, a6
	sltu	t1, a6, t1
	add	t0, t0, t1
	add	a5, t0, a5
	sltu	t0, a5, t0
	add	a7, a5, a7
	sltu	a5, a7, a5
	add	a5, t0, a5
	add	a4, a5, a4
	addi	a5, t4, 1
	sltu	t0, a5, t4
	xori	t0, t0, 1
	sub	t1, a3, t0
	add	a2, t1, a2
	sltu	t1, a2, t1
	sltu	t0, a3, t0
	subw	t0, t0, t1
	addiw	t0, t0, 1
	andi	t0, t0, 255
	sub	t1, a6, t0
	sltu	t0, a6, t0
	sub	t2, a7, t0
	add	a1, t2, a1
	sltu	t2, a1, t2
	sltu	t0, a7, t0
	subw	t0, t0, t2
	addiw	t0, t0, 1
	andi	t0, t0, 255
	sltu	a4, a4, t0
	negw	a4, a4
	andi	a4, a4, 255
	snez	a4, a4
	neg	t0, a4
	#APP
	#NO_APP
	and	t2, t0, t4
	addi	a4, a4, -1
	#APP
	#NO_APP
	and	a5, a4, a5
	or	a5, a5, t2
	and	a3, t0, a3
	and	a2, a4, a2
	or	a2, a2, a3
	and	a3, t0, a6
	and	a6, a4, t1
	or	a3, a6, a3
	and	a6, t0, a7
	and	a1, a4, a1
	or	a1, a1, a6
	sd	a5, 0(a0)
	sd	a2, 8(a0)
	sd	a3, 16(a0)
	sd	a1, 24(a0)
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
.Lfunc_end0:
	.size	mulp256, .Lfunc_end0-mulp256

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
