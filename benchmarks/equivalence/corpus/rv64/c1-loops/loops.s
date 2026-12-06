# C1 loop transformations (RV64). NAME_l original, NAME_r transformed, NAME_bad wrong.
# Most functions sum n words: sum(p, n).
	.text
	.p2align 2

# top-tested loop with an index (the original for several pairs)
	.globl sum_l
sum_l:
	li	a2, 0
	li	a3, 0
1:	bgeu	a3, a1, 2f
	sh3add	t0, a3, a0
	ld	t0, 0(t0)
	add	a2, a2, t0
	addi	a3, a3, 1
	j	1b
2:	mv	a0, a2
	ret

# loop rotation: guard, then a bottom-tested loop
	.globl rotate_r
rotate_r:
	li	a2, 0
	beqz	a1, 2f
	li	a3, 0
1:	sh3add	t0, a3, a0
	ld	t0, 0(t0)
	add	a2, a2, t0
	addi	a3, a3, 1
	bltu	a3, a1, 1b
2:	mv	a0, a2
	ret

# pointer increment with an end pointer instead of an index
	.globl endptr_r
endptr_r:
	sh3add	a1, a1, a0
	li	a2, 0
	bgeu	a0, a1, 2f
1:	ld	t0, 0(a0)
	addi	a0, a0, 8
	add	a2, a2, t0
	bltu	a0, a1, 1b
2:	mv	a0, a2
	ret

# off by one: one element too many
	.globl bound_bad
bound_bad:
	li	a2, 0
	li	a3, 0
1:	bltu	a1, a3, 2f
	sh3add	t0, a3, a0
	ld	t0, 0(t0)
	add	a2, a2, t0
	addi	a3, a3, 1
	j	1b
2:	mv	a0, a2
	ret

# unrolled by two (n even)
	.globl unroll2_r
unroll2_r:
	li	a2, 0
	srli	a1, a1, 1
	beqz	a1, 2f
1:	ld	t0, 0(a0)
	ld	t1, 8(a0)
	add	a2, a2, t0
	add	a2, a2, t1
	addi	a0, a0, 16
	addi	a1, a1, -1
	bnez	a1, 1b
2:	mv	a0, a2
	ret

# unrolled by four with a remainder loop (any n)
	.globl unroll4_r
unroll4_r:
	li	a2, 0
	srli	a3, a1, 2
	andi	a1, a1, 3
	beqz	a3, 2f
1:	ld	t0, 0(a0)
	ld	t1, 8(a0)
	ld	t2, 16(a0)
	ld	t3, 24(a0)
	add	t0, t0, t1
	add	t2, t2, t3
	add	a2, a2, t0
	add	a2, a2, t2
	addi	a0, a0, 32
	addi	a3, a3, -1
	bnez	a3, 1b
2:	beqz	a1, 4f
3:	ld	t0, 0(a0)
	add	a2, a2, t0
	addi	a0, a0, 8
	addi	a1, a1, -1
	bnez	a1, 3b
4:	mv	a0, a2
	ret

# loop-invariant code motion: s += p[i] * (k*k + 1)
	.globl licm_l
licm_l:
	li	a3, 0
	beqz	a1, 2f
1:	ld	t0, 0(a0)
	mul	t1, a2, a2
	addi	t1, t1, 1
	mul	t0, t0, t1
	add	a3, a3, t0
	addi	a0, a0, 8
	addi	a1, a1, -1
	bnez	a1, 1b
2:	mv	a0, a3
	ret
	.globl licm_r
licm_r:
	li	a3, 0
	mul	t1, a2, a2
	addi	t1, t1, 1
	beqz	a1, 2f
1:	ld	t0, 0(a0)
	mul	t0, t0, t1
	add	a3, a3, t0
	addi	a0, a0, 8
	addi	a1, a1, -1
	bnez	a1, 1b
2:	mv	a0, a3
	ret

# induction-variable strength reduction: s += i * k  against  t += k
	.globl ivsr_l
ivsr_l:
	li	a2, 0
	li	a3, 0
	beqz	a0, 2f
1:	mul	t0, a3, a1
	add	a2, a2, t0
	addi	a3, a3, 1
	bne	a3, a0, 1b
2:	mv	a0, a2
	ret
	.globl ivsr_r
ivsr_r:
	li	a2, 0
	li	t0, 0
	beqz	a0, 2f
1:	add	a2, a2, t0
	add	t0, t0, a1
	addi	a0, a0, -1
	bnez	a0, 1b
2:	mv	a0, a2
	ret

# closed form: sum of i for i < n  ==  n(n-1)/2 (mod 2^64)
	.globl gauss_l
gauss_l:
	li	a1, 0
	li	a2, 0
	beqz	a0, 2f
1:	add	a1, a1, a2
	addi	a2, a2, 1
	bne	a2, a0, 1b
2:	mv	a0, a1
	ret
	.globl gauss_r
gauss_r:
	addi	a1, a0, -1
	andi	t0, a0, 1
	bnez	t0, 1f
	srli	a0, a0, 1
	mul	a0, a0, a1
	ret
1:	srli	a1, a1, 1
	mul	a0, a0, a1
	ret

# loop fusion: (sum p) xor (sum q) with two loops against one
	.globl fuse_l
fuse_l:
	li	a3, 0
	mv	t2, a2
	mv	t3, a0
	beqz	t2, 2f
1:	ld	t0, 0(t3)
	add	a3, a3, t0
	addi	t3, t3, 8
	addi	t2, t2, -1
	bnez	t2, 1b
2:	li	a4, 0
	mv	t2, a2
	beqz	t2, 4f
3:	ld	t0, 0(a1)
	add	a4, a4, t0
	addi	a1, a1, 8
	addi	t2, t2, -1
	bnez	t2, 3b
4:	xor	a0, a3, a4
	ret
	.globl fuse_r
fuse_r:
	li	a3, 0
	li	a4, 0
	beqz	a2, 2f
1:	ld	t0, 0(a0)
	ld	t1, 0(a1)
	add	a3, a3, t0
	add	a4, a4, t1
	addi	a0, a0, 8
	addi	a1, a1, 8
	addi	a2, a2, -1
	bnez	a2, 1b
2:	xor	a0, a3, a4
	ret
	.globl fuse_bad
fuse_bad:
	li	a3, 0
	li	a4, 0
	beqz	a2, 2f
1:	ld	t0, 0(a0)
	ld	t1, 0(a1)
	add	a3, a3, t0
	add	a4, a4, t1
	addi	a0, a0, 8
	addi	a1, a1, 8
	addi	a2, a2, -1
	bnez	a2, 1b
2:	add	a0, a3, a4
	ret
