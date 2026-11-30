# diamonds_l without branches: a2 += 2 - (a0 < r).
	.text
	.globl	diamonds_r
	.p2align	2
	.type	diamonds_r,@function
diamonds_r:
	slt	t2, a0, a1
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, a3
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, a4
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, a5
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, a6
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, a7
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, t0
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, t1
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s0
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s1
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s2
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s3
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s4
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s5
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s6
	addi	a2, a2, 2
	sub	a2, a2, t2
	slt	t2, a0, s7
	addi	a2, a2, 2
	sub	a2, a2, t2
	mv	a0, a2
	ret
.Lfunc_end0:
	.size	diamonds_r, .Lfunc_end0-diamonds_r
