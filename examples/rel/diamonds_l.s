# Sixteen if/else in a row: a2 += (a0 < r) ? 1 : 2 for sixteen registers r (2^16 paths).
	.text
	.globl	diamonds_l
	.p2align	2
	.type	diamonds_l,@function
diamonds_l:
	blt	a0, a1, .Lt0
	addi	a2, a2, 2
	j	.Lj0
.Lt0:
	addi	a2, a2, 1
.Lj0:
	blt	a0, a3, .Lt1
	addi	a2, a2, 2
	j	.Lj1
.Lt1:
	addi	a2, a2, 1
.Lj1:
	blt	a0, a4, .Lt2
	addi	a2, a2, 2
	j	.Lj2
.Lt2:
	addi	a2, a2, 1
.Lj2:
	blt	a0, a5, .Lt3
	addi	a2, a2, 2
	j	.Lj3
.Lt3:
	addi	a2, a2, 1
.Lj3:
	blt	a0, a6, .Lt4
	addi	a2, a2, 2
	j	.Lj4
.Lt4:
	addi	a2, a2, 1
.Lj4:
	blt	a0, a7, .Lt5
	addi	a2, a2, 2
	j	.Lj5
.Lt5:
	addi	a2, a2, 1
.Lj5:
	blt	a0, t0, .Lt6
	addi	a2, a2, 2
	j	.Lj6
.Lt6:
	addi	a2, a2, 1
.Lj6:
	blt	a0, t1, .Lt7
	addi	a2, a2, 2
	j	.Lj7
.Lt7:
	addi	a2, a2, 1
.Lj7:
	blt	a0, s0, .Lt8
	addi	a2, a2, 2
	j	.Lj8
.Lt8:
	addi	a2, a2, 1
.Lj8:
	blt	a0, s1, .Lt9
	addi	a2, a2, 2
	j	.Lj9
.Lt9:
	addi	a2, a2, 1
.Lj9:
	blt	a0, s2, .Lt10
	addi	a2, a2, 2
	j	.Lj10
.Lt10:
	addi	a2, a2, 1
.Lj10:
	blt	a0, s3, .Lt11
	addi	a2, a2, 2
	j	.Lj11
.Lt11:
	addi	a2, a2, 1
.Lj11:
	blt	a0, s4, .Lt12
	addi	a2, a2, 2
	j	.Lj12
.Lt12:
	addi	a2, a2, 1
.Lj12:
	blt	a0, s5, .Lt13
	addi	a2, a2, 2
	j	.Lj13
.Lt13:
	addi	a2, a2, 1
.Lj13:
	blt	a0, s6, .Lt14
	addi	a2, a2, 2
	j	.Lj14
.Lt14:
	addi	a2, a2, 1
.Lj14:
	blt	a0, s7, .Lt15
	addi	a2, a2, 2
	j	.Lj15
.Lt15:
	addi	a2, a2, 1
.Lj15:
	mv	a0, a2
	ret
.Lfunc_end0:
	.size	diamonds_l, .Lfunc_end0-diamonds_l
