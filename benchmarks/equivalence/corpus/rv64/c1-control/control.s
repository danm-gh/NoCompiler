# C1 control flow (RV64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

# if-conversion: signed max by a branch against Zbb max
	.globl ifconv_l
ifconv_l:
	blt	a1, a0, 1f
	mv	a0, a1
1:	ret
	.globl ifconv_r
ifconv_r:
	max	a0, a0, a1
	ret
	.globl ifconv_bad
ifconv_bad:
	maxu	a0, a0, a1
	ret

# block reordering with the branch inverted: signed min
	.globl reorder_l
reorder_l:
	blt	a0, a1, 1f
	mv	a0, a1
	ret
1:	ret
	.globl reorder_r
reorder_r:
	bge	a0, a1, 1f
	ret
1:	mv	a0, a1
	ret

# tail duplication: a shared multiply-and-return block against a copy in each arm
	.globl taildup_l
taildup_l:
	beqz	a2, 1f
	add	a0, a0, a1
	j	2f
1:	sub	a0, a0, a1
2:	li	t0, 3
	mul	a0, a0, t0
	ret
	.globl taildup_r
taildup_r:
	bnez	a2, 1f
	sub	a0, a0, a1
	sh1add	a0, a0, a0
	ret
1:	add	a0, a0, a1
	sh1add	a0, a0, a0
	ret

# sign: branches against comparisons
	.globl sign_l
sign_l:
	bgtz	a0, 1f
	bltz	a0, 2f
	li	a0, 0
	ret
1:	li	a0, 1
	ret
2:	li	a0, -1
	ret
	.globl sign_r
sign_r:
	sgtz	a1, a0
	srai	a0, a0, 63
	or	a0, a0, a1
	ret
	.globl sign_bad
sign_bad:
	sgtz	a1, a0
	sltz	a0, a0
	or	a0, a0, a1
	ret

# switch on 0..3 (0 otherwise): compare chain against a jump table (indirect jump)
	.globl switch_l
switch_l:
	li	t0, 1
	beqz	a0, 10f
	beq	a0, t0, 11f
	li	t0, 2
	beq	a0, t0, 12f
	li	t0, 3
	beq	a0, t0, 13f
	li	a0, 0
	ret
10:	li	a0, 17
	ret
11:	li	a0, 42
	ret
12:	li	a0, -5
	ret
13:	li	a0, 1000
	ret
	.globl switch_jt
switch_jt:
	li	t0, 3
	bltu	t0, a0, 9f
	lla	t0, .Ljt
	sh3add	t0, a0, t0
	ld	t0, 0(t0)
	jr	t0
9:	li	a0, 0
	ret
20:	li	a0, 17
	ret
21:	li	a0, 42
	ret
22:	li	a0, -5
	ret
23:	li	a0, 1000
	ret
# the same switch as a lookup table of values
	.globl switch_lut
switch_lut:
	li	t0, 3
	bltu	t0, a0, 9f
	lla	t0, .Llut
	sh3add	t0, a0, t0
	ld	a0, 0(t0)
	ret
9:	li	a0, 0
	ret
	.globl switch_bad
switch_bad:
	li	t0, 4
	bltu	t0, a0, 9f
	lla	t0, .Llut
	sh3add	t0, a0, t0
	ld	a0, 0(t0)
	ret
9:	li	a0, 0
	ret

	.section .rodata
	.p2align 3
.Ljt:
	.dword	20b, 21b, 22b, 23b
.Llut:
	.dword	17, 42, -5, 1000
	.dword	0x5555
