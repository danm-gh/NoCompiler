# C1 arithmetic transformations (RV64IM + Zba + Zbb). Each pair: NAME_l (original), NAME_r
# (transformed); NAME_bad is a wrong transformation (semantic negative). Manifest: pairs.json.
	.text
	.p2align 2

# constant folding: (x + 1 + 1) << 2  ==  (x << 2) + 8
	.globl constfold_l
constfold_l:
	addi	a0, a0, 1
	addi	a0, a0, 1
	slli	a0, a0, 2
	ret
	.globl constfold_r
constfold_r:
	slli	a0, a0, 2
	addi	a0, a0, 8
	ret

# strength reduction: x * 10  ==  (x + 4x) << 1
	.globl mul10_l
mul10_l:
	li	a1, 10
	mul	a0, a0, a1
	ret
	.globl mul10_r
mul10_r:
	sh2add	a0, a0, a0
	slli	a0, a0, 1
	ret
	.globl mul10_bad
mul10_bad:
	slli	a1, a0, 3
	add	a0, a1, a0
	ret

# reassociation: ((a + b) + c) + d  ==  (a + b) + (c + d)
	.globl reassoc_l
reassoc_l:
	add	a0, a0, a1
	add	a0, a0, a2
	add	a0, a0, a3
	ret
	.globl reassoc_r
reassoc_r:
	add	a4, a0, a1
	add	a5, a2, a3
	add	a0, a4, a5
	ret

# bit identity: a - (a & b)  ==  a & ~b
	.globl andnot_l
andnot_l:
	and	a2, a0, a1
	sub	a0, a0, a2
	ret
	.globl andnot_r
andnot_r:
	andn	a0, a0, a1
	ret

# division by a constant: x / 7 (unsigned)  ==  multiply-high by the magic number, then fix-up
	.globl udiv7_l
udiv7_l:
	li	a1, 7
	divu	a0, a0, a1
	ret
	.globl udiv7_r
udiv7_r:
	li	a1, 0x2492492492492493
	mulhu	a1, a0, a1
	sub	a0, a0, a1
	srli	a0, a0, 1
	add	a0, a0, a1
	srli	a0, a0, 2
	ret
	.globl udiv7_bad
udiv7_bad:
	li	a1, 0x2492492492492493
	mulhu	a1, a0, a1
	srli	a0, a1, 0
	ret

# signed division by 4: rounds toward zero, so negative values are biased by 3 first
	.globl sdiv4_l
sdiv4_l:
	li	a1, 4
	div	a0, a0, a1
	ret
	.globl sdiv4_r
sdiv4_r:
	srai	a1, a0, 63
	srli	a1, a1, 62
	add	a0, a0, a1
	srai	a0, a0, 2
	ret
	.globl sdiv4_bad
sdiv4_bad:
	srai	a0, a0, 2
	ret

# absolute value: branch against branchless (sign mask) and against Zbb max
	.globl abs_l
abs_l:
	bgez	a0, 1f
	neg	a0, a0
1:	ret
	.globl abs_r
abs_r:
	srai	a1, a0, 63
	xor	a0, a0, a1
	sub	a0, a0, a1
	ret
	.globl abs_max
abs_max:
	neg	a1, a0
	max	a0, a0, a1
	ret
	.globl abs_bad
abs_bad:
	srai	a1, a0, 63
	xor	a0, a0, a1
	ret

# int arithmetic: 32-bit operations against 64-bit ones followed by sign extension
	.globl addw_l
addw_l:
	add	a0, a0, a1
	sext.w	a0, a0
	ret
	.globl addw_r
addw_r:
	addw	a0, a0, a1
	ret
	.globl madd32_l
madd32_l:
	mulw	a0, a0, a1
	addw	a0, a0, a2
	ret
	.globl madd32_r
madd32_r:
	mul	a0, a0, a1
	add	a0, a0, a2
	sext.w	a0, a0
	ret
	.globl madd32_bad
madd32_bad:
	mul	a0, a0, a1
	add	a0, a0, a2
	ret

# signed high product from the unsigned one: mulh(a,b) = mulhu(a,b) - (a<0 ? b : 0) - (b<0 ? a : 0)
	.globl mulh_l
mulh_l:
	mulh	a0, a0, a1
	ret
	.globl mulh_r
mulh_r:
	mulhu	a2, a0, a1
	srai	a3, a0, 63
	and	a3, a3, a1
	srai	a4, a1, 63
	and	a4, a4, a0
	sub	a2, a2, a3
	sub	a0, a2, a4
	ret
	.globl mulh_bad
mulh_bad:
	mulhu	a2, a0, a1
	srai	a3, a0, 63
	and	a3, a3, a1
	sub	a0, a2, a3
	ret
