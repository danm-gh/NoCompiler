// C1 arithmetic transformations (AArch64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

// constant folding: (x + 1 + 1) << 2  ==  (x << 2) + 8
	.globl constfold_l
constfold_l:
	add	x0, x0, #1
	add	x0, x0, #1
	lsl	x0, x0, #2
	ret
	.globl constfold_r
constfold_r:
	lsl	x0, x0, #2
	add	x0, x0, #8
	ret

// strength reduction: x * 10  ==  (x + 4x) << 1
	.globl mul10_l
mul10_l:
	mov	x1, #10
	mul	x0, x0, x1
	ret
	.globl mul10_r
mul10_r:
	add	x0, x0, x0, lsl #2
	lsl	x0, x0, #1
	ret
	.globl mul10_bad
mul10_bad:
	add	x0, x0, x0, lsl #3
	ret

// reassociation
	.globl reassoc_l
reassoc_l:
	add	x0, x0, x1
	add	x0, x0, x2
	add	x0, x0, x3
	ret
	.globl reassoc_r
reassoc_r:
	add	x4, x0, x1
	add	x5, x2, x3
	add	x0, x4, x5
	ret

// a - (a & b)  ==  a & ~b
	.globl andnot_l
andnot_l:
	and	x2, x0, x1
	sub	x0, x0, x2
	ret
	.globl andnot_r
andnot_r:
	bic	x0, x0, x1
	ret

// x / 7 (unsigned) by multiply-high (clang 15 -O2)
	.globl udiv7_l
udiv7_l:
	mov	x1, #7
	udiv	x0, x0, x1
	ret
	.globl udiv7_r
udiv7_r:
	mov	x8, #9363
	movk	x8, #37449, lsl #16
	movk	x8, #18724, lsl #32
	movk	x8, #9362, lsl #48
	umulh	x8, x0, x8
	sub	x9, x0, x8
	add	x8, x8, x9, lsr #1
	lsr	x0, x8, #2
	ret
	.globl udiv7_bad
udiv7_bad:
	mov	x8, #9363
	movk	x8, #37449, lsl #16
	movk	x8, #18724, lsl #32
	movk	x8, #9362, lsl #48
	umulh	x0, x0, x8
	ret

// x / 4 (signed)
	.globl sdiv4_l
sdiv4_l:
	mov	x1, #4
	sdiv	x0, x0, x1
	ret
	.globl sdiv4_r
sdiv4_r:
	add	x8, x0, #3
	cmp	x0, #0
	csel	x8, x8, x0, lt
	asr	x0, x8, #2
	ret
	.globl sdiv4_bad
sdiv4_bad:
	asr	x0, x0, #2
	ret

// absolute value
	.globl abs_l
abs_l:
	cmp	x0, #0
	b.ge	1f
	neg	x0, x0
1:	ret
	.globl abs_r
abs_r:
	asr	x1, x0, #63
	eor	x0, x0, x1
	sub	x0, x0, x1
	ret
	.globl abs_cneg
abs_cneg:
	cmp	x0, #0
	cneg	x0, x0, mi
	ret
	.globl abs_bad
abs_bad:
	asr	x1, x0, #63
	eor	x0, x0, x1
	ret

// int + int: 32-bit against 64-bit add (low 32 bits observed)
	.globl addw_l
addw_l:
	add	w0, w0, w1
	ret
	.globl addw_r
addw_r:
	add	x0, x0, x1
	ret
// int a*b + c: mul + add against madd, 32 against 64 bits
	.globl madd32_l
madd32_l:
	mul	w8, w0, w1
	add	w0, w8, w2
	ret
	.globl madd32_r
madd32_r:
	madd	x0, x0, x1, x2
	ret
// long f(int a) { return a; }
	.globl widen_l
widen_l:
	sxtw	x0, w0
	ret
	.globl widen_bad
widen_bad:
	mov	w0, w0
	ret

// signed high product from the unsigned one
	.globl mulh_l
mulh_l:
	smulh	x0, x0, x1
	ret
	.globl mulh_r
mulh_r:
	umulh	x2, x0, x1
	and	x3, x1, x0, asr #63
	and	x4, x0, x1, asr #63
	sub	x2, x2, x3
	sub	x0, x2, x4
	ret
	.globl mulh_bad
mulh_bad:
	umulh	x2, x0, x1
	and	x3, x1, x0, asr #63
	sub	x0, x2, x3
	ret
