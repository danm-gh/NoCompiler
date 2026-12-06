// C1 control flow (AArch64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

	.globl ifconv_l
ifconv_l:
	cmp	x1, x0
	b.lt	1f
	mov	x0, x1
1:	ret
	.globl ifconv_r
ifconv_r:
	cmp	x0, x1
	csel	x0, x0, x1, gt
	ret
	.globl ifconv_bad
ifconv_bad:
	cmp	x0, x1
	csel	x0, x0, x1, hi
	ret

	.globl reorder_l
reorder_l:
	cmp	x0, x1
	b.lt	1f
	mov	x0, x1
	ret
1:	ret
	.globl reorder_r
reorder_r:
	cmp	x0, x1
	b.ge	1f
	ret
1:	mov	x0, x1
	ret

	.globl taildup_l
taildup_l:
	cbz	x2, 1f
	add	x0, x0, x1
	b	2f
1:	sub	x0, x0, x1
2:	mov	x9, #3
	mul	x0, x0, x9
	ret
	.globl taildup_r
taildup_r:
	cbnz	x2, 1f
	sub	x0, x0, x1
	add	x0, x0, x0, lsl #1
	ret
1:	add	x0, x0, x1
	add	x0, x0, x0, lsl #1
	ret

	.globl sign_l
sign_l:
	cmp	x0, #0
	b.gt	1f
	b.lt	2f
	mov	x0, #0
	ret
1:	mov	x0, #1
	ret
2:	mov	x0, #-1
	ret
	.globl sign_r
sign_r:
	cmp	x0, #0
	cset	x9, gt
	csinv	x0, x9, xzr, ge
	ret
	.globl sign_bad
sign_bad:
	cmp	x0, #0
	cset	x9, gt
	csinc	x0, x9, xzr, ge
	ret

	.globl switch_l
switch_l:
	cbz	x0, 10f
	cmp	x0, #1
	b.eq	11f
	cmp	x0, #2
	b.eq	12f
	cmp	x0, #3
	b.eq	13f
	mov	x0, #0
	ret
10:	mov	x0, #17
	ret
11:	mov	x0, #42
	ret
12:	mov	x0, #-5
	ret
13:	mov	x0, #1000
	ret
	.globl switch_jt
switch_jt:
	cmp	x0, #3
	b.hi	9f
	adrp	x9, .Ljt
	add	x9, x9, :lo12:.Ljt
	ldr	x9, [x9, x0, lsl #3]
	br	x9
9:	mov	x0, #0
	ret
20:	mov	x0, #17
	ret
21:	mov	x0, #42
	ret
22:	mov	x0, #-5
	ret
23:	mov	x0, #1000
	ret
	.globl switch_lut
switch_lut:
	cmp	x0, #3
	b.hi	9f
	adrp	x9, .Llut
	add	x9, x9, :lo12:.Llut
	ldr	x0, [x9, x0, lsl #3]
	ret
9:	mov	x0, #0
	ret
	.globl switch_bad
switch_bad:
	cmp	x0, #4
	b.hi	9f
	adrp	x9, .Llut
	add	x9, x9, :lo12:.Llut
	ldr	x0, [x9, x0, lsl #3]
	ret
9:	mov	x0, #0
	ret

	.section .rodata
	.p2align 3
.Ljt:
	.xword	20b, 21b, 22b, 23b
.Llut:
	.xword	17, 42, -5, 1000
	.xword	0x5555
