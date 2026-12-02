	.text
	.file	"w25519.c"
	.globl	mul25519
	.p2align	4
	.type	mul25519,@function
mul25519:
	stp	x24, x23, [sp, #-48]!
	ldp	x12, x11, [x2, #8]
	mov	w8, #19
	stp	x20, x19, [sp, #32]
	ldp	x19, x16, [x1, #24]
	mul	x13, x12, x8
	ldp	x10, x9, [x2, #24]
	mul	x4, x11, x8
	stp	x22, x21, [sp, #16]
	umulh	x21, x13, x16
	mul	x22, x13, x16
	ldr	x2, [x2]
	ldp	x13, x14, [x1, #8]
	mul	x3, x10, x8
	mul	x24, x19, x4
	ldr	x1, [x1]
	mul	x18, x9, x8
	umulh	x7, x4, x16
	adds	x22, x24, x22
	mul	x20, x4, x16
	umulh	x4, x19, x4
	mul	x24, x14, x3
	adc	x4, x4, x21
	umulh	x21, x14, x3
	adds	x22, x22, x24
	mul	x24, x13, x18
	adc	x4, x4, x21
	umulh	x21, x13, x18
	adds	x22, x22, x24
	mul	x24, x1, x2
	mul	x6, x3, x16
	adc	x4, x4, x21
	umulh	x21, x1, x2
	adds	x22, x22, x24
	mul	x24, x19, x18
	umulh	x5, x3, x16
	adc	x4, x4, x21
	umulh	x23, x19, x18
	adds	x6, x24, x6
	umulh	x21, x19, x3
	mul	x3, x19, x3
	adc	x5, x23, x5
	umulh	x15, x18, x16
	extr	x4, x4, x22, #51
	mul	x17, x18, x16
	adds	x3, x3, x20
	umulh	x23, x14, x18
	adc	x7, x21, x7
	mul	x18, x14, x18
	umulh	x21, x2, x13
	adds	x18, x3, x18
	mul	x3, x2, x13
	adc	x7, x7, x23
	umulh	x23, x13, x12
	adds	x18, x18, x3
	mul	x3, x1, x12
	adc	x7, x7, x21
	umulh	x21, x1, x12
	adds	x18, x18, x3
	umulh	x20, x2, x16
	adc	x7, x7, x21
	adds	x18, x18, x4
	mul	x4, x13, x12
	cinc	x7, x7, hs
	mul	x16, x2, x16
	adds	x4, x6, x4
	umulh	x21, x2, x19
	adc	x5, x5, x23
	mul	x23, x2, x14
	mul	x6, x2, x19
	extr	x7, x7, x18, #51
	umulh	x2, x2, x14
	adds	x4, x4, x23
	mul	x23, x1, x11
	adc	x2, x5, x2
	umulh	x5, x1, x11
	adds	x4, x4, x23
	umulh	x3, x19, x12
	mul	x19, x19, x12
	adc	x2, x2, x5
	umulh	x5, x14, x12
	adds	x4, x4, x7
	mul	x12, x14, x12
	cinc	x2, x2, hs
	mul	x7, x13, x11
	adds	x12, x12, x17
	umulh	x17, x13, x11
	adc	x15, x5, x15
	adds	x12, x12, x7
	adc	x15, x15, x17
	mul	x17, x1, x10
	extr	x2, x2, x4, #51
	adds	x12, x12, x6
	umulh	x5, x1, x10
	adc	x15, x15, x21
	adds	x12, x12, x17
	umulh	x17, x14, x11
	mul	x11, x14, x11
	adc	x14, x15, x5
	adds	x12, x12, x2
	umulh	x15, x13, x10
	mul	x10, x13, x10
	cinc	x13, x14, hs
	adds	x11, x11, x19
	umulh	x14, x1, x9
	mul	x9, x1, x9
	adc	x17, x17, x3
	adds	x10, x11, x10
	extr	x11, x13, x12, #51
	adc	x13, x17, x15
	adds	x10, x10, x16
	adc	x13, x13, x20
	adds	x9, x10, x9
	adc	x10, x13, x14
	adds	x9, x9, x11
	cinc	x10, x10, hs
	and	x11, x22, #0x7ffffffffffff
	ldp	x20, x19, [sp, #32]
	extr	x10, x10, x9, #51
	and	x9, x9, #0x7ffffffffffff
	ldp	x22, x21, [sp, #16]
	madd	x8, x10, x8, x11
	and	x10, x18, #0x7ffffffffffff
	str	x9, [x0, #32]
	and	x11, x8, #0x7ffffffffffff
	add	x8, x10, x8, lsr #51
	and	x10, x4, #0x7ffffffffffff
	and	x13, x8, #0x7ffffffffffff
	add	x8, x10, x8, lsr #51
	and	x10, x12, #0x7ffffffffffff
	stp	x11, x13, [x0]
	stp	x8, x10, [x0, #16]
	ldp	x24, x23, [sp], #48
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
