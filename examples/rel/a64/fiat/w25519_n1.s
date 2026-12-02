	.text
	.file	"w25519.c"
	.globl	mul25519
	.p2align	4
	.type	mul25519,@function
mul25519:
	stp	x20, x19, [sp, #-16]!
	ldp	x13, x11, [x2]
	mov	w8, #19
	ldp	x10, x9, [x2, #16]
	mul	x15, x11, x8
	ldp	x17, x14, [x1, #24]
	mul	x18, x10, x8
	mul	x3, x9, x8
	ldr	x12, [x2, #32]
	mul	x2, x12, x8
	umulh	x4, x15, x14
	mul	x5, x15, x14
	umulh	x6, x17, x18
	ldp	x16, x15, [x1, #8]
	mul	x7, x17, x18
	ldr	x1, [x1]
	umulh	x19, x15, x3
	mul	x20, x15, x3
	adds	x5, x7, x5
	umulh	x7, x16, x2
	adc	x4, x6, x4
	mul	x6, x16, x2
	adds	x5, x5, x20
	umulh	x20, x1, x13
	adc	x4, x4, x19
	mul	x19, x1, x13
	adds	x5, x5, x6
	umulh	x6, x3, x14
	adc	x4, x4, x7
	mul	x7, x3, x14
	adds	x5, x5, x19
	umulh	x19, x17, x2
	adc	x4, x4, x20
	mul	x20, x17, x2
	extr	x4, x4, x5, #51
	adds	x7, x20, x7
	mul	x20, x18, x14
	umulh	x18, x18, x14
	adc	x6, x19, x6
	mul	x19, x17, x3
	umulh	x3, x17, x3
	adds	x19, x19, x20
	adc	x18, x3, x18
	mul	x3, x15, x2
	adds	x3, x19, x3
	umulh	x19, x15, x2
	adc	x18, x18, x19
	mul	x19, x13, x16
	adds	x3, x3, x19
	umulh	x19, x13, x16
	adc	x18, x18, x19
	mul	x19, x1, x11
	adds	x3, x3, x19
	umulh	x19, x1, x11
	adc	x18, x18, x19
	adds	x3, x3, x4
	mul	x4, x16, x11
	cinc	x18, x18, hs
	adds	x4, x7, x4
	umulh	x7, x16, x11
	extr	x18, x18, x3, #51
	adc	x6, x6, x7
	mul	x7, x13, x15
	adds	x4, x4, x7
	umulh	x7, x13, x15
	adc	x6, x6, x7
	mul	x7, x1, x10
	adds	x4, x4, x7
	umulh	x7, x1, x10
	adc	x6, x6, x7
	umulh	x7, x2, x14
	mul	x2, x2, x14
	adds	x18, x4, x18
	mul	x4, x15, x11
	cinc	x6, x6, hs
	adds	x2, x4, x2
	umulh	x4, x15, x11
	adc	x4, x4, x7
	mul	x7, x16, x10
	adds	x2, x2, x7
	umulh	x7, x16, x10
	adc	x4, x4, x7
	mul	x7, x13, x17
	adds	x2, x2, x7
	umulh	x7, x17, x11
	mul	x11, x17, x11
	umulh	x17, x13, x17
	adc	x17, x4, x17
	mul	x4, x1, x9
	adds	x2, x2, x4
	umulh	x4, x1, x9
	adc	x17, x17, x4
	extr	x4, x6, x18, #51
	adds	x2, x2, x4
	mul	x4, x15, x10
	umulh	x10, x15, x10
	mul	x15, x16, x9
	umulh	x9, x16, x9
	cinc	x17, x17, hs
	adds	x11, x4, x11
	adc	x10, x10, x7
	adds	x11, x11, x15
	adc	x9, x10, x9
	mul	x10, x13, x14
	adds	x10, x11, x10
	umulh	x11, x13, x14
	adc	x9, x9, x11
	mul	x11, x1, x12
	adds	x10, x10, x11
	umulh	x11, x1, x12
	adc	x9, x9, x11
	extr	x11, x17, x2, #51
	adds	x10, x10, x11
	and	x11, x5, #0x7ffffffffffff
	cinc	x9, x9, hs
	extr	x9, x9, x10, #51
	madd	x8, x9, x8, x11
	and	x9, x3, #0x7ffffffffffff
	and	x11, x8, #0x7ffffffffffff
	add	x8, x9, x8, lsr #51
	and	x9, x8, #0x7ffffffffffff
	stp	x11, x9, [x0]
	and	x9, x18, #0x7ffffffffffff
	add	x8, x9, x8, lsr #51
	and	x9, x2, #0x7ffffffffffff
	stp	x8, x9, [x0, #16]
	and	x8, x10, #0x7ffffffffffff
	str	x8, [x0, #32]
	ldp	x20, x19, [sp], #16
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
