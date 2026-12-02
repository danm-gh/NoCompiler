	.text
	.file	"fast25519.c"
	.globl	mul25519
	.p2align	4
	.type	mul25519,@function
mul25519:
	str	x21, [sp, #-32]!
	ldp	x13, x9, [x2]
	mov	w8, #19
	ldp	x10, x11, [x2, #16]
	mul	x15, x9, x8
	ldr	x17, [x2, #32]
	ldp	x5, x2, [x1, #24]
	mul	x12, x10, x8
	mul	x18, x11, x8
	mul	x14, x17, x8
	stp	x20, x19, [sp, #16]
	umulh	x3, x15, x2
	mul	x4, x15, x2
	ldp	x15, x16, [x1, #8]
	umulh	x6, x5, x12
	mul	x7, x5, x12
	ldr	x1, [x1]
	mul	x20, x16, x18
	umulh	x19, x16, x18
	umulh	x21, x15, x14
	adds	x4, x7, x4
	mul	x7, x15, x14
	adc	x3, x6, x3
	umulh	x6, x1, x13
	adds	x4, x4, x20
	mul	x20, x1, x13
	adc	x3, x3, x19
	adds	x4, x4, x7
	mul	x7, x5, x9
	umulh	x19, x5, x9
	adc	x3, x3, x21
	umulh	x21, x16, x10
	adds	x4, x4, x20
	mul	x20, x16, x10
	adc	x3, x3, x6
	umulh	x6, x15, x11
	adds	x7, x20, x7
	mul	x20, x15, x11
	adc	x19, x21, x19
	umulh	x21, x13, x2
	adds	x7, x7, x20
	mul	x20, x13, x2
	adc	x6, x19, x6
	umulh	x19, x1, x17
	mul	x17, x1, x17
	adds	x7, x7, x20
	umulh	x20, x16, x9
	adc	x6, x6, x21
	adds	x17, x7, x17
	mul	x21, x16, x9
	umulh	x7, x14, x2
	adc	x6, x6, x19
	mul	x19, x14, x2
	adds	x19, x21, x19
	umulh	x21, x15, x10
	adc	x7, x20, x7
	mul	x20, x15, x10
	adds	x19, x19, x20
	umulh	x20, x13, x5
	adc	x7, x7, x21
	mul	x21, x13, x5
	adds	x19, x19, x21
	mul	x21, x1, x11
	umulh	x11, x1, x11
	adc	x7, x7, x20
	umulh	x20, x18, x2
	adds	x19, x19, x21
	umulh	x21, x12, x2
	mul	x12, x12, x2
	mul	x2, x18, x2
	adc	x11, x7, x11
	mul	x7, x5, x14
	extr	x11, x11, x19, #51
	adds	x2, x7, x2
	umulh	x7, x5, x18
	mul	x18, x5, x18
	umulh	x5, x5, x14
	adc	x5, x5, x20
	mul	x20, x15, x9
	adds	x2, x2, x20
	umulh	x20, x15, x9
	adc	x5, x5, x20
	mul	x20, x13, x16
	adds	x2, x2, x20
	umulh	x20, x13, x16
	adc	x5, x5, x20
	mul	x20, x1, x10
	umulh	x10, x1, x10
	adds	x2, x2, x20
	umulh	x20, x16, x14
	mul	x14, x16, x14
	adc	x10, x5, x10
	adds	x12, x18, x12
	umulh	x18, x13, x15
	mul	x13, x13, x15
	adc	x16, x7, x21
	adds	x12, x12, x14
	extr	x10, x10, x2, #51
	adc	x14, x16, x20
	adds	x12, x12, x13
	adc	x13, x14, x18
	mul	x14, x1, x9
	umulh	x9, x1, x9
	adds	x12, x12, x14
	adc	x9, x13, x9
	extr	x14, x3, x4, #51
	and	x13, x2, #0x7ffffffffffff
	extr	x9, x9, x12, #51
	and	x12, x12, #0x7ffffffffffff
	add	x12, x12, x14
	and	x14, x17, #0x7ffffffffffff
	add	x11, x14, x11
	and	x14, x4, #0x7ffffffffffff
	add	x9, x13, x9
	and	x13, x19, #0x7ffffffffffff
	ldp	x20, x19, [sp, #16]
	add	x9, x9, x12, lsr #51
	add	x10, x13, x10
	extr	x13, x6, x17, #51
	and	x12, x12, #0x7ffffffffffff
	add	x10, x10, x9, lsr #51
	and	x9, x9, #0x7ffffffffffff
	add	x11, x11, x10, lsr #51
	add	x13, x13, x11, lsr #51
	madd	x8, x13, x8, x14
	and	x13, x8, #0x7ffffffffffff
	add	x8, x12, x8, lsr #51
	and	x12, x8, #0x7ffffffffffff
	add	x8, x9, x8, lsr #51
	and	x9, x10, #0x7ffffffffffff
	stp	x13, x12, [x0]
	stp	x8, x9, [x0, #16]
	and	x8, x11, #0x7ffffffffffff
	str	x8, [x0, #32]
	ldr	x21, [sp], #32
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
