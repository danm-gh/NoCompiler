	.text
	.file	"fast25519.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	stp	x26, x25, [sp, #-64]!
	ldp	x9, x11, [x2, #8]
	stp	x20, x19, [sp, #48]
	mov	w8, #19
	ldp	x12, x14, [x2, #24]
	stp	x24, x23, [sp, #16]
	ldp	x19, x17, [x1, #24]
	stp	x22, x21, [sp, #32]
	mul	x3, x11, x8
	ldr	x15, [x2]
	mul	x2, x9, x8
	ldp	x24, x21, [x1, #8]
	mul	x13, x12, x8
	mul	x10, x14, x8
	ldr	x1, [x1]
	umulh	x16, x3, x17
	mul	x18, x3, x17
	umulh	x20, x2, x17
	mul	x2, x2, x17
	umulh	x23, x19, x3
	mul	x3, x19, x3
	mul	x26, x21, x13
	adds	x2, x3, x2
	umulh	x25, x21, x13
	adc	x20, x23, x20
	mul	x23, x24, x10
	adds	x2, x2, x26
	umulh	x3, x24, x10
	adc	x20, x20, x25
	adds	x2, x2, x23
	mul	x23, x1, x15
	adc	x3, x20, x3
	mul	x25, x19, x9
	umulh	x20, x1, x15
	adds	x2, x2, x23
	mul	x23, x21, x11
	umulh	x26, x19, x9
	adc	x3, x3, x20
	umulh	x20, x21, x11
	adds	x23, x23, x25
	mul	x25, x24, x12
	adc	x20, x20, x26
	umulh	x26, x24, x12
	adds	x23, x23, x25
	mul	x25, x15, x17
	umulh	x4, x10, x17
	adc	x20, x20, x26
	mul	x5, x10, x17
	adds	x23, x23, x25
	umulh	x6, x13, x17
	mul	x7, x13, x17
	umulh	x17, x15, x17
	mul	x25, x1, x14
	adc	x17, x20, x17
	umulh	x14, x1, x14
	adds	x20, x23, x25
	mul	x23, x21, x9
	adc	x14, x17, x14
	umulh	x17, x21, x9
	adds	x5, x23, x5
	mul	x23, x24, x11
	adc	x17, x17, x4
	umulh	x4, x24, x11
	adds	x5, x5, x23
	mul	x23, x15, x19
	adc	x17, x17, x4
	umulh	x4, x15, x19
	adds	x5, x5, x23
	mul	x23, x1, x12
	adc	x17, x17, x4
	umulh	x12, x1, x12
	adds	x4, x5, x23
	mul	x5, x19, x10
	umulh	x22, x19, x10
	adc	x12, x17, x12
	adds	x5, x5, x7
	mul	x7, x24, x9
	adc	x6, x22, x6
	umulh	x22, x24, x9
	adds	x5, x5, x7
	mul	x7, x15, x21
	adc	x6, x6, x22
	umulh	x22, x15, x21
	adds	x5, x5, x7
	mul	x7, x1, x11
	umulh	x11, x1, x11
	adc	x6, x6, x22
	umulh	x17, x19, x13
	adds	x5, x5, x7
	mul	x13, x19, x13
	adc	x11, x6, x11
	umulh	x6, x21, x10
	extr	x12, x12, x4, #51
	mul	x10, x21, x10
	adds	x13, x13, x18
	adc	x16, x17, x16
	umulh	x17, x15, x24
	adds	x10, x13, x10
	mul	x13, x15, x24
	adc	x15, x16, x6
	mul	x16, x1, x9
	adds	x10, x10, x13
	umulh	x9, x1, x9
	adc	x13, x15, x17
	adds	x10, x10, x16
	adc	x9, x13, x9
	extr	x13, x3, x2, #51
	extr	x11, x11, x5, #51
	extr	x14, x14, x20, #51
	extr	x9, x9, x10, #51
	and	x10, x10, #0x7ffffffffffff
	add	x10, x10, x13
	and	x13, x5, #0x7ffffffffffff
	ldp	x22, x21, [sp, #32]
	add	x9, x13, x9
	and	x13, x4, #0x7ffffffffffff
	add	x9, x9, x10, lsr #51
	add	x11, x13, x11
	and	x13, x20, #0x7ffffffffffff
	and	x10, x10, #0x7ffffffffffff
	add	x11, x11, x9, lsr #51
	add	x12, x13, x12
	and	x9, x9, #0x7ffffffffffff
	add	x12, x12, x11, lsr #51
	ldp	x20, x19, [sp, #48]
	add	x13, x14, x12, lsr #51
	and	x14, x2, #0x7ffffffffffff
	ldp	x24, x23, [sp, #16]
	madd	x8, x13, x8, x14
	and	x13, x8, #0x7ffffffffffff
	add	x8, x10, x8, lsr #51
	and	x10, x8, #0x7ffffffffffff
	add	x8, x9, x8, lsr #51
	and	x9, x11, #0x7ffffffffffff
	stp	x13, x10, [x0]
	and	x10, x12, #0x7ffffffffffff
	stp	x8, x9, [x0, #16]
	str	x10, [x0, #32]
	ldp	x26, x25, [sp], #64
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
