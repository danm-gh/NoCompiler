	.text
	.file	"sh13.c"
	.globl	mul25519
	.p2align	4
	.type	mul25519,@function
mul25519:
	stp	x22, x21, [sp, #-32]!
	ldp	x9, x10, [x2]
	mov	w8, #2432
	ldp	x11, x13, [x1]
	lsl	x11, x11, #6
	lsl	x9, x9, #7
	lsl	x15, x13, #6
	mul	x18, x10, x8
	lsl	x10, x10, #7
	stp	x20, x19, [sp, #16]
	ldp	x14, x20, [x1, #24]
	ldr	x13, [x1, #16]
	umulh	x6, x9, x11
	mul	x21, x9, x15
	mul	x7, x10, x11
	ldp	x3, x4, [x2, #16]
	mul	x17, x3, x8
	mul	x12, x4, x8
	mul	x5, x9, x11
	lsl	x14, x14, #6
	lsl	x16, x13, #6
	lsl	x13, x20, #6
	ldr	x2, [x2, #32]
	mul	x20, x17, x13
	mul	x8, x2, x8
	umulh	x19, x10, x11
	lsl	x3, x3, #7
	lsl	x4, x4, #7
	lsl	x2, x2, #7
	add	x1, x6, x21, lsr #13
	umulh	x6, x8, x15
	mul	x22, x8, x15
	add	x1, x1, x7, lsr #13
	mul	x7, x18, x13
	lsr	x7, x7, #13
	umulh	x18, x18, x13
	add	x18, x1, x18
	mul	x1, x17, x14
	add	x5, x7, x5, lsr #13
	mul	x7, x12, x16
	add	x18, x18, x20, lsr #13
	umulh	x20, x9, x15
	add	x1, x5, x1, lsr #13
	umulh	x5, x12, x16
	add	x1, x1, x7, lsr #13
	umulh	x7, x17, x14
	umulh	x17, x17, x13
	add	x1, x1, x22, lsr #13
	add	x18, x18, x7
	mul	x7, x12, x14
	add	x18, x18, x7, lsr #13
	mul	x7, x8, x16
	add	x18, x18, x5
	umulh	x5, x8, x16
	add	x18, x18, x7, lsr #13
	umulh	x7, x12, x14
	add	x18, x18, x6
	mul	x6, x9, x16
	add	x6, x20, x6, lsr #13
	mul	x20, x10, x15
	add	x6, x6, x20, lsr #13
	mul	x20, x3, x11
	add	x6, x6, x19
	umulh	x19, x3, x11
	add	x6, x6, x20, lsr #13
	umulh	x20, x10, x15
	add	x17, x6, x17
	mul	x6, x12, x13
	umulh	x12, x12, x13
	add	x17, x17, x6, lsr #13
	umulh	x6, x9, x16
	add	x17, x17, x7
	mul	x7, x8, x14
	add	x17, x17, x7, lsr #13
	umulh	x7, x8, x14
	add	x17, x17, x5
	mul	x5, x9, x14
	add	x5, x6, x5, lsr #13
	mul	x6, x10, x16
	add	x5, x5, x6, lsr #13
	mul	x6, x4, x11
	add	x5, x5, x20
	mul	x20, x3, x15
	add	x5, x5, x20, lsr #13
	mul	x20, x2, x11
	umulh	x2, x2, x11
	umulh	x11, x4, x11
	add	x5, x5, x19
	mul	x19, x4, x15
	umulh	x4, x4, x15
	umulh	x15, x3, x15
	add	x5, x5, x6, lsr #13
	mul	x6, x3, x16
	umulh	x3, x3, x16
	umulh	x16, x10, x16
	add	x12, x5, x12
	mul	x5, x8, x13
	umulh	x8, x8, x13
	add	x12, x12, x5, lsr #13
	mul	x5, x10, x14
	umulh	x10, x10, x14
	umulh	x14, x9, x14
	add	x12, x12, x7
	mul	x7, x9, x13
	umulh	x9, x9, x13
	add	x14, x14, x7, lsr #13
	add	x9, x10, x9
	add	x10, x18, x1, lsr #51
	add	x14, x14, x5, lsr #13
	add	x9, x9, x3
	add	x13, x17, x10, lsr #51
	add	x9, x9, x4
	and	x10, x10, #0x7ffffffffffff
	add	x14, x14, x16
	add	x9, x9, x2
	add	x14, x14, x6, lsr #13
	add	x12, x12, x13, lsr #51
	add	x14, x14, x15
	add	x14, x14, x19, lsr #13
	add	x11, x14, x11
	mov	w14, #19
	add	x11, x11, x20, lsr #13
	ldp	x20, x19, [sp, #16]
	add	x8, x11, x8
	and	x11, x1, #0x7ffffffffffff
	add	x8, x8, x12, lsr #51
	add	x9, x9, x8, lsr #51
	and	x8, x8, #0x7ffffffffffff
	str	x8, [x0, #32]
	madd	x9, x9, x14, x11
	and	x11, x9, #0x7ffffffffffff
	add	x9, x10, x9, lsr #51
	and	x10, x9, #0x7ffffffffffff
	stp	x11, x10, [x0]
	and	x10, x13, #0x7ffffffffffff
	add	x9, x10, x9, lsr #51
	and	x10, x12, #0x7ffffffffffff
	stp	x9, x10, [x0, #16]
	ldp	x22, x21, [sp], #32
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
