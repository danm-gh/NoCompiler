	.text
	.file	"bad1.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	sub	sp, sp, #128
	ldp	x9, x11, [x1]
	mov	w8, #2432
	stp	x26, x25, [sp, #64]
	ldp	x10, x14, [x2]
	stp	x24, x23, [sp, #80]
	ldp	x3, x4, [x2, #16]
	lsl	x18, x9, #6
	lsl	x17, x11, #6
	ldr	x2, [x2, #32]
	lsl	x9, x10, #7
	mul	x5, x14, x8
	ldr	x16, [x1, #32]
	mul	x6, x3, x8
	stp	x22, x21, [sp, #96]
	mul	x12, x4, x8
	stp	x20, x19, [sp, #112]
	mul	x10, x2, x8
	stp	x28, x27, [sp, #48]
	ldp	x8, x11, [x1, #16]
	mul	x7, x9, x18
	lsl	x3, x3, #7
	mul	x26, x9, x17
	stp	x29, x30, [sp, #32]
	umulh	x19, x9, x18
	lsl	x4, x4, #7
	lsl	x15, x8, #6
	mul	x8, x10, x17
	lsl	x13, x11, #6
	lsl	x11, x16, #6
	lsl	x16, x14, #7
	mul	x20, x12, x15
	mul	x14, x5, x11
	add	x19, x19, x26, lsr #13
	mul	x22, x6, x13
	str	x8, [sp, #24]
	mul	x24, x16, x18
	lsr	x14, x14, #13
	add	x14, x14, x7, lsr #13
	umulh	x8, x10, x17
	add	x14, x14, x22, lsr #13
	umulh	x27, x9, x17
	add	x19, x19, x24, lsr #13
	mul	x24, x9, x15
	add	x14, x14, x20, lsr #13
	mul	x20, x16, x17
	umulh	x25, x16, x18
	str	x8, [sp, #8]
	mul	x7, x3, x18
	add	x24, x27, x24, lsr #13
	add	x20, x24, x20, lsr #13
	umulh	x23, x6, x13
	umulh	x5, x5, x11
	str	x14, [sp, #16]
	mul	x8, x6, x11
	add	x20, x20, x25
	umulh	x6, x6, x11
	add	x7, x20, x7, lsr #13
	mul	x14, x12, x11
	add	x5, x19, x5
	add	x6, x7, x6
	umulh	x1, x12, x13
	add	x8, x5, x8, lsr #13
	mul	x5, x10, x13
	add	x14, x6, x14, lsr #13
	mul	x6, x9, x13
	mul	x30, x12, x13
	add	x14, x14, x1
	umulh	x19, x9, x15
	add	x8, x8, x23
	mul	x7, x16, x15
	lsl	x2, x2, #7
	umulh	x21, x12, x15
	add	x14, x14, x5, lsr #13
	add	x5, x19, x6, lsr #13
	add	x8, x8, x30, lsr #13
	add	x5, x5, x7, lsr #13
	mul	x7, x9, x11
	mul	x28, x10, x15
	add	x8, x8, x21
	umulh	x29, x10, x15
	umulh	x22, x3, x18
	umulh	x26, x16, x17
	add	x8, x8, x28, lsr #13
	umulh	x23, x10, x13
	ldr	x28, [sp, #8]
	mul	x30, x4, x18
	add	x5, x5, x26
	mul	x21, x2, x18
	add	x14, x14, x29
	umulh	x2, x2, x18
	add	x8, x8, x28
	umulh	x18, x4, x18
	mul	x27, x3, x17
	mul	x24, x4, x17
	umulh	x4, x4, x17
	umulh	x17, x3, x17
	add	x5, x5, x27, lsr #13
	mul	x1, x3, x15
	add	x5, x5, x22
	umulh	x3, x3, x15
	umulh	x15, x16, x15
	mul	x6, x16, x13
	umulh	x16, x16, x13
	umulh	x13, x9, x13
	umulh	x12, x12, x11
	add	x13, x13, x7, lsr #13
	mul	x7, x10, x11
	add	x13, x13, x6, lsr #13
	umulh	x10, x10, x11
	umulh	x9, x9, x11
	add	x11, x13, x15
	add	x11, x11, x1, lsr #13
	add	x13, x5, x30, lsr #13
	add	x11, x11, x17
	add	x12, x13, x12
	add	x11, x11, x24, lsr #13
	add	x12, x12, x7, lsr #13
	add	x11, x11, x18
	add	x13, x14, x8, lsr #51
	add	x11, x11, x21, lsr #13
	add	x12, x12, x23
	add	x10, x11, x10
	add	x9, x16, x9
	ldp	x14, x11, [sp, #16]
	add	x12, x12, x13, lsr #51
	add	x9, x9, x3
	add	x9, x9, x4
	and	x8, x8, #0x7ffffffffffff
	add	x10, x10, x12, lsr #51
	add	x9, x9, x2
	ldp	x20, x19, [sp, #112]
	add	x11, x14, x11, lsr #13
	add	x9, x9, x10, lsr #51
	mov	w14, #19
	and	x11, x11, #0x7ffffffffffff
	ldp	x22, x21, [sp, #96]
	madd	x9, x9, x14, x11
	and	x10, x10, #0x7ffffffffffff
	ldp	x24, x23, [sp, #80]
	and	x11, x9, #0x7ffffffffffff
	add	x8, x8, x9, lsr #51
	and	x9, x13, #0x7ffffffffffff
	ldp	x26, x25, [sp, #64]
	and	x13, x8, #0x7ffffffffffff
	add	x8, x9, x8, lsr #51
	ldp	x28, x27, [sp, #48]
	and	x9, x12, #0x7ffffffffffff
	str	x10, [x0, #32]
	ldp	x29, x30, [sp, #32]
	stp	x11, x13, [x0]
	stp	x8, x9, [x0, #16]
	add	sp, sp, #128
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
