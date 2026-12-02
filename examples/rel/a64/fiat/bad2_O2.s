	.text
	.file	"bad2.c"
	.globl	mul25519
	.p2align	2
	.type	mul25519,@function
mul25519:
	sub	sp, sp, #128
	ldp	x8, x10, [x1]
	mov	w9, #2432
	stp	x26, x25, [sp, #64]
	ldp	x11, x12, [x2]
	stp	x22, x21, [sp, #96]
	ldp	x3, x4, [x2, #16]
	lsl	x16, x8, #6
	lsl	x15, x10, #6
	ldr	x7, [x2, #32]
	lsl	x8, x11, #7
	ldp	x11, x10, [x1, #16]
	mul	x2, x12, x9
	stp	x20, x19, [sp, #112]
	mul	x5, x3, x9
	ldr	x14, [x1, #32]
	mul	x18, x4, x9
	stp	x24, x23, [sp, #80]
	mul	x9, x7, x9
	lsl	x13, x11, #6
	mul	x6, x8, x16
	stp	x28, x27, [sp, #48]
	mul	x26, x8, x15
	lsl	x3, x3, #7
	umulh	x11, x9, x15
	stp	x29, x30, [sp, #32]
	umulh	x17, x9, x13
	lsl	x4, x4, #7
	umulh	x21, x8, x16
	lsl	x7, x7, #7
	mul	x20, x18, x13
	str	x11, [sp, #24]
	lsl	x11, x10, #6
	umulh	x10, x18, x13
	add	x21, x21, x26, lsr #13
	mul	x22, x5, x11
	str	x17, [sp, #8]
	mul	x26, x8, x13
	umulh	x27, x8, x15
	str	x10, [sp, #16]
	lsl	x10, x14, #6
	lsl	x14, x12, #7
	umulh	x23, x5, x11
	mul	x12, x2, x10
	add	x26, x27, x26, lsr #13
	mul	x24, x14, x16
	lsr	x12, x12, #13
	umulh	x2, x2, x10
	add	x12, x12, x6, lsr #13
	mul	x17, x5, x10
	add	x12, x12, x22, lsr #13
	add	x21, x21, x24, lsr #13
	add	x12, x12, x20, lsr #13
	mul	x20, x14, x15
	umulh	x29, x14, x16
	add	x2, x21, x2
	mul	x6, x3, x16
	add	x17, x2, x17, lsr #13
	add	x20, x26, x20, lsr #13
	umulh	x5, x5, x10
	add	x17, x17, x23
	mul	x23, x18, x10
	add	x20, x20, x29
	mul	x19, x9, x15
	add	x6, x20, x6, lsr #13
	umulh	x25, x18, x11
	mul	x21, x9, x11
	add	x5, x6, x5
	mul	x20, x8, x11
	add	x5, x5, x23, lsr #13
	umulh	x24, x8, x13
	add	x5, x5, x25
	mul	x6, x14, x13
	add	x1, x12, x19, lsr #13
	mul	x30, x18, x11
	ldr	x12, [sp, #16]
	umulh	x19, x14, x15
	add	x5, x5, x21, lsr #13
	ldr	x21, [sp, #8]
	add	x20, x24, x20, lsr #13
	mul	x28, x9, x13
	add	x6, x20, x6, lsr #13
	add	x17, x17, x30, lsr #13
	add	x6, x6, x19
	mul	x19, x8, x10
	add	x17, x17, x12
	umulh	x22, x3, x16
	add	x5, x5, x21
	umulh	x2, x9, x11
	add	x17, x17, x28, lsr #13
	mul	x30, x4, x16
	ldr	x28, [sp, #24]
	mul	x12, x7, x16
	umulh	x7, x7, x16
	umulh	x16, x4, x16
	add	x17, x17, x28
	mul	x27, x3, x15
	mul	x26, x4, x15
	umulh	x4, x4, x15
	umulh	x15, x3, x15
	add	x6, x6, x27, lsr #13
	mul	x23, x3, x13
	add	x6, x6, x22
	umulh	x3, x3, x13
	umulh	x13, x14, x13
	mul	x21, x14, x11
	umulh	x14, x14, x11
	umulh	x11, x8, x11
	umulh	x18, x18, x10
	add	x11, x11, x19, lsr #13
	mul	x20, x9, x10
	umulh	x9, x9, x10
	umulh	x8, x8, x10
	add	x10, x11, x21, lsr #13
	add	x10, x10, x13
	add	x11, x6, x30, lsr #13
	add	x10, x10, x23, lsr #13
	add	x13, x17, x1, lsr #51
	add	x11, x11, x18
	add	x10, x10, x15
	add	x11, x11, x20, lsr #13
	add	x10, x10, x26, lsr #13
	add	x15, x5, x13, lsr #51
	add	x10, x10, x16
	add	x11, x11, x2
	add	x10, x10, x12, lsr #13
	add	x8, x14, x8
	add	x11, x11, x15, lsr #51
	add	x9, x10, x9
	add	x8, x8, x3
	add	x8, x8, x4
	add	x9, x9, x11, lsr #51
	add	x8, x8, x7
	mov	w10, #19
	add	x8, x8, x9, lsr #51
	and	x12, x1, #0x7ffffffffffff
	ldp	x20, x19, [sp, #112]
	madd	x8, x8, x10, x12
	and	x10, x13, #0x7ffffffffffff
	ldp	x22, x21, [sp, #96]
	and	x12, x8, #0x7ffffffffffff
	and	x9, x9, #0x7ffffffffffff
	add	x8, x10, x8, lsr #50
	and	x10, x15, #0x7ffffffffffff
	ldp	x24, x23, [sp, #80]
	and	x13, x8, #0x7ffffffffffff
	add	x8, x10, x8, lsr #51
	ldp	x26, x25, [sp, #64]
	and	x10, x11, #0x7ffffffffffff
	str	x9, [x0, #32]
	ldp	x28, x27, [sp, #48]
	stp	x12, x13, [x0]
	ldp	x29, x30, [sp, #32]
	stp	x8, x10, [x0, #16]
	add	sp, sp, #128
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
