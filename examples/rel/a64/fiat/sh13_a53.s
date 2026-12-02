	.text
	.file	"sh13.c"
	.globl	mul25519
	.p2align	4
	.type	mul25519,@function
mul25519:
	sub	sp, sp, #128
	ldp	x8, x12, [x1]
	mov	w9, #2432
	ldp	x10, x11, [x2]
	ldp	x3, x4, [x2, #16]
	lsl	x16, x8, #6
	lsl	x14, x12, #6
	ldr	x17, [x2, #32]
	lsl	x8, x10, #7
	umulh	x12, x8, x16
	ldr	x15, [x1, #32]
	mul	x2, x11, x9
	stp	x24, x23, [sp, #80]
	mul	x5, x3, x9
	stp	x28, x27, [sp, #48]
	mul	x18, x4, x9
	stp	x22, x21, [sp, #96]
	mul	x9, x17, x9
	str	x12, [sp, #8]
	ldp	x13, x10, [x1, #16]
	mul	x6, x8, x16
	lsl	x3, x3, #7
	umulh	x12, x9, x14
	stp	x20, x19, [sp, #112]
	mul	x27, x8, x14
	stp	x26, x25, [sp, #64]
	lsl	x13, x13, #6
	umulh	x28, x8, x14
	mul	x20, x18, x13
	stp	x29, x30, [sp, #32]
	str	x12, [sp, #24]
	lsl	x12, x10, #6
	umulh	x10, x18, x13
	lsl	x4, x4, #7
	mul	x22, x5, x12
	lsl	x17, x17, #7
	umulh	x23, x5, x12
	umulh	x26, x18, x12
	str	x10, [sp, #16]
	lsl	x10, x15, #6
	lsl	x15, x11, #7
	umulh	x11, x9, x13
	mul	x24, x2, x10
	umulh	x7, x2, x10
	ldr	x2, [sp, #8]
	mul	x25, x15, x16
	lsr	x24, x24, #13
	str	x11, [sp]
	mul	x11, x5, x10
	umulh	x21, x5, x10
	add	x5, x24, x6, lsr #13
	add	x5, x5, x22, lsr #13
	add	x24, x2, x27, lsr #13
	mul	x27, x8, x13
	add	x5, x5, x20, lsr #13
	mul	x20, x15, x14
	add	x24, x24, x25, lsr #13
	umulh	x30, x15, x16
	add	x7, x24, x7
	mul	x6, x3, x16
	add	x27, x28, x27, lsr #13
	add	x11, x7, x11, lsr #13
	add	x20, x27, x20, lsr #13
	add	x11, x11, x23
	mul	x23, x18, x10
	add	x20, x20, x30
	mul	x24, x9, x12
	add	x6, x20, x6, lsr #13
	mul	x19, x9, x14
	add	x6, x6, x21
	mul	x21, x8, x12
	add	x6, x6, x23, lsr #13
	mul	x1, x18, x12
	umulh	x25, x8, x13
	ldr	x2, [sp, #16]
	mul	x20, x15, x13
	add	x6, x6, x26
	add	x6, x6, x24, lsr #13
	ldr	x24, [sp]
	mul	x29, x9, x13
	add	x5, x5, x19, lsr #13
	umulh	x19, x15, x14
	add	x21, x25, x21, lsr #13
	add	x11, x11, x1, lsr #13
	add	x20, x21, x20, lsr #13
	add	x11, x11, x2
	add	x19, x20, x19
	mul	x20, x8, x10
	add	x11, x11, x29, lsr #13
	umulh	x22, x3, x16
	ldr	x29, [sp, #24]
	umulh	x7, x9, x12
	add	x6, x6, x24
	mul	x1, x4, x16
	mul	x2, x17, x16
	umulh	x17, x17, x16
	add	x11, x11, x29
	umulh	x16, x4, x16
	add	x11, x11, x5, lsr #51
	mul	x28, x3, x14
	mul	x27, x4, x14
	umulh	x4, x4, x14
	umulh	x14, x3, x14
	add	x19, x19, x28, lsr #13
	mul	x23, x3, x13
	add	x19, x19, x22
	umulh	x3, x3, x13
	umulh	x13, x15, x13
	mul	x24, x15, x12
	umulh	x15, x15, x12
	umulh	x12, x8, x12
	umulh	x18, x18, x10
	add	x12, x12, x20, lsr #13
	mul	x21, x9, x10
	umulh	x9, x9, x10
	umulh	x8, x8, x10
	add	x10, x12, x24, lsr #13
	add	x10, x10, x13
	add	x12, x19, x1, lsr #13
	add	x10, x10, x23, lsr #13
	add	x12, x12, x18
	add	x10, x10, x14
	add	x12, x12, x21, lsr #13
	add	x10, x10, x27, lsr #13
	add	x13, x6, x11, lsr #51
	add	x10, x10, x16
	add	x12, x12, x7
	add	x10, x10, x2, lsr #13
	add	x8, x15, x8
	add	x12, x12, x13, lsr #51
	add	x9, x10, x9
	add	x8, x8, x3
	mov	w10, #19
	add	x8, x8, x4
	add	x9, x9, x12, lsr #51
	add	x8, x8, x17
	and	x14, x5, #0x7ffffffffffff
	add	x8, x8, x9, lsr #51
	and	x9, x9, #0x7ffffffffffff
	ldp	x20, x19, [sp, #112]
	madd	x8, x8, x10, x14
	and	x10, x11, #0x7ffffffffffff
	ldp	x22, x21, [sp, #96]
	and	x11, x8, #0x7ffffffffffff
	add	x8, x10, x8, lsr #51
	and	x10, x13, #0x7ffffffffffff
	and	x13, x8, #0x7ffffffffffff
	str	x9, [x0, #32]
	add	x8, x10, x8, lsr #51
	and	x10, x12, #0x7ffffffffffff
	ldp	x24, x23, [sp, #80]
	ldp	x26, x25, [sp, #64]
	ldp	x28, x27, [sp, #48]
	ldp	x29, x30, [sp, #32]
	stp	x11, x13, [x0]
	stp	x8, x10, [x0, #16]
	add	sp, sp, #128
	ret
.Lfunc_end0:
	.size	mul25519, .Lfunc_end0-mul25519

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
