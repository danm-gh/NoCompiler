	.text
	.file	"kernels.c"
	.globl	k_sum
	.p2align	2
	.type	k_sum,@function
k_sum:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	xzr, [sp, #8]
	str	xzr, [sp]
	b	.LBB0_1
.LBB0_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB0_4
	b	.LBB0_2
.LBB0_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldr	x9, [x8, x9, lsl #3]
	ldr	x8, [sp, #8]
	add	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB0_3
.LBB0_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB0_1
.LBB0_4:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	k_sum, .Lfunc_end0-k_sum

	.globl	k_dot
	.p2align	2
	.type	k_dot,@function
k_dot:
	sub	sp, sp, #48
	str	x0, [sp, #40]
	str	x1, [sp, #32]
	str	x2, [sp, #24]
	str	xzr, [sp, #16]
	str	xzr, [sp, #8]
	b	.LBB1_1
.LBB1_1:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #24]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB1_4
	b	.LBB1_2
.LBB1_2:
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #8]
	ldr	x8, [x8, x9, lsl #3]
	ldr	x9, [sp, #32]
	ldr	x10, [sp, #8]
	ldr	x9, [x9, x10, lsl #3]
	mul	x9, x8, x9
	ldr	x8, [sp, #16]
	add	x8, x8, x9
	str	x8, [sp, #16]
	b	.LBB1_3
.LBB1_3:
	ldr	x8, [sp, #8]
	add	x8, x8, #1
	str	x8, [sp, #8]
	b	.LBB1_1
.LBB1_4:
	ldr	x0, [sp, #16]
	add	sp, sp, #48
	ret
.Lfunc_end1:
	.size	k_dot, .Lfunc_end1-k_dot

	.globl	k_fill
	.p2align	2
	.type	k_fill,@function
k_fill:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	str	xzr, [sp]
	b	.LBB2_1
.LBB2_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB2_4
	b	.LBB2_2
.LBB2_2:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #24]
	ldr	x10, [sp]
	str	x8, [x9, x10, lsl #3]
	b	.LBB2_3
.LBB2_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB2_1
.LBB2_4:
	add	sp, sp, #32
	ret
.Lfunc_end2:
	.size	k_fill, .Lfunc_end2-k_fill

	.globl	k_copy
	.p2align	2
	.type	k_copy,@function
k_copy:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	str	xzr, [sp]
	b	.LBB3_1
.LBB3_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #8]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB3_4
	b	.LBB3_2
.LBB3_2:
	ldr	x8, [sp, #16]
	ldr	x9, [sp]
	ldr	x8, [x8, x9, lsl #3]
	ldr	x9, [sp, #24]
	ldr	x10, [sp]
	str	x8, [x9, x10, lsl #3]
	b	.LBB3_3
.LBB3_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB3_1
.LBB3_4:
	add	sp, sp, #32
	ret
.Lfunc_end3:
	.size	k_copy, .Lfunc_end3-k_copy

	.globl	k_strnlen
	.p2align	2
	.type	k_strnlen,@function
k_strnlen:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	xzr, [sp, #8]
	b	.LBB4_1
.LBB4_1:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	mov	w9, #0
	str	w9, [sp, #4]
	tbnz	w8, #0, .LBB4_3
	b	.LBB4_2
.LBB4_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp, #8]
	ldrb	w8, [x8, x9]
	subs	w8, w8, #0
	cset	w8, ne
	str	w8, [sp, #4]
	b	.LBB4_3
.LBB4_3:
	ldr	w8, [sp, #4]
	tbz	w8, #0, .LBB4_5
	b	.LBB4_4
.LBB4_4:
	ldr	x8, [sp, #8]
	add	x8, x8, #1
	str	x8, [sp, #8]
	b	.LBB4_1
.LBB4_5:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end4:
	.size	k_strnlen, .Lfunc_end4-k_strnlen

	.globl	k_clamp
	.p2align	2
	.type	k_clamp,@function
k_clamp:
	sub	sp, sp, #48
	str	x0, [sp, #40]
	str	x1, [sp, #32]
	str	x2, [sp, #24]
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #32]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB5_2
	b	.LBB5_1
.LBB5_1:
	ldr	x8, [sp, #32]
	str	x8, [sp, #16]
	b	.LBB5_6
.LBB5_2:
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #24]
	subs	x8, x8, x9
	cset	w8, le
	tbnz	w8, #0, .LBB5_4
	b	.LBB5_3
.LBB5_3:
	ldr	x8, [sp, #24]
	str	x8, [sp, #8]
	b	.LBB5_5
.LBB5_4:
	ldr	x8, [sp, #40]
	str	x8, [sp, #8]
	b	.LBB5_5
.LBB5_5:
	ldr	x8, [sp, #8]
	str	x8, [sp, #16]
	b	.LBB5_6
.LBB5_6:
	ldr	x0, [sp, #16]
	add	sp, sp, #48
	ret
.Lfunc_end5:
	.size	k_clamp, .Lfunc_end5-k_clamp

	.globl	k_absdiff
	.p2align	2
	.type	k_absdiff,@function
k_absdiff:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	ldr	x8, [sp, #24]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, le
	tbnz	w8, #0, .LBB6_2
	b	.LBB6_1
.LBB6_1:
	ldr	x8, [sp, #24]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB6_3
.LBB6_2:
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #24]
	subs	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB6_3
.LBB6_3:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end6:
	.size	k_absdiff, .Lfunc_end6-k_absdiff

	.globl	k_popcount
	.p2align	2
	.type	k_popcount,@function
k_popcount:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	str	xzr, [sp]
	b	.LBB7_1
.LBB7_1:
	ldr	x8, [sp, #8]
	subs	x8, x8, #0
	cset	w8, eq
	tbnz	w8, #0, .LBB7_3
	b	.LBB7_2
.LBB7_2:
	ldr	x8, [sp, #8]
	subs	x9, x8, #1
	ldr	x8, [sp, #8]
	and	x8, x8, x9
	str	x8, [sp, #8]
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB7_1
.LBB7_3:
	ldr	x0, [sp]
	add	sp, sp, #16
	ret
.Lfunc_end7:
	.size	k_popcount, .Lfunc_end7-k_popcount

	.globl	k_maxv
	.p2align	2
	.type	k_maxv,@function
k_maxv:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	ldr	x8, [sp, #24]
	ldr	x8, [x8]
	str	x8, [sp, #8]
	mov	x8, #1
	str	x8, [sp]
	b	.LBB8_1
.LBB8_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB8_6
	b	.LBB8_2
.LBB8_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldr	x8, [x8, x9, lsl #3]
	ldr	x9, [sp, #8]
	subs	x8, x8, x9
	cset	w8, le
	tbnz	w8, #0, .LBB8_4
	b	.LBB8_3
.LBB8_3:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldr	x8, [x8, x9, lsl #3]
	str	x8, [sp, #8]
	b	.LBB8_4
.LBB8_4:
	b	.LBB8_5
.LBB8_5:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB8_1
.LBB8_6:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end8:
	.size	k_maxv, .Lfunc_end8-k_maxv

	.globl	k_bytesum
	.p2align	2
	.type	k_bytesum,@function
k_bytesum:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	xzr, [sp, #8]
	str	xzr, [sp]
	b	.LBB9_1
.LBB9_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB9_4
	b	.LBB9_2
.LBB9_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldrsb	x9, [x8, x9]
	ldr	x8, [sp, #8]
	add	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB9_3
.LBB9_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB9_1
.LBB9_4:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end9:
	.size	k_bytesum, .Lfunc_end9-k_bytesum

	.globl	k_axpy32
	.p2align	2
	.type	k_axpy32,@function
k_axpy32:
	sub	sp, sp, #48
	str	x0, [sp, #40]
	str	x1, [sp, #32]
	str	w2, [sp, #28]
	str	x3, [sp, #16]
	str	xzr, [sp, #8]
	b	.LBB10_1
.LBB10_1:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB10_4
	b	.LBB10_2
.LBB10_2:
	ldr	w8, [sp, #28]
	ldr	x9, [sp, #32]
	ldr	x10, [sp, #8]
	ldr	w9, [x9, x10, lsl #2]
	mul	w10, w8, w9
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #8]
	add	x9, x8, x9, lsl #2
	ldr	w8, [x9]
	add	w8, w8, w10
	str	w8, [x9]
	b	.LBB10_3
.LBB10_3:
	ldr	x8, [sp, #8]
	add	x8, x8, #1
	str	x8, [sp, #8]
	b	.LBB10_1
.LBB10_4:
	add	sp, sp, #48
	ret
.Lfunc_end10:
	.size	k_axpy32, .Lfunc_end10-k_axpy32

	.globl	k_memcmp
	.p2align	2
	.type	k_memcmp,@function
k_memcmp:
	sub	sp, sp, #48
	str	x0, [sp, #32]
	str	x1, [sp, #24]
	str	x2, [sp, #16]
	str	xzr, [sp, #8]
	b	.LBB11_1
.LBB11_1:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB11_6
	b	.LBB11_2
.LBB11_2:
	ldr	x8, [sp, #32]
	ldr	x9, [sp, #8]
	ldrb	w8, [x8, x9]
	ldr	x9, [sp, #24]
	ldr	x10, [sp, #8]
	ldrb	w9, [x9, x10]
	subs	w8, w8, w9
	cset	w8, eq
	tbnz	w8, #0, .LBB11_4
	b	.LBB11_3
.LBB11_3:
	ldr	x8, [sp, #32]
	ldr	x9, [sp, #8]
	ldrb	w8, [x8, x9]
	ldr	x9, [sp, #24]
	ldr	x10, [sp, #8]
	ldrb	w9, [x9, x10]
	subs	w8, w8, w9
	cset	w8, lt
	and	w9, w8, #0x1
	mov	w8, #1
	ands	w9, w9, #0x1
	csinv	w8, w8, wzr, eq
	str	w8, [sp, #44]
	b	.LBB11_7
.LBB11_4:
	b	.LBB11_5
.LBB11_5:
	ldr	x8, [sp, #8]
	add	x8, x8, #1
	str	x8, [sp, #8]
	b	.LBB11_1
.LBB11_6:
	str	wzr, [sp, #44]
	b	.LBB11_7
.LBB11_7:
	ldr	w0, [sp, #44]
	add	sp, sp, #48
	ret
.Lfunc_end11:
	.size	k_memcmp, .Lfunc_end11-k_memcmp

	.globl	k_crc32
	.p2align	2
	.type	k_crc32,@function
k_crc32:
	sub	sp, sp, #48
	str	x0, [sp, #40]
	str	x1, [sp, #32]
	mov	w8, #-1
	str	w8, [sp, #28]
	str	xzr, [sp, #16]
	b	.LBB12_1
.LBB12_1:
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #32]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB12_8
	b	.LBB12_2
.LBB12_2:
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #16]
	ldrb	w9, [x8, x9]
	ldr	w8, [sp, #28]
	eor	w8, w8, w9
	str	w8, [sp, #28]
	str	wzr, [sp, #12]
	b	.LBB12_3
.LBB12_3:
	ldr	w8, [sp, #12]
	subs	w8, w8, #8
	cset	w8, ge
	tbnz	w8, #0, .LBB12_6
	b	.LBB12_4
.LBB12_4:
	ldr	w9, [sp, #28]
	ldr	w8, [sp, #28]
	and	w10, w8, #0x1
	mov	w8, wzr
	subs	w10, w8, w10
	mov	w8, #33568
	movk	w8, #60856, lsl #16
	and	w8, w8, w10
	eor	w8, w8, w9, lsr #1
	str	w8, [sp, #28]
	b	.LBB12_5
.LBB12_5:
	ldr	w8, [sp, #12]
	add	w8, w8, #1
	str	w8, [sp, #12]
	b	.LBB12_3
.LBB12_6:
	b	.LBB12_7
.LBB12_7:
	ldr	x8, [sp, #16]
	add	x8, x8, #1
	str	x8, [sp, #16]
	b	.LBB12_1
.LBB12_8:
	ldr	w8, [sp, #28]
	mvn	w0, w8
	add	sp, sp, #48
	ret
.Lfunc_end12:
	.size	k_crc32, .Lfunc_end12-k_crc32

	.globl	k_nibsq
	.p2align	2
	.type	k_nibsq,@function
k_nibsq:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	xzr, [sp, #16]
	str	wzr, [sp, #12]
	b	.LBB13_1
.LBB13_1:
	ldr	w8, [sp, #12]
	subs	w8, w8, #16
	cset	w8, ge
	tbnz	w8, #0, .LBB13_4
	b	.LBB13_2
.LBB13_2:
	ldr	x8, [sp, #24]
	ldr	w10, [sp, #12]
	mov	w9, #4
	mul	w9, w9, w10
	lsr	x8, x8, x9
	and	x9, x8, #0xf
	adrp	x8, sq
	add	x8, x8, :lo12:sq
	ldrb	w8, [x8, x9]
	mov	w9, w8
	ldr	x8, [sp, #16]
	add	x8, x8, x9
	str	x8, [sp, #16]
	b	.LBB13_3
.LBB13_3:
	ldr	w8, [sp, #12]
	add	w8, w8, #1
	str	w8, [sp, #12]
	b	.LBB13_1
.LBB13_4:
	ldr	x0, [sp, #16]
	add	sp, sp, #32
	ret
.Lfunc_end13:
	.size	k_nibsq, .Lfunc_end13-k_nibsq

	.globl	k_satadd
	.p2align	2
	.type	k_satadd,@function
k_satadd:
	sub	sp, sp, #32
	str	w0, [sp, #28]
	str	w1, [sp, #24]
	ldrsw	x8, [sp, #28]
	ldrsw	x9, [sp, #24]
	add	x8, x8, x9
	str	x8, [sp, #16]
	ldr	x8, [sp, #16]
	mov	x9, #2147483647
	subs	x8, x8, x9
	cset	w8, le
	tbnz	w8, #0, .LBB14_2
	b	.LBB14_1
.LBB14_1:
	mov	w8, #2147483647
	str	w8, [sp, #12]
	b	.LBB14_6
.LBB14_2:
	ldr	x8, [sp, #16]
	mov	x9, #-2147483648
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB14_4
	b	.LBB14_3
.LBB14_3:
	mov	w8, #-2147483648
	str	w8, [sp, #8]
	b	.LBB14_5
.LBB14_4:
	ldr	x8, [sp, #16]
	str	w8, [sp, #8]
	b	.LBB14_5
.LBB14_5:
	ldr	w8, [sp, #8]
	str	w8, [sp, #12]
	b	.LBB14_6
.LBB14_6:
	ldr	w0, [sp, #12]
	add	sp, sp, #32
	ret
.Lfunc_end14:
	.size	k_satadd, .Lfunc_end14-k_satadd

	.globl	k_mulhi
	.p2align	2
	.type	k_mulhi,@function
k_mulhi:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	str	x1, [sp]
	ldr	x9, [sp, #8]
	ldr	x11, [sp]
	mov	x10, xzr
	mul	x8, x10, x11
	mul	x10, x9, x10
	umulh	x9, x9, x11
	add	x8, x8, x10
	add	x0, x8, x9
	add	sp, sp, #16
	ret
.Lfunc_end15:
	.size	k_mulhi, .Lfunc_end15-k_mulhi

	.type	sq,@object
	.section	.rodata,"a",@progbits
sq:
	.ascii	"\000\001\004\t\020\031$1@Qdy\220\251\304\341"
	.size	sq, 16

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
	.addrsig_sym sq
