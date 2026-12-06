# musl 1.2.5 src/misc/a64l.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): not expressible (strchr has no v0 contract; as on RISC-V)
# Expected now (after running the checker): reject, as predicted: strchr has no v0 contract ("reads up to its NUL"); the loop is unrolled (at most 6 characters), as on RISC-V.
#! expect a64l: reject call-sig
#: fn a64l [s]
#:   in     x0: int(s)
#:   borrow s |-> bytes[6] ro
#:   out    x0: int
#:   stack  64
	.section .text.a64l,"ax",@progbits
	.globl a64l
	.p2align 2
	.type a64l,@function
a64l:
	str	x30, [sp, #-32]!                    // 0: f81e0ffe
	ldrb	w1, [x0]                           // 4: 39400001
	stp	x20, x19, [sp, #16]                 // 8: a9014ff4
	cbz	w1, .Lofc                           // c: 34000781
	mov	x19, x0                             // 10: aa0003f3
	adrp	x0, digits                         // 14: 90000000
	add	x0, x0, :lo12:digits                // 18: 91000000
	bl	strchr                               // 1c: 94000000
	cbz	x0, .Lofc                           // 20: b40006e0
	adrp	x8, digits                         // 24: 90000008
	add	x8, x8, :lo12:digits                // 28: 91000108
	ldrb	w1, [x19, #1]                      // 2c: 39400661
	sub	w20, w0, w8                         // 30: 4b080014
	cbz	w1, .Lo100                          // 34: 34000661
	adrp	x0, digits                         // 38: 90000000
	add	x0, x0, :lo12:digits                // 3c: 91000000
	bl	strchr                               // 40: 94000000
	cbz	x0, .Lo100                          // 44: b40005e0
	adrp	x8, digits                         // 48: 90000008
	add	x8, x8, :lo12:digits                // 4c: 91000108
	sub	w8, w0, w8                          // 50: 4b080008
	ldrb	w1, [x19, #2]                      // 54: 39400a61
	orr	w20, w20, w8, lsl #6                // 58: 2a081a94
	cbz	w1, .Lo100                          // 5c: 34000521
	adrp	x0, digits                         // 60: 90000000
	add	x0, x0, :lo12:digits                // 64: 91000000
	bl	strchr                               // 68: 94000000
	cbz	x0, .Lo100                          // 6c: b40004a0
	adrp	x8, digits                         // 70: 90000008
	add	x8, x8, :lo12:digits                // 74: 91000108
	sub	w8, w0, w8                          // 78: 4b080008
	ldrb	w1, [x19, #3]                      // 7c: 39400e61
	orr	w20, w20, w8, lsl #12               // 80: 2a083294
	cbz	w1, .Lo100                          // 84: 340003e1
	adrp	x0, digits                         // 88: 90000000
	add	x0, x0, :lo12:digits                // 8c: 91000000
	bl	strchr                               // 90: 94000000
	cbz	x0, .Lo100                          // 94: b4000360
	adrp	x8, digits                         // 98: 90000008
	add	x8, x8, :lo12:digits                // 9c: 91000108
	sub	w8, w0, w8                          // a0: 4b080008
	ldrb	w1, [x19, #4]                      // a4: 39401261
	orr	w20, w20, w8, lsl #18               // a8: 2a084a94
	cbz	w1, .Lo100                          // ac: 340002a1
	adrp	x0, digits                         // b0: 90000000
	add	x0, x0, :lo12:digits                // b4: 91000000
	bl	strchr                               // b8: 94000000
	cbz	x0, .Lo100                          // bc: b4000220
	adrp	x8, digits                         // c0: 90000008
	add	x8, x8, :lo12:digits                // c4: 91000108
	sub	w8, w0, w8                          // c8: 4b080008
	ldrb	w1, [x19, #5]                      // cc: 39401661
	orr	w20, w20, w8, lsl #24               // d0: 2a086294
	cbz	w1, .Lo100                          // d4: 34000161
	adrp	x0, digits                         // d8: 90000000
	add	x0, x0, :lo12:digits                // dc: 91000000
	bl	strchr                               // e0: 94000000
	cbz	x0, .Lo100                          // e4: b40000e0
	adrp	x8, digits                         // e8: 90000008
	add	x8, x8, :lo12:digits                // ec: 91000108
	sub	w8, w0, w8                          // f0: 4b080008
	orr	w20, w20, w8, lsl #30               // f4: 2a087a94
	b	.Lo100                                // f8: 14000002
.Lofc:
	mov	w20, wzr                            // fc: 2a1f03f4
.Lo100:
	sxtw	x0, w20                            // 100: 93407e80
	ldp	x20, x19, [sp, #16]                 // 104: a9414ff4
	ldr	x30, [sp], #32                      // 108: f84207fe
	ret                                     // 10c: d65f03c0
	.size a64l, .-a64l
	.section .rodata.digits,"a",@progbits
	.p2align 0
	.type digits,@object
digits:
	.byte 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68
	.byte 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84
	.byte 85, 86, 87, 88, 89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106
	.byte 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122
	.byte 0
	.size digits, 65
