# musl 1.2.5 src/string/wmemcpy.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (unrolled by 2: ldp/stp of w registers through a borrowed pointer; the pair rule is for the stack only)
# Expected now (after running the checker): accept, after the pair rule was added: the first run rejected ldp w15, w16 at 0x3c (w pairs were not parsed). The loop is unrolled by 2; the and #~1 rule gives the even count. The invariants were written before the first run and needed no change.
#! expect wmemcpy: accept
#: fn wmemcpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: int(n)
#:   borrow d |-> bytes[4n] rw
#:   borrow s |-> bytes[4n] ro
#:   where  4 | d, 4 | s
#:   out    x0: int(d)
#:   stack  0
	.section .text.wmemcpy,"ax",@progbits
	.globl wmemcpy
	.p2align 2
	.type wmemcpy,@function
wmemcpy:
	cbz	x2, .Lo6c                           // 0: b4000362
	cmp	x2, #1                              // 4: f100045f
	b.ne	.Lo1c                              // 8: 540000a1
	mov	x8, x0                              // c: aa0003e8
	mov	x9, x2                              // 10: aa0203e9
	mov	x10, x1                             // 14: aa0103ea
	b	.Lo5c                                 // 18: 14000011
.Lo1c:
	and	x11, x2, #0xfffffffffffffffe        // 1c: 927ff84b
	and	x9, x2, #0x1                        // 20: 92400049
	lsl	x10, x11, #2                        // 24: d37ef56a
	add	x12, x1, #4                         // 28: 9100102c
	add	x8, x0, x10                         // 2c: 8b0a0008
	add	x10, x1, x10                        // 30: 8b0a002a
	add	x13, x0, #4                         // 34: 9100100d
	mov	x14, x11                            // 38: aa0b03ee
.Lo3c:
	#: inv [m, y] x11: int(y), x9: int(n - y), x8: int(d + 4y), x10: int(s + 4y), x12: int(s + 4 + 4y - 4m), x13: int(d + 4 + 4y - 4m), x14: int(m) where 2 <= m <= y, y <= n, n <= y + 1, 2 | m decreases m
	ldp	w15, w16, [x12, #-4]                // 3c: 297fc18f
	add	x12, x12, #8                        // 40: 9100218c
	subs	x14, x14, #2                       // 44: f10009ce
	stp	w15, w16, [x13, #-4]                // 48: 293fc1af
	add	x13, x13, #8                        // 4c: 910021ad
	b.ne	.Lo3c                              // 50: 54ffff61
	cmp	x11, x2                             // 54: eb02017f
	b.eq	.Lo6c                              // 58: 540000a0
.Lo5c:
	#: inv [j] x8: int(d + 4n - 4j), x10: int(s + 4n - 4j), x9: int(j) where 1 <= j <= n decreases j
	ldr	w11, [x10], #4                      // 5c: b840454b
	subs	x9, x9, #1                         // 60: f1000529
	str	w11, [x8], #4                       // 64: b800450b
	b.ne	.Lo5c                              // 68: 54ffffa1
.Lo6c:
	ret                                     // 6c: d65f03c0
	.size wmemcpy, .-wmemcpy
