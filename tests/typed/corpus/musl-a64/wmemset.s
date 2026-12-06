# musl 1.2.5 src/string/wmemset.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (stp w1, w1 through a borrowed pointer, as wmemcpy)
# Expected now (after running the checker): accept, after the pair rule was added (first run: stp w1, w1 at 0x2c rejected), as wmemcpy.
#! expect wmemset: accept
#: fn wmemset [d, c, n]
#:   in     x0: int(d), x1: int(c), x2: int(n)
#:   borrow d |-> bytes[4n] rw
#:   where  4 | d
#:   out    x0: int(d)
#:   stack  0
	.section .text.wmemset,"ax",@progbits
	.globl wmemset
	.p2align 2
	.type wmemset,@function
wmemset:
	cbz	x2, .Lo50                           // 0: b4000282
	cmp	x2, #1                              // 4: f100045f
	b.ne	.Lo18                              // 8: 54000081
	mov	x8, x0                              // c: aa0003e8
	mov	x9, x2                              // 10: aa0203e9
	b	.Lo44                                 // 14: 1400000c
.Lo18:
	and	x10, x2, #0xfffffffffffffffe        // 18: 927ff84a
	and	x9, x2, #0x1                        // 1c: 92400049
	add	x11, x0, #4                         // 20: 9100100b
	mov	x12, x10                            // 24: aa0a03ec
	add	x8, x0, x10, lsl #2                 // 28: 8b0a0808
.Lo2c:
	#: inv [m, y] x10: int(y), x9: int(n - y), x8: int(d + 4y), x11: int(d + 4 + 4y - 4m), x12: int(m) where 2 <= m <= y, y <= n, n <= y + 1, 2 | m decreases m
	stp	w1, w1, [x11, #-4]                  // 2c: 293f8561
	add	x11, x11, #8                        // 30: 9100216b
	subs	x12, x12, #2                       // 34: f100098c
	b.ne	.Lo2c                              // 38: 54ffffa1
	cmp	x10, x2                             // 3c: eb02015f
	b.eq	.Lo50                              // 40: 54000080
.Lo44:
	#: inv [j] x8: int(d + 4n - 4j), x9: int(j) where 1 <= j <= n decreases j
	subs	x9, x9, #1                         // 44: f1000529
	str	w1, [x8], #4                        // 48: b8004501
	b.ne	.Lo44                              // 4c: 54ffffc1
.Lo50:
	ret                                     // 50: d65f03c0
	.size wmemset, .-wmemset
