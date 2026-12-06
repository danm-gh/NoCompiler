# musl 1.2.5 src/string/wmemchr.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept
# Expected now (after running the checker): accept.
#! expect wmemchr: accept
#: fn wmemchr [s, c, n]
#:   in     x0: int(s), x1: int(c), x2: int(n)
#:   borrow s |-> bytes[4n] ro
#:   where  4 | s
#:   out    x0: int
#:   stack  0
	.section .text.wmemchr,"ax",@progbits
	.globl wmemchr
	.p2align 2
	.type wmemchr,@function
wmemchr:
	cbz	x2, .Lo1c                           // 0: b40000e2
.Lo4:
	#: inv [m] x0: int(s + 4n - 4m), x2: int(m) where 1 <= m <= n decreases m
	ldr	w8, [x0]                            // 4: b9400008
	cmp	w8, w1                              // 8: 6b01011f
	b.eq	.Lo20                              // c: 540000a0
	subs	x2, x2, #1                         // 10: f1000442
	add	x0, x0, #4                          // 14: 91001000
	b.ne	.Lo4                               // 18: 54ffff61
.Lo1c:
	mov	x0, xzr                             // 1c: aa1f03e0
.Lo20:
	ret                                     // 20: d65f03c0
	.size wmemchr, .-wmemchr
