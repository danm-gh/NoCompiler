# musl 1.2.5 src/string/memrchr.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (the loop head is the entry, offset 0)
# Expected now (after running the checker): accept. The loop head is the entry (offset 0).
#! expect __memrchr: accept
#: fn __memrchr [s, c, n]
#:   in     x0: int(s), x1: int(c), x2: int(n)
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
	.section .text.__memrchr,"ax",@progbits
	.globl __memrchr
	.p2align 2
	.type __memrchr,@function
__memrchr:
.Lo0:
	#: inv [m] x0: int(s), x2: int(m) where 0 <= m <= n decreases m
	cbz	x2, .Lo24                           // 0: b4000122
	add	x9, x0, x2                          // 4: 8b020009
	sub	x8, x2, #1                          // 8: d1000448
	mov	x2, x8                              // c: aa0803e2
	ldurb	w9, [x9, #-1]                     // 10: 385ff129
	cmp	w9, w1, uxtb                        // 14: 6b21013f
	b.ne	.Lo0                               // 18: 54ffff41
	add	x0, x0, x8                          // 1c: 8b080000
	ret                                     // 20: d65f03c0
.Lo24:
	mov	x0, xzr                             // 24: aa1f03e0
	ret                                     // 28: d65f03c0
	.size __memrchr, .-__memrchr
