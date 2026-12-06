# musl 1.2.5 src/string/memcmp.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept
# Expected now (after running the checker): accept. Byte loop.
#! expect memcmp: accept
#: fn memcmp [l, r, n]
#:   in     x0: int(l), x1: int(r), x2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
	.section .text.memcmp,"ax",@progbits
	.globl memcmp
	.p2align 2
	.type memcmp,@function
memcmp:
	cbz	x2, .Lo24                           // 0: b4000122
.Lo4:
	#: inv [m] x0: int(l + n - m), x1: int(r + n - m), x2: int(m) where 1 <= m <= n decreases m
	ldrb	w8, [x0]                           // 4: 39400008
	ldrb	w9, [x1]                           // 8: 39400029
	subs	w8, w8, w9                         // c: 6b090108
	b.ne	.Lo28                              // 10: 540000c1
	subs	x2, x2, #1                         // 14: f1000442
	add	x0, x0, #1                          // 18: 91000400
	add	x1, x1, #1                          // 1c: 91000421
	b.ne	.Lo4                               // 20: 54ffff21
.Lo24:
	mov	w8, wzr                             // 24: 2a1f03e8
.Lo28:
	mov	w0, w8                              // 28: 2a0803e0
	ret                                     // 2c: d65f03c0
	.size memcmp, .-memcmp
