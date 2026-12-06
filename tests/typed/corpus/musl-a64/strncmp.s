# musl 1.2.5 src/string/strncmp.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (the test m >= 1 is cset hs + cbz: selSuccs splits it)
# Expected now (after running the checker): accept. The test m >= 1 is subs + cset hs + cbz (0x14-0x24); the cset rule splits it (RISC-V needed -jump-is-expensive=false for this).
#! expect strncmp: accept
#: fn strncmp [l, r, n]
#:   in     x0: int(l), x1: int(r), x2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
	.section .text.strncmp,"ax",@progbits
	.globl strncmp
	.p2align 2
	.type strncmp,@function
strncmp:
	cbz	x2, .Lo48                           // 0: b4000242
	ldrb	w8, [x0]                           // 4: 39400008
	cbz	w8, .Lo3c                           // 8: 340001a8
	sub	x9, x2, #1                          // c: d1000449
	add	x10, x0, #1                         // 10: 9100040a
.Lo14:
	#: inv [k] x1: int(r + n - 1 - k), x10: int(l + n - k), x9: int(k) where 0 <= k <= n - 1 decreases k
	subs	x9, x9, #1                         // 14: f1000529
	ldrb	w11, [x1]                          // 18: 3940002b
	cset	w12, hs                            // 1c: 1a9f37ec
	cbz	w11, .Lo3c                          // 20: 340000eb
	cbz	w12, .Lo3c                          // 24: 340000cc
	cmp	w8, w11                             // 28: 6b0b011f
	b.ne	.Lo3c                              // 2c: 54000081
	ldrb	w8, [x10], #1                      // 30: 38401548
	add	x1, x1, #1                          // 34: 91000421
	cbnz	w8, .Lo14                          // 38: 35fffee8
.Lo3c:
	#: join [q] x1: int(q) where r <= q <= r + n - 1
	ldrb	w9, [x1]                           // 3c: 39400029
	sub	w0, w8, w9                          // 40: 4b090100
	ret                                     // 44: d65f03c0
.Lo48:
	mov	w0, wzr                             // 48: 2a1f03e0
	ret                                     // 4c: d65f03c0
	.size strncmp, .-strncmp
