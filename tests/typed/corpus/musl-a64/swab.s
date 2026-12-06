# musl 1.2.5 src/string/swab.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (0 <= n < 2^63, as on RISC-V)
# Expected now (after running the checker): accept. Signed n with 0 <= n < 2^63, as on RISC-V.
#! expect swab: accept
#: fn swab [s, d, n]
#:   in     x0: int(s), x1: int(d), x2: int(n)
#:   borrow s |-> bytes[n] ro
#:   borrow d |-> bytes[n] rw
#:   where  0 <= n < 2^63
#:   stack  0
	.section .text.swab,"ax",@progbits
	.globl swab
	.p2align 2
	.type swab,@function
swab:
	cmp	x2, #2                              // 0: f100085f
	b.lt	.Lo34                              // 4: 5400018b
	add	x8, x0, #1                          // 8: 91000408
	add	x9, x2, #2                          // c: 91000849
.Lo10:
	#: inv [k] x8: int(s + n + 3 - k), x1: int(d + n + 2 - k), x9: int(k) where 4 <= k <= n + 2 decreases k
	ldrb	w10, [x8]                          // 10: 3940010a
	sub	x9, x9, #2                          // 14: d1000929
	ldurb	w11, [x8, #-1]                    // 18: 385ff10b
	add	x8, x8, #2                          // 1c: 91000908
	cmp	x9, #3                              // 20: f1000d3f
	strb	w10, [x1]                          // 24: 3900002a
	strb	w11, [x1, #1]                      // 28: 3900042b
	add	x1, x1, #2                          // 2c: 91000821
	b.hi	.Lo10                              // 30: 54ffff08
.Lo34:
	ret                                     // 34: d65f03c0
	.size swab, .-swab
