# musl 1.2.5 src/string/strnlen.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (bl memchr, with the signature of memchr; stronger than C: n bytes readable)
# Expected now (after running the checker): accept. bl memchr; the frame is 32 bytes (str x30 pre-index, stp x20, x19). The extern declaration is the body's signature (u64(n), as memchr/memset/__stpncpy in their own files), and the caller's n is u64 to meet it.
#! expect strnlen: accept
#: extern fn memchr [s, c, n]
#:   in     x0: int(s), x1: int(c), x2: u64(n)
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
#: fn strnlen [s, n]
#:   in     x0: int(s), x1: u64(n)
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  32
	.section .text.strnlen,"ax",@progbits
	.globl strnlen
	.p2align 2
	.type strnlen,@function
strnlen:
	str	x30, [sp, #-32]!                    // 0: f81e0ffe
	stp	x20, x19, [sp, #16]                 // 4: a9014ff4
	mov	x19, x1                             // 8: aa0103f3
	mov	w1, wzr                             // c: 2a1f03e1
	mov	x2, x19                             // 10: aa1303e2
	mov	x20, x0                             // 14: aa0003f4
	bl	memchr                               // 18: 94000000
	sub	x8, x0, x20                         // 1c: cb140008
	cmp	x0, #0                              // 20: f100001f
	csel	x0, x19, x8, eq                    // 24: 9a880260
	ldp	x20, x19, [sp, #16]                 // 28: a9414ff4
	ldr	x30, [sp], #32                      // 2c: f84207fe
	ret                                     // 30: d65f03c0
	.size strnlen, .-strnlen
