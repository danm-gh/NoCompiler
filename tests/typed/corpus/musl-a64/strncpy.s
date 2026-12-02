# musl 1.2.5 src/string/strncpy.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by scripts/musl-trial-a64/build.sh.
# Instructions as compiled, unchanged (scripts/musl-trial-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/typed/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (bl __stpncpy, with its signature)
# Expected now (after running the checker): accept. bl __stpncpy with its signature; d kept in x19.
#! expect strncpy: accept
#: extern fn __stpncpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: int(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
#: fn strncpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: int(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int(d)
#:   stack  16
	.section .text.strncpy,"ax",@progbits
	.globl strncpy
	.p2align 2
	.type strncpy,@function
strncpy:
	stp	x30, x19, [sp, #-16]!               // 0: a9bf4ffe
	mov	x19, x0                             // 4: aa0003f3
	bl	__stpncpy                            // 8: 94000000
	mov	x0, x19                             // c: aa1303e0
	ldp	x30, x19, [sp], #16                 // 10: a8c14ffe
	ret                                     // 14: d65f03c0
	.size strncpy, .-strncpy
