# musl 1.2.5 src/string/strncpy.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (bl __stpncpy, with its signature)
# Expected now (after running the checker): accept. bl __stpncpy with its signature; d kept in x19. The declaration of __stpncpy says stack 16 as its body uses (stp x30, x19, [sp, #-16]!), so strncpy needs 16 + 16 = 32 (the first version said 0 and 16, which the exec tester found: linked with the body, __stpncpy wrote below strncpy's permission). The extern declaration is the body's signature (u64(n), as memchr/memset/__stpncpy in their own files), and the caller's n is u64 to meet it.
#! expect strncpy: accept
#: extern fn __stpncpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  16
#: fn strncpy [d, s, n]
#:   in     x0: int(d), x1: int(s), x2: u64(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    x0: int(d)
#:   stack  32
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
