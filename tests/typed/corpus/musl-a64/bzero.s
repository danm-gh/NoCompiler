# musl 1.2.5 src/string/bzero.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by scripts/musl-trial-a64/build.sh.
# Instructions as compiled, unchanged (scripts/musl-trial-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/typed/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (tail call, with the signature of memset)
# Expected now (after running the checker): accept. Tail call to memset.
#! expect bzero: accept
#: extern fn memset [s, c, n]
#:   in     x0: int(s), x1: int(c), x2: int(n)
#:   borrow s |-> bytes[n] rw
#:   out    x0: int(s)
#:   stack  0
#: fn bzero [s, n]
#:   in     x0: int(s), x1: int(n)
#:   borrow s |-> bytes[n] rw
#:   stack  0
	.section .text.bzero,"ax",@progbits
	.globl bzero
	.p2align 2
	.type bzero,@function
bzero:
	mov	x2, x1                              // 0: aa0103e2
	mov	w1, wzr                             // 4: 2a1f03e1
	b	memset                                // 8: 14000000
	.size bzero, .-bzero
