# musl 1.2.5 src/stdlib/div.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (sdiv/msub/bfi give int)
# Expected now (after running the checker): accept. sdiv/msub/bfi give int; div_t packed in x0.
#! expect div: accept
#: fn div [a, b]
#:   in     x0: int(a), x1: int(b)
#:   out    x0: int
#:   stack  0
	.section .text.div,"ax",@progbits
	.globl div
	.p2align 2
	.type div,@function
div:
	sdiv	w8, w0, w1                         // 0: 1ac10c08
	msub	w9, w8, w1, w0                     // 4: 1b018109
	bfi	x8, x9, #32, #32                    // 8: b3607d28
	mov	x0, x8                              // c: aa0803e0
	ret                                     // 10: d65f03c0
	.size div, .-div
