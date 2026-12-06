# musl 1.2.5 src/misc/ffsl.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (rbit/clz/csinc give int)
# Expected now (after running the checker): accept. rbit/clz give int; csinc from wzr.
#! expect ffsl: accept
#: fn ffsl [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.section .text.ffsl,"ax",@progbits
	.globl ffsl
	.p2align 2
	.type ffsl,@function
ffsl:
	cmp	x0, #0                              // 0: f100001f
	rbit	x8, x0                             // 4: dac00008
	clz	x8, x8                              // 8: dac01108
	csinc	w0, wzr, w8, eq                   // c: 1a8807e0
	ret                                     // 10: d65f03c0
	.size ffsl, .-ffsl
