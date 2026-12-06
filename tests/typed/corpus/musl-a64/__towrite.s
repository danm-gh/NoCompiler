# musl 1.2.5 src/stdio/__towrite.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (ldp/stp through the FILE pointer: the pair rule is for the stack only)
# Expected now (after running the checker): accept, after the pair rule was added: the first run rejected ldp x9, x10, [x0, #88] (pairs were followed in the frame only). Added rule (one class: ldp/stp of x or w registers through a held capability, two accesses of the width; Lean pairMemSuccs) and the FILE pointer pairs are inside f |-> bytes[232]. RISC-V: accept.
#! expect __towrite: accept
#: fn __towrite [f]
#:   in     x0: int(f)
#:   borrow f |-> bytes[232] rw
#:   where  8 | f
#:   out    x0: int
#:   stack  0
	.section .text.__towrite,"ax",@progbits
	.globl __towrite
	.p2align 2
	.type __towrite,@function
__towrite:
	ldr	w8, [x0, #136]                      // 0: b9408808
	sub	w9, w8, #1                          // 4: 51000509
	orr	w9, w9, w8                          // 8: 2a080129
	ldr	w8, [x0]                            // c: b9400008
	str	w9, [x0, #136]                      // 10: b9008809
	tbnz	w8, #3, .Lo34                      // 14: 37180108
	ldp	x9, x10, [x0, #88]                  // 18: a945a809
	stp	xzr, xzr, [x0, #8]                  // 1c: a900fc1f
	str	x9, [x0, #56]                       // 20: f9001c09
	add	x10, x9, x10                        // 24: 8b0a012a
	stp	x10, x9, [x0, #32]                  // 28: a902240a
	mov	w0, wzr                             // 2c: 2a1f03e0
	ret                                     // 30: d65f03c0
.Lo34:
	orr	w9, w8, #0x20                       // 34: 321b0109
	mov	w8, #-1                             // 38: 12800008
	str	w9, [x0]                            // 3c: b9000009
	mov	w0, w8                              // 40: 2a0803e0
	ret                                     // 44: d65f03c0
	.size __towrite, .-__towrite
