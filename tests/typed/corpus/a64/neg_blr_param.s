# A-10 negative: clang 15 -O1 of `void callf(void (*f)(long), long c){ f(c); f(c + 1); }`: the
# callee is a parameter, so no signature is known for the `blr`, and the second call is a tail
# call through a register (`br x1`), a computed jump (outside the profile, as on RISC-V).
#! expect callf: reject profile
#: fn callf [f, c]
#:   in     x0: int(f), x1: int(c)
#:   stack  32
	.text
	.globl	callf
	.p2align	2
	.type	callf,@function
callf:
	stp	x29, x30, [sp, #-32]!
	mov	x29, sp
	str	x19, [sp, #16]
	mov	x19, x1
	str	x0, [x29, #24]
	mov	x0, x1
	ldr	x1, [x29, #24]
	blr	x1
	add	x0, x19, #1
	ldr	x1, [x29, #24]
	ldr	x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	br	x1
.Lfunc_end0:
	.size	callf, .Lfunc_end0-callf

