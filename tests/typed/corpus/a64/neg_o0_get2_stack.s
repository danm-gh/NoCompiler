# clang 15 -O0 --target=aarch64-unknown-elf of: long get2(const long *p){ return p[1]; } (the argument spilled to the stack and reloaded), annotated; the contract allows no stack bytes, the spill writes sp₀ − 8.
#! expect get2: reject mem-bounds
#: fn get2 [ρ]
#:   in     x0: int(ρ)
#:   borrow ρ ↦ bytes[16] ro
#:   out    x0: int
#:   stack  0
	.text
	.file	"o0a.c"
	.globl	get2
	.p2align	2
	.type	get2,@function
get2:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	ldr	x8, [sp, #8]
	ldr	x0, [x8, #8]
	add	sp, sp, #16
	ret
.Lfunc_end0:
	.size	get2, .Lfunc_end0-get2

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
