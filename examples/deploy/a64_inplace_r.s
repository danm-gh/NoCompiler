# Level-2 in-place example, AArch64 ET_EXEC (build.sh): the slot's add3 replaced in two steps; everything else as a64_inplace_l.
	.text
	.globl	add3
	.p2align	4
	.type	add3,@function
add3:
	add	x0, x0, #1
	add	x0, x0, #2
	ret
	.p2align	4	// the slot: the symbol covers 16 bytes in every version
	.size	add3, .-add3
	.globl	twice
	.type	twice,@function
twice:
	lsl	x0, x0, #1
	ret
	.size	twice, .-twice
	.section	.rodata
	.globl	k
k:
	.word	42
