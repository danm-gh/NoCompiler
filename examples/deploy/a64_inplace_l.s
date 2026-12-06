# Level-2 in-place example, AArch64 ET_EXEC (build.sh): add3 in a 16-byte slot, unchanged code (twice) and data (k) after it; the original.
	.text
	.globl	add3
	.p2align	4
	.type	add3,@function
add3:
	add	x0, x0, #3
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
