# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# int counter; int getc2(void){ return counter; }
# writable data without a capability in the signature
#! expect getc2: reject static-data
	.text
	.globl	getc2
	.p2align	2
#: fn getc2 []
#:   out    x0: int
#:   stack  0
getc2:
	adrp	x8, counter
	ldr	w0, [x8, :lo12:counter]
	ret
	.type	counter,@object
	.bss
	.globl	counter
	.p2align	2
counter:
	.word	0
	.size	counter, 4
