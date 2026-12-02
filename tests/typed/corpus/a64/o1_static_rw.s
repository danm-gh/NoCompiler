# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# int counter; int getc2(void){ return counter; }
# writable data: the signature holds a capability for @counter (I32); :lo12: as a load offset
#! expect getc2: accept
	.text
	.globl	getc2
	.p2align	2
#: fn getc2 []
#:   borrow @counter ↦ bytes[4] ro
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
