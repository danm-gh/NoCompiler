# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# static const unsigned char msg[5] = "hello";
# unsigned char ch(unsigned long i){ return i < 5 ? msg[i] : 0; }
# cmp x0, #5 in place of #4: i = 5 reads past the string
#! expect ch: reject mem-bounds
	.text
	.globl	ch
	.p2align	2
#: fn ch [i]
#:   in     x0: u64(i)
#:   out    x0: int
#:   stack  0
ch:
	cmp	x0, #5
	b.hi	.LBB2_2
	adrp	x8, msg
	add	x8, x8, :lo12:msg
	ldrb	w0, [x8, x0]
	ret
.LBB2_2:
	mov	w0, wzr
	ret
	.type	msg,@object
	.section	.rodata,"a",@progbits
msg:
	.ascii	"hello"
	.size	msg, 5
