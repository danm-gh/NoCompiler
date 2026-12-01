# clang 15 -O0 --target=aarch64-unknown-elf of the C in the comment, annotated (A-10: a call
# through a register holding a function's address, `adrp`/`add :lo12:` then `blr`; the pointer
# goes through a stack slot).
# void put(long c);
# void call_put(long c){ void (*f)(long) = put; f(c); }
#! expect put: assumed
#! expect call_put: accept
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: fn call_put [c]
#:   in     x0: int(c)
#:   stack  32
	.text
	.globl	put
	.p2align	2
	.type	put,@function
put:
	ret
.Lfunc_end1:
	.size	put, .Lfunc_end1-put
	.globl	call_put
	.p2align	2
	.type	call_put,@function
call_put:
	sub	sp, sp, #32
	stp	x29, x30, [sp, #16]
	add	x29, sp, #16
	str	x0, [sp, #8]
	adrp	x8, put
	add	x8, x8, :lo12:put
	str	x8, [sp]
	ldr	x8, [sp]
	ldr	x0, [sp, #8]
	blr	x8
	ldp	x29, x30, [sp, #16]
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	call_put, .Lfunc_end0-call_put

