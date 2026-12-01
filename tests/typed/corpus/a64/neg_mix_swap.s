# clang 15 -O1 --target=aarch64-unknown-elf of the C in the comment (18 live values), with the
# restore's registers swapped: x19 and x20 come back exchanged, annotated.
# long mix(const long *p, long n){ long a=0,…,t=17; for (long i=0;i<n;i++){ long v=p[i]; a+=v; b^=a; …; t^=s; } return a+…+t; }
#! expect mix: reject ret-preserved
#: fn mix [ρ, n]
#:   in     x0: int(ρ), x1: i64(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  16
	.text
	.file	"k.c"
	.globl	mix
	.p2align	2
	.type	mix,@function
mix:
	cmp	x1, #1
	b.lt	.LBB0_4
	stp	x20, x19, [sp, #-16]!
	mov	x8, xzr
	mov	w9, #1
	mov	w10, #2
	mov	w11, #3
	mov	w12, #4
	mov	w13, #5
	mov	w14, #6
	mov	w15, #7
	mov	w16, #8
	mov	w17, #9
	mov	w18, #10
	mov	w2, #11
	mov	w3, #12
	mov	w4, #13
	mov	w5, #14
	mov	w6, #15
	mov	w7, #16
	mov	w19, #17
.LBB0_2:
	#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k) where 1 ≤ k ≤ n decreases k
	ldr	x20, [x0], #8
	subs	x1, x1, #1
	add	x8, x20, x8
	eor	x9, x8, x9
	add	x10, x9, x10
	eor	x11, x10, x11
	add	x12, x11, x12
	eor	x13, x12, x13
	add	x14, x13, x14
	eor	x15, x14, x15
	add	x16, x15, x16
	eor	x17, x16, x17
	add	x18, x17, x18
	eor	x2, x18, x2
	add	x3, x2, x3
	eor	x4, x3, x4
	add	x5, x4, x5
	eor	x6, x5, x6
	add	x7, x6, x7
	eor	x19, x7, x19
	b.ne	.LBB0_2
	add	x9, x10, x9
	add	x9, x9, x11
	add	x9, x9, x12
	add	x9, x9, x13
	add	x9, x9, x14
	add	x9, x9, x15
	add	x9, x9, x16
	add	x9, x9, x17
	add	x9, x9, x18
	add	x9, x9, x2
	add	x9, x9, x3
	add	x9, x9, x4
	add	x9, x9, x5
	add	x9, x9, x6
	add	x9, x9, x7
	add	x9, x9, x19
	add	x0, x9, x8
	ldp	x19, x20, [sp], #16
	ret
.LBB0_4:
	mov	w0, #153
	ret
.Lfunc_end0:
	.size	mix, .Lfunc_end0-mix

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
