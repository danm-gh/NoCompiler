# clang 15 -O0 --target=aarch64-unknown-elf of the C in the comment, annotated (A-7 rest: an
# -O0 loop over `int` locals in 4-byte stack slots: `str w`, `ldr w`, `ldrsw` of the index).
# The kernel search for the bounds of p[i] alone peaks at 10.5 GB, so the test proves it with
# --certs (1.0 GB).
# int isum(const int *p, int n){ int s=0; for(int i=0;i<n;i++) s+=p[i]; return s; }
#! expect isum: accept
#! prove certs
#: fn isum [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[4n] ro
#:   where  0 ≤ n < 2^31
#:   out    x0: int
#:   stack  32
	.text
	.globl	isum
	.p2align	2
	.type	isum,@function
isum:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	w1, [sp, #20]
	str	wzr, [sp, #16]
	str	wzr, [sp, #12]
	b	.LBB0_1
.LBB0_1:
	#: inv [i] [sp + 12, 4]: int(i) where 0 ≤ i ≤ n decreases n − i
	ldr	w8, [sp, #12]
	ldr	w9, [sp, #20]
	subs	w8, w8, w9
	cset	w8, ge
	tbnz	w8, #0, .LBB0_4
	b	.LBB0_2
.LBB0_2:
	ldr	x8, [sp, #24]
	ldrsw	x9, [sp, #12]
	ldr	w9, [x8, x9, lsl #2]
	ldr	w8, [sp, #16]
	add	w8, w8, w9
	str	w8, [sp, #16]
	b	.LBB0_3
.LBB0_3:
	ldr	w8, [sp, #12]
	add	w8, w8, #1
	str	w8, [sp, #12]
	b	.LBB0_1
.LBB0_4:
	ldr	w0, [sp, #16]
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	isum, .Lfunc_end0-isum

