# clang 15 -O0 --target=aarch64-unknown-elf of the C in the comment, annotated (A-7 rest: an
# -O0 loop, its variables in stack slots: the invariant types the slots the loop writes, `cset`
# and `tbnz` take the compare's result).
# long sum(const long *p, long n){ long s=0; for(long i=0;i<n;i++) s+=p[i]; return s; }
#! expect sum: accept
#: fn sum [ρ, n]
#:   in     x0: int(ρ), x1: i64(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  32
	.text
	.globl	sum
	.p2align	2
	.type	sum,@function
sum:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	xzr, [sp, #8]
	str	xzr, [sp]
	b	.LBB0_1
.LBB0_1:
	#: inv [i] [sp]: int(i) where 0 ≤ i ≤ n decreases n − i
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB0_4
	b	.LBB0_2
.LBB0_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldr	x9, [x8, x9, lsl #3]
	ldr	x8, [sp, #8]
	add	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB0_3
.LBB0_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB0_1
.LBB0_4:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum

