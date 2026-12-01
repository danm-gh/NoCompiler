# clang 15 -O1 -fno-vectorize -fno-unroll-loops --target=aarch64-unknown-elf of the C in the
# comment, annotated (A-9: nested loops; the inner invariant names the outer one's variable).
# long sum2(const long (*p)[16], long rows){ long s=0; for(long i=0;i<rows;i++) for(long j=0;j<16;j++) s+=p[i][j]; return s; }
#! expect sum2: accept
#: fn sum2 [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[128n] ro
#:   out    x0: int
#:   stack  0
	.text
	.globl	sum2
	.p2align	2
	.type	sum2,@function
sum2:
	cmp	x1, #1
	b.lt	.LBB0_6
	mov	x9, xzr
	mov	x8, xzr
.LBB0_2:
	#: inv [i] x0: int(ρ + 128i), x9: int(i) where 0 ≤ i < n decreases n − i
	mov	x10, xzr
.LBB0_3:
	#: inv [b] x10: int(b) where 0 ≤ b < 128, 8 ∣ b decreases 128 − b
	ldr	x11, [x0, x10]
	add	x10, x10, #8
	cmp	x10, #128
	add	x8, x11, x8
	b.ne	.LBB0_3
	add	x9, x9, #1
	add	x0, x0, #128
	cmp	x9, x1
	b.ne	.LBB0_2
	mov	x0, x8
	ret
.LBB0_6:
	mov	x0, xzr
	ret
.Lfunc_end0:
	.size	sum2, .Lfunc_end0-sum2

