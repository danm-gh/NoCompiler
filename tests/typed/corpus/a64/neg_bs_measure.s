# Negative: o2_bs.s with the join before the back edge allowing m2 = m (the measure need not
# decrease).
# clang 15 -O2 -fno-vectorize -mgeneral-regs-only --target=aarch64-unknown-elf of the C in the
# comment, annotated. Natural loops (RISC-V's I36): the loop head .LBB1_4 comes after two blocks
# of its body (.LBB1_2, .LBB1_3, reached by backward branches that are not back edges), so the
# points are checked in the order τ, not by address. `mvn` gives −1 − h.
# long bs(const long *p, unsigned long n, long x){ const long *b=p; while(n>0){ unsigned long h=n/2;
#   if(b[h]<x){ b=b+h+1; n=n-h-1; } else if (b[h]>x) n=h; else return b+h-p; } return -1; }
#! expect bs: reject loop-decreases
#: fn bs [p, n, x]
#:   in     x0: int(p), x1: u64(n), x2: int(x)
#:   borrow p ↦ bytes[8n] ro
#:   where  n < 2^60
#:   out    x0: int
#:   stack  0
	.text
	.globl	bs
	.p2align	2
	.type	bs,@function
bs:
	cbz	x1, .LBB1_7
	mov	x8, x0
	b	.LBB1_4
.LBB1_2:
	#: join [b, h] x8: int(b), x10: int(h), x9: int(b + 8h) where p ≤ b, 0 ≤ h, 2h ≤ m, m ≤ 2h + 1, b + 8m ≤ p + 8n
	mvn	x10, x10
	add	x8, x9, #8
	add	x1, x1, x10
.LBB1_3:
	#: join [b, m2] x8: int(b), x1: int(m2) where p ≤ b, 0 ≤ m2, m2 ≤ m, b + 8m2 ≤ p + 8n
	cbz	x1, .LBB1_7
.LBB1_4:
	#: inv [b, m] x8: int(b), x1: int(m) where p ≤ b, 1 ≤ m, b + 8m ≤ p + 8n decreases m
	lsr	x10, x1, #1
	add	x9, x8, x10, lsl #3
	ldr	x11, [x9]
	cmp	x11, x2
	b.lt	.LBB1_2
	mov	x1, x10
	b.gt	.LBB1_3
	sub	x8, x9, x0
	asr	x0, x8, #3
	ret
.LBB1_7:
	mov	x0, #-1
	ret
.Lfunc_end1:
	.size	bs, .Lfunc_end1-bs
