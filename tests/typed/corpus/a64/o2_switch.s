# clang 15 -O2 -fno-jump-tables --target=aarch64-unknown-elf of the C in the comment (A-10: the
# switch of neg_computed_jump as compare-and-branch chains, the shape RISC-V's musl trial uses).
# long sv(unsigned long x, long y){ switch (x) { case 0: return y+1; case 1: return y*3; case 2: return y-7; case 3: return y<<2; case 4: return y^5; default: return 0; } }
#! expect sv: accept
#: fn sv [x, y]
#:   in     x0: int(x), x1: int(y)
#:   out    x0: int
#:   stack  0
	.text
	.globl	sv
	.p2align	2
	.type	sv,@function
sv:
	mov	x8, x0
	mov	x0, xzr
	cmp	x8, #1
	b.le	.LBB0_5
	cmp	x8, #2
	b.eq	.LBB0_8
	cmp	x8, #3
	b.eq	.LBB0_9
	cmp	x8, #4
	b.ne	.LBB0_10
	mov	w8, #5
	eor	x0, x1, x8
	ret
.LBB0_5:
	cbz	x8, .LBB0_11
	cmp	x8, #1
	b.ne	.LBB0_10
	add	x0, x1, x1, lsl #1
	ret
.LBB0_8:
	sub	x0, x1, #7
	ret
.LBB0_9:
	lsl	x0, x1, #2
.LBB0_10:
	ret
.LBB0_11:
	add	x0, x1, #1
	ret
.Lfunc_end0:
	.size	sv, .Lfunc_end0-sv

