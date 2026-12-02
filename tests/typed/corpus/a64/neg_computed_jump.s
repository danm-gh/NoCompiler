# A-10 negative: clang 15 -O2 of a `switch` lowered to a jump table (`br x9` to a computed
# address). Computed jumps are outside the profile, as on RISC-V (`neg_computed_jump`); compile
# with -fno-jump-tables.
# long sv(unsigned long x, long y){ switch (x) { case 0: return y+1; case 1: return y*3; case 2: return y-7; case 3: return y<<2; case 4: return y^5; default: return 0; } }
#! expect sv: reject profile
#: fn sv [x, y]
#:   in     x0: int(x), x1: int(y)
#:   out    x0: int
#:   stack  0
	.globl	sv
	.p2align	2
	.type	sv,@function
sv:
	cmp	x0, #4
	b.hi	.LBB1_3
	adrp	x8, .LJTI1_0
	add	x8, x8, :lo12:.LJTI1_0
	adr	x9, .LBB1_2
	ldrb	w10, [x8, x0]
	add	x9, x9, x10, lsl #2
	br	x9
.LBB1_2:
	add	x0, x1, #1
	ret
.LBB1_3:
	mov	x0, xzr
	ret
.LBB1_4:
	add	x0, x1, x1, lsl #1
	ret
.LBB1_5:
	sub	x0, x1, #7
	ret
.LBB1_6:
	lsl	x0, x1, #2
	ret
.LBB1_7:
	mov	w8, #5
	eor	x0, x1, x8
	ret
.Lfunc_end1:
	.size	sv, .Lfunc_end1-sv
	.section	.rodata,"a",@progbits
.LJTI1_0:
	.byte	(.LBB1_2-.LBB1_2)>>2
	.byte	(.LBB1_4-.LBB1_2)>>2
	.byte	(.LBB1_5-.LBB1_2)>>2
	.byte	(.LBB1_6-.LBB1_2)>>2
	.byte	(.LBB1_7-.LBB1_2)>>2

	.section	".note.GNU-stack","",@progbits
