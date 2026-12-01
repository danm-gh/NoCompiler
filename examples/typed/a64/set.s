# clang 15 -O1 -fno-builtin --target=aarch64-unknown-elf -S of src/store.c, unchanged but for the signature of set
# (fill and copy have no signature, so they are not checked). Check: nocompiler safe check set.s
# (add --object set.o after clang --target=aarch64-unknown-elf -c set.s to compare the object).
#: fn set [ρ, m, n, j]
#:   in     x0: int(ρ), x1: int(m), x2: int(j)
#:   borrow ρ ↦ bytes[4n] rw
#:   where  4294967296 ∣ m − n, 0 ≤ n < 4294967296
#:   stack  0
	.text
	.file	"g.c"
	.globl	fill
	.p2align	2
	.type	fill,@function
fill:
	cmp	x1, #1
	b.lt	.LBB0_2
.LBB0_1:
	subs	x1, x1, #1
	str	x2, [x0], #8
	b.ne	.LBB0_1
.LBB0_2:
	ret
.Lfunc_end0:
	.size	fill, .Lfunc_end0-fill

	.globl	set
	.p2align	2
	.type	set,@function
set:
	cmp	w2, w1
	b.hs	.LBB1_2
	str	w3, [x0, w2, uxtw #2]
.LBB1_2:
	ret
.Lfunc_end1:
	.size	set, .Lfunc_end1-set

	.globl	copy
	.p2align	2
	.type	copy,@function
copy:
	cbz	x2, .LBB2_2
.LBB2_1:
	ldr	x8, [x1], #8
	subs	x2, x2, #1
	str	x8, [x0], #8
	b.ne	.LBB2_1
.LBB2_2:
	ret
.Lfunc_end2:
	.size	copy, .Lfunc_end2-copy

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
