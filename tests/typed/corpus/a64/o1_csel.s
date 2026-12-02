# clang 15 -O1 --target=aarch64-unknown-elf of the C in the comment, annotated (csel and cset
# after a compare: the result is one operand or the other by the condition).
# unsigned long umx(unsigned long a, unsigned long b){ return a > b ? a : b; }
# long nz(unsigned long x){ return x != 0; }
#! expect umx: accept
#! expect nz: accept
#: fn umx [a, b]
#:   in     x0: u64(a), x1: u64(b)
#:   out    x0: int(r)
#:   where  a ≤ r, b ≤ r, r = a ∨ r = b
#:   stack  0
#: fn nz [x]
#:   in     x0: u64(x)
#:   out    x0: int(r)
#:   where  (x = 0 ∧ r = 0) ∨ (x ≠ 0 ∧ r = 1)
#:   stack  0
	.text
	.globl	umx
	.p2align	2
	.type	umx,@function
umx:
	cmp	x0, x1
	csel	x0, x0, x1, hi
	ret
.Lfunc_end0:
	.size	umx, .Lfunc_end0-umx

	.globl	nz
	.p2align	2
	.type	nz,@function
nz:
	cmp	x0, #0
	cset	w0, ne
	ret
.Lfunc_end1:
	.size	nz, .Lfunc_end1-nz

