# negative: o1_csel's nz with the exit constraint's two cases swapped.
#! expect nz: reject ret-out
#: fn nz [x]
#:   in     x0: u64(x)
#:   out    x0: int(r)
#:   where  (x = 0 ∧ r = 1) ∨ (x ≠ 0 ∧ r = 0)
#:   stack  0
	.text

	.globl	nz
	.p2align	2
	.type	nz,@function
nz:
	cmp	x0, #0
	cset	w0, ne
	ret
.Lfunc_end1:
	.size	nz, .Lfunc_end1-nz

