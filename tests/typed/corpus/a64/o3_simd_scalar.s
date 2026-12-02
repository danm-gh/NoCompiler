# clang 15 -O3 -mcpu=cortex-a53 --target=aarch64-unknown-elf of the C in the comment, annotated
# (audit A-11): SIMD/FP data processing gives unknown general registers; vector registers are
# not typed. popcount through cnt/uaddlv, a float compare, an integer division through double.
# int pc(unsigned long x){ return __builtin_popcountl(x); }
# int lt(float a, float b){ return a < b; }
# long fdiv(long a, long b){ return (long)((double)a / (double)b); }
# unsigned long bswapv(unsigned long x){ return __builtin_bswap64(x); }
#! expect pc: accept
#! expect lt: accept
#! expect fdiv: accept
#! expect bswapv: accept
#: fn pc [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
#: fn lt []
#:   out    x0: int
#:   stack  0
#: fn fdiv [a, b]
#:   in     x0: int(a), x1: int(b)
#:   out    x0: int
#:   stack  0
#: fn bswapv [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.text
	.globl	pc
	.p2align	4
	.type	pc,@function
pc:
	fmov	d0, x0
	cnt	v0.8b, v0.8b
	uaddlv	h0, v0.8b
	fmov	w0, s0
	ret
.Lfunc_end0:
	.size	pc, .Lfunc_end0-pc

	.globl	lt
	.p2align	4
	.type	lt,@function
lt:
	fcmp	s0, s1
	cset	w0, mi
	ret
.Lfunc_end1:
	.size	lt, .Lfunc_end1-lt

	.globl	fdiv
	.p2align	4
	.type	fdiv,@function
fdiv:
	scvtf	d0, x0
	scvtf	d1, x1
	fdiv	d0, d0, d1
	fcvtzs	x0, d0
	ret
.Lfunc_end2:
	.size	fdiv, .Lfunc_end2-fdiv

	.globl	bswapv
	.p2align	4
	.type	bswapv,@function
bswapv:
	rev	x0, x0
	ret
.Lfunc_end3:
	.size	bswapv, .Lfunc_end3-bswapv
