# Negative: o3_simd_scalar.s with pc using v8 (callee-saved low half) instead of v0.
# clang 15 -O3 -mcpu=cortex-a53 --target=aarch64-unknown-elf of the C in the comment, annotated
# (audit A-11): SIMD/FP data processing gives unknown general registers; vector registers are
# not typed. popcount through cnt/uaddlv, a float compare, an integer division through double.
# int pc(unsigned long x){ return __builtin_popcountl(x); }
# int lt(float a, float b){ return a < b; }
# long fdiv(long a, long b){ return (long)((double)a / (double)b); }
# unsigned long bswapv(unsigned long x){ return __builtin_bswap64(x); }
#! expect pc: reject ret-preserved
#: fn pc [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.text
	.globl	pc
	.p2align	4
	.type	pc,@function
pc:
	fmov	d8, x0
	cnt	v0.8b, v0.8b
	uaddlv	h0, v0.8b
	fmov	w0, s0
	ret
.Lfunc_end0:
	.size	pc, .Lfunc_end0-pc



