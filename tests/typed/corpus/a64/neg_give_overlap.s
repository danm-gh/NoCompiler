# A-8 negative: o1_take_give whose `rest` gives two writable ranges that overlap.
#! expect rest: reject ret-out
#: fn rest [ρ, n]
#:   in     x0: int(ρ)
#:   take   ρ ↦ bytes[n] rw
#:   where  16 ≤ n
#:   out    x0: int(ρ + 16)
#:   give   ρ ↦ bytes[16] rw, ρ + 8 ↦ bytes[8] rw
#:   stack  0
	.text
	.globl	rest
	.p2align	2
	.type	rest,@function
rest:
	add	x0, x0, #16
	ret
.Lfunc_end0:
	.size	rest, .Lfunc_end0-rest


