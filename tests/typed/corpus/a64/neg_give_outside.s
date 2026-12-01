# A-8 negative: o1_take_give whose `rest` gives back 16 bytes more than it took.
#! expect rest: reject ret-out
#: fn rest [ρ, n]
#:   in     x0: int(ρ)
#:   take   ρ ↦ bytes[n] rw
#:   where  16 ≤ n
#:   out    x0: int(ρ + 16)
#:   give   ρ + 16 ↦ bytes[n] rw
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


