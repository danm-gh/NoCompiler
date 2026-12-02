# The ARM_LOG.md milestone-1 example: `sum` of a borrowed array of 64-bit words, typed AArch64.
#! expect sum: accept
#: fn sum [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    x0: int
#:   stack  0
	.text
	.globl sum
	.p2align 2
	.type sum,@function
sum:
    mov x2, #0
    cbz x1, .Lexit
.Lloop:
    #: inv [k] x0: int(ρ + 8n − 8k), x1: int(k), x2: int where 1 ≤ k ≤ n decreases k
    ldr  x3, [x0], #8
    add  x2, x2, x3
    subs x1, x1, #1
    b.ne .Lloop
.Lexit:
    mov x0, x2   // result
    ret
	.size sum, .-sum
