# sum over an array that leaves with 0 when the pointer is not 8-aligned (never: the pointer is
# 8-aligned at every iteration, which the type at the loop head says and nothing else does).
# AArch64 counterpart of examples/rel/sumalign_l.s (docs/implementation/relational-checker.md).
#! expect sumalign_l: accept
#: fn sumalign_l [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    x0: int
#:   stack  0
	.text
	.globl sumalign_l
	.p2align 2
	.type sumalign_l,@function
sumalign_l:
    mov x2, #0
    cbz x1, .Lexit
.Lloop:
    #: inv [k] x0: int(ρ + 8n − 8k), x1: int(k), x2: int where 1 ≤ k ≤ n decreases k
    tst  x0, #7
    b.ne .Lodd
    ldr  x3, [x0], #8
    add  x2, x2, x3
    subs x1, x1, #1
    b.ne .Lloop
.Lexit:
    mov x0, x2
    ret
.Lodd:
    mov x0, #0
    ret
	.size sumalign_l, .-sumalign_l
