# sumalign_r without `8 ∣ ρ` (negative control for sumalign_noalign_l, docs/implementation/relational-checker.md).
#! expect sumalign_noalign_r: accept
#: fn sumalign_noalign_r [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
	.text
	.globl sumalign_noalign_r
	.p2align 2
	.type sumalign_noalign_r,@function
sumalign_noalign_r:
    mov x2, #0
    cbz x1, .Lexit
.Lloop:
    #: inv [k] x0: int(ρ + 8n − 8k), x1: int(k), x2: int where 1 ≤ k ≤ n decreases k
    ldr  x3, [x0], #8
    add  x2, x2, x3
    subs x1, x1, #1
    b.ne .Lloop
.Lexit:
    mov x0, x2
    ret
	.size sumalign_noalign_r, .-sumalign_noalign_r
