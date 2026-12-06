# sumalign_l without `8 ∣ ρ` in the signature: an unaligned pointer returns 0 where the plain
# sum sums, so against sumalign_noalign_r the pair differs and must be rejected.
#! expect sumalign_noalign_l: accept
#: fn sumalign_noalign_l [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
	.text
	.globl sumalign_noalign_l
	.p2align 2
	.type sumalign_noalign_l,@function
sumalign_noalign_l:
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
	.size sumalign_noalign_l, .-sumalign_noalign_l
