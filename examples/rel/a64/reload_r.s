# reload_l without the re-read (docs/implementation/relational-checker.md milestone 3).
#! expect reload_r: accept
#: fn reload_r [δ, ρ, n]
#:   in     x0: int(δ), x1: int(ρ), x2: int(n)
#:   borrow δ ↦ bytes[8n] rw, ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
	.text
	.globl reload_r
	.p2align 2
	.type reload_r,@function
reload_r:
    mov x3, #0
    cbz x2, .Lexit
#: inv [k] x0: int(δ + 8n − 8k), x1: int(ρ + 8n − 8k), x2: int(k), x3: int where 1 ≤ k ≤ n decreases k
.Lloop:
    ldr  x9, [x1], #8
    str  x9, [x0], #8
    add  x3, x3, x9
    subs x2, x2, #1
    b.ne .Lloop
.Lexit:
    mov x0, x3
    ret
	.size reload_r, .-reload_r
