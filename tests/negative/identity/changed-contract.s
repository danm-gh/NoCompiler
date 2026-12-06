#: fn identity [n]
#:   in a0: int(n)
#:   where 0 ≤ n
#:   out a1: int(n)
#:   stack 0
    .text
    .globl identity
    .type identity,@function
identity:
    mv a1, a0
    nop
    ret
    .size identity, .-identity
