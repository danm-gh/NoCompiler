#: fn identity [n]
#:   in a0: int(n)
#:   where 0 ≤ n
#:   out a1: int
#:   stack 0
    .text
    .globl identity
    .type identity,@function
identity:
    li a1, 1
    nop
    ret
    .size identity, .-identity
