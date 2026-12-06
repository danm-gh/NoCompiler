#! target thumb
#! expect spin: reject loop-decreases
#: fn spin [n]
#:   in r0: int(n)
#:   out r0: int(0)
#:   requires 0 ≤ n, n < 4294967296
#:   stack 0
.syntax unified
.thumb
.text
.globl spin
.thumb_func
.type spin,%function
spin:
.Lhead:
    #: inv [k] r0: int(k) where 0 ≤ k, k < 4294967296 decreases k
    cmp r0, #0
    beq .Lexit
    adds r0, #0
    b .Lhead
.Lexit:
    bx lr
.size spin, .-spin
