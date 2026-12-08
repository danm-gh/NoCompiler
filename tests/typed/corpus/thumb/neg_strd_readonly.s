#! target thumb
#! expect strd_ro: reject mem-write
#: fn strd_ro [p, a, b]
#:   in r0: int(p), r1: int(a), r2: int(b)
#:   borrow p ↦ bytes[8] ro
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl strd_ro
.thumb_func
.type strd_ro,%function
strd_ro:
    strd r1, r2, [r0]
    bx lr
