#! target thumb
#! expect strd_short: reject mem-write
#: fn strd_short [p, a, b]
#:   in r0: int(p), r1: int(a), r2: int(b)
#:   borrow p ↦ bytes[4] rw
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl strd_short
.thumb_func
.type strd_short,%function
strd_short:
    strd r1, r2, [r0]
    bx lr
