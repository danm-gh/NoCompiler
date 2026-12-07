#! target thumb
#! expect strd_unaligned: reject mem-write
#: fn strd_unaligned [p, a, b]
#:   in r0: int(p), r1: int(a), r2: int(b)
#:   borrow p ↦ bytes[8] rw
#:   stack 0
.syntax unified
.thumb
.text
.globl strd_unaligned
.thumb_func
.type strd_unaligned,%function
strd_unaligned:
    strd r1, r2, [r0]
    bx lr
