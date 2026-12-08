#! target thumb
#! expect store_pair: accept
#! expect store_pair_wb: accept
#: fn store_pair [p, a, b]
#:   in r0: int(p), r1: int(a), r2: int(b)
#:   borrow p ↦ bytes[8] rw
#:   where 4 ∣ p
#:   stack 0
#: fn store_pair_wb [p, a, b]
#:   in r0: int(p), r1: int(a), r2: int(b)
#:   borrow p ↦ bytes[16] rw
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl store_pair
.thumb_func
.type store_pair,%function
store_pair:
    strd r1, r2, [r0]
    bx lr
.globl store_pair_wb
.thumb_func
.type store_pair_wb,%function
store_pair_wb:
    strd r1, r2, [r0, #8]!
    bx lr
