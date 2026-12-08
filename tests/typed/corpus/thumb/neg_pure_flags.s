#! target thumb
#! expect ands_flags: reject mem-bounds
#: fn ands_flags [p, i, y]
#:   in r0: int(p), r1: int(i), r2: int(y)
#:   borrow p ↦ bytes[4] ro
#:   where 0 ≤ i < 4294967296
#:   stack 0
.syntax unified
.thumb
.text
.globl ands_flags
.thumb_func
.type ands_flags,%function
ands_flags:
    cmp r1, #4
    ands r2, r2, #1
    bhs .Ldone
    ldrb r0, [r0, r1]
.Ldone:
    bx lr
