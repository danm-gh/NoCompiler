#! target thumb
#! expect load_word: reject mem-bounds
#: fn load_word [p0]
#:   in r0: int(p0)
#:   borrow p0 ↦ bytes[4] ro
#:   stack 0
.syntax unified
.thumb
.text
.globl load_word
.thumb_func
.type load_word,%function
load_word:
    ldr r0, [r0]
    bx lr
