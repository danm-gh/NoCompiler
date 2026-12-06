#! target thumb
#! expect plus: accept
#: fn plus [x]
#:   in r0: int(x)
#:   out r0: int(x + 1)
#:   stack 0
.syntax unified
.thumb
.text
.globl plus
.thumb_func
.type plus,%function
plus:
  adds r0, r0, #1
  bx lr
.size plus, .-plus
