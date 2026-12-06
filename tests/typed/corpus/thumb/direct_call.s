#! target thumb
#! expect caller: accept
#! expect increment: accept
#: fn caller [x]
#:   in r0: int(x)
#:   out r0: int(x + 1)
#:   stack 8
#: fn increment [x]
#:   in r0: int(x)
#:   out r0: int(x + 1)
#:   stack 0
.syntax unified
.thumb
.text
.globl caller, increment
.thumb_func
.type caller,%function
caller:
  push {r4, lr}
  bl increment
  pop {r4, pc}
.size caller, .-caller
.thumb_func
.type increment,%function
increment:
  adds r0, r0, #1
  bx lr
.size increment, .-increment
