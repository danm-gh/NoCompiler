#! target thumb
#! expect total_caller: reject call-partial
#: fn total_caller []
#:   stack 8
#: partial fn partial_callee []
#:   stack 0
total_caller:
    push {r4, lr}
    bl partial_callee
    pop {r4, pc}
partial_callee:
    bx lr
