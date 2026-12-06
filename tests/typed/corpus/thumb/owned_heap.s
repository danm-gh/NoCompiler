#! target thumb
#! expect increment_owned: accept
#! expect consume: accept
#: fn increment_owned [p]
#:   in r0: int(p)
#:   take p ↦ bytes[4] rw heap
#:   give p ↦ bytes[4] rw heap
#:   requires 4 ∣ p
#:   stack 8
#: fn consume [p]
#:   in r0: int(p)
#:   take p ↦ bytes[4] rw heap
#:   give p ↦ bytes[4] rw heap
#:   requires 4 ∣ p
#:   stack 0
increment_owned:
    push {r4, lr}
    bl consume
    pop {r4, pc}
consume:
    ldr r1, [r0]
    adds r1, #1
    str r1, [r0]
    bx lr
