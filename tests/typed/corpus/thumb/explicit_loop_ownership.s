#! target thumb
#! expect explicit_loop_ownership: accept
#: partial fn explicit_loop_ownership [p]
#:   in r0: int(p)
#:   take p ↦ bytes[8] rw heap {0: int(0)}
#:   stack 0
explicit_loop_ownership:
    movs r1, #0
.Lhead:
    #: inv [phase] r0: int(p), r1: int(phase)
    #:   owns [phase = 0 => p ↦ bytes[8] rw heap {0: int(0)},
    #:         phase = 1 => p ↦ bytes[8] rw heap {0: int(1)}]
    #:   where 0 ≤ phase, phase ≤ 1
    cbz r1, .Ladvance
    b .Lhead
.Ladvance:
    movs r1, #1
    str r1, [r0]
    b .Lhead
