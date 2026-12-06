#! target thumb
#! expect partial_owned_loop: accept
#: partial fn partial_owned_loop [p]
#:   in r0: int(p)
#:   take p ↦ bytes[8] rw heap {0: int(2)}
#:   stack 0
partial_owned_loop:
    movs r1, #1
    strb r1, [r0, #1]
.Lloop:
    #: inv []
    b .Lloop
