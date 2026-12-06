#! target thumb
#! expect heap_field_byte_store: accept
#: fn heap_field_byte_store [p]
#:   in r0: int(p)
#:   take p ↦ bytes[8] rw heap {0: int(2)}
#:   give p ↦ bytes[8] rw heap {0: int(258)}
#:   stack 0
heap_field_byte_store:
    movs r1, #1
    strb r1, [r0, #1]
    bx lr
