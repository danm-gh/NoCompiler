#! target thumb
#! expect borrow_cannot_be_given: reject ret-give
#: fn borrow_cannot_be_given [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] rw
#:   give p ↦ bytes[4] rw heap
#:   stack 0
borrow_cannot_be_given:
    bx lr
