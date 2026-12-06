#! target thumb
#! expect post_index_store: accept
#: fn post_index_store [p]
#:   in r0: int(p)
#:   out r0: int(p + 4)
#:   borrow p ↦ bytes[4] rw
#:   requires 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl post_index_store
.thumb_func
.type post_index_store,%function
post_index_store:
    movs r1, #0
    str r1, [r0], #4
    bx lr
.size post_index_store, .-post_index_store
