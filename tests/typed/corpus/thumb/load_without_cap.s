#! target thumb
#! expect load_without_cap: reject mem-bounds
#! expect load_with_cap: accept
#! lean-without-borrows load_without_cap: load_with_cap
#: fn load_without_cap [p]
#:   in r0: int(p)
#:   where 4 ∣ p
#:   stack 0
#: fn load_with_cap [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] ro
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl load_without_cap
.thumb_func
.type load_without_cap,%function
load_without_cap:
  ldr r0, [r0]
  bx lr
.size load_without_cap, .-load_without_cap

.globl load_with_cap
.thumb_func
.type load_with_cap,%function
load_with_cap:
  ldr r0, [r0]
  bx lr
.size load_with_cap, .-load_with_cap
