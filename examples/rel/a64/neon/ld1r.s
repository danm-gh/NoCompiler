.text
.globl replicate
.type replicate,%function
#: fn replicate [src, dst]
#:   in x0: int(src), x1: int(dst)
#:   borrow src ↦ bytes[4] ro, dst ↦ bytes[16] rw
#:   stack 0
replicate:
    mov x9, x0
    ld1r { v0.4s }, [x9]
    str q0, [x1]
    ret
.size replicate, .-replicate

.globl replicate_scalar
.type replicate_scalar,%function
#: fn replicate_scalar [src, dst]
#:   in x0: int(src), x1: int(dst)
#:   borrow src ↦ bytes[4] ro, dst ↦ bytes[16] rw
#:   stack 0
replicate_scalar:
    ldr w8, [x0]
    dup v0.4s, w8
    str q0, [x1]
    ret
.size replicate_scalar, .-replicate_scalar

.globl store_s32
.type store_s32,%function
#: fn store_s32 [value, dst]
#:   in x0: int(value), x1: int(dst)
#:   borrow dst ↦ bytes[4] rw
#:   stack 0
store_s32:
    mov x17, x1
    fmov s0, w0
    str s0, [x17]
    ret
.size store_s32, .-store_s32

.globl store_w32
.type store_w32,%function
#: fn store_w32 [value, dst]
#:   in x0: int(value), x1: int(dst)
#:   borrow dst ↦ bytes[4] rw
#:   stack 0
store_w32:
    str w0, [x1]
    ret
.size store_w32, .-store_w32
