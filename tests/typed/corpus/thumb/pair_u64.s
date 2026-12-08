#! target thumb
#! expect id64: accept
#! expect low_word: accept
#! expect high_word: accept
#! expect second64: accept
#! expect minus_one: accept
#! expect low_mod: accept
#: fn id64 [x]
#:   in r0:r1: u64(x)
#:   out r0:r1: int
#:   stack 0
#: fn low_word [x]
#:   in r0:r1: u64(x)
#:   where x < 4294967296
#:   out r0: int(x)
#:   stack 0
#: fn high_word [x]
#:   in r0:r1: u64(x)
#:   where 4294967296 ≤ x < 8589934592
#:   out r0: int(1)
#:   stack 0
#: fn second64 [a, x]
#:   in r0: int(a), r2:r3: u64(x)
#:   where x < 4294967296
#:   out r0: int(x)
#:   stack 0
#: fn minus_one [x]
#:   in r0:r1: i64(x)
#:   where -1 ≤ x < 0
#:   out r0: int(4294967295), r1: int(4294967295)
#:   stack 0
#: fn low_mod [x]
#:   in r0:r1: u64(x)
#:   out r0: int(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl id64
.thumb_func
.type id64,%function
id64:
    bx lr
.globl low_word
.thumb_func
.type low_word,%function
low_word:
    bx lr
.globl high_word
.thumb_func
.type high_word,%function
high_word:
    mov r0, r1
    bx lr
.globl second64
.thumb_func
.type second64,%function
second64:
    mov r0, r2
    bx lr
.globl minus_one
.thumb_func
.type minus_one,%function
minus_one:
    bx lr
.globl low_mod
.thumb_func
.type low_mod,%function
low_mod:
    bx lr
