#! target thumb
#! expect copy_word: accept
#: fn copy_word [dst, src]
#:   in r0: int(dst), r1: int(src)
#:   borrow dst ↦ bytes[4] rw, src ↦ bytes[4] ro
#:   where 4 ∣ dst, 4 ∣ src
#:   stack 0
.syntax unified
.thumb
.text
.globl copy_word
.thumb_func
.type copy_word,%function
copy_word:
    ldr r2, [r1]
    str r2, [r0]
    bx lr
.size copy_word, .-copy_word
