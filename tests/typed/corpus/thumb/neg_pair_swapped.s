#! target thumb
#! expect swapped_words: reject ret-out
#: fn swapped_words [x]
#:   in r0:r1: u64(x)
#:   where x < 4294967296
#:   out r0: int(x)
#:   stack 0
.syntax unified
.thumb
.text
.globl swapped_words
.thumb_func
.type swapped_words,%function
swapped_words:
    mov r0, r1
    bx lr
