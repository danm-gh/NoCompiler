# exit without `exits` in the signature: a run would end the process, not return
#! expect f: reject syscall
#: fn f [] stack 0
f:
    li   a0, 0
    li   a7, 93
    ecall
