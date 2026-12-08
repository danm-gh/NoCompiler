#!/usr/bin/env bash
# Run from lean/ using the changed CLI and a built Lean library.
set -euo pipefail
ulimit -c 0
export LEAN_NUM_THREADS=2
cli=$(realpath "$1")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cat > "$tmp/runtime.S" <<'ASM'
.option norvc
.option norelax
.text
.globl copy_caller
copy_caller:
    li a2, 4
.ifdef PAD
.Lcall:
    auipc ra, %pcrel_hi(copy_leaf)
    jalr ra, %pcrel_lo(.Lcall)(ra)
    nop
    nop
.else
    jal ra, copy_leaf
    nop
.endif
.globl copy_leaf
copy_leaf:
    lwu t0, 0(a1)
    sw t0, 0(a0)
    ret
.globl copy_end
copy_end:
ASM

for variant in Left Right; do
    if [[ $variant == Left ]]; then
        base=0x18000
        leaf=0x1800c
        end=0x18018
        slot=3
        ret_offset=8
        pad=()
        entry_term="(a.setReg 1 ($base#64 + 8)).setPc $leaf#64"
        call="${variant}.linked_jal_1 ${variant}.fetch_1 rfl (by decide +kernel) live"
    else
        base=0x28000
        leaf=0x28014
        end=0x28020
        slot=5
        ret_offset=12
        pad=(-Wa,-defsym,PAD=1)
        entry_term="((a.setReg 1 ($base#64 + 4)).setReg 1 ($base#64 + 12)).setPc $leaf#64"
        call="${variant}.linked_auipc_jalr_1 ${variant}.fetch_1 ${variant}.fetch_2 rfl (by decide +kernel) (by decide +kernel) live"
    fi
    clang --target=riscv64-unknown-elf -march=rv64im "${pad[@]}" -c "$tmp/runtime.S" -o "$tmp/$variant.o"
    ld.lld --no-relax -m elf64lriscv -e copy_caller "-Ttext=$base" "$tmp/$variant.o" -o "$tmp/$variant.elf"
    "$cli" typed image-proof "$tmp/$variant.elf" --start "$base" --end "$end" --namespace "$variant" -o "$tmp/$variant.lean"

    cat > "$tmp/${variant}Call.lean" <<LEAN
import $variant
import NoCompiler.Rel.Composition

open NoCompiler

namespace ${variant}Call

private def callee : Dom := [($leaf#64, 12)]
private def caller : Dom := callee ++ [($base#64, $ret_offset)]

theorem callerCopy (P : Perm) (s : State) (pc : s.pc = $base#64) (live : s.exit = none)
    (read : P.canRead (s.reg 11) 4) (write : P.canWrite (s.reg 10) 4)
    (alignRead : aligned (s.reg 11) 4) (alignWrite : aligned (s.reg 10) 4) :
    ∃ entry, entry.reg 10 = s.reg 10 ∧ entry.reg 11 = s.reg 11 ∧ entry.reg 12 = 4 ∧
      entry.mem = s.mem ∧ entry.reg 1 = $base#64 + $ret_offset ∧
      Reach $variant.image P caller (Rel.Runtime.Memcpy.WordPost entry) s := by
  let a := (s.setReg 12 4).setPc ($base#64 + 4)
  let entry := $entry_term
  have fromCaller : Reach $variant.image P caller (· = entry) s := by
    have first : Reach $variant.image P caller (· = a) s :=
      $variant.linked_addi_0 $variant.fetch_0 pc (by decide +kernel) live
    have transfer : Reach $variant.image P caller (· = entry) a := $call
    exact first.trans (fun _ eq => eq.symm ▸ transfer)
  have contains : callee.sub caller := by
    intro addr inside
    change (callee ++ [($base#64,$ret_offset)]).any _ = true
    rw [List.any_append]
    change callee.any _ = true at inside
    rw [inside]
    rfl
  have body : Exec $variant.image P callee (Rel.Runtime.Memcpy.WordPost entry) entry :=
    ($variant.linked_memcpy_word_$slot $variant.imageBinds).run rfl live
      ⟨rfl,read,write,alignRead,alignWrite,by change aligned ($base#64+$ret_offset) 4; decide⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ¬ callee.mem ($base#64+$ret_offset); decide +kernel)
  refine ⟨entry,rfl,rfl,rfl,rfl,rfl, Rel.reach_of_call (returned := Rel.Runtime.Memcpy.WordPost entry) fromCaller contains (Perm.le_refl P) ?_ ?_⟩
  · intro u ueq; subst u; exact body
  · intro _ _ post; exact .done post

#print axioms callerCopy
end ${variant}Call
LEAN
done

lake env bash -c '
    set -euo pipefail
    export LEAN_PATH="$1:$LEAN_PATH"
    cd "$1"
    for variant in Left Right; do
        /usr/bin/time -f "$variant image seconds=%e maxrss_kb=%M" lean -j2 -M3600 -o "$variant.olean" "$variant.lean"
        /usr/bin/time -f "$variant caller seconds=%e maxrss_kb=%M" lean -j2 -M3600 "${variant}Call.lean"
    done
' bash "$tmp"
