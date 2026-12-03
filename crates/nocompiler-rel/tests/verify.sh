#!/usr/bin/env bash
# Replacement proof regressions. Build Lean (lake build NoCompiler) before running.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
if [[ -z ${NOCOMPILER_VERIFY_BIN:-} ]]; then
    cargo build --locked --release -p nocompiler-cli
fi
bin=${NOCOMPILER_VERIFY_BIN:-${CARGO_TARGET_DIR:-$root/target}/release/nocompiler}
export REL_MEM=${REL_MEM:-4G}
export REL_TIMEOUT=${REL_TIMEOUT:-120}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/original.s" <<'ASM'
#: fn identity [n]
#:   in a0: int(n)
#:   where 0 ≤ n
#:   out a1: int
#:   stack 0
    .text
    .globl identity
    .type identity,@function
identity:
    mv a1, a0
    nop
    ret
    .size identity, .-identity
ASM
sed '/^    nop$/d' "$tmp/original.s" > "$tmp/shorter.s"
sed 's/#: fn identity/#: partial fn identity/' "$tmp/original.s" > "$tmp/partial.s"
sed '/#:.*where /d' "$tmp/original.s" > "$tmp/weaker.s"
sed 's/0 ≤ n/1 ≤ n/' "$tmp/original.s" > "$tmp/stronger.s"
sed 's/nop/li a0, 1/' "$tmp/original.s" > "$tmp/changed-a0.s"
sed 's/mv a1, a0/li a1, 1/' "$tmp/original.s" > "$tmp/changed-a1.s"
sed 's/out a1: int$/out a1: int(n)/' "$tmp/original.s" > "$tmp/changed-contract.s"
sed '/nop/a\    nop' "$tmp/original.s" > "$tmp/larger.s"
sed 's/\.size identity, .-identity/.size identity, 8/' "$tmp/original.s" > "$tmp/wrong-size.s"
sed 's/    ret/    j identity/' "$tmp/original.s" > "$tmp/loop.s"

run() {
    local name=$1 expect_code=$2 expect_status=$3
    shift 3
    local rc=0 json
    json=$("$bin" verify "$@" --keep "$tmp/$name") || rc=$?
    if [[ $rc != "$expect_code" ]] ||
        ! jq -e --arg status "$expect_status" '.status == $status' <<< "$json" >/dev/null; then
        echo "FAIL $name (exit $rc): $json" >&2
        exit 1
    fi
    if [[ $rc == 0 ]]; then
        jq -e '.theorem == "RelCheck.verified_replacement" and .mode == "kernel"
            and (.axioms - ["Classical.choice", "propext", "Quot.sound"] | length == 0)' <<< "$json" >/dev/null
        local side elf hash
        for side in original replacement; do
            elf=$(jq -r --arg side "$side" '.images[$side].path' <<< "$json")
            hash=$(sha256sum "$elf")
            jq -e --arg side "$side" --arg hash "${hash%% *}" '.images[$side].sha256 == $hash' <<< "$json" >/dev/null
        done
    else
        jq -e 'has("theorem") | not' <<< "$json" >/dev/null
    fi
    verdict=$json
    echo "ok $name"
}

o="$tmp/original.s"
run same 0 verified-replacement "$o" "$o"
jq -e '.observations == {"registers":[10,11],"stack_bytes":0}' <<< "$verdict" >/dev/null
run shorter 0 verified-replacement "$o" "$tmp/shorter.s"
run weaker 0 verified-replacement "$o" "$tmp/weaker.s"
run sum-endptr 0 verified-replacement examples/rel/sum.s examples/rel/sum_endptr.s
run stronger 1 not-established "$o" "$tmp/stronger.s"
jq -e '.pre_weaker == false' <<< "$verdict" >/dev/null
run changed-a0 1 not-established "$o" "$tmp/changed-a0.s"
run changed-a1 1 not-established "$o" "$tmp/changed-a1.s"
run changed-contract 1 not-established "$o" "$tmp/changed-contract.s"
run larger 1 not-established "$o" "$tmp/larger.s"
run wrong-size 1 not-established "$o" "$tmp/wrong-size.s"
run partial 1 not-established "$o" "$tmp/partial.s"
run nonterminating 1 not-established "$o" "$tmp/loop.s"
run wrong-sum 1 not-established examples/rel/sum.s examples/rel/sum_wrong.s
run aarch64 4 unsupported examples/rel/a64/sum.s examples/rel/a64/sum_idx.s

# Run Lean with a missing or misdirected audit, a sorry dependency,
# or an ELF mutation after its words have already been captured.
export VERIFY_REAL_LAKE
VERIFY_REAL_LAKE=$(command -v lake)
mkdir "$tmp/bin"
cat > "$tmp/bin/lake" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
for file; do
    [[ $file == */Stage2.lean ]] || continue
    case "$VERIFY_TEST_MUTATION" in
        missing)
            sed -i 's/^  IO.println ("NOCOMPILER_AXIOMS " ++ report.compress)$/  pure ()/' "$file"
            ;;
        wrong)
            sed -i 's/let name := `RelCheck.verified_replacement/let name := `RelCheck.replacement_pre/' "$file"
            ;;
        sorry)
            sed -i 's/^    theorem replacement_pre : .*$/    theorem replacement_pre : sigWeaker fnL.sig fnR.sig = true := by sorry/' "$file"
            ;;
        elf)
            printf 'changed after loading' >> "${file%/*}/right.elf"
            ;;
    esac
done
exec "$VERIFY_REAL_LAKE" "$@"
SH
chmod +x "$tmp/bin/lake"
export PATH="$tmp/bin:$PATH"
export VERIFY_TEST_MUTATION=missing
run missing-audit 1 not-established "$o" "$o"
jq -e '.error == "no axiom audit for the replacement theorem" and (has("axioms") | not)' <<< "$verdict" >/dev/null
export VERIFY_TEST_MUTATION=wrong
run wrong-audit-target 1 not-established "$o" "$o"
jq -e '.error == "no axiom audit for the replacement theorem" and (has("axioms") | not)' <<< "$verdict" >/dev/null
export VERIFY_TEST_MUTATION=sorry
run sorry 1 not-established "$o" "$o"
jq -e '.axioms | index("sorryAx") != null' <<< "$verdict" >/dev/null
export VERIFY_TEST_MUTATION=elf
run changed-elf 6 tool-error "$o" "$o"
jq -e '.error | contains("linked image changed during verification")' <<< "$verdict" >/dev/null
