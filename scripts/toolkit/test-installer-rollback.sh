#!/usr/bin/env sh
# Exercise Lean replacement without a download, user toolchain or user installation.
set -eu

installer="$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)/install.sh"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/bin" "$work/home" "$work/data/1.2.3/lean" "$work/source/v1.2.3/lean"
old="$work/data/1.2.3/lean"
printf 'installed project\n' > "$old/lakefile.toml"
printf 'old artifact\n' > "$old/old.olean"
printf 'replacement project\n' > "$work/source/v1.2.3/lean/lakefile.toml"
tar -czf "$work/source.tar.gz" -C "$work/source" v1.2.3

cat > "$work/bin/curl" <<'MOCK'
#!/usr/bin/env sh
set -eu
case "$2" in
    */archive/refs/tags/v1.2.3.tar.gz) cp "$FIXTURE/source.tar.gz" "$4" ;;
    *) echo "unexpected URL $2" >&2; exit 1 ;;
esac
MOCK
cat > "$work/bin/lake" <<'MOCK'
#!/usr/bin/env sh
set -eu
[ "$*" = "build NoCompiler" ]
grep -q 'replacement project' lakefile.toml
grep -q '^installed project$' "$NOCOMPILER_HOME/1.2.3/lean/lakefile.toml"
printf 'entered build\n' >> "$FIXTURE/builds"
printf 'new artifact\n' > built.olean
if [ "$FAIL_BUILD" = 1 ]; then
    echo "fixture build failed" >&2
    exit 1
fi
MOCK
cat > "$work/bin/mv" <<'MOCK'
#!/usr/bin/env sh
set -eu
if [ "$FAIL_PUBLISH" = 1 ] && [ "$2" = "$NOCOMPILER_HOME/1.2.3/lean" ]; then
    case "$1" in
        */.lean-install.*/lean) exit 1 ;;
    esac
fi
exec "$REAL_MV" "$@"
MOCK
chmod +x "$work/bin/curl" "$work/bin/lake" "$work/bin/mv"

run() {
    env HOME="$work/home" PATH="$work/bin:$PATH" NOCOMPILER_HOME="$work/data" \
        NOCOMPILER_INSTALL_DIR="$work/install-bin" NOCOMPILER_VERSION=v1.2.3 \
        NOCOMPILER_BASE_URL=https://example.invalid NOCOMPILER_SKIP_CHECKSUM=1 \
        FIXTURE="$work" FAIL_BUILD="$1" FAIL_PUBLISH="${2:-0}" REAL_MV="$(command -v mv)" sh "$installer" --lean-only --no-elan --build-lean
}

if run 1 > "$work/failure.log" 2>&1; then
    echo 'the failing build was accepted' >&2
    exit 1
fi
grep -q 'fixture build failed' "$work/failure.log"
[ -f "$old/old.olean" ] && grep -q '^installed project$' "$old/lakefile.toml" || {
    echo 'the failing build damaged the existing Lean install' >&2
    exit 1
}
[ ! -e "$old/built.olean" ]
[ "$(find "$work/data/1.2.3" -maxdepth 1 -mindepth 1 | wc -l)" -eq 1 ]

if run 0 1 > "$work/publish.log" 2>&1; then
    echo 'the failing publish was accepted' >&2
    exit 1
fi
grep -q 'Could not publish' "$work/publish.log"
grep -q '^old artifact$' "$old/old.olean"
[ ! -e "$old/built.olean" ]

run 0 > "$work/success.log" 2>&1
[ ! -e "$old/old.olean" ]
grep -q '^replacement project$' "$old/lakefile.toml"
grep -q '^new artifact$' "$old/built.olean"
[ "$(wc -l < "$work/builds")" -eq 3 ]
echo 'ok: Lean install survives failed builds and renames and publishes a successful build'
