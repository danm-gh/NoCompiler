#!/usr/bin/env sh
# Install nocompiler from a GitHub release: the binary, and the Lean project
# its proofs are checked against, already built.
#
#   curl -fsSL https://raw.githubusercontent.com/h5i-dev/NoCompiler/main/install.sh | sh
#
# Options go after `sh -s --` when piped:  ... | sh -s -- --help
set -eu

# Everything lives in main() and main is called on the last line, so a
# truncated `curl ... | sh` cannot execute a half-downloaded prefix.
main() {
  REPO="h5i-dev/NoCompiler"
  # elan's installer, pinned as in .github/workflows/ci.yaml.
  ELAN_INIT="https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh"

  want_bin=1
  want_lean=1
  build_lean=0
  want_elan=1
  for arg in "$@"; do
    case "$arg" in
      --no-lean) want_lean=0 ;;
      --lean-only) want_bin=0 ;;
      --build-lean) build_lean=1 ;;
      --no-elan) want_elan=0 ;;
      -h | --help)
        usage
        exit 0
        ;;
      *)
        echo "Unknown option: $arg" >&2
        echo "Try: install.sh --help" >&2
        exit 1
        ;;
    esac
  done
  if [ "$want_bin" = 0 ] && [ "$want_lean" = 0 ]; then
    echo "--lean-only and --no-lean leave nothing to install." >&2
    exit 1
  fi

  INSTALL_DIR="${NOCOMPILER_INSTALL_DIR:-$HOME/.local/bin}"
  # The same rule as nocompiler_typed::prove::default_lean_dir, which is how
  # the binary finds what this unpacks without being told.
  if [ -n "${NOCOMPILER_HOME:-}" ]; then
    DATA="$NOCOMPILER_HOME"
  elif [ -n "${XDG_DATA_HOME:-}" ]; then
    DATA="$XDG_DATA_HOME/nocompiler"
  else
    DATA="$HOME/.local/share/nocompiler"
  fi

  # -- the platform -----------------------------------------------------------
  case "$(uname -s)" in
    Linux) os="linux" ;;
    Darwin) os="macos" ;;
    *)
      echo "Unsupported OS: $(uname -s)" >&2
      echo "Windows: download the .zip from https://github.com/${REPO}/releases" >&2
      echo "and put nocompiler.exe on your PATH." >&2
      exit 1
      ;;
  esac
  case "$(uname -m)" in
    x86_64 | amd64) arch="x86_64" ;;
    arm64 | aarch64) arch="aarch64" ;;
    *)
      echo "Unsupported architecture: $(uname -m)" >&2
      exit 1
      ;;
  esac
  case "${os}-${arch}" in
    linux-x86_64) target="x86_64-unknown-linux-musl" ;;
    linux-aarch64) target="aarch64-unknown-linux-musl" ;;
    macos-x86_64) target="x86_64-apple-darwin" ;;
    macos-aarch64) target="aarch64-apple-darwin" ;;
  esac
  platform="${os}-${arch}"

  # -- which release ----------------------------------------------------------
  VERSION="${NOCOMPILER_VERSION:-}"
  if [ -z "$VERSION" ] && [ -z "${NOCOMPILER_BASE_URL:-}" ]; then
    VERSION="$(curl -fsSL "https://api.github.com/repos/${REPO}/releases/latest" |
      grep '"tag_name"' | sed 's/.*"tag_name": *"\([^"]*\)".*/\1/')" || true
  fi
  if [ -z "$VERSION" ]; then
    echo "Could not determine the latest version." >&2
    echo "Set NOCOMPILER_VERSION=vX.Y.Z (required with NOCOMPILER_BASE_URL), or check" >&2
    echo "that a release exists: https://github.com/${REPO}/releases" >&2
    exit 1
  fi
  BARE="${VERSION#v}"
  BASE="${NOCOMPILER_BASE_URL:-https://github.com/${REPO}/releases/download/${VERSION}}"

  TMP="$(mktemp -d)"
  lean_stage=""
  trap cleanup EXIT
  trap 'exit 1' HUP INT TERM

  # Not a substitute for the signature (SHA256SUMS.sig, checked with
  # `cosign verify-blob`; see the release notes), since the checksums come from
  # the same place as the archives. It catches a truncated or corrupted
  # download, and tampering with one archive alone.
  if [ "${NOCOMPILER_SKIP_CHECKSUM:-0}" = "1" ]; then
    echo "!  checksum verification skipped (NOCOMPILER_SKIP_CHECKSUM=1)" >&2
  elif ! curl -fsSL "${BASE}/SHA256SUMS" -o "${TMP}/SHA256SUMS"; then
    echo "Could not fetch ${BASE}/SHA256SUMS; refusing to install unverified." >&2
    echo "Re-run with NOCOMPILER_SKIP_CHECKSUM=1 to accept the risk." >&2
    exit 1
  fi

  echo "nocompiler ${VERSION} (${platform})"

  # -- the binary -------------------------------------------------------------
  if [ "$want_bin" = 1 ]; then
    archive="nocompiler-${BARE}-${target}.tar.gz"
    fetch "$archive" || {
      echo "Could not download ${BASE}/${archive}." >&2
      echo "The assets of each release are listed on https://github.com/${REPO}/releases" >&2
      exit 1
    }
    tar -xzf "${TMP}/${archive}" -C "$TMP" --no-same-owner
    bin="${TMP}/nocompiler-${BARE}-${target}/nocompiler"
    if [ ! -x "$bin" ]; then
      echo "The archive did not contain nocompiler where expected: ${bin}" >&2
      exit 1
    fi
    mkdir -p "$INSTALL_DIR" 2> /dev/null || true
    if [ ! -w "$INSTALL_DIR" ]; then
      echo "Cannot write to ${INSTALL_DIR}." >&2
      echo "Pick another directory: NOCOMPILER_INSTALL_DIR=/some/bin sh install.sh" >&2
      exit 1
    fi
    install -m 755 "$bin" "${INSTALL_DIR}/nocompiler"
    echo "✔  binary      ${INSTALL_DIR}/nocompiler"
  fi

  # -- the Lean project -------------------------------------------------------
  lean_dir="${DATA}/${BARE}/lean"
  lean_note=""
  if [ "$want_lean" = 1 ]; then
    bundle="nocompiler-lean-${BARE}-${platform}.tar.gz"
    # Stage beside the destination so publishing the built directory is a rename.
    mkdir -p "${DATA}/${BARE}"
    lean_stage="$(mktemp -d "${DATA}/${BARE}/.lean-install.XXXXXX")"
    if [ "$build_lean" = 0 ] && fetch "$bundle"; then
      tar -xzf "${TMP}/${bundle}" -C "${lean_stage}" --no-same-owner
    else
      # No prebuilt bundle for this platform (or --build-lean): the sources of
      # the tag, built below. GitHub generates this archive, so it is not in
      # SHA256SUMS; what is built from it is what the proofs then trust.
      [ "$build_lean" = 1 ] || echo "   no prebuilt Lean bundle for ${platform}; building it from source"
      if ! curl -fsSL "https://github.com/${REPO}/archive/refs/tags/${VERSION}.tar.gz" -o "${TMP}/src.tar.gz"; then
        echo "Could not download the sources of ${VERSION}." >&2
        exit 1
      fi
      mkdir -p "${TMP}/src"
      tar -xzf "${TMP}/src.tar.gz" -C "${TMP}/src" --no-same-owner
      mv "${TMP}"/src/*/lean "${lean_stage}/lean"
      build_lean=1
    fi
    if [ ! -f "${lean_stage}/lean/lakefile.toml" ]; then
      echo "The download held no Lean project (lean/lakefile.toml)." >&2
      exit 1
    fi
    # Lean itself: lake reads lean/lean-toolchain and elan fetches that version.
    if ! command -v lake > /dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
      PATH="$HOME/.elan/bin:$PATH"
    fi
    if ! command -v lake > /dev/null 2>&1 && [ "$want_elan" = 1 ]; then
      echo "   installing elan, the Lean toolchain manager, into ~/.elan"
      curl -fsSL "$ELAN_INIT" -o "${TMP}/elan-init.sh"
      sh "${TMP}/elan-init.sh" -y --default-toolchain none > /dev/null
      PATH="$HOME/.elan/bin:$PATH"
    fi
    if command -v lake > /dev/null 2>&1; then
      # `--no-build` succeeds only when every module is up to date, which is
      # what a prebuilt bundle should be; otherwise build it here.
      if [ "$build_lean" = 0 ] && (cd "$lean_stage/lean" && lake build NoCompiler --no-build > /dev/null 2>&1); then
        :
      else
        echo "   building the Lean project (a few minutes)"
        (cd "$lean_stage/lean" && lake build NoCompiler > "${TMP}/lake.log" 2>&1) || {
          tail -20 "${TMP}/lake.log" >&2
          echo "lake build failed. The existing Lean installation was kept." >&2
          exit 1
        }
      fi
    else
      if [ "$build_lean" = 1 ]; then
        echo "lake is required to build the Lean project from source." >&2
        exit 1
      fi
      lean_note="Install elan (https://github.com/leanprover/elan) for the Lean-backed commands."
    fi

    if [ -e "$lean_dir" ] || [ -L "$lean_dir" ]; then
      mv "$lean_dir" "$lean_stage/previous"
    fi
    if ! mv "$lean_stage/lean" "$lean_dir"; then
      echo "Could not publish the replacement Lean project." >&2
      exit 1
    fi
    if [ -z "$lean_note" ]; then
      echo "✔  Lean        ${lean_dir}"
    else
      echo "✔  Lean        ${lean_dir} (unpacked; Lean itself is not installed)"
    fi
  fi

  # -- what is left to the user -----------------------------------------------
  if [ "$want_bin" = 1 ]; then
    case ":${ORIG_PATH}:" in
      *":${INSTALL_DIR}:"*) ;;
      *) echo "!  ${INSTALL_DIR} is not on your PATH; add it." >&2 ;;
    esac
  fi
  if [ "$want_lean" = 1 ]; then
    if [ "$DATA" != "$HOME/.local/share/nocompiler" ] &&
      [ "$DATA" != "${XDG_DATA_HOME:-/nonexistent}/nocompiler" ]; then
      echo "!  export NOCOMPILER_HOME=\"${DATA}\" so nocompiler finds the Lean project." >&2
    fi
    if [ -x "$HOME/.elan/bin/lake" ]; then
      case ":${ORIG_PATH}:" in
        *":$HOME/.elan/bin:"*) ;;
        *) echo "!  add ~/.elan/bin to your PATH for Lean (elan's installer prints how)." >&2 ;;
      esac
    fi
    if [ -n "$lean_note" ]; then
      echo "!  ${lean_note}" >&2
    fi
    # `safe prove`, `equiv` and `verify` assemble the program with clang and
    # link it with ld.lld (crates/nocompiler-rel/src/prove.rs), for RISC-V.
    for tool in clang ld.lld; do
      if ! command -v "$tool" > /dev/null 2>&1; then
        echo "!  no ${tool} on PATH: the Lean-backed commands need clang and ld.lld (LLVM)." >&2
      fi
    done
  fi
  return 0
}

# A build failure leaves the installed directory in place. If the final rename
# fails or is interrupted after taking the backup, restore it before cleanup.
cleanup() {
  if [ -n "$lean_stage" ]; then
    if { [ -e "$lean_stage/previous" ] || [ -L "$lean_stage/previous" ]; } &&
      [ ! -e "$lean_dir" ] && [ ! -L "$lean_dir" ]; then
      if ! mv "$lean_stage/previous" "$lean_dir"; then
        echo "Could not restore Lean. The previous install is at $lean_stage/previous." >&2
        rm -rf "$TMP"
        return 1
      fi
    fi
    rm -rf "$lean_stage"
  fi
  rm -rf "$TMP"
}

# Download one release asset into $TMP and check it against SHA256SUMS.
# One file covers every archive, so the line for this one is matched on the
# whole name, exactly once: a prefix collision cannot verify the wrong file.
fetch() {
  curl -fsSL "${BASE}/$1" -o "${TMP}/$1" 2> /dev/null || return 1
  [ "${NOCOMPILER_SKIP_CHECKSUM:-0}" = "1" ] && return 0
  if command -v sha256sum > /dev/null 2>&1; then
    actual="$(sha256sum "${TMP}/$1" | cut -d' ' -f1)"
  elif command -v shasum > /dev/null 2>&1; then
    actual="$(shasum -a 256 "${TMP}/$1" | cut -d' ' -f1)"
  else
    echo "Neither sha256sum nor shasum found; cannot verify $1." >&2
    exit 1
  fi
  line="$(grep -E "^[0-9a-f]{64} [ *]$1\$" "${TMP}/SHA256SUMS" || true)"
  if [ "$(printf '%s' "$line" | grep -c .)" != "1" ]; then
    echo "SHA256SUMS does not name $1 exactly once." >&2
    exit 1
  fi
  expected="$(printf '%s' "$line" | cut -d' ' -f1)"
  if [ "$expected" != "$actual" ]; then
    echo "Checksum mismatch for $1" >&2
    echo "  expected: ${expected}" >&2
    echo "  actual:   ${actual}" >&2
    exit 1
  fi
}

usage() {
  cat << 'EOF'
Usage: install.sh [options]

Installs the nocompiler binary and the Lean project its proofs are checked
against (built already, for Linux x86_64/aarch64 and macOS arm64), and elan,
which fetches the Lean version the project pins.

Options:
  --no-lean      the binary only (safe check and the toolkit need nothing else)
  --lean-only    the Lean project only, e.g. after `cargo install nocompiler-cli`
  --build-lean   build the Lean project here instead of using the prebuilt one;
                 a proof then trusts no .olean file that this machine did not build
  --no-elan      do not install elan when Lean is missing

Environment:
  NOCOMPILER_INSTALL_DIR    where the binary goes (default ~/.local/bin)
  NOCOMPILER_HOME           where the Lean project goes, as <home>/<version>/lean
                            (default $XDG_DATA_HOME/nocompiler, else ~/.local/share/nocompiler)
  NOCOMPILER_VERSION        a tag to install instead of the latest
  NOCOMPILER_SKIP_CHECKSUM  1 to install without verifying
  NOCOMPILER_BASE_URL       where the release assets are, for a mirror
EOF
}

ORIG_PATH="$PATH"
main "$@"
