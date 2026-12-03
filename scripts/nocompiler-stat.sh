#!/usr/bin/env bash
# Download counts of the GitHub release assets (binaries and Lean bundles).
# Requires: gh (authenticated), jq, column.
set -euo pipefail

REPO="h5i-dev/NoCompiler"
MIN_VER=""

usage() {
  echo "Usage: $0 [-s|--since <version>] [-r|--repo <owner/repo>]"
  echo "  -s, --since   Only count releases from this version on (e.g. v0.1.2 or 0.1.2)"
  echo "  -r, --repo    Target repository (default: h5i-dev/NoCompiler)"
  exit 1
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    -s|--since)
      MIN_VER="${2:-}"
      [[ -z "$MIN_VER" ]] && usage
      shift 2
      ;;
    -r|--repo)
      REPO="${2:-}"
      [[ -z "$REPO" ]] && usage
      shift 2
      ;;
    -h|--help)
      usage
      ;;
    *)
      echo "Unknown option: $1" >&2
      usage
      ;;
  esac
done

# Asset names look like:
#   nocompiler-0.1.2-x86_64-unknown-linux-musl.tar.gz
#   nocompiler-lean-0.1.2-linux-aarch64.tar.gz
# SHA256SUMS and its signature files are not counted.
DATA=$(gh api --paginate "repos/${REPO}/releases?per_page=100" | jq -s --arg min_ver "$MIN_VER" '
  def parse_ver(v):
    [v | ltrimstr("v") | split(".")[] | tonumber? // 0];

  def norm_os(t):
    if   t == "x86_64-unknown-linux-musl"  or t == "linux-x86_64"  then "linux-x64"
    elif t == "aarch64-unknown-linux-musl" or t == "linux-aarch64" then "linux-arm64"
    elif t == "aarch64-apple-darwin"       or t == "macos-aarch64" then "macos-arm64"
    elif t == "x86_64-apple-darwin"        or t == "macos-x86_64"  then "macos-x64"
    elif t == "x86_64-pc-windows-msvc"     or t == "windows-x86_64" then "win-x64"
    else t end;

  [
    .[][] | .tag_name as $ver |
    select(
      if $min_ver == "" then true
      else (parse_ver($ver) >= parse_ver($min_ver))
      end
    ) |
    .assets[] |
    select(.name | test("\\.(tar\\.gz|zip)$")) |
    (
      if (.name | test("^(?<b>.+?)-v?[0-9]+\\.[0-9]+\\.[0-9]+-(?<t>.+)\\.(tar\\.gz|zip)$")) then
        (.name | capture("^(?<b>.+?)-v?[0-9]+\\.[0-9]+\\.[0-9]+-(?<t>.+)\\.(tar\\.gz|zip)$")) |
        { bin: .b, os: norm_os(.t) }
      else
        { bin: "other", os: "other" }
      end
    ) as $parsed |
    { ver: $ver, bin: $parsed.bin, os: $parsed.os, dl: .download_count }
  ]
')

if [[ "$(echo "$DATA" | jq 'length')" == "0" ]]; then
  echo "No release archives found in ${REPO}${MIN_VER:+ since ${MIN_VER}}."
  exit 0
fi

FILTER_LABEL="${MIN_VER:+ (>= ${MIN_VER})}"

# Shared jq helpers: per-OS columns and per-binary columns.
JQ_DEFS='
  def sum_os($o): map(select(.os == $o).dl) | add // 0;
  def sum_bin($b): map(select(.bin == $b).dl) | add // 0;
  def total: map(.dl) | add // 0;
  def os_cols: [sum_os("linux-x64"), sum_os("linux-arm64"), sum_os("macos-arm64"), sum_os("macos-x64"), sum_os("win-x64")];
  def os_hdr: ["LINUX-X64", "LINUX-ARM64", "MACOS-ARM64", "MACOS-X64", "WIN-X64"];
  def bin_cols: [sum_bin("nocompiler"), sum_bin("nocompiler-lean")];
  def bin_hdr: ["nocompiler", "nocompiler-lean"];
  def rule(h): h | map(gsub("."; "-"));
  # Group while keeping first-seen order (releases come newest first).
  def ordered_groups(k):
    reduce .[] as $i ({keys: [], map: {}};
      ($i | k | tostring) as $key |
      (if (.keys | index([$key])) == null then .keys += [$key] else . end) |
      .map[$key] += [$i]
    ) | .keys[] as $key | .map[$key];
'

echo "======================================================================"
echo " 1. Total downloads by binary × OS${FILTER_LABEL}"
echo "======================================================================"
echo "$DATA" | jq -r "$JQ_DEFS"'
  (["BINARY"] + os_hdr + ["TOTAL"]) as $h |
  $h, rule($h),
  (group_by(.bin)[] | [.[0].bin] + os_cols + [total]),
  rule($h),
  (["TOTAL"] + os_cols + [total])
  | @tsv
' | column -t -s $'\t'

echo ""
echo "======================================================================"
echo " 2. Total downloads by version × binary${FILTER_LABEL}"
echo "======================================================================"
echo "$DATA" | jq -r "$JQ_DEFS"'
  (["VERSION"] + bin_hdr + ["TOTAL"]) as $h |
  $h, rule($h),
  (ordered_groups(.ver) | [.[0].ver] + bin_cols + [total]),
  rule($h),
  (["TOTAL"] + bin_cols + [total])
  | @tsv
' | column -t -s $'\t'

echo ""
echo "======================================================================"
echo " 3. Detailed breakdown (version × binary × OS)${FILTER_LABEL}"
echo "======================================================================"
echo "$DATA" | jq -r "$JQ_DEFS"'
  (["VERSION", "BINARY"] + os_hdr + ["SUBTOTAL"]) as $h |
  $h, rule($h),
  (ordered_groups(.ver + "\u0000" + .bin) | [.[0].ver, .[0].bin] + os_cols + [total])
  | @tsv
' | column -t -s $'\t'
