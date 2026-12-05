#!/usr/bin/env bash
# Build the NoCompiler demo film end to end:
#   fonts -> assets -> textures -> Blender (EEVEE) frames -> narration -> soundtrack -> MP4.
#
#   film/build.sh            # full build, ~1.5 hours on one A10G
#   film/build.sh --publish  # also copy the MP4 to media/demo/ and the poster to docs/demo/
#
# Needs: blender (5.x) on PATH and a Python with pillow, numpy, scipy,
# fonttools and imageio-ffmpeg (set PY to choose it), and a Python with
# kokoro==0.9.4 and soundfile for the narration (set TTS_PY; it defaults to PY).
set -euo pipefail
cd "$(dirname "$0")"
OUT=../out
PY=${PY:-python3}
TTS_PY=${TTS_PY:-$PY}
mkdir -p "$OUT/fonts"

# Brand fonts (OFL) from google/fonts at a pinned commit, each checked by SHA-256.
GF=https://raw.githubusercontent.com/google/fonts/4662aa00aa3cbe69de11428b65ead922c2ab9683
fetch_font() { # NAME PATH SHA256
  local dst="$OUT/fonts/$1"
  if [ ! -f "$dst" ] || ! echo "$3  $dst" | sha256sum -c --quiet - 2>/dev/null; then
    curl -fsSL -o "$dst" "$GF/$2"
    echo "$3  $dst" | sha256sum -c --quiet -
  fi
}
fetch_font Archivo-VF.ttf "ofl/archivo/Archivo%5Bwdth,wght%5D.ttf" 0e094a7d3c7c4c25cf1310c4b30014f1dae9332220b1c2c88f4fa996f0b05053
fetch_font IBMPlexMono-Regular.ttf ofl/ibmplexmono/IBMPlexMono-Regular.ttf 6a3412f058c7d8dfd9170c41e85ade48e5156ecb89356110ca57a0a27734af46
fetch_font IBMPlexMono-Medium.ttf ofl/ibmplexmono/IBMPlexMono-Medium.ttf a9b4c49bb299e05b5f6c481e7fb5e78943d2793249a0c8874ab574a2d1ea6755
fetch_font IBMPlexMono-SemiBold.ttf ofl/ibmplexmono/IBMPlexMono-SemiBold.ttf d3c38e55c78f5b0f28009fddba4834ec503278936a5986032424c9bd2d23aa46
# static instances of the variable Archivo for Pillow and Blender
"$PY" -c "
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont
import os
for n, w, wd in [('Archivo-Bold', 700, 100), ('Archivo-Medium', 500, 100), ('Archivo-ExtraBoldExp', 800, 112)]:
    p = os.path.join('$OUT/fonts', n + '.ttf')
    if not os.path.exists(p):
        f = TTFont('$OUT/fonts/Archivo-VF.ttf')
        instantiateVariableFont(f, {'wght': w, 'wdth': wd}, inplace=True)
        f.save(p)"

# Poly Haven textures and props (CC0); every URL and SHA-256 is pinned in assets.lock.json
"$PY" assets.py "$OUT"

"$PY" textures.py "$OUT"
# two processes keep the GPU busy while the other one syncs the scene
half=$("$PY" -c "from timeline import NFRAMES; print(NFRAMES // 2)")
total=$("$PY" -c "from timeline import NFRAMES; print(NFRAMES)")
blender -b --factory-startup -P scene.py -- "$OUT" --from 1 --to "$half" > "$OUT/render-a.log" 2>&1 &
blender -b --factory-startup -P scene.py -- "$OUT" --from $((half + 1)) --to "$total" > "$OUT/render-b.log" 2>&1 &
wait
"$TTS_PY" voice.py "$OUT"
"$PY" audio.py "$OUT"
"$PY" compose.py "$OUT"

if [ "${1:-}" = "--publish" ]; then
  mkdir -p ../../../media/demo
  cp "$OUT/nocompiler-demo.mp4" ../../../media/demo/nocompiler-demo.mp4
  "$PY" -c "
from PIL import Image
Image.open('$OUT/poster.png').convert('RGB').save('../poster.jpg', quality=88)"
fi
