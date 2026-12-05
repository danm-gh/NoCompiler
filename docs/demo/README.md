# NoCompiler demo film: Not Only Compilers

A 66-second 3D film, rendered in Blender (EEVEE), with captions read
aloud by [Kokoro](https://github.com/hexgrad/kokoro). The story is in [SCRIPT.md](SCRIPT.md). The production method follows the
[h5i film](https://github.com/h5i-dev/h5i/tree/main/docs/demo/film): every shot,
caption and sound is driven from one timeline, and the whole build is
deterministic.

A workshop. The Compiler, an old craftsman robot in a leather apron (a name
tag pops up: Compiler, 1951 –), turns sheets of source code into machine-code
blocks and ships them alone, past an empty inspection bench. His blocks come
out dented and scratched. One of them, built from safe Rust, reads freed
memory. The Checker (NoCompiler, 2026 –) rises into the bench and stops the
block at `lw`. An AI agent darts in and rebuilds an `-O3` block at less than
half its size, and the bench proves the two equivalent. The camera finds the
Lean theorem engraved on the bench's base. At the end the Compiler and the
agent work side by side, every block passes the bench, and the word
`NoCompiler` opens into `Not Only Compilers`.

| Time | Shot | Caption |
| --- | --- | --- |
| 0:00–0:09 | `workshop`: the Compiler builds alone; the bench is dark; tags point out the source code and the machine code | Since 1951, compilers have turned our source code into machine code. / Nearly every program we run has passed through one. |
| 0:09–0:18 | `build_bug`: a Rust sheet, the block, `lw` pulses red | But compilers have bugs. / A compiler bug can break even a memory-safe language like Rust. |
| 0:18–0:28 | `gate_reject`: the Checker rises; the capability chip disappears at `dealloc`; red at `lw`; the screen shows `REJECTED` | Our NoCompiler checks memory safety on the machine code itself. / The memory-safety violation is rejected. |
| 0:28–0:38 | `optimize`: the agent scans the dented `-O3` block and builds a clean one less than half its size; the Compiler squints | Compilers also emit machine code that is not fully optimized. / AI agents can go beyond standard compiler optimization: / up to 2.6× faster machine code. |
| 0:38–0:47 | `gate_accept`: both blocks on the bench, `≡`, green | Our NoCompiler proves each rewrite equivalent to the original. |
| 0:47–0:53 | `lean`: a raking light across the engraved theorem | The checker itself is proved sound in Lean 4. |
| 0:53–1:00 | `together`: both builders; every block through the bench | Compiler, human, or AI agent: verify and optimize the machine code that runs. |
| 1:00–1:06 | `endcard`: NoCompiler → Not Only Compilers | Verify and Optimize Your Machine Code. / nocompiler.dev |

The action is authored on a 55-second "story" clock and stretched onto the
66-second film by `KNOTS` in `film/timeline.py`, so each caption gets time to
be read without re-authoring the motion.

## What is real and what is illustrated

`film/content.py` reads everything that appears as code from the repository at
build time.

- **The bug block** shows the three instructions the pinned nightly emits for
  `borrowck_soundness_bug`, as recorded in
  [`examples/rust-typed/fixtures/borrowck_uaf/README.md`](../../examples/rust-typed/fixtures/borrowck_uaf/README.md).
  The Rust sheet is that fixture's `src/main.rs`; its header names
  rust-lang/rust#160525.
- **The rejection** on the bench screen is the output recorded in the same
  README: `REJECTED …/annotated.s:193: [mem-bounds] no capability provably
  covers the 4-byte access at q2`. The film did not re-run it (the RV64 Rust
  frontend's toolchain is not part of the film build).
- **The `-O3` and AI blocks** are `examples/rel/tflm/rdpot_O3.s` (Clang 15
  `-O3`, 12 instructions) and `rdpot_widened.s` (written by `gpt-6.2-sol`,
  8 instructions). [examples/rel/tflm/README.md](../../examples/rel/tflm/README.md)
  models them at 7.04 and 5.03 cycles on the SiFive U74 (−29%).
- **The equivalence** on the bench screen is a real run, in
  `examples/rel/tflm`, with z3 as the solver:

  ```
  $ L=$(nocompiler equiv link rdpot_O3.s:rounding_divide_by_pot o3)
  $ R=$(nocompiler equiv link rdpot_widened.s:rounding_divide_by_pot ai)
  $ nocompiler equiv check --left $L --right $R --sext a0,a1 --range a1:0:31
  equal by the Rust checker (45 atoms, 54 values, 508.645971ms)
  ```

  The screen also names the Lean theorem `widened_equiv` in
  `examples/rel/tflm/rdpot_Proof.lean`, which states the same equivalence.
- **The engraving** is the statement of `Fn.check_sound` from
  `lean/NoCompiler/Typed/Sound/Main.lean`: a function that passes the checker
  meets its typed contract.
- **The everyday blocks** in shots 1 and 7 are other functions from
  `examples/rel` (`sum`, `alias_l`, `copysum_l`, `diamonds_l`, `sumalign_l`,
  `MultiplyByQuantizedMultiplier`), and the other sheets are C and Rust from
  `examples/`.

Illustrated: the characters and their name tags, the workshop, the dents
and scratches on the Compiler's blocks and the AI block's size (both stand
for how much each version leaves to be desired, not for a measurement), the
chip that stands for the heap capability, the scan lines, and the `›` markers and capability line in the
middle of the rejection screen (the checker prints only the final line).
The `<function>: checked` lines on the screen in shot 7 are in the checker's
output format but were not produced by a run.

The shot-4 caption, "up to 2.6× faster machine code", is the
benchmark's best result: `fix16_sadd` on the SiFive U74, 8.0 → 3.0 modeled
cycles (−62%, 2.67×; see the README and the
[blog post](../blog/ai-optimize-beyond-o3.md)). The cycles come from a model of
the core, not from a measurement. The blocks on screen
are the `RoundingDivideByPOT` pair, because its code is in `examples/rel/tflm`.

Changes from the script: the human hands at the start and end are left out
(the sheets come down a chute instead); the captions tell the broader story
(compilers since 1951, their bugs, their missed optimizations) instead of the
one rustc issue, whose number is on the Rust sheet's header.

## Building

`film/build.sh` runs the whole pipeline.

| Step | File | Output |
| --- | --- | --- |
| Timing | `film/timeline.py` | Shot times, captions, name tags and story beats, and the story-to-film time map, shared by every step |
| Choreography | `film/story.py` | When sheets land, when the hammer strikes, where each block is |
| Content | `film/content.py` | The code on blocks, sheets, the screen and the engraving, read from the repo |
| Assets | `film/assets.py` | `out/polyhaven/`: CC0 textures and props, every URL and SHA-256 pinned in `film/assets.lock.json` |
| Textures | `film/textures.py` | `out/tex/`: block faces, sheets, the theorem, and the bench screen per frame (Pillow) |
| Characters | `film/robots.py` | The Compiler, the AI agent and the Checker, posed by two-bone IK |
| 3D frames | `film/scene.py` | `out/frames/NNNN.png`. It builds the workshop and drives everything from `update(t)` |
| Narration | `film/voice.py` | `out/voice/`: each caption read by Kokoro-82M (voice `af_heart`), model pinned by revision and SHA-256 |
| Soundtrack | `film/audio.py` | `out/soundtrack.wav`: the score and every sound, synthesized, ducked under the narration |
| Finish | `film/compose.py` | `out/nocompiler-demo.mp4`: lens effects, bloom, grain, name tags (at the anchors scene.py writes to `out/anchors/`), captions, the end card, the audio |

```bash
PY=python3.12 TTS_PY=out/tts-venv/bin/python film/build.sh --publish   # ~3 h on one A10G; copies the MP4 to media/demo/
blender -b --factory-startup -P film/scene.py -- out --stills 15.3,42 --pct 50 --samples 16 --no-blur  # quick 3D stills
blender -b --factory-startup -P film/scene.py -- out --anchors                                          # only the name tags' anchors
python3 film/compose.py out --still 15.3,62                                                               # finished stills
python3 film/contact.py sheet.png out/stills/*.png                                                        # a contact sheet
```

You need Blender 5.x and a Python with `pillow numpy scipy fonttools
imageio-ffmpeg`; the narration needs `kokoro==0.9.4 soundfile` (and
PyTorch; the CPU build is enough), in the same Python or the one `TTS_PY`
names. The fonts are the site's, Archivo and IBM Plex Mono, fetched
from google/fonts at a pinned commit and checked by SHA-256; DejaVu Sans Mono
fills in the symbols Plex lacks (`∀`, `∃`, `≡`), and `NOC_FILM_SYMBOLS` points
elsewhere if it is not at the Fedora path. `out/` is git-ignored.

## Credits

Everything the film downloads is CC0 (public domain), OFL or Apache-2.0.

- Textures from [Poly Haven](https://polyhaven.com): `concrete_floor_worn_001`
  (floor), `factory_brick` (walls), `wood_table_001` (benches and crate),
  `metal_plate` (the inspection bench), `rusty_metal_02` (the Compiler's paint).
- Models from [Poly Haven](https://polyhaven.com): `metal_tool_chest`,
  `steel_frame_shelves_03`, `drill_press_01`, `Barrel_01`, `cardboard_box_01`,
  `caged_hanging_light`.
- Voice: [Kokoro-82M](https://huggingface.co/hexgrad/Kokoro-82M) (Apache-2.0),
  voice `af_heart`.
- Fonts: [Archivo](https://fonts.google.com/specimen/Archivo) and
  [IBM Plex Mono](https://fonts.google.com/specimen/IBM+Plex+Mono) (OFL).

The robots, the conveyor, the inspection bench, the blocks and the room are
built in `scene.py` and `robots.py`.
