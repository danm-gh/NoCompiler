# NoCompiler demo film: story script

About 66 seconds, with captions read aloud (Kokoro-82M). The production method follows the [h5i film](https://github.com/h5i-dev/h5i/tree/main/docs/demo/film): rendered in Blender, with shots and captions held in a `timeline.py`.

Status: produced. The film is built by [film/build.sh](film/build.sh); [README.md](README.md) lists what is real on screen and where the film departs from this script.

## Direction

- **The opening question:** Why do we rely only on compilers to build and optimize machine code? The answer is the name: Not Only Compilers.
- **The compiler is a character, and not a villain or a fool.** NoCompiler does not say compilers are unnecessary. It says we should not rely on them alone. The compiler is a skilled craftsman who translates the world's code by himself. He rarely makes a mistake, but nobody inspects his work. The problem is that he is alone, not that he is bad at the job.
- **Both pillars get equal weight.** The same inspection bench is used twice. The first time it stops the compiler's output (a use-after-free) in red. The second time it passes the AI agent's rewrite in green.
- **The pictures carry the metaphor and the captions state facts.** A viewer who reads only the captions should still learn what the tool does.
- **Metaphor and real artifacts share the frame.** The blocks show real assembly on their faces, and the bench's screen shows real CLI output.
- **The ending shows what the name means.** The word `NoCompiler` opens into `Not Only Compilers`. The compiler is no longer alone.

## Characters

| Role | Look | Character |
|---|---|---|
| Compiler | An old craftsman robot at a workbench | Quiet and precise. Everyone trusts him, and he carries all the work alone |
| AI agent | A small, quick, new robot | Fast and bold. Nobody trusts it yet |
| Checker (NoCompiler) | An inspector at the inspection bench. A Lean theorem is engraved on the bench's base | Does not look at who built a block, only at the machine code |

Robots can be built from rigid parts, so they cost less to make than the human meshes in the h5i film. The human engineer appears only as hands passing source code in, at the start and the end.

## Timeline

| # | Seconds | Shot | Picture | Caption |
|---|---|---|---|---|
| 1 | 0–8 | `workshop` | A workshop. Sheets of source code arrive without pause. The Compiler assembles them into machine-code blocks and ships them, alone. The inspection bench is empty. | Compilers build and optimize nearly all machine code. / Why rely only on compilers? |
| 2 | 8–15 | `build_bug` | A sheet of safe Rust arrives. The Compiler builds it quickly but places an `lw` after the `dealloc`. He ships it without noticing, and the block pulses red. | Compilers have soundness bugs. rustc compiles this safe Rust into a use-after-free. (rust-lang/rust#160525) |
| 3 | 15–23 | `gate_reject` | The Checker takes its place at the bench. The same block goes through: the capability tag disappears at `dealloc`, and the bench stops red at `lw`. The real `REJECTED` output is shown. The Compiler turns around and rebuilds the block. | NoCompiler verifies memory safety on the machine code itself. / The memory-safety violation is rejected. |
| 4 | 23–30 | `optimize` | The AI agent darts in, looks at the Compiler's `-O3` block and rebuilds it shorter. The Compiler watches with suspicion. | AI agents can go beyond standard compiler optimization: up to 2.6× faster machine code. |
| 5 | 30–38 | `gate_accept` | The original block and the new block go onto the bench side by side. They merge at `≡` and pass in green. | Our NoCompiler proves each rewrite equivalent to the original. |
| 6 | 38–44 | `lean` | The camera moves in on the base of the bench, where a Lean theorem is engraved. | The checker's soundness is proved in Lean 4. |
| 7 | 44–50 | `together` | A wide shot. The Compiler and the AI agent work side by side, and every block passes the bench before it ships. | Compiler, human, or AI agent: verify and optimize the machine code that runs. |
| 8 | 50–55 | `endcard` | The word `NoCompiler` opens into `Not Only Compilers`. | Verify and Optimize Your Machine Code. / nocompiler.dev |

Directing notes:

- In shot 3 the Compiler rebuilds the block himself. The Checker does not scold him. The point is that he could fix it because someone inspected it.
- In shot 4 the Compiler's suspicious look stands for the viewer's question: can an AI's rewrite be trusted? The captions do not ask it. Shot 5 gives only the answer.

## Real artifacts on screen

- **Shots 2–3:** `examples/rust-typed/fixtures/borrowck_uaf`. The instructions are `sw s0, 0(a0)`, then `call …dealloc`, then `lw a0, 0(s1)`. The output is `borrowck_soundness_bug: REJECTED …: [mem-bounds] no capability provably covers the 4-byte access at q2`.
- **Shots 4–5:** `examples/rel/tflm/rdpot_O3.s` and `rdpot_widened.s` (TFLM `RoundingDivideByPOT`, Clang 15 `-O3` against `gpt-6.2-sol`'s rewrite, 12 → 8 instructions). The best-case `fix16_sadd` pair is not in the repository.
- **Shot 6:** the statement of `Fn.check_sound` (`lean/NoCompiler/Typed/Sound/Main.lean`).

## Open questions

- The caption of shot 2 carries a lot. Can it be read in 7 seconds? If not, move the issue number out of the caption and show it small beside the block.
- The speedup caption says "2.6× faster": 8.0 → 3.0 modeled cycles is 62% fewer cycles, which is 2.67× faster, not "62% faster".
- Which function shots 4–5 show.
- The design of the three characters (silhouette and color).
- How much of the h5i film's room and assets to reuse.

## Ideas considered and dropped

- **A programmer writes a bug.** The viewer concludes "be more careful", and the need for NoCompiler does not come across.
- **Memory safety as the main story with optimization as a 10-second extra.** The optimization pillar disappears.
- **The compiler as "the one door" all code passes through.** A character carries more feeling and gives the ending (he is no longer alone).
- **The AI agent as the lead.** The strongest real example, safe Rust that becomes a use-after-free, turns into a side story.
- **Metaphorical captions** such as "All the world's code passes through one pair of hands." They blur the technical claims.
