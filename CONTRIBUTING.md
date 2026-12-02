# Contributing to NoCompiler

Thank you for your interest in contributing to NoCompiler! We welcome bug reports, feature requests, research ideas, and pull requests.

## Areas of Contribution

- **Typed assembly:** Type systems for memory safety and functional equivalence verification.
- **Formal verification:** Machine semantics, soundness proofs, and proof automation in Lean 4.
- **Compiler targets:** Automatic generation of typed assembly from Rust, C/C++, and other programming languages.
- **Architecture support:** Additional instructions, ISA extensions, and architectures.
- **Binary optimization:** AI-driven machine-code optimization and performance evaluation.
- **Binary analysis:** Disassembly, decompilation, and related tooling.
- **Documentation and examples:** Tutorials, benchmarks, and real-world use cases.

## Development

Install Rust, Lean 4, and LLVM, then build the project:

```sh
git clone https://github.com/h5i-dev/NoCompiler.git
cd NoCompiler
cargo build --release
(cd lean && lake build)
```

## Pull Requests

Before submitting a pull request, run the relevant checks:

```sh
cargo fmt --all -- --check
cargo clippy --all-targets
cargo test
(cd lean && lake build)
```

Include tests for new features and bug fixes. Changes to verification logic must preserve soundness guarantees, and Lean proofs must not introduce `sorry` or additional axioms.

For substantial changes, we encourage opening an issue to discuss the design first.

AI-assisted contributions are welcome, provided that contributors review and validate their changes.

## License

All contributions are licensed under the [Apache License 2.0](LICENSE).
