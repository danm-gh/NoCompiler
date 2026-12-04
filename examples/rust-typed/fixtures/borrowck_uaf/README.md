# A use after free that rustc accepts

rustc issue [rust-lang/rust#160525](https://github.com/rust-lang/rust/issues/160525) ("ConstantIndex and Index not flagged as potential aliases", `I-unsound`, open as of 2026-12-04) is a borrow-checker soundness bug. rustc accepts the following function, which reads a freed `Box`:

```rust
pub fn borrowck_soundness_bug(value: i32) -> i32 {
    let mut arr = [[Box::new(value)]];
    let alias = &mut arr[0][{
        let [row] = arr;
        drop(row);
        0
    }];
    **alias
}
```

The function is safe Rust: it has no `unsafe` block and is not an `unsafe fn`. (The `#[unsafe(no_mangle)]` attribute in [src/main.rs](src/main.rs) is required by edition 2024 for `no_mangle` itself and does not make the body unsafe.) Safe code must not cause undefined behavior, so rustc should reject this function.

The index block moves `arr` into `row` and drops it, which frees the box. Then `**alias` reads through the freed box. With a constant index, rustc reports the error:

```rust
let [row] = arr;
drop(row);
let alias = &mut arr[0][0]; // error[E0382]: use of partially moved value: `arr`
```

With the runtime index `{ ...; 0 }`, the borrow checker does not see that the moved place `arr[0]` (a `ConstantIndex`) can be the same element as `arr[0][i]` (an `Index`), so it accepts the code.

The pinned nightly (`nightly-2026-09-17`) compiles it to:

```asm
sw    s0, 0(a0)       # Box::new(value)
call  ...dealloc      # drop(row)
lw    a0, 0(s1)       # **alias: reads the freed allocation
```

## NoCompiler rejects it

NoCompiler does not trust rustc's borrow checker. It checks the linked machine code, so it rejects the read:

```sh
nocompiler compile \
    --manifest-path examples/rust-typed/fixtures/borrowck_uaf/Cargo.toml \
    --bin borrowck_uaf \
    --function borrowck_soundness_bug \
    --function borrowck_control \
    -o /tmp/borrowck_uaf
```

```
borrowck_control: checked (5 queries, ...)
borrowck_soundness_bug: REJECTED .../annotated.s:193: [mem-bounds] no capability provably covers the 4-byte access at q2
```

The `dealloc` call consumes the heap capability for the box, so no capability covers the following `lw`.

`borrowck_control` is a control case. It has the same shape but borrows the array instead of moving it, so the box is still live:

```rust
pub fn borrowck_control(value: i32) -> i32 {
    let mut arr = [[Box::new(value)]];
    let alias = &mut arr[0][{
        let [row] = &arr;
        let _ = row;
        0
    }];
    **alias
}
```

This function is checked, which shows that the rejection is caused by the use after free, not by an unsupported feature.

## With `--prove`

Add `--prove` to the command above to also request a Lean kernel proof (this needs the Lean project built, see [../../README.md](../../README.md)):

```
borrowck_control: checked (5 queries, ...)
borrowck_soundness_bug: REJECTED .../annotated.s:193: [mem-bounds] no capability provably covers the 4-byte access at q2
prove: prog_meets_rel (axioms: propext, Classical.choice, Quot.sound)
```

`borrowck_soundness_bug` is correctly rejected, and `borrowck_control` is proved in Lean.

The issue's original version calls `println!` and needs `std`. This fixture is the same code as a `no_std` function for the RV64 Rust frontend, with the probe allocator from [`global_alloc_probe`](../global_alloc_probe).
