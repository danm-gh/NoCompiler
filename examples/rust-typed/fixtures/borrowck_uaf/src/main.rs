//! rustc accepts `borrowck_soundness_bug` although it reads freed heap memory:
//! https://github.com/rust-lang/rust/issues/160525 (borrowck does not treat a
//! moved `ConstantIndex` place as a possible alias of a later runtime `Index`).
//! NoCompiler checks the machine code instead, and rejects it. See README.md.

#![no_std]
#![no_main]

extern crate alloc;

use alloc::boxed::Box;
use core::alloc::{GlobalAlloc, Layout};

struct ProbeAllocator;

static mut STORAGE: [u64; 4] = [0; 4];

unsafe impl GlobalAlloc for ProbeAllocator {
    #[inline(never)]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if core::hint::black_box(layout.size()) <= 32 && layout.align() <= 8 {
            (&raw mut STORAGE).cast()
        } else {
            core::ptr::null_mut()
        }
    }

    #[inline(never)]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        core::hint::black_box((ptr, layout));
    }
}

// Fixture allocator used only under explicit external-contract assumptions.
#[global_allocator]
static ALLOCATOR: ProbeAllocator = ProbeAllocator;

/// Use after free: `row` (the only `Box`) is dropped inside the index
/// expression, then `**alias` reads through it. rustc accepts this.
#[unsafe(no_mangle)]
#[inline(never)]
pub fn borrowck_soundness_bug(value: i32) -> i32 {
    let mut arr = [[Box::new(value)]];
    let alias = &mut arr[0][{
        let [row] = arr;
        drop(row);
        0
    }];
    **alias
}

/// Control: the same shape without the move, so the `Box` is still live.
#[unsafe(no_mangle)]
#[inline(never)]
pub fn borrowck_control(value: i32) -> i32 {
    let mut arr = [[Box::new(value)]];
    let alias = &mut arr[0][{
        let [row] = &arr;
        let _ = row;
        0
    }];
    **alias
}

#[unsafe(no_mangle)]
extern "C" fn _start() -> ! {
    core::hint::black_box(borrowck_soundness_bug(core::hint::black_box(42)));
    core::hint::black_box(borrowck_control(core::hint::black_box(42)));
    loop {
        core::hint::spin_loop();
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}
