//! Which instruction set an ARM image holds, which the bytes never say.
//!
//! A32 and T32 share one `e_machine`, so a loader that does not decide reads
//! every Thumb image as A32 and produces plausible nonsense from the first
//! halfword on. Two things decide it, and both are checked here against real
//! images: the low bit of a code address, which is what `bx` reads to switch,
//! and the CPU profile an `.ARM.attributes` section declares.

use std::path::{Path, PathBuf};

use nocompiler_core::Arch;
use nocompiler_format::LoadOptions;

fn build_dir() -> Option<PathBuf> {
    let d = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/build");
    d.is_dir().then(|| d.canonicalize().unwrap())
}

fn load(name: &str) -> Option<nocompiler_format::Object> {
    let data = std::fs::read(build_dir()?.join(name)).ok()?;
    nocompiler_format::load(&data, &LoadOptions::default()).ok()
}

/// A Thumb object's function symbols carry the Thumb bit, and that is what
/// says the image is Thumb.
#[test]
fn a_thumb_object_is_read_as_thumb() {
    for name in [
        "shapes.thumb.O0.o",
        "shapes.thumb.O1.o",
        "shapes.thumb.O2.o",
    ] {
        let Some(obj) = load(name) else {
            continue; // the corpus has not been built
        };
        assert_eq!(obj.arch, Arch::Thumb, "{name}");
        assert_eq!(
            obj.metadata.get("arm.mode").map(String::as_str),
            Some("thumb")
        );
    }
}

/// And an A32 object is not, which is the half that would pass by accident if
/// the answer were always Thumb.
#[test]
fn an_a32_object_is_read_as_a32() {
    for name in ["shapes.arm.O0.o", "shapes.arm.O1.o", "shapes.arm.O2.o"] {
        let Some(obj) = load(name) else {
            continue;
        };
        assert_eq!(obj.arch, Arch::Arm, "{name}");
        assert_eq!(
            obj.metadata.get("arm.mode").map(String::as_str),
            Some("a32")
        );
    }
}

/// The Thumb bit is not part of the address.
///
/// Leaving it on puts every function one byte past where it starts, and the
/// decode then runs from the wrong offset for the rest of the file.
#[test]
fn the_thumb_bit_is_not_part_of_a_symbol_address() {
    let Some(obj) = load("shapes.thumb.O1.o") else {
        return;
    };
    let functions: Vec<_> = obj
        .symbols
        .iter()
        .filter(|s| s.kind == nocompiler_format::SymbolKind::Function)
        .collect();
    assert!(!functions.is_empty(), "the fixture names no functions");
    for s in functions {
        assert_eq!(
            s.addr.get() & 1,
            0,
            "{} is at {:#x}, which is not an address",
            s.name,
            s.addr.get()
        );
    }
}

#[test]
fn cortex_m4_and_m7_elf_attributes_and_thumb_bits() {
    use std::process::Command;

    if Command::new("clang").arg("--version").output().is_err()
        || Command::new("ld.lld").arg("--version").output().is_err()
    {
        return;
    }

    let tmp = std::env::temp_dir().join(format!("nocompiler_m4m7_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&tmp);
    let src_int = tmp.join("int.c");
    std::fs::write(&src_int, "int add1(int x) { return x + 1; }\n").unwrap();
    let src_fp = tmp.join("fp.c");
    std::fs::write(
        &src_fp,
        "float fp_add(float a, float b) { return a + b; }\n",
    )
    .unwrap();

    for cpu in ["cortex-m4", "cortex-m7"] {
        let obj_path = tmp.join(format!("{cpu}.o"));
        let elf_path = tmp.join(format!("{cpu}.elf"));
        let st = Command::new("clang")
            .args([
                "--target=thumbv7em-none-eabi",
                &format!("-mcpu={cpu}"),
                "-mfloat-abi=soft",
                "-O1",
                "-ffreestanding",
                "-c",
            ])
            .arg(&src_int)
            .arg("-o")
            .arg(&obj_path)
            .status()
            .unwrap();
        assert!(st.success(), "clang failed for {cpu}");

        let st = Command::new("ld.lld")
            .args(["-e", "add1", "-Ttext=0x08000000"])
            .arg(&obj_path)
            .arg("-o")
            .arg(&elf_path)
            .status()
            .unwrap();
        assert!(st.success(), "ld.lld failed for {cpu}");

        let data = std::fs::read(&elf_path).unwrap();
        let obj = nocompiler_format::load(&data, &LoadOptions::default()).unwrap();
        assert_eq!(obj.arch, Arch::Thumb);
        assert_eq!(
            obj.metadata.get("arm.mode").map(String::as_str),
            Some("thumb")
        );
        assert_eq!(
            obj.metadata.get("arm.profile").map(String::as_str),
            Some("M")
        );
        assert_eq!(
            obj.metadata.get("arm.cpu_arch").map(String::as_str),
            Some("armv7e-m")
        );
        assert_eq!(obj.metadata.get("arm.cpu").map(String::as_str), Some(cpu));
        assert_eq!(
            obj.metadata.get("arm.thumb_isa").map(String::as_str),
            Some("2")
        );
        assert_eq!(
            obj.metadata.get("arm.arm_isa").map(String::as_str),
            Some("0")
        );
        assert_eq!(
            obj.metadata.get("arm.float_abi").map(String::as_str),
            Some("soft")
        );
        assert_eq!(obj.metadata.get("arm.fp_arch"), None);
        assert_eq!(obj.entry.unwrap().get() & 1, 0);
        let add1 = obj.symbols.iter().find(|s| s.name == "add1").unwrap();
        assert_eq!(add1.addr.get(), 0x0800_0000);
    }

    // Hard-float Cortex-M4F ELF must expose FP build attributes so integer profiles reject it.
    let obj_fp = tmp.join("m4f.o");
    let elf_fp = tmp.join("m4f.elf");
    let st = Command::new("clang")
        .args([
            "--target=thumbv7em-none-eabi",
            "-mcpu=cortex-m4",
            "-mfloat-abi=hard",
            "-mfpu=fpv4-sp-d16",
            "-O1",
            "-ffreestanding",
            "-c",
        ])
        .arg(&src_fp)
        .arg("-o")
        .arg(&obj_fp)
        .status()
        .unwrap();
    assert!(st.success());
    let st = Command::new("ld.lld")
        .args(["-e", "fp_add", "-Ttext=0x08000000"])
        .arg(&obj_fp)
        .arg("-o")
        .arg(&elf_fp)
        .status()
        .unwrap();
    assert!(st.success());
    let data = std::fs::read(&elf_fp).unwrap();
    let obj = nocompiler_format::load(&data, &LoadOptions::default()).unwrap();
    assert_eq!(
        obj.metadata.get("arm.float_abi").map(String::as_str),
        Some("hard")
    );
    assert!(obj.metadata.contains_key("arm.fp_arch"));

    let _ = std::fs::remove_dir_all(&tmp);
}
