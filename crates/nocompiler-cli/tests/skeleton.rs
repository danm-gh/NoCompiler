//! `nocompiler typed skeleton | annotate | verify-text` on small objects of both instruction
//! sets, compiled here by clang (the tests print SKIPPED without it), and the negative cases:
//! an edited instruction, a wrong relocation, a wrong encoding comment, a line that is
//! neither skeleton nor annotation, a label the skeleton lacks. The musl corpora are checked by
//! benchmarks/memory-safety/musl-rv64/verify.sh and benchmarks/memory-safety/musl-a64/verify.sh.
use std::path::PathBuf;
use std::process::{Command, Output};

const SOURCE: &str = r#"
static const unsigned char table[8] = {3, 1, 4, 1, 5, 9, 2, 6};
static unsigned long counter;
unsigned long helper(unsigned long);
unsigned long f(const unsigned long *p, unsigned long n) {
    unsigned long s = 0;
    for (unsigned long i = 0; i < n; i++)
        s += p[i] * table[i & 7];
    counter += s;
    return helper(s) + counter;
}
"#;

fn have_clang() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn nc(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(args)
        .output()
        .unwrap()
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

struct Case {
    dir: PathBuf,
    comment: &'static str,
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl Case {
    fn path(&self, name: &str) -> String {
        self.dir.join(name).to_str().unwrap().to_owned()
    }
    fn obj(&self) -> String {
        self.path("f.o")
    }
    /// Write `text` to `name` and run verify-text on it.
    fn verify(&self, name: &str, text: &str, extra: &[&str]) -> Output {
        std::fs::write(self.dir.join(name), text).unwrap();
        let file = self.path(name);
        let obj = self.obj();
        let mut args = vec!["typed", "verify-text", file.as_str(), obj.as_str()];
        args.extend(extra);
        nc(&args)
    }
}

fn compile(isa: &str, tag: &str) -> Option<Case> {
    if !have_clang() {
        eprintln!("SKIPPED: no clang");
        return None;
    }
    let dir = std::env::temp_dir().join(format!(
        "nocompiler-skeleton-{isa}-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("f.c"), SOURCE).unwrap();
    let flags: &[&str] = match isa {
        "riscv64" => &[
            "--target=riscv64-linux-musl",
            "-march=rv64im_zba_zbb",
            "-mabi=lp64",
            "-mno-relax",
            "-mcmodel=medany",
            "-msmall-data-limit=0",
        ],
        _ => &["--target=aarch64-linux-musl", "-mgeneral-regs-only"],
    };
    let out = Command::new("clang")
        .args(flags)
        .args(["-O2", "-ffreestanding", "-fno-pic", "-fno-jump-tables"])
        .args(["-ffunction-sections", "-fdata-sections", "-c"])
        .arg(dir.join("f.c"))
        .arg("-o")
        .arg(dir.join("f.o"))
        .output()
        .unwrap();
    if !out.status.success() {
        eprintln!("SKIPPED: clang cannot build for {isa}: {}", text(&out));
        return None;
    }
    Some(Case {
        dir,
        comment: if isa == "riscv64" { "#" } else { "//" },
    })
}

fn skeleton(c: &Case) -> String {
    let obj = c.obj();
    let out = nc(&["typed", "skeleton", &obj, "--function", "f"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn image_proof_exports_fixed_width_linked_ranges() {
    if !Command::new("ld.lld")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        eprintln!("SKIPPED: no ld.lld");
        return;
    }
    for isa in ["riscv64", "aarch64"] {
        let Some(c) = compile(isa, "image-proof") else {
            continue;
        };
        let obj = c.obj();
        let elf = c.path("f.elf");
        let link = Command::new("ld.lld")
            .args([
                "--no-relax",
                "--unresolved-symbols=ignore-all",
                "-Ttext=0x1000",
                "-e",
                "f",
                "-o",
                &elf,
                &obj,
            ])
            .output()
            .unwrap();
        assert!(link.status.success(), "{}", text(&link));
        let out = nc(&[
            "typed",
            "image-proof",
            &elf,
            "--start",
            "0x1000",
            "--end",
            "0x1004",
            "--namespace",
            "RangeCheck",
        ]);
        assert!(out.status.success(), "{}", text(&out));
        let module = String::from_utf8(out.stdout).unwrap();
        assert!(module.contains("namespace «RangeCheck»"));
        assert!(module.contains("def domain : Dom := [(0x1000#64, 4)]"));
        assert!(module.contains("theorem bound_0"));
        assert!(module.contains("theorem step_0"));
        assert!(!module.contains("theorem step_1"));
        assert!(module.contains("def dom : Dom := [(0x1000#64, 4)]"));
        assert!(module.contains("theorem slice"));
        let composed = nc(&[
            "typed",
            "image-proof",
            &elf,
            "--start",
            "0x1000",
            "--end",
            "0x1008",
        ]);
        assert!(composed.status.success(), "{}", text(&composed));
        let module = text(&composed);
        assert!(module.contains("access_1004"));
        assert!(module.contains("theorem path "));
        for (input, start, end) in [
            (&obj, "0x1000", "0x1004"),
            (&elf, "0x1001", "0x1004"),
            (&elf, "0x0", "0x4"),
        ] {
            let invalid = nc(&[
                "typed",
                "image-proof",
                input,
                "--start",
                start,
                "--end",
                end,
            ]);
            assert_eq!(invalid.status.code(), Some(3), "{}", text(&invalid));
        }
    }
}

#[test]
fn image_proof_exports_mixed_width_rv64_ranges() {
    if !have_clang()
        || !Command::new("ld.lld")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    {
        eprintln!("SKIPPED: clang and ld.lld are required");
        return;
    }
    let dir = std::env::temp_dir().join(format!(
        "nocompiler-image-proof-mixed-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let case = Case { dir, comment: "#" };
    let asm = case.path("mixed.s");
    let obj = case.path("mixed.o");
    let elf = case.path("mixed.elf");
    std::fs::write(
        &asm,
        ".text\n.global f\nf:\n.2byte 0x7179\n.4byte 0x00813407\n.2byte 0x8082\n",
    )
    .unwrap();
    let assemble = Command::new("clang")
        .args(["--target=riscv64-linux-musl", "-march=rv64imafdc", "-c"])
        .arg(&asm)
        .arg("-o")
        .arg(&obj)
        .output()
        .unwrap();
    assert!(assemble.status.success(), "{}", text(&assemble));
    let link = Command::new("ld.lld")
        .args(["--no-relax", "-Ttext=0x1000", "-e", "f", "-o"])
        .arg(&elf)
        .arg(&obj)
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", text(&link));
    let out = nc(&[
        "typed",
        "image-proof",
        &elf,
        "--start",
        "0x1000",
        "--end",
        "0x1008",
    ]);
    assert!(out.status.success(), "{}", text(&out));
    let module = text(&out);
    assert!(module.contains("def domain : Dom := [(0x1000#64, 8)]"));
    assert!(module.contains("(.compressed, 0x7179#32)"));
    assert!(module.contains("(.ordinary, 0x813407#32)"));
    assert!(module.contains("access_1002"));
    assert!(module.contains("access_1006"));
    let truncated = nc(&[
        "typed",
        "image-proof",
        &elf,
        "--start",
        "0x1000",
        "--end",
        "0x1004",
    ]);
    assert_eq!(truncated.status.code(), Some(3));
    assert!(text(&truncated).contains("truncated instruction at 0x1002"));
}

/// The instruction line whose comment is the first one containing `needle` in its text.
fn line_with<'a>(skel: &'a str, needle: &str) -> &'a str {
    skel.lines()
        .find(|l| {
            l.starts_with('\t')
                && l.contains(needle)
                && !l.contains(".section")
                && (needle.contains("helper") || !(l.contains(":lo12:") || l.contains("%pcrel")))
        })
        .unwrap_or_else(|| panic!("no line with {needle} in\n{skel}"))
}

fn round_trip(isa: &str) {
    let Some(c) = compile(isa, "round") else {
        return;
    };
    let skel = skeleton(&c);
    // ties to the binary, symbols, labels and the copied data
    assert!(skel.contains(&format!("{} 0: ", c.comment)), "{skel}");
    assert!(skel.contains("helper"), "{skel}");
    assert!(skel.contains("table") || skel.contains(".rodata"), "{skel}");
    let out = c.verify("skel.s", &skel, &["--function", "f"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert!(
        text(&out).contains("f: text matches the object"),
        "{}",
        text(&out)
    );
    let result = c.verify("skel.s", &skel, &["--json"]);
    assert_eq!(result.status.code(), Some(0));
    let json: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(json["status"], "matches");
    assert_eq!(json["target"], isa);
    assert!(json["differences"].as_array().unwrap().is_empty());
    // -o and the default --function (the first .globl)
    let (obj, s2) = (c.obj(), c.path("skel2.s"));
    assert_eq!(
        nc(&["typed", "skeleton", &obj, "--function", "f", "-o", &s2])
            .status
            .code(),
        Some(0)
    );
    assert_eq!(std::fs::read_to_string(&s2).unwrap(), skel);
    assert_eq!(c.verify("skel2.s", &skel, &[]).status.code(), Some(0));
    // A valid target flag paired with a different object machine is invalid input.
    let other = if isa == "riscv64" {
        "aarch64"
    } else {
        "riscv64"
    };
    let out = nc(&[
        "typed",
        "skeleton",
        &obj,
        "--function",
        "f",
        "--target",
        other,
    ]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
    // annotate: header and a block after the function's label
    let spec = "# header comment\n#: fn f [p, n]\n\n[at f]\n#: a note\n";
    std::fs::write(c.dir.join("f.ann"), spec).unwrap();
    let (sk, ann, annotated) = (c.path("skel.s"), c.path("f.ann"), c.path("f.s"));
    let out = nc(&["typed", "annotate", &sk, &ann, "-o", &annotated]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    let a = std::fs::read_to_string(&annotated).unwrap();
    assert!(
        a.starts_with("# header comment\n#: fn f [p, n]\n\t.section"),
        "{a}"
    );
    assert!(a.contains("\nf:\n\t#: a note\n"), "{a}");
    let out = c.verify("f.s", &a, &["--ann", &ann]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert_eq!(c.verify("f.s", &a, &[]).status.code(), Some(0));
    // the file differs from the spec's result
    let out = c.verify(
        "f.s",
        &a.replace("#: a note", "#: another note"),
        &["--ann", &ann],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("[text-skeleton]"), "{}", text(&out));
    // a label the skeleton lacks
    std::fs::write(c.dir.join("bad.ann"), "[at .Lnowhere]\n#: x\n").unwrap();
    let bad = c.path("bad.ann");
    let out = nc(&["typed", "annotate", &sk, &bad]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
    assert!(
        text(&out).contains("bad.ann:1: [spec] label .Lnowhere is not in the skeleton"),
        "{}",
        text(&out)
    );
}

#[test]
fn riscv64_round_trip_and_annotate() {
    round_trip("riscv64");
}

#[test]
fn aarch64_round_trip_and_annotate() {
    round_trip("aarch64");
}

fn negatives(isa: &str, edit_from: &str, edit_to: &str, call: &str) {
    let Some(c) = compile(isa, "neg") else { return };
    let skel = skeleton(&c);
    let check = |name: &str, text_: String, rule: &str| {
        let out = c.verify(name, &text_, &[]);
        assert_eq!(out.status.code(), Some(1), "{name}: {}", text(&out));
        let t = text(&out);
        assert!(t.contains(&format!("[{rule}]")), "{name}: {t}");
        assert!(t.contains("f: TEXT DIFFERS"), "{name}: {t}");
    };
    // an edited instruction: the bytes differ (and the line is no longer the skeleton's)
    let line = line_with(&skel, edit_from);
    let edited = skel.replacen(line, &line.replacen(edit_from, edit_to, 1), 1);
    check("edited.s", edited.clone(), "text-bytes");
    check("edited.s", edited.clone(), "text-skeleton");
    let result = c.verify("edited.s", &edited, &["--json"]);
    assert_eq!(result.status.code(), Some(1));
    let json: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(json["status"], "differs");
    assert!(
        json["differences"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["rule"] == "text-bytes")
    );
    let oversized = skel.replacen(
        &format!("{} 0: ", c.comment),
        &format!("{} ffffffffffffffff: ", c.comment),
        1,
    );
    assert_eq!(
        c.verify("oversized.s", &oversized, &["--json"])
            .status
            .code(),
        Some(1)
    );
    // a call to another symbol: a wrong relocation
    let line = line_with(&skel, call);
    let wrong = skel.replacen(line, &line.replacen("helper", "other", 1), 1);
    check("reloc.s", wrong, "text-reloc");
    // an encoding comment that is not the object's word
    let line = line_with(&skel, &format!("{} 0: ", c.comment));
    let (head, word) = line.rsplit_once(' ').unwrap();
    let flipped = format!(
        "{head} {}",
        if word == "00000000" {
            "ffffffff"
        } else {
            "00000000"
        }
    );
    check(
        "comment.s",
        skel.replacen(line, &flipped, 1),
        "text-encoding",
    );
    // a line that is neither the skeleton's nor an annotation
    check(
        "extra.s",
        skel.replacen("f:\n", "f:\n\t.p2align 2\n", 1),
        "text-skeleton",
    );
    // a missing label: the file does not assemble
    let label = skel
        .lines()
        .find(|l| l.starts_with(".L") && l.ends_with(':') && !l.starts_with(".Lpcrel"))
        .expect("a branch label");
    check(
        "label.s",
        skel.replacen(&format!("{label}\n"), "", 1),
        "text-assemble",
    );
}

#[test]
fn riscv64_pcrel_relocations_keep_their_own_high_anchor() {
    if !have_clang() {
        eprintln!("SKIPPED: no clang");
        return;
    }
    let c = Case {
        dir: std::env::temp_dir().join(format!("nocompiler-pcrel-{}", std::process::id())),
        comment: "#",
    };
    std::fs::create_dir_all(&c.dir).unwrap();
    let source = c.path("f.s");
    // The first load uses the first AUIPC despite the intervening AUIPC.
    // The original function begins four bytes into its section.
    let input = r#"
.text
.Lbase:
nop
.globl f
.type f,@function
f:
.Lfirst:
    auipc a0, %pcrel_hi(data + 8)
.Lsecond:
    auipc a1, %pcrel_hi(data)
    .reloc ., R_RISCV_PCREL_LO12_I, .Lbase+4
    ld a0, 0(a0)
    sd a0, %pcrel_lo(.Lsecond)(a1)
    ret
.size f, .-f
.section .data,"aw",@progbits
.p2align 3
.globl data
data:
    .quad 1, 2
"#;
    let build = |input: &str| {
        std::fs::write(&source, input).unwrap();
        let built = Command::new("clang")
            .args([
                "--target=riscv64-linux-musl",
                "-march=rv64im",
                "-mno-relax",
                "-c",
                &source,
                "-o",
                &c.obj(),
            ])
            .output()
            .unwrap();
        assert!(built.status.success(), "{}", text(&built));
    };
    build(input);

    let skel = skeleton(&c);
    assert!(skel.contains("%pcrel_lo(.Lpcrel_0)(a0)"));
    assert!(skel.contains("%pcrel_lo(.Lpcrel_4)(a1)"));
    let verified = c.verify("correct.s", &skel, &[]);
    assert_eq!(verified.status.code(), Some(0), "{}", text(&verified));

    // The placeholder instruction bytes stay identical after this edit.
    // The relocation check must independently diagnose the wrong anchor.
    let wrong = skel.replace("%pcrel_lo(.Lpcrel_0)(a0)", "%pcrel_lo(.Lpcrel_4)(a0)");
    let checked = c.verify("wrong.s", &wrong, &[]);
    assert_eq!(checked.status.code(), Some(1), "{}", text(&checked));
    let findings = text(&checked);
    assert!(!findings.contains("[text-bytes]"), "{findings}");
    assert!(
        findings.lines().any(|l| l.contains("[text-reloc]")
            && l.contains("function+0x4")
            && l.contains("function+0x0")),
        "{findings}"
    );
    for (anchor, reason) in [
        ("data", "does not refer to the function's section"),
        (
            ".Lbase+12",
            "does not identify a unique PCREL_HI20 relocation",
        ),
    ] {
        build(&input.replace(".Lbase+4", anchor));
        let out = nc(&["typed", "skeleton", &c.obj(), "--function", "f"]);
        assert_eq!(out.status.code(), Some(3), "{}", text(&out));
        assert!(text(&out).contains(reason), "{}", text(&out));
    }
}

#[test]
fn riscv64_negatives() {
    negatives("riscv64", "addi\t", "xori\t", "call\thelper");
}

#[test]
fn aarch64_negatives() {
    negatives("aarch64", "add\t", "sub\t", "\tbl\thelper");
}

#[test]
fn bad_inputs_exit_3() {
    let dir = std::env::temp_dir().join(format!("nocompiler-skeleton-bad-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let not_elf = dir.join("x.o");
    std::fs::write(&not_elf, "not an object").unwrap();
    let p = not_elf.to_str().unwrap();
    let out = nc(&["typed", "skeleton", p, "--function", "f"]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
    assert!(text(&out).contains("not an ELF file"));
    let out = nc(&["typed", "skeleton", "/nonexistent.o", "--function", "f"]);
    assert_eq!(out.status.code(), Some(3));
    let out = nc(&["typed", "skeleton", p]);
    assert_eq!(out.status.code(), Some(2), "{}", text(&out));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn missing_symbol_is_bad_input() {
    let Some(c) = compile("riscv64", "missing") else {
        return;
    };
    let obj = c.obj();
    let out = nc(&["typed", "skeleton", &obj, "--function", "nosuch"]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
    assert!(
        text(&out).contains("no defined symbol `nosuch`"),
        "{}",
        text(&out)
    );
}

/// Thumb-2 ranges of the committed Cortex-M4/M7 ELFs (`fixtures/armv7em`): mixed 16/32-bit
/// instructions split as the Lean fetch splits them, and refused ranges.
#[test]
fn image_proof_exports_armv7em_thumb_ranges() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/armv7em");
    for cpu in ["cortex-m4", "cortex-m7"] {
        let elf = dir.join(format!("kernels-{cpu}.elf"));
        let elf = elf.to_str().unwrap();
        // copy_pair: ldrd (32), strd (32), bx lr (16).
        let out = nc(&[
            "typed",
            "image-proof",
            elf,
            "--start",
            "0x800000c",
            "--end",
            "0x8000016",
            "--namespace",
            "CopyPair",
        ]);
        assert!(out.status.success(), "{}", text(&out));
        let module = String::from_utf8(out.stdout).unwrap();
        assert!(
            module.contains(&format!("cpu {cpu}, arch armv7e-m")),
            "{module}"
        );
        assert!(
            module.contains("def raw_0 : RawInstr := .wide hw_0 hw_1"),
            "{module}"
        );
        assert!(
            module.contains("def raw_1 : RawInstr := .wide hw_2 hw_3"),
            "{module}"
        );
        assert!(
            module.contains("def raw_2 : RawInstr := .narrow hw_4"),
            "{module}"
        );
        assert!(module.contains("theorem step_2 "), "{module}");
        assert!(!module.contains("step_3"), "{module}");
        let suffix = nc(&[
            "typed",
            "image-proof",
            elf,
            "--start",
            "0x8000010",
            "--end",
            "0x8000016",
        ]);
        assert!(suffix.status.success(), "{}", text(&suffix));
        // Semantic negative: starting at the second halfword of ldrd.
        let middle = nc(&[
            "typed",
            "image-proof",
            elf,
            "--start",
            "0x800000e",
            "--end",
            "0x8000016",
        ]);
        assert_eq!(middle.status.code(), Some(3), "{}", text(&middle));
        assert!(
            text(&middle).contains("range start is in the middle of a 32-bit Thumb instruction"),
            "{}",
            text(&middle)
        );
        for (start, end, why) in [
            ("0x800000d", "0x8000016", "odd start (Thumb bit set)"),
            ("0x800000c", "0x800000e", "32-bit ldrd cut by the range end"),
            ("0x800000c", "0x800000c", "empty range"),
            (
                "0x7fffffe",
                "0x8000002",
                "range outside the executable section",
            ),
        ] {
            let out = nc(&[
                "typed",
                "image-proof",
                elf,
                "--start",
                start,
                "--end",
                end,
                "--namespace",
                "Bad",
            ]);
            assert_eq!(out.status.code(), Some(3), "{why}: {}", text(&out));
        }
    }
}

/// The Thumb path accepts only linked executables: the same committed ELF with `e_type`
/// patched to ET_REL, ET_DYN or ET_NONE is refused before any range is read.
#[test]
fn image_proof_rejects_non_executable_arm_elf() {
    let src = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/armv7em/kernels-cortex-m4.elf");
    let bytes = std::fs::read(src).unwrap();
    assert_eq!(&bytes[16..18], &[2, 0], "fixture must be ET_EXEC");
    let dir = std::env::temp_dir().join(format!("nocompiler-thumb-etype-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (e_type, name) in [(1u16, "ET_REL"), (3, "ET_DYN"), (0, "ET_NONE")] {
        let mut patched = bytes.clone();
        patched[16..18].copy_from_slice(&e_type.to_le_bytes());
        let path = dir.join(format!("kernels-{name}.elf"));
        std::fs::write(&path, &patched).unwrap();
        let out = nc(&[
            "typed",
            "image-proof",
            path.to_str().unwrap(),
            "--start",
            "0x800000c",
            "--end",
            "0x8000016",
        ]);
        assert_eq!(out.status.code(), Some(3), "{name}: {}", text(&out));
        assert!(
            text(&out).contains("expected a linked ET_EXEC ARM executable"),
            "{name}: {}",
            text(&out)
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
