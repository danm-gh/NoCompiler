//! Shared by the oracle tests: what to do when a tool is missing, and where QEMU is.
#![allow(dead_code)]

/// A test whose oracle is missing: prints `SKIPPED: why`, or fails when
/// `NOCOMPILER_REQUIRE_ORACLES=1` (CI sets it where the oracles are installed, so a missing
/// tool is an error there instead of a green run that measured nothing).
pub fn skipped(why: &str) {
    if std::env::var("NOCOMPILER_REQUIRE_ORACLES").as_deref() == Ok("1") {
        panic!("NOCOMPILER_REQUIRE_ORACLES=1 but the oracle is missing: {why}");
    }
    println!("SKIPPED: {why}");
}

/// QEMU user mode for AArch64: `QEMU_AARCH64`, else `qemu-aarch64-static` or `qemu-aarch64`
/// (Debian's `qemu-user-static` and `qemu-user`), on PATH or in /usr/bin.
pub fn qemu_aarch64() -> Option<String> {
    let cands: Vec<String> = match std::env::var("QEMU_AARCH64") {
        Ok(v) => vec![v],
        Err(_) => ["qemu-aarch64-static", "qemu-aarch64"]
            .iter()
            .flat_map(|n| [n.to_string(), format!("/usr/bin/{n}")])
            .collect(),
    };
    cands.into_iter().find(|c| {
        std::process::Command::new(c)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    })
}
