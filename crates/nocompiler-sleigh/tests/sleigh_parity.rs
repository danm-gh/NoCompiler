//! The SLEIGH decode engine's context database.

use nocompiler_sleigh::Decoder;

/// A `globalset` must reach the address it names, not the one it ran at.
#[test]
fn a_globalset_lands_in_the_database_at_the_address_it_names() {
    let spec = nocompiler_sleigh::parse_str(
        r#"
define endian=little;
define space ram type=ram_space size=4 default;
define space register type=register_space size=4;
define register offset=0x100 size=4 [ ctxreg ];
define context ctxreg
    mode=(0,0)
;
define token instr(16) op=(8,15) imm=(0,7);
:setmode imm is op=0x10 & imm [ mode=1; globalset(inst_next, mode); ] { }
:normal imm is op=0x11 & mode=0 & imm { }
:special imm is op=0x11 & mode=1 & imm { }
"#,
    );
    let spec = match spec {
        Ok(s) => s,
        Err(e) => panic!("the specification should parse: {e}"),
    };
    let mut d = Decoder::new(&spec);
    let _ = d.decode(&[0x00, 0x10], 0x1000).expect("setmode decodes");
    assert!(
        !d.context_db().is_empty(),
        "the globalset should have published something"
    );
    let next = d.decode(&[0x00, 0x11], 0x1002).expect("decodes");
    assert_eq!(
        next.text(&spec).split_whitespace().next(),
        Some("special"),
        "the published mode should have selected the second constructor"
    );
    // And an address the globalset did not name still sees the default.
    let elsewhere = d.decode(&[0x00, 0x11], 0x2000).expect("decodes");
    assert_eq!(
        elsewhere.text(&spec).split_whitespace().next(),
        Some("normal")
    );
}
