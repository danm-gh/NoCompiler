//! What the front end hands a decode engine.
//!
//! Parsing without failing is not the same as parsing correctly: a mask with
//! the bits in the wrong byte parses beautifully and decodes nothing. These
//! tests take small specifications and assert that each constructor's reduced
//! pattern, operands and offsets land where the specification means them to.

use nocompiler_sleigh::model::{DisplayPiece, Offset, OperandSource, Symbol};
use std::path::Path;

fn toy() -> nocompiler_sleigh::Spec {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/toy.slaspec");
    nocompiler_sleigh::parse_file(&path).expect("the toy specification parses")
}

#[test]
fn a_field_constraint_lands_in_the_right_byte() {
    let spec = toy();
    let root = spec.table(spec.root());
    let and = spec.constructor(root.constructors[0]);
    assert_eq!(and.display.mnemonic.as_deref(), Some("and"));
    assert_eq!(and.resolved.alternatives.len(), 1);
    let alt = &and.resolved.alternatives[0];
    // `op` is bits 10 to 15 of a big endian sixteen bit token, so it is the
    // top six bits of the first byte. `op=0x10` is 0b010000 there.
    assert_eq!(alt.instr.mask, vec![0xfc]);
    assert_eq!(alt.instr.value, vec![0x40]);
    assert_eq!(alt.length, 2, "one sixteen bit token");
    assert!(alt.residual.is_empty());
    assert!(!and.resolved.is_approximate());

    assert!(alt.instr.matches(&[0x40, 0x00]));
    assert!(alt.instr.matches(&[0x43, 0xff]));
    assert!(!alt.instr.matches(&[0x44, 0x00]), "op=0x11 is xor, not and");
}

#[test]
fn operands_carry_their_source_and_their_offset() {
    let spec = toy();
    let and = spec.constructor(spec.table(spec.root()).constructors[0]);
    let names: Vec<&str> = and.operands.iter().map(|o| o.name.as_str()).collect();
    assert_eq!(names, ["reg1", "op2"]);
    assert!(matches!(and.operands[0].source, OperandSource::Field(_)));
    assert!(matches!(and.operands[1].source, OperandSource::Table(_)));
    // A single token, so everything reads from the first byte.
    assert_eq!(and.operands[0].offset, Offset::absolute(0));
    assert_eq!(and.operands[1].offset, Offset::absolute(0));
    assert!(!and.operands[0].invisible);
    assert_eq!(
        and.display.pieces,
        vec![
            DisplayPiece::Literal(" ".into()),
            DisplayPiece::Operand(0),
            DisplayPiece::Literal(",".into()),
            DisplayPiece::Operand(1),
        ]
    );
}

#[test]
fn an_attachment_turns_a_field_into_registers() {
    let spec = toy();
    let Some(Symbol::Field(reg1)) = spec.lookup("reg1") else {
        panic!("reg1 should be a field");
    };
    let attach = &spec.field(reg1).attach;
    assert_eq!(attach.len(), 8);
    let nocompiler_sleigh::model::Attach::Variables(regs) = attach else {
        panic!("reg1 should have registers attached");
    };
    let third = regs[2].expect("r2 is attached at index two");
    assert_eq!(spec.varnode(third).name, "r2");
    assert_eq!(spec.varnode(third).offset, 8);
}

/// A variable width architecture puts the second token at the offset the first
/// one ends at, which is what `;` in a pattern means.
#[test]
fn a_second_token_lands_after_the_first() {
    let spec = nocompiler_sleigh::parse_str(
        r#"
        define endian=little;
        define space ram type=ram_space size=4 default;
        define space register type=register_space size=4;
        define register offset=0 size=1 [ a b c d ];
        define token base(8) op=(0,3) mode=(4,4) reg=(5,7);
        define token immtoken(16) imm16=(0,15);
        attach variables [ reg ] [ a b c d ];
        :inc reg       is op=2 & reg        { reg = reg + 1; }
        :add reg,imm16 is op=3 & reg; imm16 { reg = reg + imm16:1; }
        "#,
    )
    .expect("parses");

    let root = spec.table(spec.root());
    let inc = spec.constructor(root.constructors[0]);
    assert_eq!(inc.resolved.alternatives[0].length, 1);

    let add = spec.constructor(root.constructors[1]);
    let alt = &add.resolved.alternatives[0];
    assert_eq!(alt.length, 3, "one byte of base then two of immtoken");
    assert_eq!(alt.instr.mask, vec![0x0f]);
    assert_eq!(alt.instr.value, vec![0x03]);
    let imm = add
        .operands
        .iter()
        .find(|o| o.name == "imm16")
        .expect("imm16 is an operand");
    assert_eq!(
        imm.offset,
        Offset::absolute(1),
        "the immediate follows the opcode byte"
    );
    let reg = add
        .operands
        .iter()
        .find(|o| o.name == "reg")
        .expect("reg is an operand");
    assert_eq!(reg.offset, Offset::absolute(0));
}

/// `|` in a pattern is a disjunction, and the reduction has to keep both sides
/// rather than intersecting them into something that matches too much.
#[test]
fn a_disjunction_keeps_both_alternatives() {
    let spec = nocompiler_sleigh::parse_str(
        r#"
        define endian=big;
        define space ram type=ram_space size=4 default;
        define token instr(8) opcode=(0,7) mode=(0,3);
        :nop is (opcode=0 & mode=0) | (opcode=15) { }
        "#,
    )
    .expect("parses");
    let nop = spec.constructor(spec.table(spec.root()).constructors[0]);
    assert_eq!(nop.resolved.alternatives.len(), 2);
    assert!(!nop.resolved.is_approximate());
    assert!(nop.resolved.may_match(&[0x00], &[]));
    assert!(nop.resolved.may_match(&[0x0f], &[]));
    assert!(!nop.resolved.may_match(&[0x07], &[]));
}

/// A constraint that is not `field = constant` cannot be a mask test, and has
/// to come back as something the decoder evaluates itself.
#[test]
fn an_unreducible_constraint_survives_as_a_residual() {
    let spec = nocompiler_sleigh::parse_str(
        r#"
        define endian=big;
        define space ram type=ram_space size=4 default;
        define space register type=register_space size=4;
        define register offset=0 size=1 [ g0 g1 g2 g3 ];
        define token instr(16) opcode=(8,15) ra=(4,7) rb=(0,3);
        attach variables [ ra rb ] [ g0 g1 g2 g3 ];
        :xor ra,rb is opcode=0xcd & ra & rb { ra = ra ^ rb; }
        :clr ra    is opcode=0xcd & ra & ra=rb { ra = 0; }
        "#,
    )
    .expect("parses");
    let clr = spec.constructor(spec.table(spec.root()).constructors[1]);
    let alt = &clr.resolved.alternatives[0];
    assert_eq!(alt.instr.mask, vec![0xff]);
    assert_eq!(alt.residual.len(), 1, "ra = rb is not a bit test");
    // The mask alone still admits every register pair, which is exactly why
    // the residual has to be evaluated.
    assert!(alt.instr.matches(&[0xcd, 0x12]));
}

/// Context is a separate image from the instruction stream, and a constraint
/// on it must not land in the instruction mask.
#[test]
fn context_constraints_go_to_the_context_mask() {
    let spec = nocompiler_sleigh::parse_str(
        r#"
        define endian=big;
        define space ram type=ram_space size=4 default;
        define space register type=register_space size=4;
        define register offset=0x200 size=4 [ statusreg ];
        define token instr(16) op=(10,15) imm=(0,6);
        define context statusreg mode=(3,3);
        :addi imm is op=1 & mode=1 & imm { }
        "#,
    )
    .expect("parses");
    let addi = spec.constructor(spec.table(spec.root()).constructors[0]);
    let alt = &addi.resolved.alternatives[0];
    assert_eq!(alt.instr.mask, vec![0xfc]);
    // Context bit three counts from the register's most significant end, so it
    // is bit four of the first byte.
    assert_eq!(alt.context.mask, vec![0x10]);
    assert_eq!(alt.context.value, vec![0x10]);
    assert!(addi.resolved.may_match(&[0x04, 0x00], &[0x10, 0, 0, 0]));
    assert!(!addi.resolved.may_match(&[0x04, 0x00], &[0x00, 0, 0, 0]));
}

/// A subtable of fixed width places what follows it, and one of varying width
/// does not.
#[test]
fn a_fixed_width_subtable_places_what_follows_it() {
    let source = r#"
        define endian=little;
        define space ram type=ram_space size=4 default;
        define space register type=register_space size=4;
        define register offset=0 size=1 [ a b c d ];
        define token op(8) code=(0,3) sel=(4,7);
        define token arg(8) v=(0,7);
        define token tail(8) t=(0,7);
        REG: a is sel=0 { export a; }
        REG: b is sel=1 { export b; }
        WIDE: v is sel=2; v { export *[const]:1 v; }
        WIDE: a is sel=3 { export a; }
        :one REG,t is code=1 & REG; t { }
        :two WIDE,t is code=2 & WIDE; t { }
    "#;
    let spec = nocompiler_sleigh::parse_str(source).expect("parses");

    let reg = match spec.lookup("REG") {
        Some(nocompiler_sleigh::model::Symbol::Table(id)) => id,
        other => panic!("REG should be a table, found {other:?}"),
    };
    let wide = match spec.lookup("WIDE") {
        Some(nocompiler_sleigh::model::Symbol::Table(id)) => id,
        other => panic!("WIDE should be a table, found {other:?}"),
    };
    assert!(spec.table(reg).is_fixed_length());
    assert_eq!(spec.table(reg).min_length, 1);
    assert!(!spec.table(wide).is_fixed_length());
    assert_eq!(spec.table(wide).min_length, 1);
    assert_eq!(spec.table(wide).max_length, 2);

    let one = spec.constructor(spec.table(spec.root()).constructors[0]);
    assert!(!one.resolved.is_approximate());
    assert_eq!(one.resolved.alternatives[0].length, 2, "one byte each");
    let t = one.operands.iter().find(|o| o.name == "t").expect("t");
    assert_eq!(t.offset, Offset::absolute(1));

    let two = spec.constructor(spec.table(spec.root()).constructors[1]);
    assert_eq!(
        two.resolved.approximation,
        Some(nocompiler_sleigh::model::Approximation::UnknownTokenOffset),
        "WIDE is one or two bytes, so where t sits depends on which matched"
    );
    // What the decoder gets instead of a number: t begins where WIDE ends.
    let wide_operand = two
        .operands
        .iter()
        .position(|o| o.name == "WIDE")
        .expect("WIDE is an operand") as u16;
    let t = two.operands.iter().find(|o| o.name == "t").expect("t");
    assert_eq!(
        t.offset,
        Offset {
            base: Some(wide_operand),
            delta: 0
        }
    );
    assert_eq!(
        t.offset.resolve(|i| (i == wide_operand).then_some(3)),
        Some(3),
        "resolving against a WIDE that matched two bytes at offset one"
    );

    // And the mask must not pretend to know where t sits. Byte one is WIDE's
    // first byte, so a mask that constrained it would reject `two` with a
    // two-byte WIDE, which is an encoding the constructor does match.
    for alt in &two.resolved.alternatives {
        assert!(
            alt.instr.mask.len() <= 1,
            "the mask reached past the opcode byte: {:x?}",
            alt.instr.mask
        );
    }
}
