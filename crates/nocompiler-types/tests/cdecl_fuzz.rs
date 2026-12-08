//! Declaration-parser robustness regressions.
//!
//! Same contract as the loaders in `nocompiler-format`: given any text, the parser
//! returns a value or an error, and never panics, hangs or allocates without
//! bound. This one is worth more than most, because the text comes straight
//! from a person's keyboard and from headers nobody in this project wrote.

use nocompiler_types::cdecl;
use nocompiler_types::ctype::Types;

#[test]
fn pathological_nesting_is_refused_rather_than_crashing() {
    let mut types = Types::new();
    let deep = format!("int {}{}{}", "(".repeat(5000), "*x", ")".repeat(5000));
    assert!(cdecl::declaration(&mut types, &deep).is_err());
    let stars = format!("int {}x", "*".repeat(5000));
    // A long chain of pointers is legal and must not be refused for depth,
    // because it is a loop rather than a recursion.
    assert!(cdecl::declaration(&mut types, &stars).is_ok());
    let braces = "struct s {".repeat(5000);
    assert!(cdecl::declaration(&mut types, &braces).is_err());
    let expr = format!("int x[{}1{}]", "(".repeat(5000), ")".repeat(5000));
    assert!(cdecl::declaration(&mut types, &expr).is_err());
}
