//! Entry requirements written in C or C++ source and carried through the compiler.
//!
//! Clang keeps `__attribute__((annotate("...")))` on a function in the IR's
//! `llvm.global.annotations`. NoCompiler reads strings of this form:
//!
//! ```text
//! nocompiler.borrow <param> <bytes> ro|rw   the caller lends <bytes> bytes at <param>
//! nocompiler.align <param> <n>              <param> is a multiple of <n>
//! nocompiler.inband <param> <h> be32@<k> <t> the caller lends a read-only <h>-byte header at
//!                                            <param> and a read-only body whose length <t> is
//!                                            the big-endian 32-bit header field at offset <k>
//! nocompiler.ensures <formula>               on return, <formula> holds; it may name the
//!                                            parameters, `result` and an `inband` length
//! ```
//!
//! The `inband` form is a contract over a value stored in the borrowed bytes (decision I43). It is
//! only taken from an explicit annotation, never inferred.
//!
//! `<bytes>` is an affine expression over the integer parameters by source name, such as
//! `8*n` or `n + 4`. A requirement is a contract the caller must meet. The checker
//! verifies the function against it, as for any other entry contract.
use crate::contract_ir::{Expr, Input};
use std::collections::BTreeMap;

pub const PREFIX: &str = "nocompiler.";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Borrow {
    pub bytes: Expr,
    pub write: bool,
}

/// A header whose big-endian 32-bit field gives the length of the body (I43).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inband {
    pub header: u64,
    pub offset: u64,
    /// The name the length has in `ensures`.
    pub name: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Requirements {
    pub borrows: BTreeMap<usize, Borrow>,
    pub alignment: BTreeMap<usize, u64>,
    pub inband: BTreeMap<usize, Inband>,
    /// The exit condition, in the typed formula syntax over source names.
    pub ensures: Option<String>,
    /// The source parameter names, for `ensures`.
    pub params: Vec<String>,
    pub errors: Vec<String>,
}

fn affine(text: &str, params: &[String]) -> Result<Expr, String> {
    let text: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    if text.is_empty() {
        return Err("empty expression".into());
    }
    let mut expr = Expr::constant(0);
    let mut rest = text.as_str();
    while !rest.is_empty() {
        let sign = if let Some(r) = rest.strip_prefix('-') {
            rest = r;
            -1
        } else {
            rest = rest.strip_prefix('+').unwrap_or(rest);
            1
        };
        let end = rest.find(['+', '-']).unwrap_or(rest.len());
        let (term, tail) = rest.split_at(end);
        rest = tail;
        let mut coefficient: i128 = sign;
        let mut input = None;
        for factor in term.split('*') {
            if let Ok(value) = factor.parse::<i128>() {
                coefficient = coefficient
                    .checked_mul(value)
                    .ok_or("coefficient overflow")?;
            } else if let Some(index) = params.iter().position(|p| p == factor) {
                if input.replace(index).is_some() {
                    return Err(format!("nonlinear term {term}"));
                }
            } else {
                return Err(format!("unknown parameter {factor}"));
            }
        }
        let term = match input {
            Some(index) => Expr::input(Input::Value(index)).scale(coefficient),
            None => Some(Expr::constant(coefficient)),
        }
        .ok_or("coefficient overflow")?;
        expr = expr.add(&term, 1).ok_or("coefficient overflow")?;
    }
    Ok(expr)
}

/// Read the annotations of one function with parameter names `params`.
pub fn parse(texts: &[String], params: &[String]) -> Requirements {
    let mut result = Requirements {
        params: params.to_vec(),
        ..Requirements::default()
    };
    for text in texts {
        let Some(body) = text.strip_prefix(PREFIX) else {
            continue;
        };
        if let Some(formula) = body.strip_prefix("ensures ") {
            result.ensures = Some(formula.trim().to_owned());
            continue;
        }
        let words: Vec<_> = body.split_whitespace().collect();
        let param = |name: &str| {
            params
                .iter()
                .position(|p| p == name)
                .ok_or_else(|| format!("unknown parameter {name}"))
        };
        let parsed = match words.as_slice() {
            ["borrow", name, bytes @ .., mode] if !bytes.is_empty() => (|| {
                let write = match *mode {
                    "ro" => false,
                    "rw" => true,
                    other => return Err(format!("unknown permission {other}")),
                };
                let argument = param(name)?;
                let bytes = affine(&bytes.join(" "), params)?;
                result.borrows.insert(argument, Borrow { bytes, write });
                Ok(())
            })(),
            ["align", name, n] => (|| {
                let n: u64 = n.parse().map_err(|_| format!("invalid alignment {n}"))?;
                if !n.is_power_of_two() {
                    return Err(format!("alignment {n} is not a power of two"));
                }
                result.alignment.insert(param(name)?, n);
                Ok(())
            })(),
            ["inband", name, header, field, length] => (|| {
                let header: u64 = header
                    .parse()
                    .map_err(|_| format!("invalid header size {header}"))?;
                let offset: u64 = field
                    .strip_prefix("be32@")
                    .and_then(|k| k.parse().ok())
                    .ok_or_else(|| format!("expected be32@<offset>, found {field}"))?;
                if offset + 4 > header {
                    return Err(format!("the field at {offset} is not inside the {header}-byte header"));
                }
                if params.iter().any(|p| p == length) || *length == "result" {
                    return Err(format!("the length name {length} is already a name"));
                }
                result.inband.insert(
                    param(name)?,
                    Inband {
                        header,
                        offset,
                        name: (*length).to_owned(),
                    },
                );
                Ok(())
            })(),
            _ => Err(
                "expected `borrow <param> <bytes> ro|rw`, `align <param> <n>`, `inband <param> <h> be32@<k> <t>` or `ensures <formula>`"
                    .into(),
            ),
        };
        if let Err(error) = parsed {
            result.errors.push(format!("{text}: {error}"));
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn borrows_and_alignment_are_read() {
        let params = ["p".to_owned(), "n".to_owned()];
        let texts = [
            "nocompiler.borrow p 8*n + 8 rw".to_owned(),
            "nocompiler.align p 8".to_owned(),
            "other tool".to_owned(),
            "nocompiler.borrow q 4 ro".to_owned(),
            "nocompiler.borrow p n*n ro".to_owned(),
        ];
        let result = parse(&texts, &params);
        let expected = Expr::input(Input::Value(1))
            .scale(8)
            .unwrap()
            .add(&Expr::constant(8), 1)
            .unwrap();
        assert_eq!(
            result.borrows[&0],
            Borrow {
                bytes: expected,
                write: true
            }
        );
        assert_eq!(result.alignment[&0], 8);
        assert_eq!(result.errors.len(), 2, "{:?}", result.errors);
        assert_eq!(affine("16 - n", &params).unwrap().constant, 16);
    }

    #[test]
    fn inband_and_ensures_are_read() {
        let params = ["fdt".to_owned(), "len".to_owned()];
        let texts = [
            "nocompiler.inband fdt 40 be32@4 total".to_owned(),
            "nocompiler.ensures result = 0 || result + len <= fdt + total".to_owned(),
            "nocompiler.inband fdt 4 be32@4 t".to_owned(),
            "nocompiler.inband fdt 40 be32@4 len".to_owned(),
        ];
        let result = parse(&texts, &params);
        assert_eq!(
            result.inband[&0],
            Inband {
                header: 40,
                offset: 4,
                name: "total".into()
            }
        );
        assert_eq!(
            result.ensures.as_deref(),
            Some("result = 0 || result + len <= fdt + total")
        );
        // the field must lie inside the header; the length name must be new
        assert_eq!(result.errors.len(), 2, "{:?}", result.errors);
    }
}
