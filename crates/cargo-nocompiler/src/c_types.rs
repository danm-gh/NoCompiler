//! C struct layouts from the DWARF of the linked image.
//!
//! A C pointer to a complete struct type names an object of that type: the caller
//! lends `sizeof(T)` bytes at the pointer. The loader drops qualifiers, so the borrow
//! is read-only when LLVM marks the parameter `readonly` (set by the caller). This is
//! the type-based entry condition (provenance `c-pointee-type`), and the struct's word
//! and array fields let the type invariants of `--infer-type-invariants` apply to C.
use crate::abi::{Aggregate, Arg, Field, FieldKind, Permission};
use nocompiler_types::ctype::{Composite, Type, TypeId, Types};
use std::{collections::BTreeMap, path::Path};

/// The natural alignment of a type under LP64.
fn alignment(types: &Types, id: TypeId, depth: u8) -> Option<u64> {
    if depth == 0 {
        return None;
    }
    match types.get(types.resolve(id))? {
        Type::Int { size, .. } | Type::Float { size } => Some(u64::from(*size)),
        Type::Bool => Some(1),
        Type::Pointer(_) => Some(8),
        Type::Array(element, _) => alignment(types, *element, depth - 1),
        Type::Enum(_) => Some(4),
        Type::Composite(c) => c
            .fields
            .iter()
            .map(|f| alignment(types, f.ty, depth - 1))
            .try_fold(1, |a, b| Some(a.max(b?))),
        _ => None,
    }
}

/// Word and fixed-array fields, with dotted paths for nested structs.
fn fields(types: &Types, c: &Composite, prefix: &str, base: u64, out: &mut Vec<Field>, depth: u8) {
    if depth == 0 || c.union {
        return;
    }
    for field in &c.fields {
        if field.name.is_empty()
            || !field
                .name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            continue;
        }
        let path = format!("{prefix}{}", field.name);
        let offset = base + field.offset;
        match types.get(types.resolve(field.ty)) {
            Some(Type::Int {
                size: 8,
                signed: false,
            }) if offset % 8 == 0 => out.push(Field {
                path,
                offset,
                kind: FieldKind::Word,
            }),
            Some(Type::Array(_, Some(count))) => out.push(Field {
                path,
                offset,
                kind: FieldKind::Array(*count),
            }),
            Some(Type::Composite(inner)) => {
                fields(types, inner, &format!("{path}."), offset, out, depth - 1);
            }
            _ => {}
        }
    }
}

/// The borrow a pointer-to-struct parameter names, if its pointee is a complete struct.
fn pointee(types: &Types, id: TypeId) -> Option<Arg> {
    let Type::Pointer(target) = types.get(types.resolve(id))? else {
        return None;
    };
    let Type::Composite(c) = types.get(types.resolve(*target))? else {
        return None;
    };
    let size = c.size.filter(|&s| s > 0)?;
    if c.union {
        return None;
    }
    let align = alignment(types, types.resolve(*target), 8)?;
    let mut out = vec![];
    fields(types, c, "", 0, &mut out, 8);
    Some(Arg::Ref {
        size,
        align,
        permission: Permission::ReadWrite,
        aggregate: Some(Aggregate {
            type_path: c
                .name
                .clone()
                .map_or_else(|| "struct".into(), |n| format!("struct {n}")),
            fields: out,
        }),
    })
}

/// A 64-bit unsigned integer parameter (`size_t`, `unsigned long`) is a machine word
/// read as unsigned: `u64(x)` describes every register value, so the type adds no
/// requirement on a caller that passes any word, and a count the code decrements
/// to zero is then known to be nonnegative.
fn word(types: &Types, id: TypeId) -> Option<Arg> {
    match types.get(types.resolve(id))? {
        Type::Int {
            size: 8,
            signed: false,
        } => Some(Arg::Int(crate::abi::Int::U64)),
        _ => None,
    }
}

/// For each function with debug information, the struct borrow or unsigned word type of
/// each parameter.
pub fn struct_parameters(image: &Path) -> BTreeMap<String, Vec<Option<Arg>>> {
    let Ok(bytes) = std::fs::read(image) else {
        return BTreeMap::new();
    };
    let Ok(object) = nocompiler_format::load(&bytes, &nocompiler_format::LoadOptions::default())
    else {
        return BTreeMap::new();
    };
    let Some(debug) = object.debug else {
        return BTreeMap::new();
    };
    debug
        .functions
        .values()
        .map(|function| {
            let name = function
                .linkage_name
                .clone()
                .unwrap_or_else(|| function.name.clone());
            let params = function
                .signature
                .parameters
                .iter()
                .map(|(_, ty)| pointee(&debug.types, *ty).or_else(|| word(&debug.types, *ty)))
                .collect();
            (name, params)
        })
        .collect()
}
