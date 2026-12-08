// Built separately with the pinned rustc-dev toolchain.
#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_target;

#[allow(dead_code)]
mod abi;
mod capture_mir;
#[allow(dead_code)]
mod contract_ir;

use rustc_abi::{BackendRepr, CanonAbi, Primitive};
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_interface::interface::Compiler;
use rustc_middle::mir::TerminatorKind;
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use rustc_target::callconv::{ArgAttributes, ArgExtension, PassMode};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::process::ExitCode;

fn current_target() -> abi::Target {
    env::var("NOCOMPILER_TARGET")
        .ok()
        .and_then(|value| abi::Target::parse(&value))
        .unwrap_or(abi::Target::Riscv64)
}

fn word_integer(ty: Ty<'_>) -> Option<abi::Int> {
    let target = current_target();
    match (target.word_bits(), ty.kind()) {
        (64, ty::Int(ty::IntTy::I64 | ty::IntTy::Isize)) => Some(abi::Int::I64),
        (64, ty::Uint(ty::UintTy::U64 | ty::UintTy::Usize)) => Some(abi::Int::U64),
        (32, ty::Int(ty::IntTy::I32 | ty::IntTy::Isize)) => Some(abi::Int::I32),
        (32, ty::Uint(ty::UintTy::U32 | ty::UintTy::Usize)) => Some(abi::Int::U32),
        _ => None,
    }
}

/// A 64-bit integer on a 32-bit target: an AAPCS register pair.
fn pair_integer(ty: Ty<'_>) -> Option<abi::Int> {
    match (current_target().word_bits(), ty.kind()) {
        (32, ty::Int(ty::IntTy::I64)) => Some(abi::Int::I64),
        (32, ty::Uint(ty::UintTy::U64)) => Some(abi::Int::U64),
        _ => None,
    }
}

/// An integer passed directly in one register (or, on Thumb, a register pair) for the
/// active target.
fn register_integer(ty: Ty<'_>) -> Option<abi::Int> {
    let target = current_target();
    let (bits, signed) = match ty.kind() {
        ty::Bool => (1, false),
        ty::Int(ty::IntTy::I8) => (8, true),
        ty::Int(ty::IntTy::I16) => (16, true),
        ty::Int(ty::IntTy::I32) => (32, true),
        ty::Uint(ty::UintTy::U8) => (8, false),
        ty::Uint(ty::UintTy::U16) => (16, false),
        ty::Uint(ty::UintTy::U32) => (32, false),
        _ => return word_integer(ty).or_else(|| pair_integer(ty)),
    };
    (bits <= target.word_bits()).then_some(abi::Int { bits, signed })
}

/// Integers, possibly uninitialized, and arrays of them: a borrow grants the bytes.
fn buffer_element<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        ty::Int(_) | ty::Uint(_) => true,
        ty::Array(element, _) => buffer_element(tcx, *element),
        ty::Adt(def, args) if Some(def.did()) == tcx.lang_items().maybe_uninit() => {
            buffer_element(tcx, args.type_at(0))
        }
        _ => false,
    }
}

fn describe_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    prefix: &str,
    offset: u64,
    fields: &mut Vec<abi::Field>,
) -> Result<(), String> {
    let env = TypingEnv::fully_monomorphized();
    let layout = tcx
        .layout_of(env.as_query_input(ty))
        .map_err(|error| format!("field layout for {ty}: {error:?}"))?;
    match ty.kind() {
        // `MaybeUninit<T>` has `T`'s layout at the same offset.
        ty::Adt(def, args) if Some(def.did()) == tcx.lang_items().maybe_uninit() => {
            describe_fields(tcx, args.type_at(0), prefix, offset, fields)?;
        }
        ty::Adt(def, _) if def.is_struct() => {
            for (index, field) in def.non_enum_variant().fields.iter().enumerate() {
                let name = format!("{prefix}{}", field.name);
                if !name
                    .bytes()
                    .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, b'_' | b'.'))
                {
                    continue;
                }
                let child = layout.field(&ty::layout::LayoutCx::new(tcx, env), index);
                describe_fields(
                    tcx,
                    child.ty,
                    &format!("{name}."),
                    offset + layout.fields.offset(index).bytes(),
                    fields,
                )?;
            }
        }
        ty::Uint(ty::UintTy::U64 | ty::UintTy::U32 | ty::UintTy::Usize)
            if word_integer(ty).is_some_and(|w| !w.signed)
                && offset % current_target().word_bytes() == 0
                && layout.size.bytes() == current_target().word_bytes() =>
        {
            fields.push(abi::Field {
                path: prefix.trim_end_matches('.').to_owned(),
                offset,
                kind: abi::FieldKind::Word,
            });
        }
        ty::Array(_, count) => {
            if let Some(count) = count.try_to_target_usize(tcx) {
                fields.push(abi::Field {
                    path: prefix.trim_end_matches('.').to_owned(),
                    offset,
                    kind: abi::FieldKind::Array(count),
                });
            }
        }
        _ => {}
    }
    Ok(())
}

fn box_descriptor<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<(u64, u64)> {
    let ty::Adt(def, args) = ty.kind() else {
        return None;
    };
    if Some(def.did()) != tcx.lang_items().owned_box() {
        return None;
    }
    let element = args.type_at(0);
    let allocator = args.type_at(1);
    let ty::Adt(allocator_def, _) = allocator.kind() else {
        return None;
    };
    if qualified_path(tcx, allocator_def.did(), &[]) != "alloc::alloc::Global"
        || !buffer_element(tcx, element)
    {
        return None;
    }
    let env = TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(element)).ok()?;
    let size = layout.size.bytes();
    (size > 0).then(|| (size, layout.align.abi.bytes()))
}

fn capture_abi<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Result<(String, abi::Layout), (abi::Unsupported, String)> {
    use abi::Unsupported::{Argument, CallingConvention, Result as Output, StackArguments, Symbol};
    let name = tcx.symbol_name(instance).name;
    if name.is_empty()
        || !name
            .bytes()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == b'_')
    {
        return Err((Symbol, format!("unsupported assembly symbol {name}")));
    }

    let typing_env = TypingEnv::fully_monomorphized();
    // Only the integer/pointer register convention is modelled. Pass modes
    // below establish how many consecutive RV64 argument registers each uses.
    let abi = tcx
        .fn_abi_of_instance(typing_env.as_query_input((instance, ty::List::empty())))
        .map_err(|e| (CallingConvention, format!("could not compute ABI: {e:?}")))?;
    if abi.c_variadic || !matches!(abi.conv, CanonAbi::C | CanonAbi::Rust) {
        return Err((CallingConvention, "unsupported calling convention".into()));
    }
    let target = current_target();
    let word_bytes = target.word_bytes();
    let word_scalar = |scalar: rustc_abi::Scalar| match scalar.primitive() {
        Primitive::Int(size, _) => size.size().bytes() <= word_bytes,
        Primitive::Pointer(_) => true,
        Primitive::Float(_) => false,
    };
    let output = match abi.ret.mode {
        PassMode::Ignore => abi::Ret::Void,
        PassMode::Direct(_) if register_integer(abi.ret.layout.ty).is_some() => {
            abi::Ret::Int(register_integer(abi.ret.layout.ty).unwrap())
        }
        PassMode::Direct(_) if abi.ret.layout.ty.is_box() => {
            let (size, align) = box_descriptor(tcx, abi.ret.layout.ty)
                .ok_or_else(|| (Output, format!("unsupported Box return type {}", abi.ret.layout.ty)))?;
            abi::Ret::Box { size, align }
        }
        PassMode::Pair(..)
            if abi.conv == CanonAbi::Rust
                && matches!(
                    abi.ret.layout.backend_repr, BackendRepr::ScalarPair { a, b, .. }
                        if word_scalar(a) && word_scalar(b)
                ) =>
        {
            abi::Ret::Pair
        }
        _ => return Err((Output, format!("unsupported return type {}", abi.ret.layout.ty))),
    };

    let mut registers = 0;
    let mut arguments = Vec::new();
    for (index, arg) in abi.args.iter().enumerate() {
        let arg_ty = arg.layout.ty;
        let arg_desc = match (&arg.mode, arg_ty.kind()) {
            (PassMode::Direct(attrs), _) if register_integer(arg_ty).is_some() => {
                let mut int = register_integer(arg_ty).unwrap();
                if target != abi::Target::Riscv64 && int.bits < target.word_bits() {
                    int = match attrs {
                        ArgAttributes {
                            arg_ext: ArgExtension::Zext,
                            ..
                        } => abi::Int {
                            bits: int.bits,
                            signed: false,
                        },
                        ArgAttributes {
                            arg_ext: ArgExtension::Sext,
                            ..
                        } => abi::Int {
                            bits: int.bits,
                            signed: true,
                        },
                        // Upper register bits are unspecified without an ABI extension.
                        _ => abi::Int::signed_word(target),
                    };
                }
                abi::Arg::Int(int)
            }
            (PassMode::Direct(_), ty::RawPtr(..)) => abi::Arg::Ptr,
            (PassMode::Direct(_), _) if arg_ty.is_box() => {
                let (size, align) = box_descriptor(tcx, arg_ty)
                    .ok_or_else(|| (Argument, format!("unsupported Box argument {arg_ty}")))?;
                abi::Arg::Box { size, align }
            }
            (mode, ty::Ref(_, pointee, mutability)) => {
                let (element, slice) = match (mode, pointee.kind()) {
                    (PassMode::Pair(..), ty::Slice(element)) => (*element, true),
                    (PassMode::Direct(_), _) => (*pointee, false),
                    _ => {
                        return Err((
                            Argument,
                            format!("unsupported ABI for argument {index}: {arg_ty}"),
                        ));
                    }
                };
                let aggregate =
                    !slice && matches!(element.kind(), ty::Adt(def, _) if def.is_struct());
                if (!buffer_element(tcx, element) && !aggregate)
                    || (!mutability.is_mut() && !element.is_freeze(tcx, typing_env))
                {
                    return Err((
                        Argument,
                        format!("unsupported referent for argument {index}: {element}"),
                    ));
                }
                let layout = tcx
                    .layout_of(typing_env.as_query_input(element))
                    .map_err(|e| (Argument, format!("could not compute layout of {element}: {e:?}")))?;
                let size = layout.size.bytes();
                let align = layout.align.abi.bytes();
                let permission = if mutability.is_mut() {
                    abi::Permission::ReadWrite
                } else {
                    abi::Permission::ReadOnly
                };
                if slice {
                    abi::Arg::Slice {
                        element: size,
                        align,
                        permission,
                    }
                } else if aggregate {
                    let mut fields = Vec::new();
                    describe_fields(tcx, element, "", 0, &mut fields).map_err(|e| (Argument, e))?;
                    let ty::Adt(def, _) = element.kind() else {
                        unreachable!()
                    };
                    abi::Arg::Ref {
                        size,
                        align,
                        permission,
                        aggregate: Some(abi::Aggregate {
                            type_path: qualified_path(tcx, def.did(), &[]),
                            fields,
                        }),
                    }
                } else {
                    abi::Arg::Ref {
                        size,
                        align,
                        permission,
                        aggregate: None,
                    }
                }
            }
            _ => return Err((Argument, format!("unsupported argument {index}: {arg_ty}"))),
        };
        registers += if matches!(arg.mode, PassMode::Pair(..)) {
            2
        } else if arg_desc.is_pair_for(target) {
            // AAPCS: a 64-bit argument takes the next even register pair
            registers += registers % 2;
            2
        } else {
            1
        };
        if registers > target.max_arg_regs() {
            return Err((StackArguments, "arguments passed on the stack are unsupported".into()));
        }
        arguments.push(arg_desc);
    }
    let safety = tcx
        .fn_sig(instance.def_id())
        .instantiate(tcx, instance.args)
        .skip_binder()
        .safety();
    Ok((
        name.into(),
        abi::Layout {
            output,
            args: arguments,
            is_unsafe: safety.is_unsafe(),
        },
    ))
}

fn qualified_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: rustc_hir::def_id::DefId,
    args: &'tcx [ty::GenericArg<'tcx>],
) -> String {
    let path = tcx.def_path_str_with_args(def, args);
    let crate_name = tcx.crate_name(def.krate);
    if path.starts_with(&format!("{crate_name}::")) {
        path
    } else {
        format!("{crate_name}::{path}")
    }
}

struct Capture;

impl Callbacks for Capture {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let destinations = env::var("NOCOMPILER_CAPTURE_PATH").expect("capture destination");
        let targets = env::var("NOCOMPILER_CAPTURE_TARGETS").expect("capture targets");
        let mut functions = BTreeMap::new();
        for id in tcx.hir_body_owners().map(|id| id.to_def_id()) {
            if matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                && !tcx.generics_of(id).requires_monomorphization(tcx)
            {
                functions.insert(qualified_path(tcx, id, &[]), Some(Instance::mono(tcx, id)));
            }
        }
        let targets: Vec<_> = targets.lines().collect();
        let mut instances = BTreeSet::new();
        for cgu in tcx.collect_and_partition_mono_items(()).codegen_units {
            for item in cgu.items().keys() {
                let MonoItem::Fn(instance) = *item else {
                    continue;
                };
                let name = tcx.symbol_name(instance).name;
                let path = qualified_path(tcx, instance.def_id(), instance.args);
                let bare = qualified_path(tcx, instance.def_id(), &[]);
                instances.insert(format!("{path}\t{name}"));
                for key in [name, path.as_str(), bare.as_str()] {
                    if targets.contains(&key) {
                        functions
                            .entry(key.to_owned())
                            .and_modify(|existing| {
                                if existing.is_some_and(|previous| previous != instance) {
                                    *existing = None;
                                }
                            })
                            .or_insert(Some(instance));
                    }
                }
            }
        }
        let mut layouts = String::new();
        let mut diagnostics = String::new();
        let mut inlining = String::new();
        let mut calls = String::new();
        let mut selected_mir = BTreeMap::new();
        for path in targets {
            let instance = match functions.get(path) {
                Some(&Some(def)) => def,
                Some(None) => {
                    diagnostics.push_str(&format!("{path}\tambiguous\tfunction path is ambiguous\n"));
                    continue;
                }
                None => {
                    diagnostics.push_str(&format!(
                        "{path}\tnot_found\tfunction was not found in the selected Cargo binary\n"
                    ));
                    continue;
                }
            };
            match capture_abi(tcx, instance).and_then(|(name, layout)| {
                Ok((name, layout.encode().map_err(|e| (abi::Unsupported::Argument, e))?))
            }) {
                Ok((name, layout)) => {
                    layouts.push_str(&format!("{path}\t{name}\t{layout}\n"));
                    if tcx.is_mir_available(instance.def_id()) {
                        let body = tcx.instance_mir(instance.def);
                        selected_mir.insert(name.clone(), instance);
                        let callees: BTreeSet<_> = body
                            .source_scopes
                            .iter()
                            .filter_map(|scope| scope.inlined)
                            .map(|(callee, _)| qualified_path(tcx, callee.def_id(), callee.args))
                            .collect();
                        for callee in callees {
                            inlining.push_str(&format!("{path}\t{callee}\n"));
                        }
                        let direct: BTreeSet<_> = body
                            .basic_blocks
                            .iter()
                            .filter_map(|block| match &block.terminator().kind {
                                TerminatorKind::Call { func, .. } => {
                                    match *func.ty(&body.local_decls, tcx).kind() {
                                        ty::FnDef(def, args) => {
                                            Some(qualified_path(tcx, def, args.skip_binder()))
                                        }
                                        _ => None,
                                    }
                                }
                                _ => None,
                            })
                            .collect();
                        for callee in direct {
                            calls.push_str(&format!("{path}\t{callee}\n"));
                        }
                    }
                }
                Err((kind, error)) => {
                    let error = error.replace(['\t', '\r', '\n'], " ");
                    diagnostics.push_str(&format!("{path}\t{}\t{error}\n", kind.code()));
                }
            }
        }
        let mut summaries = String::new();
        for (name, summary) in capture_mir::summarize_selected(tcx, &selected_mir) {
            summary.encode(&name, &mut summaries);
        }
        let result = std::fs::write(format!("{destinations}/abi.tsv"), layouts)
            .and_then(|()| std::fs::write(format!("{destinations}/mir-contracts.tsv"), summaries))
            .and_then(|()| std::fs::write(format!("{destinations}/unsupported.tsv"), diagnostics))
            .and_then(|()| std::fs::write(format!("{destinations}/inlined.tsv"), inlining))
            .and_then(|()| std::fs::write(format!("{destinations}/mir-calls.tsv"), calls))
            .and_then(|()| {
                std::fs::write(
                    format!("{destinations}/instances.tsv"),
                    instances.into_iter().collect::<Vec<_>>().join("\n"),
                )
            });
        if let Err(error) = result {
            tcx.dcx()
                .err(format!("NoCompiler: could not write annotations: {error}"));
        }
        Compilation::Continue
    }
}

/// Entry layouts of every monomorphic function of a dependency crate, so that the
/// frontend can check the linked callees of the selected functions.
struct DependencyCapture;

impl Callbacks for DependencyCapture {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let destination = env::var("NOCOMPILER_CAPTURE_PATH").expect("capture destination");
        let mut layouts = String::new();
        let mut unsupported = String::new();
        for id in tcx.hir_body_owners().map(|id| id.to_def_id()) {
            if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                || tcx.generics_of(id).requires_monomorphization(tcx)
            {
                continue;
            }
            let instance = Instance::mono(tcx, id);
            let path = qualified_path(tcx, id, &[]);
            match capture_abi(tcx, instance) {
                Ok((name, layout)) => match layout.encode() {
                    Ok(layout) => layouts.push_str(&format!("{path}\t{name}\t{layout}\n")),
                    Err(error) => unsupported.push_str(&format!("{path}\t{name}\t{error}\n")),
                },
                Err((kind, error)) => {
                    let error = error.replace(['\t', '\r', '\n'], " ");
                    let name = tcx.symbol_name(instance).name;
                    unsupported.push_str(&format!("{path}\t{name}\t{}: {error}\n", kind.code()));
                }
            }
        }
        let directory = format!("{destination}/dependency-abi");
        let crate_name = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE);
        let stem = format!("{directory}/{crate_name}-{}", std::process::id());
        let result = std::fs::create_dir_all(&directory)
            .and_then(|()| std::fs::write(format!("{stem}.tsv"), layouts))
            .and_then(|()| std::fs::write(format!("{stem}.unsupported"), unsupported));
        if let Err(error) = result {
            tcx.dcx()
                .err(format!("NoCompiler: could not write dependency layouts: {error}"));
        }
        Compilation::Continue
    }
}

/// A library crate for the verification target, compiled by Cargo as a dependency.
fn dependency(args: &[String]) -> bool {
    let expected = env::var("NOCOMPILER_RUST_TARGET")
        .unwrap_or_else(|_| "riscv64imac-unknown-none-elf".into());
    let target = args
        .windows(2)
        .any(|pair| pair[0] == "--target" && pair[1] == expected)
        || args
            .iter()
            .any(|arg| arg.strip_prefix("--target=") == Some(expected.as_str()));
    let library = args
        .windows(2)
        .any(|pair| pair[0] == "--crate-type" && matches!(pair[1].as_str(), "lib" | "rlib"));
    let linked = args
        .iter()
        .any(|arg| arg.strip_prefix("--emit=").is_some_and(|kinds| kinds.split(',').any(|k| k == "link")));
    env::var_os("NOCOMPILER_CAPTURE_PATH").is_some() && target && library && linked
}

fn main() -> ExitCode {
    let mut args: Vec<_> = env::args().skip(1).collect();
    if let Some(index) = args.iter().position(|arg| arg == "--nocompiler-capture") {
        args.remove(index);
        args.extend([
            "--sysroot".into(),
            env::var("NOCOMPILER_RUST_SYSROOT").expect("rustc sysroot"),
        ]);
        rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut Capture))
    } else if dependency(&args) {
        // The checked profile: no compressed instructions, and one codegen unit so that
        // the emitted assembly and IR are those of the linked object.
        for arg in &mut args {
            if let Some(kinds) = arg.strip_prefix("--emit=") {
                *arg = format!("--emit={kinds},asm,llvm-ir");
            }
        }
        match current_target() {
            abi::Target::Riscv64 => {
                args.extend(["-C", "target-feature=-c,-zca"].map(String::from));
            }
            abi::Target::Aarch64 => {
                args.extend(["-C", "target-feature=-neon"].map(String::from));
            }
            abi::Target::Thumb => {
                args.extend(
                    [
                        "-C",
                        "force-frame-pointers=no",
                        "-C",
                        "llvm-args=-align-loops=1",
                    ]
                    .map(String::from),
                );
            }
        }
        args.extend(["-C", "codegen-units=1", "--sysroot"].map(String::from));
        args.push(env::var("NOCOMPILER_RUST_SYSROOT").expect("rustc sysroot"));
        rustc_driver::catch_with_exit_code(|| {
            rustc_driver::run_compiler(&args, &mut DependencyCapture)
        })
    } else {
        use std::os::unix::process::CommandExt;
        let error = std::process::Command::new(&args[0]).args(&args[1..]).exec();
        eprintln!("cannot run {}: {error}", args[0]);
        ExitCode::FAILURE
    }
}
