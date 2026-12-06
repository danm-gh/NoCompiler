use super::{check, parse};
use crate::certificate::{lean_bindings, lean_formula, lean_lin, lean_sig, point_table};
use crate::cli::CheckArgs;
use crate::lin::Names;
use crate::syntax::FnKind;
use crate::target::Target;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::process::ExitCode;

fn offsets(text: &[u16], start: u64, count: usize) -> Option<Vec<u64>> {
    let start = usize::try_from(start / 2).ok()?;
    let mut index = start;
    let mut offsets = vec![0];
    for _ in 0..count {
        let head = *text.get(index)?;
        index = index.checked_add(if head >= 0xe800 { 2 } else { 1 })?;
        if index > text.len() {
            return None;
        }
        offsets.push(2 * (index - start) as u64);
    }
    Some(offsets)
}

pub(crate) fn check_file(file: &str, source: &str, args: &CheckArgs) -> ExitCode {
    check_sources(file, [(file, source)], args)
}

pub(crate) fn check_sources<'a>(
    file: &str,
    sources: impl IntoIterator<Item = (&'a str, &'a str)>,
    args: &CheckArgs,
) -> ExitCode {
    let fail = |message: String| {
        eprintln!("{file}: {message}");
        ExitCode::FAILURE
    };
    if args.object.is_some() || args.states || args.certs {
        return fail(
            "Thumb assembly checking does not support --object, --states or --certs yet".into(),
        );
    }
    if args.image.is_none()
        && (args.export_lean.is_some() || args.export_json.is_some() || args.ledger.is_some())
    {
        return fail("Thumb assembly export needs a linked --image".into());
    }
    let mut declarations = Vec::new();
    let mut functions = Vec::new();
    for (path, source) in sources {
        match parse::parse(source) {
            Ok(program) => {
                declarations.extend(program.sigs);
                functions.extend(program.funcs);
            }
            Err(error) => return fail(format!("{path}:{}: {}", error.line, error.msg)),
        }
    }
    let mut names = Names::default();
    let (signatures, errors) = crate::program::resolve_signatures(
        &declarations,
        Target::Thumb,
        &mut names,
        &BTreeMap::new(),
        true,
        |_, error| error,
    );
    if let Some(error) = errors.first() {
        return fail(format!("{}: {}", error.line, error.msg));
    }

    let image = match args.image.as_deref() {
        Some(path) => {
            let result = std::fs::read(path)
                .map_err(|e| e.to_string())
                .and_then(|bytes| {
                    if Target::of_elf(&bytes) != Some(Target::Thumb) {
                        return Err("expected a Thumb ELF32 image".into());
                    }
                    Ok((
                        crate::object::text_halfwords(&bytes)?,
                        crate::object::symbol_addresses(&bytes)?,
                        crate::object::symbol_sizes(&bytes)?,
                    ))
                });
            match result {
                Ok(image) => Some(image),
                Err(err) => return fail(format!("{path}: {err}")),
            }
        }
        None => None,
    };
    let mut out = String::from(
        "import NoCompiler.Armv7em.Sound.Main\n\nopen NoCompiler NoCompiler.Armv7em\n",
    );
    let safe: Vec<_> = signatures
        .values()
        .filter(|s| s.kind == FnKind::Safe)
        .map(|s| s.name.as_str())
        .collect();
    let dependencies = |name: &str| -> Vec<String> {
        functions
            .iter()
            .filter(|f| f.name == name)
            .flat_map(|f| &f.instrs)
            .filter_map(|p| match &p.instr {
                parse::Instr::Bl { target } => Some(target.clone()),
                _ => None,
            })
            .collect()
    };
    let (order, blocked) = crate::cfg::callee_order(
        &safe,
        dependencies,
        |_| false,
        crate::cfg::CalleeOrder::FirstReady,
    );
    if !blocked.is_empty() {
        return fail(format!(
            "missing safe callee or recursive call among {}",
            blocked.join(", ")
        ));
    }
    let has_calls = safe.iter().any(|name| !dependencies(name).is_empty());
    if image.is_some() {
        for sig in safe.iter().map(|name| &signatures[*name]) {
            let _ = writeln!(
                out,
                "def sig_{} : NoCompiler.Typed.Sig := {}",
                sig.name,
                lean_sig(sig)
            );
        }
    }
    let mut checked = Vec::new();
    for sig in order.iter().map(|name| &signatures[*name]) {
        let mut bodies = functions.iter().filter(|f| f.name == sig.name);
        let Some(func) = bodies.next() else {
            return fail(format!("missing body for {}", sig.name));
        };
        if bodies.next().is_some() {
            return fail(format!("multiple bodies for {}", sig.name));
        }
        if !sig
            .name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return fail(format!("unsupported function name {}", sig.name));
        }
        let record = match check::function(func, sig, &signatures, &mut names) {
            Ok(record) => record,
            Err(error) => {
                eprintln!(
                    "{}: rejected [{}] at line {}: {}",
                    sig.name,
                    error.rule.as_str(),
                    error.line,
                    error.msg
                );
                return ExitCode::FAILURE;
            }
        };
        if let Some(((base, text), symbols, sizes)) = &image {
            let explicit_ownership = func.instrs.iter().flat_map(|point| &point.annots)
                .any(|(_, annotation)| matches!(annotation, crate::syntax::Annot::Inv(inv) if inv.owns.is_some()));
            if !check::supports_lean(sig) || explicit_ownership {
                return fail(format!(
                    "{}: contract requires a Thumb Lean certificate extension",
                    sig.name
                ));
            }
            let Some(&entry) = symbols.get(&sig.name) else {
                return fail(format!("{} is missing from the linked image", sig.name));
            };
            let Some(size_offsets) = entry
                .checked_sub(*base)
                .filter(|delta| delta % 2 == 0)
                .and_then(|delta| offsets(text, delta, record.points.len()))
            else {
                return fail(format!("{} has an invalid instruction range", sig.name));
            };
            if sizes
                .get(&sig.name)
                .is_some_and(|&size| size != 0 && Some(&size) != size_offsets.last())
            {
                return fail(format!(
                    "{}: source instruction count does not span the linked symbol",
                    sig.name
                ));
            }
            let id = &sig.name;
            let mut callees = Vec::new();
            for target in dependencies(id)
                .into_iter()
                .collect::<std::collections::BTreeSet<_>>()
            {
                let Some(address) = symbols.get(&target) else {
                    return fail(format!("{target} is missing from the linked image"));
                };
                callees.push(format!("(0x{address:x}#32, sig_{target})"));
            }
            let points = point_table(
                &mut out,
                id,
                "Ty",
                record
                    .points
                    .iter()
                    .enumerate()
                    .filter_map(|(index, point)| point.as_ref().map(|point| (index, point))),
                |_, point| {
                    let registers = lean_bindings(&point.regs);
                    let facts = point
                        .facts
                        .iter()
                        .map(lean_formula)
                        .collect::<Vec<_>>()
                        .join(", ");
                    let slots = lean_bindings(&point.slots.wide);
                    let flags = point.extra.as_ref().map_or_else(
                        || "none".into(),
                        |cmp| {
                            format!(
                                "some {{ sub := true, a := {}, b := {} }}",
                                lean_lin(&cmp.left),
                                lean_lin(&cmp.right)
                            )
                        },
                    );
                    format!(
                        "{{ regs := {registers}, facts := [{facts}], slots4 := {slots}, flags := {flags} }}"
                    )
                },
            );
            let loops = record
                .loops
                .iter()
                .map(|lp| {
                    let vars: Vec<_> = lp.vars.iter().map(|v| v.0).collect();
                    format!(
                        "{{ head := {}, last := {}, vars := {vars:?}, meas := {} }}",
                        lp.head,
                        lp.last,
                        lean_lin(&lp.measure)
                    )
                })
                .collect::<Vec<_>>();
            let kept = record
                .kept
                .iter()
                .map(|(r, v)| format!("({r}, {})", v.0))
                .collect::<Vec<_>>();
            let _ = writeln!(
                out,
                "def fn_{id} : Fn where\n  sig := sig_{id}\n  entry := 0x{entry:x}#32\n  offsets := {size_offsets:?}\n  regVar := [{}]\n  fresh := {}\n  types := [{}]\n  callees := [{}]\n  loops := [{}]",
                kept.join(", "),
                record.fresh,
                points.join(", "),
                callees.join(", "),
                loops.join(", "),
            );
        }
        checked.push(&sig.name);
    }
    if checked.is_empty() {
        return fail("no safe Thumb functions have a signature".into());
    }
    if image.is_some() {
        if has_calls {
            let functions = order
                .iter()
                .map(|name| format!("fn_{name}"))
                .collect::<Vec<_>>();
            let _ = writeln!(out, "def program : List Fn := [{}]", functions.join(", "));
        }
        return crate::cli::check_thumb_lean(file, &out, args, has_calls);
    }
    for name in checked {
        println!("{name}: checked (Thumb assembly)");
    }
    ExitCode::SUCCESS
}
