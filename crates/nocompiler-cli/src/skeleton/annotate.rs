//! Insert `#:` annotation lines into a skeleton from a spec file:
//!
//! ```text
//! lines before the first block    the header: put before the skeleton's first line
//! [header]                        (optional) starts the header explicitly
//! [at <label>]                    lines put right after that label, each indented by a tab
//! ```
//!
//! Blank spec lines are dropped. A block for a label the skeleton lacks, or two blocks for
//! one label, is an error. The skeleton's lines are copied unchanged.

/// A problem with the spec, at a 1-based line of the spec file.
#[derive(Debug, PartialEq, Eq)]
pub struct SpecError {
    pub line: usize,
    pub msg: String,
}

/// A label definition line: `.Lname:` or `name:`.
fn label_of(line: &str) -> Option<&str> {
    let name = line.trim_end().strip_suffix(':')?;
    let word = name.strip_prefix(".L").unwrap_or(name);
    (!word.is_empty() && word.chars().all(|c| c.is_alphanumeric() || c == '_')).then_some(name)
}

/// `[header]` or `[at LABEL]`.
fn block_name(line: &str) -> Option<Option<&str>> {
    let inner = line.trim_end().strip_prefix('[')?.strip_suffix(']')?;
    if inner == "header" {
        return Some(None);
    }
    let label = inner.strip_prefix("at ")?;
    (!label.is_empty() && !label.contains(char::is_whitespace)).then_some(Some(label))
}

/// The annotated text: the header, then the skeleton with each block after its label.
pub fn annotate(skeleton: &str, spec: &str) -> Result<String, Vec<SpecError>> {
    let mut header: Vec<&str> = vec![];
    // (label, spec line, lines, a repeated block: reported once, never placed)
    let mut blocks: Vec<(&str, usize, Vec<&str>, bool)> = vec![];
    let mut errors = vec![];
    let mut in_header = true;
    let mut header_seen = false;
    for (n, line) in spec.lines().enumerate() {
        match block_name(line) {
            Some(None) => {
                if header_seen || !header.is_empty() {
                    errors.push(SpecError {
                        line: n + 1,
                        msg: "a second header block".into(),
                    });
                }
                header_seen = true;
                in_header = true;
            }
            Some(Some(label)) => {
                let repeated = blocks.iter().any(|(l, _, _, _)| *l == label);
                if repeated {
                    errors.push(SpecError {
                        line: n + 1,
                        msg: format!("a second block for {label}"),
                    });
                }
                blocks.push((label, n + 1, vec![], repeated));
                in_header = false;
            }
            None if line.trim().is_empty() => {}
            None if in_header => header.push(line),
            None => blocks.last_mut().unwrap().2.push(line),
        }
    }
    let mut out: Vec<String> = header.iter().map(|l| l.to_string()).collect();
    let mut used = vec![false; blocks.len()];
    for line in skeleton.lines() {
        out.push(line.to_owned());
        if let Some(label) = label_of(line)
            && let Some(k) = blocks.iter().position(|(l, _, _, _)| *l == label)
            && !used[k]
        {
            used[k] = true;
            out.extend(blocks[k].2.iter().map(|l| format!("\t{l}")));
        }
    }
    for (k, (label, line, _, repeated)) in blocks.iter().enumerate() {
        if !used[k] && !repeated {
            errors.push(SpecError {
                line: *line,
                msg: format!("label {label} is not in the skeleton"),
            });
        }
    }
    if errors.is_empty() {
        Ok(out.join("\n") + "\n")
    } else {
        errors.sort_by_key(|e| e.line);
        Err(errors)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SKEL: &str = "\t.globl f\nf:\n\tnop  # 0\n.Lf_4:\n\tret  # 4\n";

    #[test]
    fn header_and_blocks() {
        let spec = "# about f\n#: fn f []\n\n[at .Lf_4]\n#: join [] where true\n\n[at f]\n#: x\n";
        assert_eq!(
            annotate(SKEL, spec).unwrap(),
            "# about f\n#: fn f []\n\t.globl f\nf:\n\t#: x\n\tnop  # 0\n.Lf_4:\n\t#: join [] where true\n\tret  # 4\n"
        );
    }

    #[test]
    fn missing_and_repeated_labels_are_errors() {
        let e = annotate(SKEL, "[at .Lf_8]\n#: a\n[at f]\n[at f]\n").unwrap_err();
        assert_eq!(
            e,
            vec![
                SpecError {
                    line: 1,
                    msg: "label .Lf_8 is not in the skeleton".into()
                },
                SpecError {
                    line: 4,
                    msg: "a second block for f".into()
                },
            ]
        );
    }

    #[test]
    fn an_empty_spec_copies_the_skeleton() {
        assert_eq!(annotate(SKEL, "").unwrap(), SKEL);
    }
}
