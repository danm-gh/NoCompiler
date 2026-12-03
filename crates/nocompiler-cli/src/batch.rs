//! Running several commands over one file and printing one document.
//!
//! Each entry uses the normal analysis command and its own options. The
//! response pairs each exit status and output with the command that produced it.

use std::ffi::OsString;
use std::path::Path;

use clap::Parser;

use crate::out::{Out, outln};
use crate::{AnalysisCommand, Cli, Common, exit};

/// Run a script of commands and print one JSON document.
pub fn run(
    w: &mut Out,
    common: &Common,
    script: Option<&Path>,
    commands: &[String],
) -> Result<u8, String> {
    let mut lines: Vec<String> = commands.to_vec();
    if let Some(path) = script {
        let text = if path == Path::new("-") {
            std::io::read_to_string(std::io::stdin()).map_err(|e| e.to_string())?
        } else {
            std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?
        };
        lines.extend(
            text.lines()
                .map(|l| l.split('#').next().unwrap_or("").trim().to_string())
                .filter(|l| !l.is_empty()),
        );
    }
    if lines.is_empty() {
        return Err("a batch needs commands: pass --command or --script".into());
    }

    let file = serde_json::json!(common.file.display().to_string());
    outln!(
        w,
        "{{\"schema\":\"nocompiler/1\",\"file\":{file},\"results\":["
    );
    let mut worst = exit::OK;
    for (index, line) in lines.iter().enumerate() {
        let (status, output) = one(common, line);
        worst = worst.max(status);
        let row = serde_json::json!({"command": line, "status": status, "output": output});
        let separator = if index + 1 == lines.len() { "" } else { "," };
        outln!(w, "  {row}{separator}");
    }
    outln!(w, "]}}");
    Ok(worst)
}

/// Use a nested analysis parse so other top-level commands cannot run in a batch.
fn one(common: &Common, line: &str) -> (u8, serde_json::Value) {
    let usage = |message: &str| (exit::USAGE, serde_json::Value::String(message.to_owned()));
    let Some(words) = split(line) else {
        return usage("a quote was never closed");
    };
    let Some((subcommand, rest)) = words.split_first() else {
        return usage("an empty command");
    };
    let file = if common.file.as_os_str().as_encoded_bytes().starts_with(b"-") {
        Path::new(".").join(&common.file)
    } else {
        common.file.clone()
    };
    let mut argv: Vec<OsString> = ["nocompiler", "analyze", subcommand]
        .map(OsString::from)
        .into();
    argv.push(file.into_os_string());
    argv.extend(rest.iter().map(OsString::from));

    let mut parsed = match Cli::try_parse_from(&argv) {
        Ok(parsed) => parsed,
        Err(e) => {
            let status = e.exit_code() as u8;
            let text = e.to_string();
            let output = if status == exit::OK {
                text
            } else {
                first_line(&text)
            };
            return (status, output.into());
        }
    };
    let Some(command) = parsed.command.analysis() else {
        return usage("expected an analysis command");
    };
    if matches!(
        command,
        AnalysisCommand::Batch { .. } | AnalysisCommand::Repl { .. }
    ) {
        return usage("batch and repl are unavailable inside a batch");
    }
    let Some(child) = command.common() else {
        return usage("expected a binary analysis command");
    };
    let mut defaults = Vec::new();
    // Insert options before positional command arguments, including any explicit `--`.
    // The parsed child tells us which values the entry supplied itself.
    for (flag, value) in [
        (
            "--arch",
            common
                .arch
                .as_ref()
                .filter(|_| child.arch.is_none())
                .map(OsString::from),
        ),
        (
            "--base",
            common
                .base
                .filter(|_| child.base.is_none())
                .map(|n| n.to_string().into()),
        ),
        (
            "--db",
            common
                .db
                .as_ref()
                .filter(|_| child.db.is_none())
                .map(|p| p.as_os_str().to_owned()),
        ),
        (
            "--threads",
            common
                .threads
                .filter(|_| child.threads.is_none())
                .map(|n| n.to_string().into()),
        ),
        (
            "--limit",
            common
                .limit
                .filter(|_| child.limit.is_none())
                .map(|n| n.to_string().into()),
        ),
        (
            "--budget",
            common
                .budget
                .filter(|_| child.budget.is_none())
                .map(|n| n.as_secs_f64().to_string().into()),
        ),
    ] {
        if let Some(value) = value {
            defaults.push(OsString::from(flag));
            defaults.push(value);
        }
    }
    for (flag, enabled) in [
        ("--json", !child.json),
        ("--no-scan", common.no_scan && !child.no_scan),
        ("--progress", common.progress && !child.progress),
    ] {
        if enabled {
            defaults.push(flag.into());
        }
    }
    if !defaults.is_empty() {
        argv.splice(3..3, defaults);
        parsed = match Cli::try_parse_from(&argv) {
            Ok(parsed) => parsed,
            Err(e) => return usage(&first_line(&e.to_string())),
        };
    }

    let mut buffer = Out::buffer();
    let status = match crate::run(&parsed, &mut buffer) {
        Ok(status) => status,
        Err(e) => return (exit::BAD_INPUT, e.into()),
    };
    let text = buffer.take();
    let output = if text.trim().is_empty() {
        serde_json::Value::Null
    } else {
        serde_json::from_str(&text).unwrap_or(serde_json::Value::String(text))
    };
    (status, output)
}

/// The words of a command line, respecting quotes.
pub fn split(line: &str) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut current = String::new();
    let mut quote: Option<char> = None;
    let mut any = false;
    for c in line.chars() {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (Some(_), c) => current.push(c),
            (None, '"') | (None, '\'') => {
                quote = Some(c);
                any = true;
            }
            (None, c) if c.is_whitespace() => {
                if !current.is_empty() || any {
                    out.push(std::mem::take(&mut current));
                    any = false;
                }
            }
            (None, c) => current.push(c),
        }
    }
    if quote.is_some() {
        return None;
    }
    if !current.is_empty() || any {
        out.push(current);
    }
    Some(out)
}

fn first_line(text: &str) -> String {
    text.lines()
        .find(|l| !l.trim().is_empty())
        .unwrap_or("")
        .trim_start_matches("error: ")
        .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quotes_keep_words_together() {
        let words = split("query 'functions where insns > 10'").expect("splits");
        assert_eq!(words, vec!["query", "functions where insns > 10"]);
    }

    #[test]
    fn an_unclosed_quote_is_an_error() {
        assert!(split("query 'oops").is_none());
    }

    #[test]
    fn an_empty_argument_survives_splitting() {
        let words = split("notes name main ''").expect("splits");
        assert_eq!(words.len(), 4);
        assert_eq!(words[3], "");
    }
}
