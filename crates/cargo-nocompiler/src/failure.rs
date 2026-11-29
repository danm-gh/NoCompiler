//! Classify why a requested function was not proved, from structured results.
//!
//! The classes key benchmark aggregates, so they only use fields the checker
//! and the compiler adapters report as data, never diagnostic text.
use crate::build::Symbols;
use serde_json::{Value, json};
use std::collections::BTreeMap;

/// The failure class of a per-function result, or `None` when it was proved.
pub fn classify(
    entry: &Value,
    symbols: &Symbols,
    external: &BTreeMap<String, String>,
) -> Option<Value> {
    let status = entry["status"].as_str().unwrap_or("checker_error");
    let class = match status {
        "proved" | "proved_assuming" => return None,
        "unsupported" => format!(
            "unsupported/{}",
            entry["reason_code"].as_str().unwrap_or("unknown")
        ),
        "rejected" => {
            let rule = entry["error"]["rule"].as_str().unwrap_or("unknown");
            match entry["error"]["callee"].as_str() {
                Some(callee) if rule == "call-sig" => {
                    let kind = if external.contains_key(callee) {
                        "declared"
                    } else if symbols.contains_key(callee) {
                        "linked_without_contract"
                    } else {
                        "not_linked"
                    };
                    return Some(
                        json!({"class": format!("rejected/call-sig/{kind}"), "callee": callee}),
                    );
                }
                _ => format!("rejected/{rule}"),
            }
        }
        other => other.to_owned(),
    };
    Some(json!({ "class": class }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classes_use_structured_fields() {
        let symbols = Symbols::from([("panic".to_owned(), (0, 4))]);
        let external = BTreeMap::new();
        let call = json!({"status": "rejected", "error": {"rule": "call-sig", "callee": "panic"}});
        assert_eq!(
            classify(&call, &symbols, &external).unwrap()["class"],
            "rejected/call-sig/linked_without_contract"
        );
        let missing =
            json!({"status": "rejected", "error": {"rule": "call-sig", "callee": "gone"}});
        assert_eq!(
            classify(&missing, &symbols, &external).unwrap()["class"],
            "rejected/call-sig/not_linked"
        );
        let bounds = json!({"status": "rejected", "error": {"rule": "mem-bounds"}});
        assert_eq!(
            classify(&bounds, &symbols, &external).unwrap()["class"],
            "rejected/mem-bounds"
        );
        let abi = json!({"status": "unsupported", "reason_code": "result"});
        assert_eq!(
            classify(&abi, &symbols, &external).unwrap()["class"],
            "unsupported/result"
        );
        assert_eq!(
            classify(&json!({"status": "proved"}), &symbols, &external),
            None
        );
    }
}
