//! Shared Charon LLBC JSON inspection and rewrite helpers.

use std::fs;
use std::path::Path;

use serde::Deserialize;
use serde_json::{Map, Value, json};

/// Returns `Err` with context if `condition` is false.
pub(crate) fn require(condition: bool, context: &str, message: impl AsRef<str>) -> Result<(), String> {
    if condition {
        Ok(())
    } else {
        Err(format!("{context}: {}", message.as_ref()))
    }
}

/// Canonical `f64` type node in Charon LLBC JSON.
pub(crate) fn f64_ty() -> Value {
    json!({"Untagged": {"Literal": {"Float": "F64"}}})
}

/// Canonical `u64` type node in Charon LLBC JSON.
pub(crate) fn u64_ty() -> Value {
    json!({"Untagged": {"Literal": {"UInt": "U64"}}})
}

/// Canonical `bool` type node in Charon LLBC JSON.
pub(crate) fn bool_ty() -> Value {
    json!({"Untagged": {"Literal": "Bool"}})
}

/// Canonical unsigned scalar literal in Charon LLBC JSON.
pub(crate) fn unsigned_scalar(ty: &str, value: u128) -> Value {
    json!({"Scalar": {"Unsigned": [ty, value.to_string()]}})
}

/// Canonical shared slice indexing builtin call target.
pub(crate) fn shared_slice_index() -> Value {
    json!({"Builtin": {"Index": {"is_array": false, "mutability": "Shared", "is_range": false}}})
}

/// Canonical shared array indexing builtin call target.
pub(crate) fn shared_array_index() -> Value {
    json!({"Builtin": {"Index": {"is_array": true, "mutability": "Shared", "is_range": false}}})
}

/// Builds a Charon `Name` path from identifier segments.
pub(crate) fn named(parts: &[&str]) -> Vec<Value> {
    parts.iter().map(|part| json!({"Ident": [part, 0]})).collect()
}

/// Canonical empty Charon generic arguments object.
pub(crate) fn empty_args() -> Value {
    json!({"regions": [], "types": [], "const_generics": [], "trait_refs": []})
}

/// Canonical ADT type node with type arguments.
pub(crate) fn adt_ty(ident: Value, types: Vec<Value>) -> Value {
    json!({"Untagged": {"Adt": {"id": ident, "generics": {
        "regions": [], "types": types, "const_generics": [], "trait_refs": []
    }}}})
}

/// Canonical Rust function signature object.
pub(crate) fn function_type(inputs: Vec<Value>, output: Value) -> Value {
    json!({"is_unsafe": false, "abi": "Rust", "is_variadic": false, "inputs": inputs, "output": output})
}

/// Returns `true` if any nested object in `node` contains a `"Float"` key.
pub(crate) fn has_float(node: &Value) -> bool {
    match node {
        Value::Array(items) => items.iter().any(has_float),
        Value::Object(map) => map.contains_key("Float") || map.values().any(has_float),
        _ => false,
    }
}

/// Extracts the `ty` field of a single-key `Copy`/`Move`/`Const` operand.
pub(crate) fn operand_type<'a>(operand: &'a Value, context: &str) -> Result<&'a Value, String> {
    let map = operand
        .as_object()
        .ok_or_else(|| format!("{context}: operand is not an object"))?;
    require(
        map.len() == 1
            && map
                .keys()
                .all(|k| matches!(k.as_str(), "Copy" | "Move" | "Const")),
        context,
        "unexpected operand",
    )?;
    let inner = map.values().next().unwrap();
    Ok(&inner["ty"])
}

/// Returns the single non-null declaration whose exact `item_meta.name` equals `name`.
pub(crate) fn by_exact_name<'a>(
    decls: &'a [Value],
    name: &[Value],
    context: &str,
) -> Result<&'a Value, String> {
    let matches: Vec<&Value> = decls
        .iter()
        .filter(|d| !d.is_null() && d["item_meta"]["name"].as_array().is_some_and(|a| a.as_slice() == name))
        .collect();
    require(
        matches.len() == 1,
        context,
        format!("expected one declaration matching {name:?}, found {}", matches.len()),
    )?;
    Ok(matches[0])
}

/// Extracts identifier segments from a declaration's `item_meta.name`.
pub(crate) fn decl_ident_path(decl: &Value) -> Vec<String> {
    decl["item_meta"]["name"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|part| {
            part.get("Ident")
                .and_then(Value::as_array)
                .and_then(|arr| arr.first())
                .and_then(Value::as_str)
                .map(str::to_owned)
        })
        .collect()
}

/// Compares a declaration's identifier segments against `expected`.
pub(crate) fn decl_name_eq(decl: &Value, expected: &[&str]) -> bool {
    let parts = decl_ident_path(decl);
    parts.len() == expected.len() && parts.iter().zip(expected).all(|(a, b)| a == b)
}

/// Replaces `f64` type nodes with `u64`, rejecting any other `"Float"` key.
pub(crate) fn word_types(node: &Value, context: &str) -> Result<Value, String> {
    if *node == f64_ty() {
        return Ok(u64_ty());
    }
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(word_types(item, context)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            require(!map.contains_key("Float"), context, "unexpected float type or literal")?;
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), word_types(v, context)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

/// Removes a function declaration from `fun_decls` (setting slot to `null`),
/// `ordered_decls`, `item_names`, and `short_names`.
pub(crate) fn remove_fun_decl(ir: &mut Value, def_id: usize, context: &str) -> Result<(), String> {
    let funs = ir["fun_decls"]
        .as_array_mut()
        .ok_or_else(|| format!("{context}: missing fun_decls array"))?;
    require(def_id < funs.len(), context, "fun def_id out of bounds")?;
    funs[def_id] = Value::Null;

    let ordered_entry = json!({"Fun": {"NonRec": def_id}});
    let ordered = ir["ordered_decls"]
        .as_array_mut()
        .ok_or_else(|| format!("{context}: missing ordered_decls array"))?;
    let pos = ordered
        .iter()
        .position(|v| *v == ordered_entry)
        .ok_or_else(|| format!("{context}: fun {def_id} missing from ordered_decls"))?;
    ordered.remove(pos);

    let removed_key = json!({"Fun": def_id});
    for table in ["item_names", "short_names"] {
        if let Some(entries) = ir[table].as_array_mut() {
            entries.retain(|entry| entry["key"] != removed_key);
        }
    }
    Ok(())
}

/// Reads and parses a Charon LLBC JSON file without a 128-level recursion cap.
pub(crate) fn read_llbc(path: &Path) -> Result<Value, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let mut de = serde_json::Deserializer::from_str(&text);
    de.disable_recursion_limit();
    let value = Value::deserialize(&mut de)
        .map_err(|e| format!("invalid LLBC JSON in {}: {e}", path.display()))?;
    de.end()
        .map_err(|e| format!("trailing data in LLBC JSON {}: {e}", path.display()))?;
    Ok(value)
}

/// Serializes a modified Charon LLBC JSON document to disk.
pub(crate) fn write_llbc(path: &Path, doc: &Value) -> Result<(), String> {
    let text = serde_json::to_string(doc).map_err(|e| format!("cannot serialize LLBC: {e}"))?;
    fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// Appends `suffix` after every call-site occurrence of `name` followed by
/// whitespace, optionally skipping occurrences preceded by `"def "`.
pub(crate) fn replace_call_sites(
    source: &str,
    name: &str,
    suffix: &str,
    skip_after_def: bool,
) -> (String, usize) {
    let mut found = 0usize;
    let mut out = String::with_capacity(source.len() + 64);
    let bytes = source.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = source[pos..].find(name) {
        let start = pos + rel;
        let end = start + name.len();
        let before_ok = start == 0 || {
            let prev = bytes[start - 1];
            !(prev.is_ascii_alphanumeric() || prev == b'_' || prev == b'.')
        };
        let not_def = !skip_after_def || !source[..start].ends_with("def ");
        let after_ws = end < bytes.len() && bytes[end].is_ascii_whitespace();
        if before_ok && not_def && after_ws {
            out.push_str(&source[pos..end]);
            out.push_str(suffix);
            found += 1;
        } else {
            out.push_str(&source[pos..end]);
        }
        pos = end;
    }
    out.push_str(&source[pos..]);
    (out, found)
}

/// Extracts one contiguous Lean `inductive`/`structure`/`def` declaration block
/// (including leading `@[...]` attributes on immediately preceding lines).
pub(crate) fn lean_declaration_block<'a>(
    source: &'a str,
    name: &str,
    ctx: &str,
) -> Result<&'a str, String> {
    let mut offset = 0usize;
    let lines: Vec<(usize, &str)> = source
        .split_inclusive('\n')
        .map(|seg| {
            let cur = offset;
            offset += seg.len();
            (cur, seg)
        })
        .collect();
    for (idx, &(_, seg)) in lines.iter().enumerate() {
        let line = seg.strip_suffix('\n').unwrap_or(seg);
        let matched = ["inductive ", "structure ", "def "].iter().any(|kw| {
            line.strip_prefix(kw)
                .and_then(|rest| rest.strip_prefix(name))
                .is_some_and(|after| after.is_empty() || after.starts_with(' '))
        });
        if matched {
            let mut start_idx = idx;
            while start_idx > 0 {
                let prev = lines[start_idx - 1]
                    .1
                    .strip_suffix('\n')
                    .unwrap_or(lines[start_idx - 1].1);
                if prev.starts_with("@[") && prev.ends_with(']') {
                    start_idx -= 1;
                } else {
                    break;
                }
            }
            let start = lines[start_idx].0;
            let mut end_idx = idx;
            while end_idx + 1 < lines.len() {
                let next = lines[end_idx + 1]
                    .1
                    .strip_suffix('\n')
                    .unwrap_or(lines[end_idx + 1].1);
                if next.is_empty() {
                    break;
                }
                end_idx += 1;
            }
            let end = lines[end_idx].0
                + lines[end_idx]
                    .1
                    .strip_suffix('\n')
                    .unwrap_or(lines[end_idx].1)
                    .len();
            return Ok(&source[start..end]);
        }
    }
    Err(format!("{ctx}: missing Lean type {name}"))
}

/// Strips trailing spaces and tabs from every line while preserving newlines.
pub(crate) fn strip_trailing_blanks(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for segment in text.split_inclusive('\n') {
        if let Some(body) = segment.strip_suffix('\n') {
            out.push_str(body.trim_end_matches([' ', '\t']));
            out.push('\n');
        } else {
            out.push_str(segment.trim_end_matches([' ', '\t']));
        }
    }
    out
}

/// Checks or writes one generated Lean file relative to `proofs/`.
pub(crate) fn check_or_write_file(
    repo_root: &Path,
    rel_proof_path: &str,
    generated: &[u8],
    write: bool,
) -> Result<(), String> {
    let dest = repo_root.join("proofs").join(rel_proof_path);
    if write {
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
        }
        fs::write(&dest, generated)
            .map_err(|e| format!("cannot write {}: {e}", dest.display()))?;
        return Ok(());
    }
    let committed = fs::read(&dest)
        .map_err(|e| format!("missing committed {}: {e}", dest.display()))?;
    if committed != generated {
        let detail = first_line_diff(&committed, generated);
        return Err(format!(
            "generated Lean differs from committed {}{detail}",
            dest.display()
        ));
    }
    Ok(())
}

fn first_line_diff(committed: &[u8], generated: &[u8]) -> String {
    let Ok(c_str) = std::str::from_utf8(committed) else {
        return String::new();
    };
    let Ok(g_str) = std::str::from_utf8(generated) else {
        return String::new();
    };
    let token_eq = c_str.split_whitespace().eq(g_str.split_whitespace());
    let mut c_lines = c_str.lines();
    let mut g_lines = g_str.lines();
    let mut line_no = 1usize;
    loop {
        match (c_lines.next(), g_lines.next()) {
            (Some(c), Some(g)) if c == g => line_no += 1,
            (c, g) => {
                return format!(
                    " (tokens_equal={token_eq}, first diff line {line_no}:\n  committed: {c:?}\n  generated: {g:?})"
                );
            }
        }
    }
}
