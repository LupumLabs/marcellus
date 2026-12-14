//! Pure-Rust NonZero scalar-validity adapter (replaces `adapt-whitney-nonzero.py`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use crate::llbc::{empty_args, named, require};

pub(crate) const NONZERO: &[&str] = &["core", "num", "nonzero"];
pub(crate) const NICHE: &[&str] = &["core", "num", "niche_types"];
pub(crate) const GETTER: &str =
    "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get";

pub(crate) struct NonZeroProfile {
    pub(crate) widths: &'static [u32],
    pub(crate) calls: &'static [(&'static [&'static str], u32, usize)],
}

pub(crate) const WHITNEY_VERDICT_PROFILE: NonZeroProfile = NonZeroProfile {
    widths: &[32, 64],
    calls: &[
        (&["max", "patch_curl", "decode_word"], 64, 1),
        (&["max", "patch_curl", "budget_word"], 32, 1),
        (&["max", "patch_curl", "chain", "witness", "target"], 32, 1),
    ],
};

pub(crate) const LEDGER_STEP_PROFILE: NonZeroProfile = NonZeroProfile {
    widths: &[64],
    calls: &[(&["max", "ledger_step", "verify"], 64, 8)],
};

pub(crate) const SWITCHED_QUADRATIC_PROFILE: NonZeroProfile = NonZeroProfile {
    widths: &[64],
    calls: &[(&["max", "switched_quadratic_read", "denominator_product"], 64, 2)],
};

pub(crate) fn adt_indexed(index: usize, types: Vec<Value>) -> Value {
    let mut generics = empty_args();
    generics["types"] = Value::Array(types);
    json!({"Untagged": {"Adt": {"id": {"Adt": index}, "generics": generics}}})
}

pub(crate) fn type_var(binding: &str, index: Value) -> Value {
    json!({"Untagged": {"TypeVar": {binding: index}}})
}

pub(crate) fn uint_scalar(bits: u32) -> Value {
    json!({"Untagged": {"Literal": {"UInt": format!("U{bits}")}}})
}

pub(crate) fn uint_const(bits: u32, value: u128) -> Value {
    json!({
        "kind": {"Literal": {"Scalar": {"Unsigned": [format!("U{bits}"), value.to_string()]}}},
        "ty": uint_scalar(bits),
    })
}

pub(crate) fn unique_decl<'a>(
    decls: &'a [Value],
    pred: impl Fn(&Value) -> bool,
    desc: &str,
    ctx: &str,
) -> Result<&'a Value, String> {
    let found: Vec<&Value> = decls.iter().filter(|d| !d.is_null() && pred(d)).collect();
    require(found.len() == 1, ctx, format!("expected one {desc}"))?;
    Ok(found[0])
}

pub(crate) fn private_field<'a>(
    ir: &'a Value,
    parts: &[&str],
    ctx: &str,
) -> Result<(&'a Value, &'a Value), String> {
    let full_name = parts.join("::");
    let target = Value::Array(named(parts));
    let decl = unique_decl(
        ir["type_decls"].as_array().ok_or("missing type_decls")?,
        |item| item["item_meta"]["name"] == target,
        &full_name,
        ctx,
    )?;
    let meta = &decl["item_meta"];
    require(
        meta["is_local"] == false && meta["opacity"] == "Transparent" && decl["src"] == "TopLevel",
        ctx,
        format!("expected a transparent core type for {full_name}"),
    )?;
    let fields = decl["kind"]
        .get("Struct")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    require(
        fields.len() == 1
            && fields[0]["name"].is_null()
            && fields[0]["attr_info"]["public"] == false,
        ctx,
        format!("expected one private unnamed field in {full_name}"),
    )?;
    Ok((decl, &fields[0]["ty"]))
}

pub(crate) fn check_wrapper_repr(
    ir: &Value,
    wrapper: &Value,
    sysroot: &Path,
    ctx: &str,
) -> Result<(), String> {
    let span = &wrapper["item_meta"]["span"];
    let location = &span["data"];
    let file_id = &location["file_id"];
    let source_file = unique_decl(
        ir["files"].as_array().ok_or("missing files")?,
        |f| &f["id"] == file_id,
        "NonZero declaration source file",
        ctx,
    )?;
    let relative = "library/core/src/num/nonzero.rs";
    require(
        source_file["crate_name"] == "core"
            && source_file["name"] == json!({"Local": format!("/rustc/{relative}")}),
        ctx,
        format!("expected the pinned core NonZero source file, got {source_file}"),
    )?;

    let declaration = "pub struct NonZero<T: ZeroablePrimitive>";
    let field = "T::NonZeroInner";
    let line = location["beg"]["line"]
        .as_u64()
        .ok_or_else(|| format!("{ctx}: missing NonZero line"))? as usize;
    let field_col = declaration.len() + 1;
    let expected_field_span = json!({
        "data": {
            "file_id": file_id,
            "beg": {"line": line, "col": field_col},
            "end": {"line": line, "col": field_col + field.len()},
        },
        "generated_from_span": null,
    });
    require(
        span["generated_from_span"].is_null()
            && location["beg"] == json!({"line": line, "col": 0})
            && location["end"] == json!({"line": line, "col": declaration.len()})
            && wrapper["kind"]["Struct"][0]["span"] == expected_field_span,
        ctx,
        "unexpected core NonZero declaration span",
    )?;

    let source_path = sysroot.join("lib/rustlib/src/rust").join(relative);
    let content = fs::read_to_string(&source_path).map_err(|e| {
        format!(
            "{ctx}: cannot read pinned nightly rust-src at {}: {e}",
            source_path.display()
        )
    })?;
    let lines: Vec<&str> = content.lines().collect();
    let decl_line = format!("{declaration}({field});");
    let declaration_block = [
        "#[stable(feature = \"generic_nonzero\", since = \"1.79.0\")]",
        "#[repr(transparent)]",
        "#[rustc_nonnull_optimization_guaranteed]",
        "#[rustc_diagnostic_item = \"NonZero\"]",
        &decl_line,
    ];
    require(
        line >= declaration_block.len()
            && lines[line - declaration_block.len()..line] == declaration_block,
        ctx,
        "expected #[repr(transparent)] on the pinned core NonZero declaration",
    )
}

pub(crate) fn check_getter(ir: &Value, wrapper_id: usize, ctx: &str) -> Result<usize, String> {
    let pref = named(NONZERO);
    let suf = named(&["get"]);
    let get = unique_decl(
        ir["fun_decls"].as_array().ok_or("missing fun_decls")?,
        |item| {
            item["item_meta"]["name"]
                .as_array()
                .is_some_and(|n| n.len() >= 3 && n[..3] == pref[..] && n[n.len() - 1..] == suf[..])
        },
        "core NonZero getter",
        ctx,
    )?;
    let meta = &get["item_meta"];
    let name = meta["name"].as_array().ok_or("missing getter name")?;
    let owner = &name[name.len() - 2]["Impl"]["Ty"];
    let bound_wrapper = adt_indexed(
        wrapper_id,
        vec![
            type_var("Bound", json!([0, 0])),
            type_var("Bound", json!([0, 1])),
        ],
    );
    require(
        name.len() == 5
            && owner["kind"] == "InherentImplBlock"
            && owner["skip_binder"] == bound_wrapper
            && meta["is_local"] == false
            && meta["opacity"] == "Transparent",
        ctx,
        "unexpected getter identity",
    )?;
    let params = get["generics"].as_object().ok_or("missing getter generics")?;
    let type_indices: Vec<u64> = params["types"]
        .as_array()
        .ok_or("missing getter type params")?
        .iter()
        .filter_map(|p| p["index"].as_u64())
        .collect();
    let other_nonempty = params.iter().any(|(k, v)| {
        k != "types" && v.as_array().is_some_and(|a| !a.is_empty())
    });
    require(
        type_indices == [0, 1] && !other_nonempty,
        ctx,
        "unexpected getter generic parameters",
    )?;
    let primitive = type_var("Free", json!(0));
    let wrapped = adt_indexed(
        wrapper_id,
        vec![primitive.clone(), type_var("Free", json!(1))],
    );
    require(
        get["signature"]
            == json!({
                "is_unsafe": false,
                "abi": "Rust",
                "is_variadic": false,
                "inputs": [wrapped],
                "output": primitive,
            }),
        ctx,
        "unexpected getter signature",
    )?;

    let body = get["body"]
        .get("Structured")
        .ok_or_else(|| format!("{ctx}: expected the Rust getter body"))?;
    let local_tys: Vec<&Value> = body["locals"]["locals"]
        .as_array()
        .ok_or("missing getter locals")?
        .iter()
        .map(|l| &l["ty"])
        .collect();
    require(
        body["locals"]["arg_count"] == 1 && local_tys == [&primitive, &wrapped],
        ctx,
        "unexpected getter locals",
    )?;
    let kinds: Vec<&Value> = body["body"]["statements"]
        .as_array()
        .ok_or("missing getter statements")?
        .iter()
        .map(|s| &s["kind"])
        .collect();
    let expected = [
        json!({"StorageLive": 0}),
        json!({"Assign": [
            {"kind": {"Local": 0}, "ty": primitive},
            {"UnaryOp": [
                {"Cast": {"Transmute": [wrapped, primitive]}},
                {"Copy": {"kind": {"Local": 1}, "ty": wrapped}},
            ]},
        ]}),
        json!({"StorageDead": 1}),
        json!("Return"),
    ];
    let expected_refs: Vec<&Value> = expected.iter().collect();
    require(
        kinds == expected_refs,
        ctx,
        "expected the Rust getter to return the transmuted argument",
    )?;
    Ok(get["def_id"].as_u64().unwrap() as usize)
}

pub(crate) fn visit_objects<'a>(node: &'a Value, out: &mut Vec<&'a Value>) {
    match node {
        Value::Array(items) => {
            for item in items {
                visit_objects(item, out);
            }
        }
        Value::Object(map) => {
            out.push(node);
            for child in map.values() {
                visit_objects(child, out);
            }
        }
        _ => {}
    }
}

fn check_calls(
    ir: &Value,
    getter_id: usize,
    wrapper_id: usize,
    inner: &BTreeMap<u32, usize>,
    profile: &NonZeroProfile,
    ctx: &str,
) -> Result<(), String> {
    let expected_map: BTreeMap<Vec<String>, (u32, usize)> = profile
        .calls
        .iter()
        .map(|(path, bits, count)| {
            (
                path.iter().map(|s| (*s).to_owned()).collect(),
                (*bits, *count),
            )
        })
        .collect();
    let mut counted: BTreeMap<Vec<String>, usize> = BTreeMap::new();
    let getter_ref = json!({"Fun": {"Regular": getter_id}});

    for decl in ir["fun_decls"].as_array().ok_or("missing fun_decls")? {
        if decl.is_null() {
            continue;
        }
        let mut nodes = Vec::new();
        visit_objects(&decl["body"], &mut nodes);
        let mut references: BTreeSet<usize> = BTreeSet::new();
        let mut direct: BTreeSet<usize> = BTreeSet::new();
        for node in nodes {
            if node.get("kind") == Some(&getter_ref) {
                references.insert(node as *const Value as usize);
            }
            let Some(call_obj) = node.get("Call") else {
                continue;
            };
            let call = &call_obj["call"];
            let Some(callee) = call["func"].get("Regular") else {
                continue;
            };
            if callee.get("kind") != Some(&getter_ref) {
                continue;
            }
            let names = decl["item_meta"]["name"]
                .as_array()
                .ok_or("missing caller name")?;
            let caller: Vec<String> = names
                .iter()
                .filter_map(|p| p.get("Ident").and_then(|a| a[0].as_str()).map(str::to_owned))
                .collect();
            let caller_refs: Vec<&str> = caller.iter().map(String::as_str).collect();
            let Some(&(bits, _)) = expected_map.get(&caller) else {
                return Err(format!("{ctx}: unexpected getter caller {names:?}"));
            };
            require(
                *names == named(&caller_refs) && decl["item_meta"]["is_local"] == true,
                ctx,
                format!("unexpected getter caller {names:?}"),
            )?;
            let word = uint_scalar(bits);
            let niche = adt_indexed(inner[&bits], vec![]);
            let mut expected_generics = empty_args();
            expected_generics["types"] = Value::Array(vec![word.clone(), niche.clone()]);
            let arguments = call["args"].as_array().ok_or("missing call args")?;
            let arg_ok = arguments.len() == 1
                && arguments[0].as_object().is_some_and(|m| {
                    m.len() == 1
                        && (m.contains_key("Copy") || m.contains_key("Move"))
                        && m.values().next().unwrap()["ty"]
                            == adt_indexed(wrapper_id, vec![word.clone(), niche.clone()])
                });
            require(
                callee["generics"] == expected_generics && arg_ok && call["dest"]["ty"] == word,
                ctx,
                format!("unexpected U{bits} getter call in {}", caller.join("::")),
            )?;
            direct.insert(callee as *const Value as usize);
            *counted.entry(caller).or_insert(0) += 1;
        }
        require(
            references == direct,
            ctx,
            "expected the getter to occur only in direct calls",
        )?;
    }

    let expected_counts: BTreeMap<Vec<String>, usize> = expected_map
        .into_iter()
        .map(|(k, (_, c))| (k, c))
        .collect();
    require(
        counted == expected_counts,
        ctx,
        format!("unexpected getter call counts {counted:?}"),
    )
}

pub(crate) fn prepare_nonzero(
    doc: &mut Value,
    sysroot: &Path,
    profile: &NonZeroProfile,
) -> Result<(), String> {
    let ctx = "NonZero capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(
        !has_errors && ir["crate_name"] == "max",
        ctx,
        "expected a clean Max capture",
    )?;

    let (wrapper_id, getter_id, niche_ids) = {
        let mut wrapper_path = NONZERO.to_vec();
        wrapper_path.push("NonZero");
        let (wrapper, field) = private_field(ir, &wrapper_path, ctx)?;
        require(
            *field == type_var("Free", json!(1))
                && wrapper["item_meta"]["diagnostic_item"] == "NonZero",
            ctx,
            "unexpected NonZero representation",
        )?;
        check_wrapper_repr(ir, wrapper, sysroot, ctx)?;
        let wrapper_id = wrapper["def_id"].as_u64().unwrap() as usize;
        let getter_id = check_getter(ir, wrapper_id, ctx)?;

        let mut niche_ids: BTreeMap<u32, usize> = BTreeMap::new();
        for &bits in profile.widths {
            let niche_name = format!("NonZeroU{bits}Inner");
            let mut niche_path = NICHE.to_vec();
            niche_path.push(&niche_name);
            let (decl, field) = private_field(ir, &niche_path, ctx)?;
            let max_val = (1u128 << bits) - 1;
            let expected_field = json!({"Untagged": {"Pattern": [
                uint_scalar(bits),
                {"Range": [uint_const(bits, 1), uint_const(bits, max_val)]},
            ]}});
            require(*field == expected_field, ctx, format!("unexpected U{bits} niche range"))?;
            let layouts = decl["layout"].as_array();
            let layout_ok = layouts.is_some_and(|ls| {
                !ls.is_empty()
                    && ls.iter().all(|l| {
                        l["value"]["size"] == (bits / 8)
                            && l["value"]["repr"]["transparent"] == true
                            && l["value"]["variant_layouts"]
                                == json!([{"field_offsets": [0], "tagger": [], "uninhabited": false}])
                    })
            });
            require(layout_ok, ctx, format!("unexpected U{bits} niche layout"))?;
            niche_ids.insert(bits, decl["def_id"].as_u64().unwrap() as usize);
        }
        check_calls(ir, getter_id, wrapper_id, &niche_ids, profile, ctx)?;
        (wrapper_id, getter_id, niche_ids)
    };
    let _ = wrapper_id;

    for &id in niche_ids.values() {
        ir["type_decls"][id]["kind"] = json!("Opaque");
        ir["type_decls"][id]["item_meta"]["opacity"] = json!("Foreign");
    }
    ir["fun_decls"][getter_id]["body"] = json!("Opaque");
    ir["fun_decls"][getter_id]["item_meta"]["opacity"] = json!("Foreign");
    Ok(())
}

/// Replaces a single line-anchored whitespace-normalized Lean declaration.
pub(crate) fn replace_lean_decl(
    source: &str,
    original: &str,
    replacement: &str,
    ctx: &str,
) -> Result<String, String> {
    let tokens: Vec<&str> = original.split_whitespace().collect();
    let label = original.lines().last().unwrap_or(original);
    if tokens.is_empty() {
        return Err(format!("{ctx}: empty declaration pattern"));
    }

    let bytes = source.as_bytes();
    let mut matches: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0usize;
    while pos <= bytes.len() {
        if let Some(end) = match_tokens_at(source, pos, &tokens) {
            matches.push((pos, end));
            // Advance past this match to mirror non-overlapping regex search.
            pos = end;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            if pos < bytes.len() {
                pos += 1;
            } else {
                break;
            }
        } else {
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            if pos < bytes.len() {
                pos += 1;
            } else {
                break;
            }
        }
    }

    require(
        matches.len() == 1,
        ctx,
        format!("expected one Lean declaration of {label} (found {})", matches.len()),
    )?;
    let (start, end) = matches[0];
    let mut out = String::with_capacity(source.len() + replacement.len());
    out.push_str(&source[..start]);
    out.push_str(replacement);
    out.push_str(&source[end..]);
    Ok(out)
}

fn match_tokens_at(source: &str, start: usize, tokens: &[&str]) -> Option<usize> {
    let bytes = source.as_bytes();
    if !source[start..].starts_with(tokens[0]) {
        return None;
    }
    let mut cursor = start + tokens[0].len();
    for tok in &tokens[1..] {
        let ws_start = cursor;
        while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
            cursor += 1;
        }
        if cursor == ws_start || !source[cursor..].starts_with(tok) {
            return None;
        }
        cursor += tok.len();
    }
    while cursor < bytes.len() && matches!(bytes[cursor], b' ' | b'\t') {
        cursor += 1;
    }
    if cursor == bytes.len() || bytes[cursor] == b'\n' {
        Some(cursor)
    } else {
        None
    }
}

pub(crate) fn bind_nonzero_lean(source: &str, profile: &NonZeroProfile) -> Result<String, String> {
    let ctx = "NonZero capture";
    let mut out = source.to_owned();
    for &bits in profile.widths {
        let name = format!("NonZeroU{bits}Inner");
        let qualified = format!("{}.{name}", NICHE.join("."));
        let attribute = format!("@[rust_type \"{}::{name}\"]", NICHE.join("::"));
        let orig = format!("{attribute}\naxiom {qualified} : Type");
        let repl = format!(
            "{attribute}\nabbrev {qualified} := {{ value : U{bits} // value ≠ 0#u{bits} }}"
        );
        out = replace_lean_decl(&out, &orig, &repl, ctx)?;
    }

    let attribute = format!("@[rust_fun \"{GETTER}\"]");
    let orig = format!(
        "{attribute}
axiom core.num.nonzero.NonZero.get
  {{T : Type}} {{Clause0_NonZeroInner : Type}} :
  core.num.nonzero.NonZero T Clause0_NonZeroInner → Result T"
    );
    let mut instances = String::new();
    for &bits in profile.widths {
        instances.push_str(&format!(
            "private instance : NonZeroRead core.num.niche_types.NonZeroU{bits}Inner U{bits} where
  read := Subtype.val

"
        ));
    }
    let repl = format!(
        "private class NonZeroRead (Inner : Type) (Word : outParam Type) where
  read : Inner → Word

{instances}{attribute}
def core.num.nonzero.NonZero.get {{T Inner : Type}} [NonZeroRead Inner T]
    (word : core.num.nonzero.NonZero T Inner) : Result T :=
  ok (NonZeroRead.read word)"
    );
    replace_lean_decl(&out, &orig, &repl, ctx)
}
