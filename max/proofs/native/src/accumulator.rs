//! Pure-Rust adapters for `compact-update`, `accumulator`, `combine`, `words`,
//! and `rescan`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use merci::capture::extract::{CharonArgs, run_aeneas_raw, run_charon_raw};
use merci::capture::toolchain::{ScratchDir, VerifiedToolchain};
use serde_json::{Map, Value, json};

use crate::llbc::{
    adt_ty, bool_ty, by_exact_name, check_or_write_file, empty_args, f64_ty, function_type,
    has_float, named, operand_type, read_llbc, remove_fun_decl, require, shared_slice_index,
    u64_ty, unsigned_scalar, word_types, write_llbc,
};
use crate::simple::MAX_RUSTC_FLAGS;

// ---------------------------------------------------------------------------
// compact-update
// ---------------------------------------------------------------------------

pub(crate) fn run_compact_update(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-compact-update", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("compact_update_float.llbc");
    let llbc_out = scratch.path().join("compact_update_source.llbc");
    let raw = scratch.path().join("raw");
    fs::create_dir_all(&raw).map_err(|e| e.to_string())?;

    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &llbc_in,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--start-from",
                "crate::sum::add_compact",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_compact_update_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxCompactUpdateSource",
        "Max/Generated/CompactUpdateSource",
        true,
        true,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/CompactUpdateSource");
    let types = fs::read(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs = fs::read(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    check_or_write_file(repo_root, "Max/Generated/CompactUpdateSource/Types.lean", &types, write)?;
    check_or_write_file(repo_root, "Max/Generated/CompactUpdateSource/Funs.lean", &funs, write)?;
    Ok(2)
}

fn max_annotated_id(node: &Value) -> u64 {
    match node {
        Value::Array(items) => items.iter().map(max_annotated_id).max().unwrap_or(0),
        Value::Object(map) => {
            let own = map.get("id").and_then(Value::as_u64).unwrap_or(0);
            let child = map.values().map(max_annotated_id).max().unwrap_or(0);
            own.max(child)
        }
        _ => 0,
    }
}

fn rename_binary64(ir: &mut Value, def_id: usize, name: &str) {
    let path = Value::Array(named(&["max", "binary64", name]));
    let short = Value::Array(named(&[name]));
    ir["fun_decls"][def_id]["item_meta"]["name"] = path.clone();
    ir["fun_decls"][def_id]["item_meta"]["attr_info"]["attributes"] = json!([]);
    let key = json!({"Fun": def_id});
    for (field, val) in [("item_names", path), ("short_names", short)] {
        if let Some(arr) = ir[field].as_array_mut() {
            arr.retain(|e| e["key"] != key);
            arr.push(json!({"key": key, "value": val}));
        }
    }
}

fn adapt_compact_update_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "compact update capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;

    let funs = ir["fun_decls"].as_array().ok_or("missing fun_decls")?;
    let types = ir["type_decls"].as_array().ok_or("missing type_decls")?;
    let traits = ir["trait_decls"].as_array().ok_or("missing trait_decls")?;
    let impls = ir["trait_impls"].as_array().ok_or("missing trait_impls")?;
    require(
        funs.len() == 8
            && funs
                .iter()
                .enumerate()
                .all(|(i, f)| !f.is_null() && f["def_id"].as_u64() == Some(i as u64)),
        ctx,
        "unexpected function declarations",
    )?;
    require(
        types.len() == 3 && ir["global_decls"].as_array().is_some_and(Vec::is_empty),
        ctx,
        "unexpected data declarations",
    )?;

    let option_id = json!({"Adt": by_exact_name(types, &named(&["core", "option", "Option"]), ctx)?["def_id"]});
    let flow_id = json!({"Adt": by_exact_name(types, &named(&["core", "ops", "control_flow", "ControlFlow"]), ctx)?["def_id"]});
    let infallible = adt_ty(
        json!({"Adt": by_exact_name(types, &named(&["core", "convert", "Infallible"]), ctx)?["def_id"]}),
        vec![],
    );
    let returned = adt_ty(option_id.clone(), vec![adt_ty(json!("Tuple"), vec![f64_ty(), f64_ty()])]);
    let compact_id = by_exact_name(funs, &named(&["max", "sum", "add_compact"]), ctx)?["def_id"]
        .as_u64()
        .unwrap() as usize;
    let two_sum_id = by_exact_name(funs, &named(&["max", "sum", "two_sum"]), ctx)?["def_id"]
        .as_u64()
        .unwrap() as usize;
    for (id, arity) in [(compact_id, 3usize), (two_sum_id, 2usize)] {
        let decl = &funs[id];
        require(
            decl["item_meta"]["is_local"] == true
                && decl["signature"] == function_type(vec![f64_ty(); arity], returned.clone())
                && decl["body"].get("Structured").is_some(),
            ctx,
            "unexpected local kernel signature or body",
        )?;
    }

    let float_method = |mname: &str, result: Value| -> Result<usize, String> {
        let matches: Vec<&Value> = funs
            .iter()
            .filter(|d| {
                d["item_meta"]["name"].as_array().is_some_and(|p| {
                    p.len() == 4
                        && p[..2] == named(&["core", "f64"])[..]
                        && p[3..] == named(&[mname])[..]
                })
            })
            .collect();
        require(matches.len() == 1, ctx, format!("expected one f64::{mname}"))?;
        let d = matches[0];
        let imp = &d["item_meta"]["name"][2]["Impl"]["Ty"];
        require(
            imp["skip_binder"] == f64_ty()
                && imp["kind"] == "InherentImplBlock"
                && d["signature"] == function_type(vec![f64_ty()], result),
            ctx,
            format!("unexpected f64::{mname} signature"),
        )?;
        Ok(d["def_id"].as_u64().unwrap() as usize)
    };

    let option_method = |tr: &str,
                         params: Vec<Value>,
                         mname: &str,
                         inputs: Vec<Value>,
                         output: Value|
     -> Result<usize, String> {
        let trait_id = by_exact_name(traits, &named(&["core", "ops", "try_trait", tr]), ctx)?["def_id"]
            .clone();
        let trait_ref = json!({"id": trait_id, "generics": {
            "regions": [], "types": params, "const_generics": [], "trait_refs": []
        }});
        let matches: Vec<&Value> = impls
            .iter()
            .filter(|im| im["impl_trait"] == trait_ref)
            .collect();
        require(matches.len() == 1, ctx, format!("expected Option impl of {tr}"))?;
        let imp = matches[0];
        let mut path = named(&["core", "option"]);
        path.push(json!({"Impl": {"Trait": imp["def_id"]}}));
        path.push(json!({"Ident": [mname, 0]}));
        let decl = by_exact_name(funs, &path, ctx)?;
        let def_id = decl["def_id"].as_u64().unwrap() as usize;
        let in_methods = imp["methods"]
            .as_array()
            .is_some_and(|ms| ms.iter().any(|m| m["skip_binder"]["id"].as_u64() == Some(def_id as u64)));
        require(
            decl["signature"] == function_type(inputs, output) && in_methods,
            ctx,
            format!("unexpected Option::{mname} signature"),
        )?;
        Ok(def_id)
    };

    let type_param = json!({"Untagged": {"TypeVar": {"Free": 0}}});
    let param_opt = adt_ty(option_id.clone(), vec![type_param.clone()]);
    let residual = adt_ty(option_id.clone(), vec![infallible]);
    let branch_id = option_method(
        "Try",
        vec![param_opt.clone()],
        "branch",
        vec![param_opt.clone()],
        adt_ty(flow_id.clone(), vec![residual.clone(), type_param.clone()]),
    )?;
    let from_output_id = option_method(
        "Try",
        vec![param_opt.clone()],
        "from_output",
        vec![type_param.clone()],
        param_opt.clone(),
    )?;
    let from_residual_id = option_method(
        "FromResidual",
        vec![param_opt.clone(), residual.clone()],
        "from_residual",
        vec![residual.clone()],
        param_opt,
    )?;
    let abs_id = float_method("abs", f64_ty())?;
    let finite_id = float_method("is_finite", bool_ty())?;
    let swap_decl = by_exact_name(funs, &named(&["core", "mem", "swap"]), ctx)?;
    let swap_id = swap_decl["def_id"].as_u64().unwrap() as usize;
    let swap_inputs = vec![
        json!({"Untagged": {"Ref": [{"Var": {"Free": 0}}, type_param, "Mut"]}}),
        json!({"Untagged": {"Ref": [{"Var": {"Free": 1}}, type_param, "Mut"]}}),
    ];
    require(
        swap_decl["signature"] == function_type(swap_inputs, adt_ty(json!("Tuple"), vec![])),
        ctx,
        "unexpected mem::swap signature",
    )?;
    for id in [branch_id, from_output_id, from_residual_id, abs_id, finite_id, swap_id] {
        require(
            funs[id]["body"] == "Opaque" && funs[id]["item_meta"]["is_local"] == false,
            ctx,
            "expected only recognized std leaves",
        )?;
    }

    let allowed_calls: BTreeSet<usize> =
        [two_sum_id, branch_id, from_residual_id, abs_id, finite_id, swap_id]
            .into_iter()
            .collect();
    let expected_match_ty = adt_ty(
        flow_id,
        vec![residual, adt_ty(json!("Tuple"), vec![f64_ty(), f64_ty()])],
    );

    rename_binary64(ir, abs_id, "abs");
    rename_binary64(ir, finite_id, "is_finite");

    let operators: &[(Value, &str, Value)] = &[
        (json!({"Add": "Wrap"}), "add", f64_ty()),
        (json!({"Sub": "Wrap"}), "sub", f64_ty()),
        (json!("Lt"), "lt", bool_ty()),
        (json!("Eq"), "eq", bool_ty()),
        (json!("Ne"), "ne", bool_ty()),
    ];
    let abs_template = ir["fun_decls"][abs_id].clone();
    let mut operator_ids: BTreeMap<String, usize> = BTreeMap::new();
    let mut prepend_ordered = Vec::new();
    for (_, name, out_ty) in operators {
        let new_id = ir["fun_decls"].as_array().unwrap().len();
        let mut decl = abs_template.clone();
        decl["def_id"] = json!(new_id);
        decl["signature"] = function_type(vec![f64_ty(), f64_ty()], out_ty.clone());
        ir["fun_decls"].as_array_mut().unwrap().push(decl);
        rename_binary64(ir, new_id, name);
        operator_ids.insert((*name).to_owned(), new_id);
        prepend_ordered.push(json!({"Fun": {"NonRec": new_id}}));
    }
    let ordered = ir["ordered_decls"].as_array_mut().unwrap();
    prepend_ordered.extend(ordered.iter().cloned());
    *ordered = prepend_ordered;

    let mut next_block = max_annotated_id(&ir["fun_decls"][compact_id]["body"])
        .max(max_annotated_id(&ir["fun_decls"][two_sum_id]["body"]))
        + 1;
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut operator_spans: BTreeMap<usize, Value> = BTreeMap::new();

    for id in [compact_id, two_sum_id] {
        let mut body = ir["fun_decls"][id]["body"].clone();
        adapt_cu_block(
            &mut body["Structured"]["body"],
            &allowed_calls,
            &expected_match_ty,
            operators,
            &operator_ids,
            &mut next_block,
            &mut counts,
            &mut operator_spans,
        )?;
        ir["fun_decls"][id]["body"] = word_types_with_zero(&body, &mut counts, ctx)?;
    }
    for (id, span) in operator_spans {
        ir["fun_decls"][id]["item_meta"]["span"] = span;
    }
    for decl in ir["fun_decls"].as_array_mut().unwrap() {
        decl["signature"] = word_types_with_zero(&decl["signature"], &mut counts, ctx)?;
    }

    let expected_counts: BTreeMap<String, usize> = [
        ("add", 2),
        ("sub", 1),
        ("lt", 1),
        ("eq", 1),
        ("ne", 1),
        ("positive zero", 2),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_owned(), v))
    .collect();
    require(
        counts == expected_counts,
        ctx,
        format!("unexpected arithmetic or literal counts {counts:?}"),
    )?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn adapt_cu_block(
    block: &mut Value,
    allowed_calls: &BTreeSet<usize>,
    expected_match_ty: &Value,
    operators: &[(Value, &str, Value)],
    operator_ids: &BTreeMap<String, usize>,
    next_block: &mut u64,
    counts: &mut BTreeMap<String, usize>,
    operator_spans: &mut BTreeMap<usize, Value>,
) -> Result<(), String> {
    let ctx = "compact update capture";
    let statements = block["statements"].as_array_mut().ok_or("missing statements")?;
    for stmt in statements {
        let span = stmt["span"].clone();
        let kind = stmt.get_mut("kind").ok_or("missing kind")?;
        if *kind == "Return" || *kind == "UnwindResume" {
            continue;
        }
        let map = kind
            .as_object()
            .ok_or_else(|| format!("{ctx}: unsupported statement {kind}"))?;
        require(map.len() == 1, ctx, format!("unsupported statement {kind}"))?;
        if kind.get("Switch").is_some() {
            let sw = kind.get_mut("Switch").unwrap();
            if let Some(arr) = sw.get_mut("If").and_then(Value::as_array_mut) {
                require(operand_type(&arr[0], ctx)? == &bool_ty(), ctx, "expected boolean conditional")?;
                let (yes_s, no_s) = arr.split_at_mut(2);
                adapt_cu_block(
                    &mut yes_s[1],
                    allowed_calls,
                    expected_match_ty,
                    operators,
                    operator_ids,
                    next_block,
                    counts,
                    operator_spans,
                )?;
                adapt_cu_block(
                    &mut no_s[0],
                    allowed_calls,
                    expected_match_ty,
                    operators,
                    operator_ids,
                    next_block,
                    counts,
                    operator_spans,
                )?;
            } else {
                require(
                    sw.as_object().is_some_and(|m| m.len() == 1 && m.contains_key("Match")),
                    ctx,
                    "unsupported switch",
                )?;
                let arr = sw["Match"].as_array_mut().unwrap();
                require(
                    arr[0]["ty"] == *expected_match_ty,
                    ctx,
                    "expected match on Option branch result",
                )?;
                for pair in arr[1].as_array_mut().unwrap() {
                    adapt_cu_block(
                        &mut pair[1],
                        allowed_calls,
                        expected_match_ty,
                        operators,
                        operator_ids,
                        next_block,
                        counts,
                        operator_spans,
                    )?;
                }
                if !arr[2].is_null() {
                    adapt_cu_block(
                        &mut arr[2],
                        allowed_calls,
                        expected_match_ty,
                        operators,
                        operator_ids,
                        next_block,
                        counts,
                        operator_spans,
                    )?;
                }
            }
        } else if kind.get("Call").is_some() {
            let target = kind["Call"]["call"]["func"]
                .get("Regular")
                .and_then(|r| r.get("kind"))
                .and_then(|k| k.get("Fun"))
                .and_then(|f| f.get("Regular"))
                .and_then(Value::as_u64)
                .map(|id| id as usize);
            require(
                target.is_some_and(|id| allowed_calls.contains(&id)),
                ctx,
                format!("unsupported call {target:?}"),
            )?;
            adapt_cu_block(
                &mut kind["Call"]["on_unwind"],
                allowed_calls,
                expected_match_ty,
                operators,
                operator_ids,
                next_block,
                counts,
                operator_spans,
            )?;
        } else if kind.get("Assign").is_some() {
            let dest = kind["Assign"][0].clone();
            let expr = kind["Assign"][1].clone();
            let expr_map = expr.as_object().ok_or("unexpected assignment")?;
            require(expr_map.len() == 1, ctx, "unexpected assignment")?;
            if let Some(binop) = expr_map.get("BinaryOp").and_then(Value::as_array) {
                let (op, left, right) = (&binop[0], &binop[1], &binop[2]);
                let matching: Vec<(&str, &Value)> = operators
                    .iter()
                    .filter(|(pat, _, _)| pat == op)
                    .map(|(_, n, o)| (*n, o))
                    .collect();
                require(
                    matching.len() == 1
                        && operand_type(left, ctx)? == &f64_ty()
                        && operand_type(right, ctx)? == &f64_ty(),
                    ctx,
                    format!("unsupported binary64 operation {op}"),
                )?;
                let (name, out_ty) = matching[0];
                require(dest["ty"] == *out_ty, ctx, format!("unexpected type of {name} result"))?;
                *counts.entry(name.to_owned()).or_insert(0) += 1;
                let ident = operator_ids[name];
                operator_spans.insert(ident, span.clone());
                *kind = json!({"Call": {
                    "call": {
                        "func": {"Regular": {"kind": {"Fun": {"Regular": ident}}, "generics": empty_args()}},
                        "args": [left, right],
                        "dest": dest,
                    },
                    "on_unwind": {"span": span, "id": *next_block, "statements": []},
                }});
                *next_block += 1;
            } else {
                require(
                    expr_map
                        .keys()
                        .all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate")),
                    ctx,
                    "unsupported assignment",
                )?;
            }
        } else {
            require(
                map.keys()
                    .all(|k| matches!(k.as_str(), "StorageLive" | "StorageDead" | "Borrowck")),
                ctx,
                format!("unsupported statement {kind}"),
            )?;
        }
    }
    Ok(())
}

fn word_types_with_zero(
    node: &Value,
    counts: &mut BTreeMap<String, usize>,
    ctx: &str,
) -> Result<Value, String> {
    if *node == f64_ty() {
        return Ok(u64_ty());
    }
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(word_types_with_zero(item, counts, ctx)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            if map.contains_key("Float") {
                require(
                    *node == json!({"Float": {"value": "0", "ty": "F64"}}),
                    ctx,
                    "unsupported float literal or type",
                )?;
                *counts.entry("positive zero".to_owned()).or_insert(0) += 1;
                return Ok(unsigned_scalar("U64", 0));
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), word_types_with_zero(v, counts, ctx)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

// ---------------------------------------------------------------------------
// accumulator
// ---------------------------------------------------------------------------

pub(crate) fn run_accumulator(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-accumulator", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("accumulator_float.llbc");
    let llbc_out = scratch.path().join("accumulator_source.llbc");
    let raw = scratch.path().join("raw");
    fs::create_dir_all(&raw).map_err(|e| e.to_string())?;

    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &llbc_in,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--no-dedup-serialized-ast",
                "--start-from",
                "{impl core::default::Default for crate::sum::ExactSum}::default",
                "--start-from",
                "crate::sum::_::add_term",
                "--start-from",
                "crate::sum::_::add_at",
                "--start-from",
                "crate::sum::_::add_for_total",
                "--start-from",
                "crate::sum::_::add",
                "--start-from",
                "crate::sum::_::clear",
                "--start-from",
                "crate::sum::_::total",
                "--start-from",
                "crate::sum::_::exceeds",
                "--opaque",
                "crate::sum::add_compact",
                "--opaque",
                "crate::sum::replay_promotion_bits",
                "--opaque",
                "crate::sum::compact::exceeds",
                "--opaque",
                "crate::sum::wide_exceeds",
                "--opaque",
                "crate::sum::add_value_bits",
                "--opaque",
                "crate::sum::round_bits",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_accumulator_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxAccumulatorSource",
        "Max/Generated/AccumulatorSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/AccumulatorSource");
    let types = fs::read(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    let funs = bind_accumulator_allocation(&funs_raw)?;
    check_or_write_file(repo_root, "Max/Generated/AccumulatorSource/Types.lean", &types, write)?;
    check_or_write_file(
        repo_root,
        "Max/Generated/AccumulatorSource/Funs.lean",
        funs.as_bytes(),
        write,
    )?;
    Ok(2)
}

fn find_opaque_leaf(decls: &[Value], module: &[Value], name: &str, ctx: &str) -> Result<usize, String> {
    let suffix = named(&[name]);
    let matches: Vec<&Value> = decls
        .iter()
        .filter(|d| {
            !d.is_null()
                && d["item_meta"]["name"].as_array().is_some_and(|p| {
                    p.len() > module.len()
                        && p[..module.len()] == *module
                        && p[p.len() - 1..] == suffix[..]
                })
        })
        .collect();
    require(
        matches.len() == 1 && matches[0]["body"] == "Opaque",
        ctx,
        format!("expected one external {name} declaration"),
    )?;
    Ok(matches[0]["def_id"].as_u64().unwrap() as usize)
}

fn adapt_accumulator_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "accumulator capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;

    let funs = ir["fun_decls"].as_array().ok_or("missing fun_decls")?;
    let bits_id = find_opaque_leaf(funs, &named(&["core", "f64"]), "to_bits", ctx)?;
    let from_bits_id = find_opaque_leaf(funs, &named(&["core", "f64"]), "from_bits", ctx)?;
    let finite_id = find_opaque_leaf(funs, &named(&["core", "f64"]), "is_finite", ctx)?;
    let mapper_id = find_opaque_leaf(funs, &named(&["core", "option"]), "map", ctx)?;
    let compact_id = find_opaque_leaf(funs, &named(&["max", "sum"]), "add_compact", ctx)?;

    for (id, arg, res) in [
        (bits_id, f64_ty(), u64_ty()),
        (from_bits_id, u64_ty(), f64_ty()),
        (finite_id, f64_ty(), bool_ty()),
    ] {
        let decl = &funs[id];
        let path = decl["item_meta"]["name"].as_array().unwrap();
        require(
            path.len() == 4
                && path[2]["Impl"]["Ty"]["skip_binder"] == f64_ty()
                && decl["signature"]["inputs"] == json!([arg])
                && decl["signature"]["output"] == res,
            ctx,
            "unexpected binary64 primitive signature",
        )?;
    }
    require(
        funs[compact_id]["signature"]["inputs"] == json!([f64_ty(), f64_ty(), f64_ty()]),
        ctx,
        "unexpected compact kernel inputs",
    )?;
    let option_id = json!({"Adt": by_exact_name(
        ir["type_decls"].as_array().unwrap(),
        &named(&["core", "option", "Option"]),
        ctx,
    )?["def_id"]});
    let opt_u64 = adt_ty(option_id.clone(), vec![u64_ty()]);
    let opt_f64 = adt_ty(option_id, vec![f64_ty()]);

    let funs_snapshot = funs.clone();
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for decl in ir["fun_decls"].as_array_mut().unwrap() {
        if !decl.is_null() && decl["body"].is_object() {
            adapt_acc_block(
                &mut decl["body"]["Structured"]["body"],
                &funs_snapshot,
                bits_id,
                from_bits_id,
                finite_id,
                mapper_id,
                &opt_u64,
                &opt_f64,
                &mut counts,
            )?;
        }
    }

    rename_binary64(ir, finite_id, "is_finite");
    let removals: BTreeSet<usize> = [bits_id, from_bits_id, mapper_id].into_iter().collect();
    for &id in &removals {
        ir["fun_decls"][id] = Value::Null;
    }
    ir["ordered_decls"].as_array_mut().unwrap().retain(|g| {
        g.get("Fun")
            .and_then(|f| f.get("NonRec"))
            .and_then(Value::as_u64)
            .is_none_or(|id| !removals.contains(&(id as usize)))
    });
    for field in ["item_names", "short_names"] {
        ir[field].as_array_mut().unwrap().retain(|e| {
            e["key"]
                .get("Fun")
                .and_then(Value::as_u64)
                .is_none_or(|id| !removals.contains(&(id as usize)))
        });
    }

    for field in ["type_decls", "fun_decls", "global_decls", "trait_decls", "trait_impls"] {
        ir[field] = word_types_with_zero(&ir[field], &mut counts, ctx)?;
    }

    let expected: BTreeMap<String, usize> = [
        ("map(from_bits)", 1),
        ("positive zero", 4),
        ("to_bits", 9),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_owned(), v))
    .collect();
    require(
        counts == expected,
        ctx,
        format!("unexpected binary64 operations {counts:?}"),
    )?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn adapt_acc_block(
    block: &mut Value,
    funcs: &[Value],
    bits_id: usize,
    from_bits_id: usize,
    finite_id: usize,
    mapper_id: usize,
    opt_u64: &Value,
    opt_f64: &Value,
    counts: &mut BTreeMap<String, usize>,
) -> Result<(), String> {
    let ctx = "accumulator capture";
    let statements = block["statements"].as_array_mut().ok_or("missing statements")?;
    for stmt in statements {
        let Some(kind) = stmt.get_mut("kind") else {
            continue;
        };
        if !kind.is_object() {
            continue;
        }
        if kind.get("Switch").is_some() {
            let sw = kind.get_mut("Switch").unwrap();
            if let Some(arr) = sw.get_mut("If").and_then(Value::as_array_mut) {
                require(operand_type(&arr[0], ctx)? == &bool_ty(), ctx, "expected a boolean branch")?;
                let (yes_s, no_s) = arr.split_at_mut(2);
                adapt_acc_block(&mut yes_s[1], funcs, bits_id, from_bits_id, finite_id, mapper_id, opt_u64, opt_f64, counts)?;
                adapt_acc_block(&mut no_s[0], funcs, bits_id, from_bits_id, finite_id, mapper_id, opt_u64, opt_f64, counts)?;
            } else if let Some(arr) = sw.get_mut("Match").and_then(Value::as_array_mut) {
                require(arr[0]["ty"] != f64_ty(), ctx, "unexpected floating match")?;
                for pair in arr[1].as_array_mut().unwrap() {
                    adapt_acc_block(&mut pair[1], funcs, bits_id, from_bits_id, finite_id, mapper_id, opt_u64, opt_f64, counts)?;
                }
                if !arr[2].is_null() {
                    adapt_acc_block(&mut arr[2], funcs, bits_id, from_bits_id, finite_id, mapper_id, opt_u64, opt_f64, counts)?;
                }
            } else {
                require(!has_float(sw), ctx, "unexpected switch on floating values")?;
            }
        } else if kind.get("Call").is_some() {
            let call = kind["Call"]["call"].clone();
            let ident = call["func"]
                .get("Regular")
                .and_then(|r| r.get("kind"))
                .and_then(|k| k.get("Fun"))
                .and_then(|f| f.get("Regular"))
                .and_then(Value::as_u64)
                .map(|id| id as usize);
            if ident == Some(bits_id) {
                let args = call["args"].as_array().unwrap();
                require(
                    args.len() == 1
                        && operand_type(&args[0], ctx)? == &f64_ty()
                        && call["dest"]["ty"] == u64_ty(),
                    ctx,
                    "expected the f64 bit reinterpretation",
                )?;
                *kind = json!({"Assign": [call["dest"], {"Use": [args[0], "Yes"]}]});
                *counts.entry("to_bits".to_owned()).or_insert(0) += 1;
            } else if ident == Some(mapper_id) {
                let args = call["args"].as_array().unwrap();
                require(args.len() == 2, ctx, "expected 2 args to Option::map")?;
                let conv_kind = &args[1]["Const"]["kind"]["FnDef"]["kind"];
                require(
                    *conv_kind == json!({"Fun": {"Regular": from_bits_id}})
                        && operand_type(&args[0], ctx)? == opt_u64
                        && call["dest"]["ty"] == *opt_f64,
                    ctx,
                    "expected exactly bit reinterpretation of Option<u64>",
                )?;
                *kind = json!({"Assign": [call["dest"], {"Use": [args[0], "Yes"]}]});
                *counts.entry("map(from_bits)".to_owned()).or_insert(0) += 1;
            } else {
                require(ident != Some(from_bits_id), ctx, "unexpected standalone from_bits")?;
                if has_float(&call) {
                    let ok = ident.is_some_and(|id| {
                        let d = &funcs[id];
                        let p = d["item_meta"]["name"].as_array();
                        d["item_meta"]["is_local"] == true
                            || id == finite_id
                            || p.is_some_and(|n| {
                                n.len() >= 3
                                    && n[..2] == named(&["core", "option"])[..]
                                    && n[n.len() - 1..] == named(&["is_none"])[..]
                            })
                    });
                    require(ok, ctx, format!("unexpected external float operation {ident:?}"))?;
                }
                adapt_acc_block(
                    &mut kind["Call"]["on_unwind"],
                    funcs,
                    bits_id,
                    from_bits_id,
                    finite_id,
                    mapper_id,
                    opt_u64,
                    opt_f64,
                    counts,
                )?;
            }
        } else if kind.get("Assign").is_some() && has_float(kind) {
            let val = kind["Assign"][1].as_object().ok_or("unexpected assign")?;
            require(
                val.keys()
                    .all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate")),
                ctx,
                "unexpected floating expression",
            )?;
        } else if has_float(kind) {
            let map = kind.as_object().unwrap();
            require(
                map.keys().all(|k| matches!(k.as_str(), "Drop" | "Borrowck")),
                ctx,
                "unexpected use of an f64",
            )?;
        }
    }
    Ok(())
}

fn bind_accumulator_allocation(source: &str) -> Result<String, String> {
    let ctx = "accumulator capture";
    let edits: &[(&str, &str, usize)] = &[
        (
            "namespace MaxAccumulatorSource\n",
            "namespace MaxAccumulatorSource\n\nvariable (allocate : Bool)\n",
            1,
        ),
        (
            "alloc.vec.Vec.try_reserve_exact Global (alloc.vec.Vec.new T) length",
            "reserveExact allocate Global (alloc.vec.Vec.new T) length",
            1,
        ),
        (
            "let r ← error.zeros core.clone.CloneU64",
            "let r ← error.zeros allocate core.clone.CloneU64",
            1,
        ),
        ("let r ← sum.Wide.new\n", "let r ← sum.Wide.new allocate\n", 1),
        (
            "  sum.ExactSum.add_term self value ",
            "  sum.ExactSum.add_term allocate self value ",
            2,
        ),
        (
            "  sum.ExactSum.add_at self value ",
            "  sum.ExactSum.add_at allocate self value ",
            1,
        ),
    ];
    let mut out = source.to_owned();
    for (orig, repl, expected) in edits {
        require(
            out.matches(orig).count() == *expected,
            ctx,
            format!("unexpected uses of {}", orig.trim()),
        )?;
        out = out.replace(orig, repl);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// combine
// ---------------------------------------------------------------------------

pub(crate) fn run_combine(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-combine", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("combine_native.llbc");
    let llbc_out = scratch.path().join("combine_source.llbc");
    let raw = scratch.path().join("raw");
    fs::create_dir_all(&raw).map_err(|e| e.to_string())?;

    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &llbc_in,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--start-from",
                "crate::sum::_::combine",
                "--no-dedup-serialized-ast",
                "--opaque",
                "crate::sum::add_value_bits",
                "--opaque",
                "crate::sum::add_signed_words",
                "--opaque",
                "crate::sum::round_bits",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_combine_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxCombineSource",
        "Max/Generated/CombineSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/CombineSource");
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    require(!funs_raw.contains("discriminant"), "combine capture", "a discriminant is read")?;
    let attr = "@[discriminant isize]\n";
    require(types_raw.matches(attr).count() == 4, "combine capture", "unexpected derived discriminants")?;
    let types = types_raw.replace(attr, "");

    check_or_write_file(repo_root, "Max/Generated/CombineSource/Types.lean", types.as_bytes(), write)?;
    check_or_write_file(repo_root, "Max/Generated/CombineSource/Funs.lean", funs_raw.as_bytes(), write)?;
    Ok(2)
}

fn channel_ref<'a>(ty: &'a Value, exact_id: u64, ctx: &str) -> Result<Option<&'a Value>, String> {
    if let Some(r) = ty.get("Untagged").and_then(|u| u.get("Ref")).and_then(Value::as_array)
        && r.len() == 3
        && r[1].get("Untagged").and_then(|u| u.get("Adt")).and_then(|a| a.get("id"))
            == Some(&json!({"Adt": exact_id}))
    {
        require(r[2] == "Shared", ctx, "expected a read-only channel reference")?;
        return Ok(Some(&r[1]));
    }
    Ok(None)
}

fn has_channel_ref(node: &Value, exact_id: u64, ctx: &str) -> Result<bool, String> {
    match node {
        Value::Array(items) => {
            for item in items {
                if has_channel_ref(item, exact_id, ctx)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::Object(map) => {
            if channel_ref(node, exact_id, ctx)?.is_some() {
                return Ok(true);
            }
            for v in map.values() {
                if has_channel_ref(v, exact_id, ctx)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

fn rewrite_channel_read_view(
    node: &Value,
    exact_id: u64,
    dereferences: &mut usize,
    ctx: &str,
) -> Result<Value, String> {
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(rewrite_channel_read_view(item, exact_id, dereferences, ctx)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            if let Some(state) = channel_ref(node, exact_id, ctx)? {
                return Ok(state.clone());
            }
            if let Some(proj) = map
                .get("kind")
                .and_then(|k| k.get("Projection"))
                .and_then(Value::as_array)
            {
                let place = &proj[0];
                let field = &proj[1];
                if let Some(state) = channel_ref(&place["ty"], exact_id, ctx)? {
                    require(
                        *field == "Deref" && node["ty"] == *state,
                        ctx,
                        "unexpected channel projection",
                    )?;
                    *dereferences += 1;
                    return rewrite_channel_read_view(place, exact_id, dereferences, ctx);
                }
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), rewrite_channel_read_view(v, exact_id, dereferences, ctx)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn adapt_combine_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "combine capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;
    require(
        ir["options"]["start_from"] == json!(["crate::sum::_::combine"]),
        ctx,
        "expected native combine method",
    )?;
    let opaque_set: BTreeSet<String> = ir["options"]["opaque"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(str::to_owned))
        .collect();
    let expected_opaque: BTreeSet<String> = [
        "crate::sum::add_value_bits",
        "crate::sum::add_signed_words",
        "crate::sum::round_bits",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    require(opaque_set == expected_opaque, ctx, "expected checked integer kernels to be opaque")?;

    let funs = ir["fun_decls"].as_array().unwrap();
    let mut conversions: BTreeMap<usize, (&str, Value, Value)> = BTreeMap::new();
    for (method, arg, res) in [("to_bits", f64_ty(), u64_ty()), ("from_bits", u64_ty(), f64_ty())] {
        let id = find_opaque_leaf(funs, &named(&["core", "f64"]), method, ctx)?;
        let leaf = &funs[id];
        let path = leaf["item_meta"]["name"].as_array().unwrap();
        require(
            path.len() == 4
                && path[2]["Impl"]["Ty"]["skip_binder"] == f64_ty()
                && leaf["item_meta"]["is_local"] == false
                && leaf["signature"]["inputs"] == json!([arg])
                && leaf["signature"]["output"] == res,
            ctx,
            format!("unexpected f64::{method} signature"),
        )?;
        conversions.insert(id, (method, arg, res));
    }

    let types = ir["type_decls"].as_array().unwrap();
    let repr = by_exact_name(types, &named(&["max", "sum", "Representation"]), ctx)?;
    let variants = repr["kind"]["Enum"].as_array().unwrap();
    require(
        variants.len() == 2
            && variants[0]["name"] == "Compact"
            && variants[1]["name"] == "Wide"
            && variants[0]["fields"].as_array().is_some_and(|fs| {
                fs.len() == 2
                    && fs[0]["name"] == "high"
                    && fs[0]["ty"] == f64_ty()
                    && fs[1]["name"] == "low"
                    && fs[1]["ty"] == f64_ty()
            })
            && word_types(&variants[1], ctx)? == variants[1],
        ctx,
        "unexpected accumulator fields",
    )?;
    let exact_id = by_exact_name(types, &named(&["max", "sum", "ExactSum"]), ctx)?["def_id"]
        .as_u64()
        .unwrap();

    let structured: Vec<usize> = funs
        .iter()
        .filter(|d| !d.is_null() && d["body"].is_object())
        .map(|d| d["def_id"].as_u64().unwrap() as usize)
        .collect();
    require(
        structured.len() == 1
            && funs[structured[0]]["item_meta"]["name"]
                .as_array()
                .is_some_and(|p| p.last() == Some(&json!({"Ident": ["combine", 0]}))),
        ctx,
        "expected a single structured combine body",
    )?;
    let combine_id = structured[0];
    let funs_snapshot = funs.clone();

    let mut calls: BTreeMap<String, usize> = BTreeMap::new();
    adapt_combine_block(
        &mut ir["fun_decls"][combine_id]["body"]["Structured"]["body"],
        &funs_snapshot,
        &conversions,
        exact_id,
        &mut calls,
    )?;

    let mut dereferences = 0usize;
    ir["fun_decls"][combine_id] =
        rewrite_channel_read_view(&ir["fun_decls"][combine_id], exact_id, &mut dereferences, ctx)?;
    require(dereferences == 1, ctx, "expected one read of the pointed-to channel")?;
    let expected_calls: BTreeMap<String, usize> =
        [("to_bits".to_owned(), 2), ("from_bits".to_owned(), 1)]
            .into_iter()
            .collect();
    require(calls == expected_calls, ctx, format!("unexpected conversions {calls:?}"))?;

    for &id in conversions.keys() {
        remove_fun_decl(ir, id, ctx)?;
    }
    ir["type_decls"] = word_types(&ir["type_decls"], ctx)?;
    ir["fun_decls"] = word_types(&ir["fun_decls"], ctx)?;
    Ok(())
}

fn is_combine_channel_read(call: &Value, funcs: &[Value]) -> bool {
    let fun = &call["func"]["Regular"]["kind"]["Fun"];
    if let Some(id) = fun.get("Regular").and_then(Value::as_u64) {
        let p = funcs[id as usize]["item_meta"]["name"].as_array();
        return p.is_some_and(|n| {
            n.len() == 4
                && n[..2] == named(&["core", "slice"])[..]
                && n[3..] == named(&["len"])[..]
        });
    }
    *fun == shared_slice_index()
}

fn adapt_combine_block(
    block: &mut Value,
    funcs: &[Value],
    conversions: &BTreeMap<usize, (&str, Value, Value)>,
    exact_id: u64,
    calls: &mut BTreeMap<String, usize>,
) -> Result<(), String> {
    let ctx = "combine capture";
    let statements = block["statements"].as_array_mut().ok_or("missing statements")?;
    for stmt in statements {
        let Some(kind) = stmt.get_mut("kind") else {
            continue;
        };
        if !kind.is_object() {
            continue;
        }
        if let Some(loop_b) = kind.get_mut("Loop") {
            adapt_combine_block(loop_b, funcs, conversions, exact_id, calls)?;
        } else if kind.get("Switch").is_some() {
            let sw = kind.get_mut("Switch").unwrap();
            if let Some(arr) = sw.get_mut("If").and_then(Value::as_array_mut) {
                require(
                    word_types(&arr[0], ctx)? == arr[0] && !has_channel_ref(&arr[0], exact_id, ctx)?,
                    ctx,
                    "unexpected branch on float or channel ref",
                )?;
                let (yes_s, no_s) = arr.split_at_mut(2);
                adapt_combine_block(&mut yes_s[1], funcs, conversions, exact_id, calls)?;
                adapt_combine_block(&mut no_s[0], funcs, conversions, exact_id, calls)?;
            } else if let Some(arr) = sw.get_mut("Match").and_then(Value::as_array_mut) {
                require(
                    word_types(&arr[0], ctx)? == arr[0] && !has_channel_ref(&arr[0], exact_id, ctx)?,
                    ctx,
                    "unexpected match on float or channel ref",
                )?;
                for pair in arr[1].as_array_mut().unwrap() {
                    adapt_combine_block(&mut pair[1], funcs, conversions, exact_id, calls)?;
                }
                if !arr[2].is_null() {
                    adapt_combine_block(&mut arr[2], funcs, conversions, exact_id, calls)?;
                }
            } else {
                require(
                    word_types(sw, ctx)? == *sw && !has_channel_ref(sw, exact_id, ctx)?,
                    ctx,
                    "unexpected switch on float or channel ref",
                )?;
            }
        } else if kind.get("Call").is_some() {
            let call = kind["Call"]["call"].clone();
            let target = call["func"]
                .get("Regular")
                .and_then(|r| r.get("kind"))
                .and_then(|k| k.get("Fun"))
                .and_then(|f| f.get("Regular"))
                .and_then(Value::as_u64)
                .map(|id| id as usize);
            if let Some((method, arg_ty, res_ty)) = target.and_then(|id| conversions.get(&id)) {
                let args = call["args"].as_array().unwrap();
                require(args.len() == 1, ctx, format!("unexpected f64::{method} arity"))?;
                let operand = &args[0];
                let place = operand.get("Copy").or_else(|| operand.get("Move"));
                require(
                    place.is_some_and(|p| p["ty"] == *arg_ty) && call["dest"]["ty"] == *res_ty,
                    ctx,
                    format!("unexpected f64::{method} call"),
                )?;
                *kind = json!({"Assign": [call["dest"], {"Use": [operand, "Yes"]}]});
                *calls.entry((*method).to_owned()).or_insert(0) += 1;
            } else {
                require(word_types(&call, ctx)? == call, ctx, "unexpected external use of float")?;
                require(
                    !has_channel_ref(&call, exact_id, ctx)? || is_combine_channel_read(&call, funcs),
                    ctx,
                    "unexpected operation on channel reference",
                )?;
                adapt_combine_block(&mut kind["Call"]["on_unwind"], funcs, conversions, exact_id, calls)?;
            }
        } else if kind.get("Assign").is_some() {
            let expr = &kind["Assign"][1];
            if word_types(kind, ctx)? != *kind {
                require(
                    expr.as_object()
                        .is_some_and(|m| m.keys().all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate"))),
                    ctx,
                    "unexpected float operation",
                )?;
            }
            if has_channel_ref(kind, exact_id, ctx)? {
                let shared = expr.get("Ref").and_then(|r| r.get("kind")) == Some(&json!("Shared"));
                let copy = expr
                    .get("Use")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .and_then(Value::as_object)
                    .is_some_and(|o| o.len() == 1 && o.contains_key("Copy"));
                require(shared || copy, ctx, "unexpected expression on channel reference")?;
            }
        } else {
            require(word_types(kind, ctx)? == *kind, ctx, "unexpected use of float")?;
            require(
                !has_channel_ref(kind, exact_id, ctx)?
                    || kind.as_object().is_some_and(|m| m.len() == 1 && m.contains_key("PlaceMention")),
                ctx,
                "unexpected use of channel reference",
            )?;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// words
// ---------------------------------------------------------------------------

pub(crate) fn run_words(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-words", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("word_expansion_float.llbc");
    let llbc_out = scratch.path().join("word_expansion_source.llbc");
    let iter_llbc = scratch.path().join("iterator_next.llbc");
    let raw = scratch.path().join("raw");
    fs::create_dir_all(&raw).map_err(|e| e.to_string())?;

    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &llbc_in,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--start-from",
                "crate::sum::_::words",
                "--start-from",
                "crate::sum::_::next_bits",
                "--opaque",
                "crate::sum::round_bits",
                "--opaque",
                "crate::sum::add_value_bits",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_word_expansion_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxWordExpansionSource",
        "Max/Generated/WordExpansionSource",
        true,
        true,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/WordExpansionSource");
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    require(!funs_raw.contains("discriminant"), "word expansion capture", "discriminant is read")?;
    let attr = "@[discriminant isize]\n";
    require(types_raw.matches(attr).count() == 2, "word expansion capture", "unexpected derived discriminants")?;
    let mut types = types_raw;
    for name in ["sum.Representation", "sum.WordExpansion"] {
        let decl = format!("inductive {name} where\n");
        let target = format!("{attr}{decl}");
        require(
            types.matches(&target).count() == 1,
            "word expansion capture",
            format!("unexpected discriminant for {name}"),
        )?;
        types = types.replace(&target, &decl);
    }

    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &iter_llbc,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--no-dedup-serialized-ast",
                "--start-from",
                "{impl core::iter::traits::iterator::Iterator for crate::sum::WordExpansion}::next",
                "--opaque",
                "crate::sum::_::next_bits",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let iter_doc = read_llbc(&iter_llbc)?;
    let location = validate_word_iterator_next(&iter_doc)?;
    let iter_lean = format!(
        "-- Generated from the checked Charon Iterator::next wrapper at {location}.
-- Option::map(f64::from_bits) preserves the Option of binary64 words.
import Max.Generated.WordExpansionSource.Funs

open Aeneas.Std Result

namespace MaxWordExpansionSource.sum.WordExpansion

def iterator_next (self : MaxWordExpansionSource.sum.WordExpansion) :
    Result (Option U64 × MaxWordExpansionSource.sum.WordExpansion) := do
  let (word, updated) ← next_bits self
  match word with
  | none => ok (none, updated)
  | some bits => ok (some bits, updated)

end MaxWordExpansionSource.sum.WordExpansion
"
    );

    check_or_write_file(repo_root, "Max/Generated/WordExpansionSource/Types.lean", types.as_bytes(), write)?;
    check_or_write_file(repo_root, "Max/Generated/WordExpansionSource/Funs.lean", funs_raw.as_bytes(), write)?;
    check_or_write_file(
        repo_root,
        "Max/Generated/WordExpansionSource/IteratorNext.lean",
        iter_lean.as_bytes(),
        write,
    )?;
    Ok(3)
}

fn adapt_word_expansion_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "word expansion capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;
    let opaque_set: BTreeSet<String> = ir["options"]["opaque"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(str::to_owned))
        .collect();
    let expected_opaque: BTreeSet<String> = ["crate::sum::round_bits", "crate::sum::add_value_bits"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    require(opaque_set == expected_opaque, ctx, "expected checked child kernels opaque")?;

    let funs = ir["fun_decls"].as_array().unwrap();
    let find_len4 = |prefix: &[&str], method: &str| -> Result<usize, String> {
        let pref = named(prefix);
        let suf = named(&[method]);
        let matches: Vec<&Value> = funs
            .iter()
            .filter(|d| {
                !d.is_null()
                    && d["item_meta"]["name"]
                        .as_array()
                        .is_some_and(|n| n.len() == 4 && n[..2] == pref[..] && n[3..] == suf[..])
            })
            .collect();
        require(matches.len() == 1, ctx, format!("expected one {method}"))?;
        Ok(matches[0]["def_id"].as_u64().unwrap() as usize)
    };
    let snapshot_id = find_len4(&["max", "sum"], "word_expansion")?;
    let step_id = find_len4(&["max", "sum"], "next_bits")?;
    let bits_id = find_len4(&["core", "f64"], "to_bits")?;

    let bits = &funs[bits_id];
    require(
        bits["body"] == "Opaque"
            && bits["item_meta"]["is_local"] == false
            && bits["signature"]["inputs"] == json!([f64_ty()])
            && bits["signature"]["output"] == u64_ty()
            && bits["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] == f64_ty(),
        ctx,
        "unexpected bit reinterpretation signature",
    )?;
    let repr_id = by_exact_name(
        ir["type_decls"].as_array().unwrap(),
        &named(&["max", "sum", "Representation"]),
        ctx,
    )?["def_id"]
        .as_u64()
        .unwrap() as usize;
    let variants = ir["type_decls"][repr_id]["kind"]["Enum"].as_array().unwrap();
    require(
        variants.len() == 2
            && variants[0]["name"] == "Compact"
            && variants[1]["name"] == "Wide"
            && variants[0]["fields"].as_array().is_some_and(|fs| {
                fs.len() == 2
                    && fs[0]["name"] == "high"
                    && fs[0]["ty"] == f64_ty()
                    && fs[1]["name"] == "low"
                    && fs[1]["ty"] == f64_ty()
            })
            && word_types(&variants[1], ctx)? == variants[1],
        ctx,
        "unexpected compact/wide field types",
    )?;
    require(
        word_types(&funs[step_id], ctx)? == funs[step_id],
        ctx,
        "remainder step must operate only on integer words",
    )?;

    let mut reinterpretations = 0usize;
    adapt_words_block(
        &mut ir["fun_decls"][snapshot_id]["body"]["Structured"]["body"],
        bits_id,
        &mut reinterpretations,
    )?;
    require(reinterpretations == 2, ctx, "expected exactly two compact to_bits calls")?;
    require(
        word_types(&ir["fun_decls"][snapshot_id]["body"]["Structured"]["body"], ctx)?
            == ir["fun_decls"][snapshot_id]["body"]["Structured"]["body"],
        ctx,
        "snapshot still contains a float operand",
    )?;
    ir["fun_decls"][snapshot_id]["body"]["Structured"]["locals"] =
        word_types(&ir["fun_decls"][snapshot_id]["body"]["Structured"]["locals"], ctx)?;
    ir["type_decls"][repr_id]["kind"] = word_types(&ir["type_decls"][repr_id]["kind"], ctx)?;
    remove_fun_decl(ir, bits_id, ctx)?;
    Ok(())
}

fn adapt_words_block(
    block: &mut Value,
    bits_id: usize,
    reinterpretations: &mut usize,
) -> Result<(), String> {
    let ctx = "word expansion capture";
    let statements = block["statements"].as_array_mut().ok_or("missing statements")?;
    for stmt in statements {
        let Some(kind) = stmt.get_mut("kind") else {
            continue;
        };
        if !kind.is_object() {
            continue;
        }
        if kind.get("Switch").is_some() {
            let sw = kind.get_mut("Switch").unwrap();
            require(
                sw.as_object().is_some_and(|m| m.len() == 1 && m.contains_key("Match")),
                ctx,
                "unexpected snapshot control flow",
            )?;
            let arr = sw["Match"].as_array_mut().unwrap();
            require(word_types(&arr[0], ctx)? == arr[0], ctx, "unexpected floating match operand")?;
            for pair in arr[1].as_array_mut().unwrap() {
                adapt_words_block(&mut pair[1], bits_id, reinterpretations)?;
            }
            if !arr[2].is_null() {
                adapt_words_block(&mut arr[2], bits_id, reinterpretations)?;
            }
        } else if kind.get("Call").is_some() {
            let call = kind["Call"]["call"].clone();
            let target = &call["func"]["Regular"]["kind"]["Fun"];
            if *target == json!({"Regular": bits_id}) {
                let args = call["args"].as_array().unwrap();
                require(args.len() == 1, ctx, "unexpected to_bits arity")?;
                let operand = &args[0];
                let place = operand.get("Copy").or_else(|| operand.get("Move"));
                require(
                    place.is_some_and(|p| p["ty"] == f64_ty()) && call["dest"]["ty"] == u64_ty(),
                    ctx,
                    "to_bits must copy a compact binary64 word",
                )?;
                *kind = json!({"Assign": [call["dest"], {"Use": [word_types(operand, ctx)?, "Yes"]}]});
                *reinterpretations += 1;
            } else {
                require(word_types(kind, ctx)? == *kind, ctx, "unexpected call on float")?;
            }
        } else if word_types(kind, ctx)? != *kind {
            require(kind.get("Assign").is_some(), ctx, "unexpected use of float")?;
            let expr = &kind["Assign"][1];
            let copy = expr
                .get("Use")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(Value::as_object)
                .is_some_and(|o| o.keys().all(|k| k == "Copy" || k == "Move"));
            let shared = expr.get("Ref").and_then(|r| r.get("kind")) == Some(&json!("Shared"));
            require(copy || shared, ctx, "unexpected operation on float")?;
            *kind = word_types(kind, ctx)?;
        }
    }
    Ok(())
}

fn validate_word_iterator_next(doc: &Value) -> Result<String, String> {
    let ctx = "iterator next capture";
    let ir = &doc["translated"];
    require(
        doc["has_errors"] == false && ir["crate_name"] == "max",
        ctx,
        "expected a clean Max capture",
    )?;
    let funs = ir["fun_decls"].as_array().unwrap();
    let types = ir["type_decls"].as_array().unwrap();
    let traits = ir["trait_decls"].as_array().unwrap();
    let impls = ir["trait_impls"].as_array().unwrap();

    let method = |prefix: &[&str], name: &str| -> Result<&Value, String> {
        let pref = named(prefix);
        let suf = named(&[name]);
        let matches: Vec<&Value> = funs
            .iter()
            .filter(|d| {
                !d.is_null()
                    && d["item_meta"]["name"].as_array().is_some_and(|n| {
                        n.len() == pref.len() + 2 && n[..pref.len()] == pref[..] && n[n.len() - 1..] == suf[..]
                    })
            })
            .collect();
        require(matches.len() == 1, ctx, format!("expected one {name}"))?;
        Ok(matches[0])
    };

    let expansion = by_exact_name(types, &named(&["max", "sum", "WordExpansion"]), ctx)?;
    let state = adt_ty(json!({"Adt": expansion["def_id"]}), vec![]);
    let option = by_exact_name(types, &named(&["core", "option", "Option"]), ctx)?;
    let variants = option["kind"]["Enum"].as_array().unwrap();
    require(
        variants.len() == 2
            && variants[0]["id"] == 0
            && variants[0]["name"] == "None"
            && variants[1]["id"] == 1
            && variants[1]["name"] == "Some",
        ctx,
        "unexpected Option variants",
    )?;
    let opt_id = json!({"Adt": option["def_id"]});
    let opt_bits = adt_ty(opt_id.clone(), vec![u64_ty()]);
    let opt_float = adt_ty(opt_id.clone(), vec![f64_ty()]);
    let mut_ref = |region: Value, inner: Value| json!({"Untagged": {"Ref": [region, inner, "Mut"]}});
    let input_ref = mut_ref(json!({"Var": {"Free": 0}}), state.clone());

    let wrapper = method(&["max", "sum"], "next")?;
    let impl_id = wrapper["item_meta"]["name"][2]["Impl"]["Trait"]
        .as_u64()
        .ok_or("missing impl_id")? as usize;
    let implementation = &impls[impl_id];
    let trait_id = implementation["impl_trait"]["id"].as_u64().unwrap() as usize;
    let tr = &traits[trait_id];
    require(
        tr["item_meta"]["name"] == Value::Array(named(&["core", "iter", "traits", "iterator", "Iterator"]))
            && implementation["impl_trait"]["generics"]
                == json!({"regions": [], "types": [state, f64_ty()], "const_generics": [], "trait_refs": []})
            && wrapper["src"]["TraitImpl"]["impl_ref"]["id"].as_u64() == Some(impl_id as u64),
        ctx,
        "expected native Iterator impl for WordExpansion",
    )?;

    let advance = method(&["max", "sum"], "next_bits")?;
    let option_map = method(&["core", "option"], "map")?;
    let bits = method(&["core", "f64"], "from_bits")?;
    require(
        wrapper["signature"] == function_type(vec![input_ref.clone()], opt_float.clone())
            && wrapper["item_meta"]["is_local"] == true,
        ctx,
        "unexpected Iterator::next signature",
    )?;
    require(
        advance["signature"] == function_type(vec![input_ref], opt_bits.clone())
            && advance["body"] == "Opaque"
            && advance["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] == state,
        ctx,
        "expected call to separately captured next_bits",
    )?;
    require(
        bits["signature"] == function_type(vec![u64_ty()], f64_ty())
            && bits["body"] == "Opaque"
            && bits["item_meta"]["is_local"] == false
            && bits["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] == f64_ty(),
        ctx,
        "expected standard f64::from_bits",
    )?;
    let map_recv = adt_ty(opt_id.clone(), vec![json!({"Untagged": {"TypeVar": {"Bound": [0, 0]}}})]);
    let tp = |i: u64| json!({"Untagged": {"TypeVar": {"Free": i}}});
    require(
        option_map["signature"]
            == function_type(
                vec![adt_ty(opt_id.clone(), vec![tp(0)]), tp(2)],
                adt_ty(opt_id, vec![tp(1)]),
            )
            && option_map["body"] == "Opaque"
            && option_map["item_meta"]["is_local"] == false
            && option_map["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] == map_recv,
        ctx,
        "expected standard Option::map",
    )?;

    let body = &wrapper["body"]["Structured"];
    let vars = body["locals"]["locals"].as_array().unwrap();
    let expected_types = [
        opt_float,
        mut_ref(json!({"Body": 1}), state.clone()),
        opt_bits,
        mut_ref(json!({"Body": 2}), state.clone()),
    ];
    require(
        body["locals"]["arg_count"] == 1
            && vars.len() == expected_types.len()
            && vars.iter().enumerate().all(|(i, v)| {
                v["index"].as_u64() == Some(i as u64) && v["ty"] == expected_types[i]
            }),
        ctx,
        "unexpected wrapper locals",
    )?;

    let instructions = |block: &Value| -> Result<Vec<Value>, String> {
        let mut active = Vec::new();
        for stmt in block["statements"].as_array().unwrap() {
            let kind = &stmt["kind"];
            if let Some(m) = kind.as_object()
                && m.len() == 1
                && m.keys().all(|k| k == "StorageLive" || k == "StorageDead")
            {
                let idx = m.values().next().unwrap().as_u64().unwrap_or(u64::MAX) as usize;
                require(idx < vars.len(), ctx, "unexpected storage lifetime")?;
            } else {
                active.push(kind.clone());
            }
        }
        Ok(active)
    };
    let local = |idx: usize| json!({"kind": {"Local": idx}, "ty": expected_types[idx]});
    let check_call = |stmt: &Value,
                      callee: &Value,
                      operands: Vec<Value>,
                      dest: usize,
                      generics: Value,
                      desc: &str|
     -> Result<(), String> {
        let call = &stmt["Call"];
        let expected_call = json!({
            "func": {"Regular": {"kind": {"Fun": {"Regular": callee["def_id"]}}, "generics": generics}},
            "args": operands,
            "dest": local(dest),
        });
        require(
            call["call"] == expected_call && instructions(&call["on_unwind"])? == vec![json!("UnwindResume")],
            ctx,
            desc,
        )
    };

    let code = instructions(&body["body"])?;
    require(code.len() == 4, ctx, "unexpected operations in wrapper")?;
    let expected_borrow = json!({"Assign": [local(3), {"Ref": {
        "place": {"kind": {"Projection": [local(1), "Deref"]}, "ty": state},
        "kind": "TwoPhaseMut",
        "ptr_metadata": {"Const": {"kind": {"Adt": [null, []]}, "ty": adt_ty(json!("Tuple"), vec![])}},
    }}]});
    require(code[0] == expected_borrow, ctx, "next_bits must borrow original iterator mutably")?;
    check_call(
        &code[1],
        advance,
        vec![json!({"Move": local(3)})],
        2,
        json!({"regions": [{"Body": 4}], "types": [], "const_generics": [], "trait_refs": []}),
        "expected next_bits on borrowed iterator",
    )?;

    let bit_conv = json!({"kind": {"Fun": {"Regular": bits["def_id"]}}, "generics": empty_args()});
    let conv_ty = json!({"Untagged": {"FnDef": {"regions": [], "skip_binder": bit_conv}}});
    let callback = json!({"Const": {"kind": {"FnDef": bit_conv}, "ty": conv_ty}});
    let builtin_trait = |path: &[&str], builtin: &str, tys: Vec<Value>| -> Result<Value, String> {
        let d = by_exact_name(traits, &named(path), ctx)?;
        Ok(json!({"Untagged": {
            "kind": {"BuiltinOrAuto": {"builtin_data": builtin, "parent_trait_refs": [], "types": []}},
            "trait_decl_ref": {"regions": [], "skip_binder": {
                "id": d["def_id"],
                "generics": {"regions": [], "types": tys, "const_generics": [], "trait_refs": []}
            }},
        }}))
    };
    let map_traits = vec![
        builtin_trait(
            &["core", "ops", "function", "FnOnce"],
            "FnOnce",
            vec![conv_ty.clone(), adt_ty(json!("Tuple"), vec![u64_ty()]), f64_ty()],
        )?,
        builtin_trait(&["core", "marker", "Destruct"], "NoopDestruct", vec![conv_ty.clone()])?,
    ];
    check_call(
        &code[2],
        option_map,
        vec![json!({"Move": local(2)}), callback],
        0,
        json!({"regions": [], "types": [u64_ty(), f64_ty(), conv_ty], "const_generics": [], "trait_refs": map_traits}),
        "expected Option::map with f64::from_bits",
    )?;
    require(code[3] == "Return", ctx, "expected map result to be returned")?;

    let span = &wrapper["item_meta"]["span"]["data"];
    let file_id = span["file_id"].as_u64().unwrap() as usize;
    let file = ir["files"][file_id]["name"]["Local"].as_str().unwrap_or("");
    require(file == "src/sum.rs", ctx, "unexpected source for Iterator::next")?;
    Ok(format!("{file}:{}:{}", span["beg"]["line"], span["beg"]["col"]))
}

// ---------------------------------------------------------------------------
// rescan
// ---------------------------------------------------------------------------

pub(crate) fn run_rescan(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-rescan", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("rescan_float.llbc");
    let llbc_out = scratch.path().join("rescan_source.llbc");
    let raw = scratch.path().join("raw");
    fs::create_dir_all(&raw).map_err(|e| e.to_string())?;

    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &llbc_in,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--start-from",
                "crate::heat::forest::check_witness",
                "--no-dedup-serialized-ast",
                "--opaque",
                "crate::sum::_::clear",
                "--opaque",
                "crate::sum::_::add_for_total",
                "--opaque",
                "crate::sum::_::total",
                "--opaque",
                "crate::sum::_::exceeds",
                "--opaque",
                "crate::sum::_::words",
                "--opaque",
                "{impl core::iter::traits::iterator::Iterator for crate::sum::WordExpansion}::next",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_rescan_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxRescanSource",
        "Max/Generated/RescanSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/RescanSource");
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;

    let attr = "@[discriminant isize]\n";
    require(types_raw.matches(attr).count() == 8, "original-cell rescan capture", "unexpected enum discriminants")?;
    let types = types_raw.replace(attr, "");
    let funs = bind_rescan_allocation(&funs_raw)?;

    check_or_write_file(repo_root, "Max/Generated/RescanSource/Types.lean", types.as_bytes(), write)?;
    check_or_write_file(repo_root, "Max/Generated/RescanSource/Funs.lean", funs.as_bytes(), write)?;
    Ok(2)
}

fn adapt_rescan_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "original-cell rescan capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;
    let funcs = ir["fun_decls"].as_array().unwrap().clone();
    let mut leaves: BTreeMap<String, usize> = BTreeMap::new();
    for field in ["type_decls", "fun_decls", "global_decls", "trait_decls", "trait_impls"] {
        ir[field] = rewrite_rescan_node(&ir[field], &funcs, &mut leaves)?;
    }
    let expected: BTreeMap<String, usize> =
        [("positive zero".to_owned(), 1), ("negation".to_owned(), 2)]
            .into_iter()
            .collect();
    require(leaves == expected, ctx, format!("unexpected binary64 ops {leaves:?}"))?;
    Ok(())
}

fn rewrite_rescan_node(
    node: &Value,
    funcs: &[Value],
    leaves: &mut BTreeMap<String, usize>,
) -> Result<Value, String> {
    let ctx = "original-cell rescan capture";
    if *node == f64_ty() {
        return Ok(u64_ty());
    }
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(rewrite_rescan_node(item, funcs, leaves)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            if map.contains_key("Float") {
                require(
                    *node == json!({"Float": {"value": "0", "ty": "F64"}}),
                    ctx,
                    "unexpected float type or literal",
                )?;
                *leaves.entry("positive zero".to_owned()).or_insert(0) += 1;
                return Ok(unsigned_scalar("U64", 0));
            }
            if let Some(call_wrap) = map.get("Call") {
                let call = &call_wrap["call"];
                let target = call["func"]
                    .get("Regular")
                    .and_then(|r| r.get("kind"))
                    .and_then(|k| k.get("Fun"));
                if has_float(call) {
                    let ident = target.and_then(|t| t.get("Regular")).and_then(Value::as_u64);
                    let ok = target == Some(&shared_slice_index())
                        || ident.is_some_and(|id| {
                            let d = &funcs[id as usize];
                            let p = d["item_meta"]["name"].as_array();
                            d["item_meta"]["is_local"] == true
                                || p.is_some_and(|n| {
                                    (n.len() >= 3 && n[..2] == named(&["core", "slice"])[..] && n[n.len() - 1..] == named(&["len"])[..])
                                        || (n.len() >= 3 && n[..2] == named(&["core", "option"])[..] && n[n.len() - 1..] == named(&["is_none"])[..])
                                })
                        });
                    require(ok, ctx, format!("unexpected external float op {target:?}"))?;
                }
            }
            if let Some(assign) = map.get("Assign").and_then(Value::as_array)
                && has_float(node)
            {
                let (dest, val) = (&assign[0], &assign[1]);
                if let Some(unary) = val.get("UnaryOp").and_then(Value::as_array) {
                    let (op, arg) = (&unary[0], &unary[1]);
                    require(
                        *op == json!({"Neg": "Wrap"})
                            && dest["ty"] == f64_ty()
                            && operand_type(arg, ctx)? == &f64_ty(),
                        ctx,
                        "unexpected float arithmetic",
                    )?;
                    *leaves.entry("negation".to_owned()).or_insert(0) += 1;
                    let mask = json!({"Const": {"kind": {"Literal": unsigned_scalar("U64", 1u128 << 63)}, "ty": u64_ty()}});
                    return Ok(json!({"Assign": [
                        rewrite_rescan_node(dest, funcs, leaves)?,
                        {"BinaryOp": ["BitXor", rewrite_rescan_node(arg, funcs, leaves)?, mask]}
                    ]}));
                }
                require(
                    val.as_object()
                        .is_some_and(|m| m.keys().all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate"))),
                    ctx,
                    "unexpected floating assignment",
                )?;
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), rewrite_rescan_node(v, funcs, leaves)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn bind_rescan_allocation(source: &str) -> Result<String, String> {
    let ctx = "original-cell rescan capture";
    require(
        !source.to_ascii_lowercase().contains("discriminant"),
        ctx,
        "unexpected enum discriminant operation",
    )?;
    let ns = "namespace MaxRescanSource\n";
    let leaf = "sum.ExactSum.add_for_total sum word cell";
    let binder = "(sum : sum.ExactSum)";
    require(
        source.matches(ns).count() == 1
            && source.matches(leaf).count() == 1
            && source.matches(binder).count() == 1,
        ctx,
        "unexpected allocation leaf",
    )?;
    let mut out = source
        .replace(ns, &format!("{ns}\nvariable (available : Std.Usize → Bool)\n"))
        .replace(binder, "(accumulator : sum.ExactSum)")
        .replace(leaf, "sum.ExactSum.add_for_total (available cell) accumulator word cell");

    let users: &[(&str, usize)] = &[
        ("add_word", 2),
        ("add_at_endpoint", 2),
        ("scatter_word", 1),
        ("scatter_face_loop.body", 1),
        ("scatter_face_loop", 1),
        ("scatter_face", 1),
        ("scatter_faces_loop.body", 1),
        ("scatter_faces_loop", 1),
        ("scatter_faces", 2),
        ("subtract_ports_loop.body", 1),
        ("subtract_ports_loop", 1),
        ("subtract_ports", 1),
    ];
    for (func, expected) in users {
        let name = format!("heat.forest.{func}");
        let mut found = 0usize;
        let mut rebuilt = String::with_capacity(out.len() + 32);
        let bytes = out.as_bytes();
        let mut pos = 0usize;
        while let Some(rel) = out[pos..].find(&name) {
            let start = pos + rel;
            let end = start + name.len();
            let before_ok = start == 0 || {
                let prev = bytes[start - 1];
                !(prev.is_ascii_alphanumeric() || prev == b'_')
            };
            let not_def = !out[..start].ends_with("def ");
            let after_ws = end < bytes.len() && bytes[end].is_ascii_whitespace();
            if before_ok && not_def && after_ws {
                rebuilt.push_str(&out[pos..end]);
                rebuilt.push_str(" available");
                found += 1;
            } else {
                rebuilt.push_str(&out[pos..end]);
            }
            pos = end;
        }
        rebuilt.push_str(&out[pos..]);
        require(
            found == *expected,
            ctx,
            format!("unexpected number of callers ({found} != {expected}) for {name}"),
        )?;
        out = rebuilt;
    }
    Ok(out)
}
