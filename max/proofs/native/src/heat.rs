//! Pure-Rust adapters for the heat family: `heat-arithmetic`, `heat-enclosure`,
//! `heat-wire`, `heat-witness`, and `heat-dispatch`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use merci::capture::extract::{CharonArgs, run_aeneas_raw, run_charon_raw};
use merci::capture::toolchain::{ScratchDir, VerifiedToolchain};
use serde_json::{Map, Value, json};

use crate::heat_identity::{HeatCapture, TypeShape};
use crate::llbc::{
    adt_ty, bool_ty, by_exact_name, check_or_write_file, decl_ident_path, empty_args, f64_ty,
    function_type, has_float, lean_declaration_block, named, operand_type, read_llbc,
    replace_call_sites, require, shared_slice_index, u64_ty, unsigned_scalar, write_llbc,
};
use crate::simple::MAX_RUSTC_FLAGS;

const BOUNDS_FIELDS: &str =
    "structure heat.enclosure.Bounds where\n  lower : Std.U64\n  upper : Std.U64";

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

fn word_types_zero(node: &Value, ctx: &str) -> Result<Value, String> {
    if *node == f64_ty() {
        return Ok(u64_ty());
    }
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(word_types_zero(item, ctx)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            if map.contains_key("Float") {
                require(
                    *node == json!({"Float": {"value": "0", "ty": "F64"}}),
                    ctx,
                    format!("unsupported float type or literal {node}"),
                )?;
                return Ok(unsigned_scalar("U64", 0));
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), word_types_zero(v, ctx)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn strip_doc_comments(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(pos) = rest.find("/-- ") {
        out.push_str(&rest[..pos]);
        let after = &rest[pos + 4..];
        if let Some(end) = after.find(" -/\n") {
            rest = &after[end + 4..];
        } else {
            out.push_str(&rest[pos..]);
            return out;
        }
    }
    out.push_str(rest);
    out
}

// ---------------------------------------------------------------------------
// heat-arithmetic
// ---------------------------------------------------------------------------

pub(crate) fn run_heat_arithmetic(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-heat-arith", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("arithmetic_float.llbc");
    let llbc_out = scratch.path().join("enclosure_arithmetic_source.llbc");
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
                "crate::heat::enclosure::exact_sum_bounds",
                "--start-from",
                "crate::heat::enclosure::directed_bounds",
                "--start-from",
                "crate::heat::enclosure::product_bounds",
                "--start-from",
                "crate::heat::enclosure::quotient_bounds",
                "--start-from",
                "crate::heat::enclosure::square_div_upper",
                "--start-from",
                "crate::heat::enclosure::sqrt_bounds",
                "--opaque",
                "crate::sum::_::total",
                "--opaque",
                "crate::sum::_::words",
                "--opaque",
                "{impl core::iter::traits::iterator::Iterator for crate::sum::WordExpansion}::next",
                "--opaque",
                "crate::heat::enclosure::product::compare_magnitudes",
                "--opaque",
                "crate::heat::enclosure::product::brackets_square_root",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_enclosure_arith_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxEnclosureArithmeticSource",
        "Max/Generated/EnclosureArithmeticSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/EnclosureArithmeticSource");
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs = bind_enclosure_arith_funs(&funs_raw)?;
    let types = bind_enclosure_arith_types(&types_raw)?;

    check_or_write_file(
        repo_root,
        "Max/Generated/EnclosureArithmeticSource/Funs.lean",
        funs.as_bytes(),
        write,
    )?;
    check_or_write_file(
        repo_root,
        "Max/Generated/EnclosureArithmeticSource/Types.lean",
        types.as_bytes(),
        write,
    )?;
    Ok(2)
}

fn adapt_enclosure_arith_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "enclosure arithmetic capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;

    let roots = [
        "exact_sum_bounds",
        "directed_bounds",
        "product_bounds",
        "quotient_bounds",
        "square_div_upper",
        "square_div_upper_by_quotient",
        "square_div_upper_by_square",
        "sqrt_bounds",
    ];
    let funs = ir["fun_decls"].as_array().unwrap();
    let types = ir["type_decls"].as_array().unwrap();
    let option_id = json!({"Adt": by_exact_name(types, &named(&["core", "option", "Option"]), ctx)?["def_id"]});
    let ordering = adt_ty(
        json!({"Adt": by_exact_name(types, &named(&["core", "cmp", "Ordering"]), ctx)?["def_id"]}),
        vec![],
    );
    let bounds = adt_ty(
        json!({"Adt": by_exact_name(types, &named(&["max", "heat", "enclosure", "Bounds"]), ctx)?["def_id"]}),
        vec![],
    );

    let mut native_ids: BTreeMap<&str, usize> = BTreeMap::new();
    for name in roots {
        let decl = by_exact_name(funs, &named(&["max", "heat", "enclosure", name]), ctx)?;
        require(
            decl["item_meta"]["is_local"] == true && decl["body"].get("Structured").is_some(),
            ctx,
            format!("expected native {name}"),
        )?;
        native_ids.insert(name, decl["def_id"].as_u64().unwrap() as usize);
    }
    let sig_checks: &[(&str, Vec<Value>, Value)] = &[
        ("directed_bounds", vec![f64_ty(), ordering.clone()], bounds.clone()),
        ("product_bounds", vec![f64_ty(), f64_ty()], bounds.clone()),
        ("quotient_bounds", vec![f64_ty(), f64_ty()], bounds.clone()),
        ("sqrt_bounds", vec![f64_ty()], bounds),
        ("square_div_upper", vec![f64_ty(), f64_ty()], f64_ty()),
        ("square_div_upper_by_quotient", vec![f64_ty(), f64_ty()], f64_ty()),
        ("square_div_upper_by_square", vec![f64_ty(), f64_ty()], f64_ty()),
    ];
    for (name, inputs, out) in sig_checks {
        require(
            funs[native_ids[name]]["signature"]
                == function_type(inputs.clone(), adt_ty(option_id.clone(), vec![out.clone()])),
            ctx,
            format!("unexpected signature of {name}"),
        )?;
    }

    let find_method = |module: &[&str], mname: &str, recv: &Value, out: &Value| -> Result<usize, String> {
        let pref = named(module);
        let suf = named(&[mname]);
        let matches: Vec<&Value> = funs
            .iter()
            .filter(|d| {
                !d.is_null()
                    && d["item_meta"]["name"]
                        .as_array()
                        .is_some_and(|p| p.len() == 4 && p[..2] == pref[..] && p[3..] == suf[..])
            })
            .collect();
        require(matches.len() == 1, ctx, format!("expected one {mname}"))?;
        let d = matches[0];
        let inh = &d["item_meta"]["name"][2]["Impl"]["Ty"];
        require(
            inh["skip_binder"] == *recv
                && inh["kind"] == "InherentImplBlock"
                && d["signature"] == function_type(vec![recv.clone()], out.clone())
                && d["body"] == "Opaque"
                && d["item_meta"]["is_local"] == false,
            ctx,
            format!("unsupported signature of {mname}"),
        )?;
        Ok(d["def_id"].as_u64().unwrap() as usize)
    };

    let mut leaf_ids: BTreeMap<&str, usize> = BTreeMap::new();
    for (mname, out) in [
        ("is_sign_negative", bool_ty()),
        ("is_finite", bool_ty()),
        ("next_up", f64_ty()),
        ("next_down", f64_ty()),
        ("to_bits", u64_ty()),
    ] {
        leaf_ids.insert(mname, find_method(&["core", "f64"], mname, &f64_ty(), &out)?);
    }
    leaf_ids.insert("sqrt", find_method(&["std", "f64"], "sqrt", &f64_ty(), &f64_ty())?);
    leaf_ids.insert(
        "reverse",
        find_method(&["core", "cmp"], "reverse", &ordering, &ordering)?,
    );

    let capture = HeatCapture::new(ir);
    let exact_sum = TypeShape::nominal("max::sum::ExactSum");
    let expansion = TypeShape::nominal("max::sum::WordExpansion");
    let opt_f64 = TypeShape::option(TypeShape::lit("F64"));
    let sum_ids = [
        capture.function(
            "max::sum::total",
            &[TypeShape::shared(exact_sum.clone())],
            &opt_f64,
            Some(&exact_sum),
            None,
            "Opaque",
            Some(1),
        )?,
        capture.function(
            "max::sum::words",
            &[TypeShape::shared(exact_sum.clone())],
            &expansion,
            Some(&exact_sum),
            None,
            "Opaque",
            Some(1),
        )?,
        capture.function(
            "max::sum::next",
            &[TypeShape::mut_ref(expansion.clone())],
            &opt_f64,
            None,
            Some((
                "core::iter::traits::iterator::Iterator",
                &[expansion.clone(), TypeShape::lit("F64")],
            )),
            "Opaque",
            Some(2),
        )?,
    ];

    let mut checked_calls: BTreeSet<usize> = BTreeSet::new();
    checked_calls.extend(native_ids.values().copied());
    checked_calls.extend(leaf_ids.values().copied());
    checked_calls.extend(sum_ids);

    for opt_m in ["branch", "from_residual", "from_output"] {
        let suf = named(&[opt_m]);
        let matches: Vec<&Value> = funs
            .iter()
            .filter(|d| !d.is_null() && d["item_meta"]["name"].as_array().is_some_and(|p| p.last() == Some(&suf[0])))
            .collect();
        require(matches.len() == 1, ctx, format!("expected one Option::{opt_m}"))?;
        let d = matches[0];
        let p = d["item_meta"]["name"].as_array().unwrap();
        require(
            p.len() >= 3
                && p[..2] == named(&["core", "option"])[..]
                && p[2].get("Impl").is_some()
                && d["body"] == "Opaque",
            ctx,
            format!("unsupported Option leaf {opt_m}"),
        )?;
        checked_calls.insert(d["def_id"].as_u64().unwrap() as usize);
    }
    for pname in ["compare_magnitudes", "brackets_square_root"] {
        let d = by_exact_name(funs, &named(&["max", "heat", "enclosure", "product", pname]), ctx)?;
        require(d["body"] == "Opaque", ctx, format!("expected separately verified {pname}"))?;
        checked_calls.insert(d["def_id"].as_u64().unwrap() as usize);
    }

    for (&name, &id) in &leaf_ids {
        rename_binary64(ir, id, name);
    }
    let operators: &[(Value, &str, Value)] = &[
        (json!({"Mul": "Wrap"}), "mul", f64_ty()),
        (json!({"Div": "UB"}), "div", f64_ty()),
        (json!("Ge"), "ge_zero", bool_ty()),
        (json!("Gt"), "gt_zero", bool_ty()),
    ];
    let template = ir["fun_decls"][leaf_ids["next_up"]].clone();
    let mut op_ids: BTreeMap<String, usize> = BTreeMap::new();
    let mut prepend = Vec::new();
    for (_, name, out_ty) in operators {
        let new_id = ir["fun_decls"].as_array().unwrap().len();
        let mut decl = template.clone();
        decl["def_id"] = json!(new_id);
        let inputs = if name.ends_with("_zero") {
            vec![f64_ty()]
        } else {
            vec![f64_ty(), f64_ty()]
        };
        decl["signature"] = function_type(inputs, out_ty.clone());
        ir["fun_decls"].as_array_mut().unwrap().push(decl);
        rename_binary64(ir, new_id, name);
        op_ids.insert((*name).to_owned(), new_id);
        prepend.push(json!({"Fun": {"NonRec": new_id}}));
    }
    let ordered = ir["ordered_decls"].as_array_mut().unwrap();
    prepend.extend(ordered.iter().cloned());
    *ordered = prepend;

    let mut next_block = native_ids
        .values()
        .map(|&id| max_annotated_id(&ir["fun_decls"][id]["body"]))
        .max()
        .unwrap_or(0)
        + 1;
    let mut op_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut op_spans: BTreeMap<usize, Value> = BTreeMap::new();
    for &id in native_ids.values() {
        adapt_ea_block(
            &mut ir["fun_decls"][id]["body"]["Structured"]["body"],
            &checked_calls,
            operators,
            &op_ids,
            &mut next_block,
            &mut op_counts,
            &mut op_spans,
        )?;
    }
    for (id, span) in op_spans {
        ir["fun_decls"][id]["item_meta"]["span"] = span;
    }
    let expected: BTreeMap<String, usize> = [("mul", 1), ("div", 1), ("ge_zero", 2), ("gt_zero", 1)]
        .into_iter()
        .map(|(k, v)| (k.to_owned(), v))
        .collect();
    require(
        op_counts == expected,
        ctx,
        format!("unexpected floating operator counts {op_counts:?}"),
    )?;

    let ir_obj = ir.as_object_mut().unwrap();
    let mut rebuilt = Map::with_capacity(ir_obj.len());
    for (k, v) in ir_obj.iter() {
        if k == "target_information" {
            rebuilt.insert(k.clone(), v.clone());
        } else {
            rebuilt.insert(k.clone(), word_types_zero(v, ctx)?);
        }
    }
    *ir = Value::Object(rebuilt);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn adapt_ea_block(
    block: &mut Value,
    checked_calls: &BTreeSet<usize>,
    operators: &[(Value, &str, Value)],
    op_ids: &BTreeMap<String, usize>,
    next_block: &mut u64,
    op_counts: &mut BTreeMap<String, usize>,
    op_spans: &mut BTreeMap<usize, Value>,
) -> Result<(), String> {
    let ctx = "enclosure arithmetic capture";
    let zero = json!({"Float": {"value": "0", "ty": "F64"}});
    let statements = block["statements"].as_array_mut().ok_or("missing statements")?;
    for stmt in statements {
        let span = stmt["span"].clone();
        let kind = stmt.get_mut("kind").ok_or("missing kind")?;
        if *kind == "Return" || *kind == "UnwindResume" {
            continue;
        }
        let map = kind.as_object().ok_or("unsupported statement")?;
        require(map.len() == 1, ctx, "unsupported statement")?;
        if kind.get("Switch").is_some() {
            let sw = kind.get_mut("Switch").unwrap();
            if let Some(arr) = sw.get_mut("If").and_then(Value::as_array_mut) {
                require(operand_type(&arr[0], ctx)? == &bool_ty(), ctx, "expected boolean condition")?;
                let (yes_s, no_s) = arr.split_at_mut(2);
                adapt_ea_block(&mut yes_s[1], checked_calls, operators, op_ids, next_block, op_counts, op_spans)?;
                adapt_ea_block(&mut no_s[0], checked_calls, operators, op_ids, next_block, op_counts, op_spans)?;
            } else {
                require(
                    sw.as_object().is_some_and(|m| m.len() == 1 && m.contains_key("Match")),
                    ctx,
                    "unexpected switch",
                )?;
                let arr = sw["Match"].as_array_mut().unwrap();
                require(arr[0]["ty"] != f64_ty(), ctx, "unexpected floating match")?;
                for pair in arr[1].as_array_mut().unwrap() {
                    adapt_ea_block(&mut pair[1], checked_calls, operators, op_ids, next_block, op_counts, op_spans)?;
                }
                if !arr[2].is_null() {
                    adapt_ea_block(&mut arr[2], checked_calls, operators, op_ids, next_block, op_counts, op_spans)?;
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
                target.is_some_and(|id| checked_calls.contains(&id)),
                ctx,
                format!("unexpected call {target:?}"),
            )?;
            adapt_ea_block(
                &mut kind["Call"]["on_unwind"],
                checked_calls,
                operators,
                op_ids,
                next_block,
                op_counts,
                op_spans,
            )?;
        } else if kind.get("Assign").is_some() {
            let dest = kind["Assign"][0].clone();
            let expr = kind["Assign"][1].clone();
            if let Some(binop) = expr.get("BinaryOp").and_then(Value::as_array)
                && has_float(&expr)
            {
                let (op, left, right) = (&binop[0], &binop[1], &binop[2]);
                let choices: Vec<(&str, &Value)> = operators
                    .iter()
                    .filter(|(pat, _, _)| pat == op)
                    .map(|(_, n, o)| (*n, o))
                    .collect();
                require(
                    choices.len() == 1
                        && operand_type(left, ctx)? == &f64_ty()
                        && operand_type(right, ctx)? == &f64_ty(),
                    ctx,
                    format!("unsupported float operation {op}"),
                )?;
                let (name, out_ty) = choices[0];
                require(dest["ty"] == *out_ty, ctx, format!("unexpected type of {name} result"))?;
                let args = if name.ends_with("_zero") {
                    require(
                        right["Const"]["kind"]["Literal"] == zero,
                        ctx,
                        format!("{name} expected positive zero"),
                    )?;
                    vec![left.clone()]
                } else {
                    vec![left.clone(), right.clone()]
                };
                *op_counts.entry(name.to_owned()).or_insert(0) += 1;
                let ident = op_ids[name];
                op_spans.insert(ident, span.clone());
                *kind = json!({"Call": {
                    "call": {
                        "func": {"Regular": {"kind": {"Fun": {"Regular": ident}}, "generics": empty_args()}},
                        "args": args,
                        "dest": dest,
                    },
                    "on_unwind": {"span": span, "id": *next_block, "statements": []},
                }});
                *next_block += 1;
            } else if has_float(&expr) {
                require(
                    expr.as_object()
                        .is_some_and(|m| m.keys().all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate"))),
                    ctx,
                    "unexpected floating assignment",
                )?;
            }
        } else if has_float(kind) {
            require(
                map.keys()
                    .all(|k| matches!(k.as_str(), "StorageLive" | "StorageDead" | "Borrowck")),
                ctx,
                "unexpected use of a float",
            )?;
        }
    }
    Ok(())
}

fn bind_enclosure_arith_funs(source: &str) -> Result<String, String> {
    let ctx = "enclosure arithmetic capture";
    let ns = "namespace MaxEnclosureArithmeticSource\n";
    require(source.matches(ns).count() == 1, ctx, "missing generated namespace")?;
    let mut out = source.replace(ns, &format!("{ns}\nvariable (float : FloatOps)\n"));
    for (orig, repl) in [
        ("(sum : sum.ExactSum)", "(accumulator : sum.ExactSum)"),
        ("sum.ExactSum.total sum", "sum.ExactSum.total accumulator"),
        ("sum.ExactSum.words sum", "sum.ExactSum.words accumulator"),
    ] {
        require(out.matches(orig).count() == 1, ctx, format!("unexpected capture of {orig}"))?;
        out = out.replace(orig, repl);
    }
    let stepped: &[(&str, usize)] = &[
        ("max.binary64.mul", 1),
        ("max.binary64.div", 1),
        ("max.binary64.sqrt", 1),
        ("heat.enclosure.product_bounds", 2),
        ("heat.enclosure.quotient_bounds", 2),
        ("heat.enclosure.square_div_upper_by_quotient", 1),
        ("heat.enclosure.square_div_upper_by_square", 1),
    ];
    for (name, expected) in stepped {
        let (next, found) = replace_call_sites(&out, name, " float", true);
        require(found == *expected, ctx, format!("unexpected call count ({found} != {expected}) for {name}"))?;
        out = next;
    }
    Ok(out)
}

fn bind_enclosure_arith_types(source: &str) -> Result<String, String> {
    let ctx = "enclosure arithmetic capture";
    let out = source.replacen(
        "import Aeneas\n",
        "import Aeneas\nimport Max.Generated.AccumulatorSource.Types\nimport Max.Generated.WordExpansionSource.Types\n",
        1,
    );
    let expected = concat!(
        "@[discriminant isize]\n",
        "inductive sum.WordExpansion where\n",
        "| Compact : Std.U64 → Std.U64 → sum.WordExpansion\n",
        "| Wide : Array Std.U64 34#usize → Bool → sum.WordExpansion\n",
        "\n",
        "structure sum.Wide where\n",
        "  words : alloc.vec.Vec Std.U64\n",
        "  negative : Bool\n",
        "\n",
        "@[discriminant isize]\n",
        "inductive sum.Representation where\n",
        "| Compact : Std.U64 → Std.U64 → sum.Representation\n",
        "| Wide : sum.Wide → sum.Representation\n",
        "\n",
        "@[reducible]\n",
        "def sum.ExactSum := sum.Representation\n",
    );
    let start = out
        .find("/-- [max::sum::WordExpansion]")
        .ok_or_else(|| format!("{ctx}: missing WordExpansion"))?;
    let stop = out
        .find("\nend MaxEnclosureArithmeticSource")
        .ok_or_else(|| format!("{ctx}: missing end namespace"))?;
    let stripped = strip_doc_comments(&out[start..stop]);
    require(stripped == expected, ctx, "unexpected native accumulator or iterator type")?;
    Ok(format!(
        "{}abbrev sum.ExactSum := MaxAccumulatorSource.sum.ExactSum\n\
abbrev sum.WordExpansion := MaxWordExpansionSource.sum.WordExpansion\n{}",
        &out[..start],
        &out[stop..]
    ))
}

// ---------------------------------------------------------------------------
// heat-enclosure
// ---------------------------------------------------------------------------

pub(crate) fn run_heat_enclosure(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-heat-enclosure", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("heat_enclosure_native.llbc");
    let llbc_out = scratch.path().join("heat_words.llbc");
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
                "crate::heat::enclosure::replay_totals",
                "--start-from",
                "crate::heat::enclosure::enclose_port_heat",
                "--start-from",
                "crate::heat::enclosure::finish_zero_port_certificate",
                "--start-from",
                "crate::heat::enclosure::flow_energy_upper",
                "--opaque",
                "crate::heat::enclosure::exact_sum_bounds",
                "--opaque",
                "crate::heat::enclosure::product_bounds",
                "--opaque",
                "crate::heat::enclosure::sqrt_bounds",
                "--opaque",
                "crate::heat::enclosure::square_div_upper",
                "--opaque",
                "crate::sum::_::add_for_total",
                "--opaque",
                "crate::circuit::_::motional_voltage_and_cross",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_heat_enclosure_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxHeatEnclosureSource",
        "Max/Generated/HeatEnclosureSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/HeatEnclosureSource");
    let rescan_types = fs::read_to_string(repo_root.join("proofs/Max/Generated/RescanSource/Types.lean"))
        .map_err(|e| e.to_string())?;
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    let types = bind_heat_enclosure_types(&types_raw, &rescan_types)?;
    let funs = bind_heat_enclosure_funs(&funs_raw)?;

    check_or_write_file(
        repo_root,
        "Max/Generated/HeatEnclosureSource/Types.lean",
        types.as_bytes(),
        write,
    )?;
    check_or_write_file(
        repo_root,
        "Max/Generated/HeatEnclosureSource/Funs.lean",
        funs.as_bytes(),
        write,
    )?;
    Ok(2)
}

fn adapt_heat_enclosure_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "heat enclosure capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;

    let capture = HeatCapture::new(ir);
    let exact_sum = TypeShape::nominal("max::sum::ExactSum");
    let face = TypeShape::nominal("max::circuit::Face");
    let vector = TypeShape::array(TypeShape::lit("F64"), 3);
    let bounds_opt = TypeShape::option(TypeShape::nominal("max::heat::enclosure::Bounds"));
    let mut trusted: BTreeSet<usize> = [
        capture.function(
            "max::sum::add_for_total",
            &[
                TypeShape::mut_ref(exact_sum.clone()),
                TypeShape::lit("F64"),
                TypeShape::lit("Usize"),
            ],
            &TypeShape::result(TypeShape::tuple(vec![]), TypeShape::nominal("max::error::Error")),
            Some(&exact_sum),
            None,
            "Opaque",
            Some(1),
        )?,
        capture.function(
            "max::circuit::motional_voltage_and_cross",
            &[TypeShape::shared(face.clone()), vector.clone(), vector.clone()],
            &TypeShape::tuple(vec![TypeShape::lit("F64"), vector]),
            Some(&face),
            None,
            "Opaque",
            Some(1),
        )?,
        capture.function(
            "max::heat::enclosure::exact_sum_bounds",
            &[TypeShape::shared(exact_sum)],
            &bounds_opt,
            None,
            None,
            "Opaque",
            Some(7),
        )?,
        capture.function(
            "max::heat::enclosure::product_bounds",
            &[TypeShape::lit("F64"), TypeShape::lit("F64")],
            &bounds_opt,
            None,
            None,
            "Opaque",
            Some(8),
        )?,
        capture.function(
            "max::heat::enclosure::sqrt_bounds",
            &[TypeShape::lit("F64")],
            &bounds_opt,
            None,
            None,
            "Opaque",
            Some(5),
        )?,
        capture.function(
            "max::heat::enclosure::square_div_upper",
            &[TypeShape::lit("F64"), TypeShape::lit("F64")],
            &TypeShape::option(TypeShape::lit("F64")),
            None,
            None,
            "Opaque",
            Some(2),
        )?,
        capture.function(
            "core::option::ok_or",
            &[TypeShape::option(TypeShape::free(0)), TypeShape::free(1)],
            &TypeShape::result(TypeShape::free(0), TypeShape::free(1)),
            Some(&TypeShape::option(TypeShape::bound(0, 0))),
            None,
            "Opaque",
            Some(19),
        )?,
    ]
    .into_iter()
    .collect();

    let f64_shape = TypeShape::lit("F64");
    let bool_shape = TypeShape::lit("Bool");
    let method_specs: &[(&str, Vec<TypeShape>, TypeShape)] = &[
        ("abs", vec![f64_shape.clone()], f64_shape.clone()),
        ("min", vec![f64_shape.clone(), f64_shape.clone()], f64_shape.clone()),
        ("max", vec![f64_shape.clone(), f64_shape.clone()], f64_shape.clone()),
        ("is_finite", vec![f64_shape.clone()], bool_shape),
        ("INFINITY", vec![], f64_shape.clone()),
    ];
    let mut float_methods: BTreeMap<&str, usize> = BTreeMap::new();
    for (mname, inputs, out) in method_specs {
        let id = capture.function(
            &format!("core::f64::{mname}"),
            inputs,
            out,
            Some(&f64_shape),
            None,
            "Opaque",
            None,
        )?;
        trusted.insert(id);
        float_methods.insert(*mname, id);
    }
    for (&mname, &id) in &float_methods {
        rename_binary64(ir, id, if mname == "INFINITY" { "infinity" } else { mname });
    }

    let op_names = ["equal", "less", "less_equal"];
    let template = ir["fun_decls"][float_methods["is_finite"]].clone();
    let mut op_ids: BTreeMap<&str, usize> = BTreeMap::new();
    let mut prepend = Vec::new();
    for name in op_names {
        let new_id = ir["fun_decls"].as_array().unwrap().len();
        let mut decl = template.clone();
        decl["def_id"] = json!(new_id);
        decl["signature"]["inputs"] = json!([f64_ty(), f64_ty()]);
        ir["fun_decls"].as_array_mut().unwrap().push(decl);
        rename_binary64(ir, new_id, name);
        trusted.insert(new_id);
        op_ids.insert(name, new_id);
        prepend.push(json!({"Fun": {"NonRec": new_id}}));
    }
    let ordered = ir["ordered_decls"].as_array_mut().unwrap();
    prepend.extend(ordered.iter().cloned());
    *ordered = prepend;

    let mut next_block = max_annotated_id(&ir["fun_decls"]) + 1;
    let funcs_snap = ir["fun_decls"].as_array().unwrap().clone();
    let traits_snap = ir["trait_decls"].as_array().unwrap().clone();
    let mut ops: BTreeMap<String, usize> = BTreeMap::new();

    for field in [
        "type_decls",
        "fun_decls",
        "global_decls",
        "trait_decls",
        "trait_impls",
        "item_names",
    ] {
        ir[field] = rewrite_he_node(
            &ir[field],
            None,
            &funcs_snap,
            &traits_snap,
            &trusted,
            &op_ids,
            &mut next_block,
            &mut ops,
        )?;
    }

    let expected: BTreeMap<String, usize> = [
        ("Eq", 1),
        ("zero", 11),
        ("Gt", 6),
        ("negation", 12),
        ("Lt", 1),
        ("Le", 1),
        ("Ge", 1),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_owned(), v))
    .collect();
    require(ops == expected, ctx, format!("unexpected floating operators {ops:?}"))?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn rewrite_he_node(
    node: &Value,
    span: Option<&Value>,
    funcs: &[Value],
    traits: &[Value],
    trusted: &BTreeSet<usize>,
    op_ids: &BTreeMap<&str, usize>,
    next_block: &mut u64,
    ops: &mut BTreeMap<String, usize>,
) -> Result<Value, String> {
    let ctx = "heat enclosure capture";
    if *node == f64_ty() {
        return Ok(u64_ty());
    }
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(rewrite_he_node(item, span, funcs, traits, trusted, op_ids, next_block, ops)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            let cur_span = map.get("span").or(span);
            if map.contains_key("Float") {
                require(
                    *node == json!({"Float": {"value": "0", "ty": "F64"}}),
                    ctx,
                    "unexpected floating literal",
                )?;
                *ops.entry("zero".to_owned()).or_insert(0) += 1;
                return Ok(unsigned_scalar("U64", 0));
            }
            if let Some(assign) = map.get("Assign").and_then(Value::as_array)
                && has_float(node)
            {
                let (dest, expr) = (&assign[0], &assign[1]);
                if let Some(unary) = expr.get("UnaryOp").and_then(Value::as_array) {
                    let (op, word) = (&unary[0], &unary[1]);
                    require(
                        *op == json!({"Neg": "Wrap"})
                            && dest["ty"] == f64_ty()
                            && operand_type(word, ctx)? == &f64_ty(),
                        ctx,
                        "unexpected floating unary operator",
                    )?;
                    *ops.entry("negation".to_owned()).or_insert(0) += 1;
                    let mask = json!({"Const": {"kind": {"Literal": unsigned_scalar("U64", 1u128 << 63)}, "ty": u64_ty()}});
                    return Ok(json!({"Assign": [
                        rewrite_he_node(dest, cur_span, funcs, traits, trusted, op_ids, next_block, ops)?,
                        {"BinaryOp": ["BitXor", rewrite_he_node(word, cur_span, funcs, traits, trusted, op_ids, next_block, ops)?, mask]}
                    ]}));
                }
                if let Some(binop) = expr.get("BinaryOp").and_then(Value::as_array) {
                    let op_str = binop[0].as_str().ok_or("unexpected float binop")?;
                    let (name, swap) = match op_str {
                        "Eq" => ("equal", false),
                        "Lt" => ("less", false),
                        "Gt" => ("less", true),
                        "Le" => ("less_equal", false),
                        "Ge" => ("less_equal", true),
                        other => return Err(format!("{ctx}: unexpected floating operator {other}")),
                    };
                    let (left, right) = (&binop[1], &binop[2]);
                    require(
                        dest["ty"] == bool_ty()
                            && operand_type(left, ctx)? == &f64_ty()
                            && operand_type(right, ctx)? == &f64_ty(),
                        ctx,
                        format!("unexpected floating operator {op_str}"),
                    )?;
                    *ops.entry(op_str.to_owned()).or_insert(0) += 1;
                    let block_id = *next_block;
                    *next_block += 1;
                    let args_val = if swap {
                        json!([right, left])
                    } else {
                        json!([left, right])
                    };
                    let rewritten_args = rewrite_he_node(
                        &args_val, cur_span, funcs, traits, trusted, op_ids, next_block, ops,
                    )?;
                    return Ok(json!({"Call": {
                        "call": {
                            "func": {"Regular": {"kind": {"Fun": {"Regular": op_ids[name]}}, "generics": empty_args()}},
                            "args": rewritten_args,
                            "dest": dest,
                        },
                        "on_unwind": {"span": cur_span.cloned().unwrap_or(Value::Null), "id": block_id, "statements": []},
                    }}));
                }
                require(
                    expr.as_object()
                        .is_some_and(|m| m.keys().all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate"))),
                    ctx,
                    "unexpected floating assignment",
                )?;
            }
            if let Some(call_wrap) = map.get("Call")
                && has_float(node)
            {
                let kind = &call_wrap["call"]["func"]["Regular"]["kind"];
                let target = &kind["Fun"];
                if let Some(id) = target.get("Regular").and_then(Value::as_u64) {
                    let id = id as usize;
                    let decl = &funcs[id];
                    let nm = decl_ident_path(decl);
                    let refs: Vec<&str> = nm.iter().map(String::as_str).collect();
                    let ok = trusted.contains(&id)
                        || (decl["item_meta"]["is_local"] == true && decl["body"] != "Opaque")
                        || matches!(
                            refs.as_slice(),
                            ["core", "result", "branch"]
                                | ["core", "result", "from_residual"]
                                | ["core", "slice", "len"]
                        );
                    require(ok, ctx, format!("unexpected floating leaf {nm:?}"))?;
                } else {
                    let builtin = target.get("Builtin");
                    let fn_once_ok = kind.get("Trait").and_then(Value::as_array).is_some_and(|t| {
                        t[1] == 0
                            && t[0]["Untagged"]["trait_decl_ref"]["skip_binder"]["id"]
                                .as_u64()
                                .is_some_and(|tid| {
                                    let tn = decl_ident_path(&traits[tid as usize]);
                                    tn == ["core", "ops", "function", "FnOnce"]
                                })
                    });
                    require(
                        builtin == Some(&json!("ArrayToSliceShared"))
                            || builtin == Some(&shared_slice_index()["Builtin"])
                            || fn_once_ok,
                        ctx,
                        format!("unexpected floating call {kind}"),
                    )?;
                }
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(
                    k.clone(),
                    rewrite_he_node(v, cur_span, funcs, traits, trusted, op_ids, next_block, ops)?,
                );
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn bind_heat_enclosure_types(source: &str, rescan: &str) -> Result<String, String> {
    let ctx = "heat enclosure capture";
    let attr = "@[discriminant isize]\n";
    require(source.matches(attr).count() == 7, ctx, "unexpected discriminant count")?;
    let mut out = source.replace(attr, "");
    let rescan_types = [
        "circuit.Axis",
        "circuit.Node",
        "circuit.Face",
        "error.Field",
        "error.Stage",
        "error.Error",
        "heat.HeatCertificateError",
        "sum.Wide",
        "sum.Representation",
        "sum.ExactSum",
    ];
    for name in rescan_types {
        let block = lean_declaration_block(&out, name, ctx)?.to_owned();
        let expected = lean_declaration_block(rescan, name, ctx)?;
        require(block == expected, ctx, format!("rescan type {name} disagrees"))?;
        out = out.replacen(&block, &format!("abbrev {name} := MaxRescanSource.{name}"), 1);
    }
    require(
        lean_declaration_block(&out, "heat.enclosure.Bounds", ctx)? == BOUNDS_FIELDS,
        ctx,
        "arithmetic bounds have changed",
    )?;
    out = out.replace(
        BOUNDS_FIELDS,
        "abbrev heat.enclosure.Bounds := MaxEnclosureArithmeticSource.heat.enclosure.Bounds",
    );
    Ok(out.replacen(
        "import Aeneas\n",
        "import Max.Generated.RescanSource.Types\nimport Max.Generated.EnclosureArithmeticSource.Types\n",
        1,
    ))
}

fn bind_heat_enclosure_funs(source: &str) -> Result<String, String> {
    let ctx = "heat enclosure capture";
    let available: BTreeSet<&str> = [
        "add_term",
        "add_bounds_if_finite_loop.body",
        "add_bounds_if_finite_loop",
        "add_bounds_if_finite",
        "add_bounds",
        "enclose_face_replay",
        "enclose_face_gap",
        "replay_totals_loop.body",
        "replay_totals_loop",
        "replay_totals",
        "finish_certificate",
        "finish_zero_port_certificate",
        "flow_energy_upper_loop.body",
        "flow_energy_upper_loop",
        "flow_energy_upper",
        "upper_sum",
        "enclose_norm_heat",
        "tighten_port_heat",
        "enclose_port_heat",
    ]
    .into_iter()
    .collect();
    let arithmetic: BTreeSet<&str> = [
        "enclose_face_replay",
        "enclose_face_gap",
        "replay_totals_loop.body",
        "replay_totals_loop",
        "replay_totals",
        "flow_energy_upper_loop.body",
        "flow_energy_upper_loop",
        "flow_energy_upper",
        "enclose_norm_heat",
        "tighten_port_heat",
        "enclose_port_heat",
    ]
    .into_iter()
    .collect();
    let motion: BTreeSet<&str> = ["replay_totals_loop.body", "replay_totals_loop", "replay_totals"]
        .into_iter()
        .collect();
    let roots: BTreeSet<&str> = [
        "replay_totals",
        "finish_zero_port_certificate",
        "flow_energy_upper",
        "enclose_port_heat",
    ]
    .into_iter()
    .collect();

    let mut out = source.to_owned();
    let mut all_names: BTreeSet<&str> = BTreeSet::new();
    all_names.extend(&available);
    all_names.extend(&arithmetic);
    all_names.extend(&motion);
    for name in all_names {
        let mut params = Vec::new();
        if available.contains(name) {
            params.push(("available", "Std.Usize → Bool"));
        }
        if name == "enclose_port_heat" {
            params.push(("availableTighten", "Std.Usize → Bool"));
        }
        if arithmetic.contains(name) {
            params.push(("float", "MaxEnclosureArithmeticSource.FloatOps"));
        }
        if motion.contains(name) {
            params.push(("motion_word", "Motion"));
        }
        let qual = format!("heat.enclosure.{name}");
        let def_hdr = format!("def {qual}\n");
        require(out.matches(&def_hdr).count() == 1, ctx, format!("unexpected def for {name}"))?;
        let param_decl = params
            .iter()
            .map(|(p, k)| format!("({p} : {k})"))
            .collect::<Vec<_>>()
            .join(" ");
        out = out.replace(&def_hdr, &format!("{def_hdr}  {param_decl}\n"));
        let arg_str = format!(
            " {}",
            params.iter().map(|(p, _)| *p).collect::<Vec<_>>().join(" ")
        );
        let (next, calls) = replace_call_sites(&out, &qual, &arg_str, true);
        require(calls > 0 || roots.contains(name), ctx, format!("expected caller of {name}"))?;
        out = next;
    }

    let tighten = "heat.enclosure.tighten_port_heat available float";
    require(out.matches(tighten).count() == 1, ctx, "expected one optional tightening call")?;
    out = out.replace(tighten, "heat.enclosure.tighten_port_heat availableTighten float");

    let externals = [
        ("sum.ExactSum.add_for_total", " available"),
        ("circuit.Face.motional_voltage_and_cross", " motion_word"),
        ("heat.enclosure.product_bounds", " float"),
        ("heat.enclosure.sqrt_bounds", " float"),
        ("heat.enclosure.square_div_upper", " float"),
    ];
    for (name, arg) in externals {
        let (next, calls) = replace_call_sites(&out, name, arg, false);
        require(calls > 0, ctx, format!("expected caller of {name}"))?;
        out = next;
    }
    for name in [
        "circuit.Node",
        "error.Error",
        "heat.HeatCertificateError",
        "sum.Representation",
    ] {
        out = out.replace(&format!("{name}."), &format!("MaxRescanSource.{name}."));
    }
    out = replace_bare_exact_sum(&out);
    Ok(out.replace("max.binary64.", "binary64."))
}

fn replace_bare_exact_sum(source: &str) -> String {
    let needle = "sum.ExactSum";
    let repl = "MaxHeatEnclosureSource.sum.ExactSum";
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len() + 64);
    let mut pos = 0usize;
    while let Some(rel) = source[pos..].find(needle) {
        let start = pos + rel;
        let end = start + needle.len();
        let before_ok = start == 0 || {
            let p = bytes[start - 1];
            !(p.is_ascii_alphanumeric() || p == b'_' || p == b'.')
        };
        let after_ok = end == bytes.len() || {
            let n = bytes[end];
            !(n.is_ascii_alphanumeric() || n == b'_')
        };
        let not_def = !source[..start].ends_with("def ");
        if before_ok && after_ok && not_def {
            out.push_str(&source[pos..start]);
            out.push_str(repl);
        } else {
            out.push_str(&source[pos..end]);
        }
        pos = end;
    }
    out.push_str(&source[pos..]);
    out
}

// ---------------------------------------------------------------------------
// heat-wire
// ---------------------------------------------------------------------------

pub(crate) fn run_heat_wire(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-heat-wire", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("heat_wire_native.llbc");
    let llbc_out = scratch.path().join("heat_words.llbc");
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
                "crate::heat::enclosure::enclose",
                "--start-from",
                "crate::heat::enclosure::enclose_with_ports",
                "--start-from",
                "crate::heat::forest::accept_witness",
                "--opaque",
                "crate::heat::enclosure::replay_totals",
                "--opaque",
                "crate::heat::enclosure::finish_certificate",
                "--opaque",
                "crate::heat::enclosure::finish_zero_port_certificate",
                "--opaque",
                "crate::heat::enclosure::enclose_port_heat",
                "--opaque",
                "crate::heat::enclosure::flow_energy_upper",
                "--opaque",
                "crate::heat::forest::check_witness",
                "--opaque",
                "crate::heat::forest::_::seeded_witness",
                "--opaque",
                "crate::heat::forest::_::port_only",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    let trusted = bound_wire_leaves(&doc["translated"])?;
    adapt_wire_words(&mut doc, Some(&trusted))?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxHeatWireSource",
        "Max/Generated/HeatWireSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/HeatWireSource");
    let rescan_types = fs::read_to_string(repo_root.join("proofs/Max/Generated/RescanSource/Types.lean"))
        .map_err(|e| e.to_string())?;
    let enc_types =
        fs::read_to_string(repo_root.join("proofs/Max/Generated/HeatEnclosureSource/Types.lean"))
            .map_err(|e| e.to_string())?;
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    let types = bind_heat_wire_types(&types_raw, &rescan_types, &enc_types)?;
    let funs = bind_heat_wire_funs(&funs_raw)?;

    check_or_write_file(repo_root, "Max/Generated/HeatWireSource/Types.lean", types.as_bytes(), write)?;
    check_or_write_file(repo_root, "Max/Generated/HeatWireSource/Funs.lean", funs.as_bytes(), write)?;
    Ok(2)
}

fn bound_wire_leaves(ir: &Value) -> Result<BTreeSet<usize>, String> {
    let cap = HeatCapture::new(ir);
    let problem = TypeShape::nominal("max::heat::HeatCertificateError");
    let bounds = TypeShape::nominal("max::heat::enclosure::Bounds");
    let port_forest = TypeShape::nominal("max::heat::forest::PortForest");
    let witness = TypeShape::nominal("max::heat::forest::CheckedWitness");
    let inputs = TypeShape::nominal("max::solve::PotentialInputs");
    let solution = TypeShape::shared(TypeShape::nominal("max::solve::PotentialSolution"));
    let face_slice = TypeShape::shared(TypeShape::slice(TypeShape::nominal("max::circuit::Face")));
    let words = TypeShape::shared(TypeShape::slice(TypeShape::lit("F64")));
    let sums = TypeShape::slice(TypeShape::nominal("max::sum::ExactSum"));
    let ans = |v: TypeShape| TypeShape::result(v, problem.clone());
    let totals = ans(TypeShape::tuple(vec![bounds.clone(), TypeShape::lit("F64")]));
    let cert = ans(TypeShape::nominal("max::heat::HeatCertificate"));
    let vec_sum = TypeShape::adt("alloc::vec::Vec", vec![TypeShape::nominal("max::sum::ExactSum")]);
    let circuit = TypeShape::nominal("max::circuit::Circuit");

    cap.function("max::heat::enclosure::enclose", &[inputs.clone(), solution.clone(), witness.clone()], &cert, None, None, "Structured", None)?;
    cap.function("max::heat::enclosure::enclose_with_ports", &[inputs.clone(), solution.clone(), port_forest.clone()], &cert, None, None, "Structured", None)?;
    cap.function("max::heat::enclosure::enclose_replay", &[inputs.clone(), solution, TypeShape::shared(witness.clone())], &totals, None, None, "Structured", Some(2))?;
    cap.function("max::heat::forest::accept_witness", &[face_slice.clone(), TypeShape::option(words.clone()), ans(TypeShape::tuple(vec![vec_sum.clone(), vec_sum.clone()]))], &ans(vec_sum), None, None, "Structured", None)?;
    cap.function("max::circuit::faces", &[TypeShape::shared(circuit.clone())], &face_slice, Some(&circuit), None, "Structured", Some(1))?;

    let leaves = [
        cap.function("max::heat::enclosure::replay_totals", &[face_slice.clone(), words.clone(), inputs, words.clone(), TypeShape::shared(sums.clone())], &totals, None, None, "Opaque", Some(1))?,
        cap.function("max::heat::enclosure::finish_zero_port_certificate", &[bounds.clone(), TypeShape::lit("F64"), TypeShape::lit("F64")], &cert, None, None, "Opaque", Some(1))?,
        cap.function("max::heat::enclosure::finish_certificate", &[bounds.clone(), bounds.clone(), TypeShape::lit("F64"), TypeShape::lit("F64")], &cert, None, None, "Opaque", Some(1))?,
        cap.function("max::heat::enclosure::enclose_port_heat", &[bounds.clone(), TypeShape::lit("F64"), TypeShape::free(0)], &ans(bounds), None, None, "Opaque", Some(1))?,
        cap.function("max::heat::enclosure::flow_energy_upper", &[words.clone(), TypeShape::shared(sums.clone())], &ans(TypeShape::option(TypeShape::lit("F64"))), None, None, "Opaque", Some(1))?,
        cap.function("max::heat::forest::check_witness", &[face_slice, TypeShape::shared(sums.clone()), TypeShape::option(words), TypeShape::mut_ref(sums)], &ans(TypeShape::tuple(vec![])), None, None, "Opaque", Some(1))?,
        cap.function("max::heat::forest::seeded_witness", &[TypeShape::shared(port_forest.clone())], &ans(witness.clone()), Some(&port_forest), None, "Opaque", Some(1))?,
        cap.function("max::heat::forest::port_only", std::slice::from_ref(&port_forest), &ans(witness), Some(&port_forest), None, "Opaque", Some(1))?,
    ];
    Ok(leaves.into_iter().collect())
}

fn adapt_wire_words(doc: &mut Value, trusted: Option<&BTreeSet<usize>>) -> Result<(), String> {
    let ctx = "heat forwarding capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;
    let funcs = ir["fun_decls"].as_array().unwrap().clone();
    for field in [
        "type_decls",
        "fun_decls",
        "global_decls",
        "trait_decls",
        "trait_impls",
        "item_names",
    ] {
        ir[field] = rewrite_wire_node(&ir[field], &funcs, trusted)?;
    }
    Ok(())
}

fn rewrite_wire_node(
    node: &Value,
    funcs: &[Value],
    trusted: Option<&BTreeSet<usize>>,
) -> Result<Value, String> {
    let ctx = "heat forwarding capture";
    if *node == f64_ty() {
        return Ok(u64_ty());
    }
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(rewrite_wire_node(item, funcs, trusted)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            require(!map.contains_key("Float"), ctx, "unexpected floating literal")?;
            if let Some(assign) = map.get("Assign").and_then(Value::as_array)
                && has_float(node)
            {
                require(
                    assign[1]
                        .as_object()
                        .is_some_and(|m| m.keys().all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate"))),
                    ctx,
                    "unexpected arithmetic in heat handoff",
                )?;
            }
            if let Some(call_wrap) = map.get("Call")
                && has_float(node)
            {
                let ident = call_wrap["call"]["func"]
                    .get("Regular")
                    .and_then(|r| r.get("kind"))
                    .and_then(|k| k.get("Fun"))
                    .and_then(|f| f.get("Regular"))
                    .and_then(Value::as_u64)
                    .map(|id| id as usize)
                    .ok_or_else(|| format!("{ctx}: unexpected call taking binary64 words"))?;
                let decl = &funcs[ident];
                let local = decl["item_meta"]["is_local"] == true
                    && (trusted.is_none()
                        || decl["body"] != "Opaque"
                        || trusted.unwrap().contains(&ident));
                let nm = decl_ident_path(decl);
                let refs: Vec<&str> = nm.iter().map(String::as_str).collect();
                let std_ok = matches!(
                    refs.as_slice(),
                    ["core", "result", "branch"]
                        | ["core", "result", "from_residual"]
                        | ["core", "option", "unwrap_or"]
                        | ["alloc", "vec", "deref"]
                );
                require(local || std_ok, ctx, format!("unexpected binary64 leaf {nm:?}"))?;
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), rewrite_wire_node(v, funcs, trusted)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn bind_heat_wire_types(source: &str, rescan: &str, enclosure: &str) -> Result<String, String> {
    let ctx = "heat forwarding capture";
    let marker = "@[discriminant isize]\n";
    require(source.matches(marker).count() == 5, ctx, "unexpected discriminant count")?;
    let mut out = source.replace(marker, "");
    let groups: &[(&[&str], &str, &str)] = &[
        (
            &[
                "circuit.Axis",
                "circuit.Face",
                "circuit.Node",
                "heat.HeatCertificateError",
                "sum.ExactSum",
                "sum.Representation",
                "sum.Wide",
            ],
            rescan,
            "MaxRescanSource",
        ),
        (
            &[
                "heat.HeatCertificate",
                "heat.WattInterval",
                "heat.enclosure.Bounds",
                "solve.PotentialInputs",
            ],
            enclosure,
            "MaxHeatEnclosureSource",
        ),
    ];
    for &(names, shared, ns) in groups {
        for &name in names {
            let block = lean_declaration_block(&out, name, ctx)?.to_owned();
            let expected = if name == "heat.enclosure.Bounds" {
                BOUNDS_FIELDS
            } else {
                lean_declaration_block(shared, name, ctx)?
            };
            require(block == expected, ctx, format!("shared type {name} disagrees"))?;
            out = out.replacen(&block, &format!("abbrev {name} := {ns}.{name}"), 1);
        }
    }
    Ok(out.replacen("import Aeneas\n", "import Max.Generated.HeatEnclosureSource.Types\n", 1))
}

fn bind_heat_wire_funs(source: &str) -> Result<String, String> {
    let ctx = "heat forwarding capture";
    let closure = "heat.enclosure.enclose_with_ports.closure.Insts.CoreOpsFunctionFnOnceTupleResultOptionU64HeatCertificateError";
    let closure_call = format!("{closure}.call_once");
    let defs = [
        "heat.enclosure.enclose_replay",
        "heat.enclosure.enclose",
        "heat.enclosure.enclose_with_ports",
        "heat.forest.accept_witness",
        closure,
        &closure_call,
    ];
    let mut out = source.to_owned();
    for name in defs {
        let mut count = 0usize;
        let mut rebuilt = String::with_capacity(out.len() + 32);
        let bytes = out.as_bytes();
        let mut pos = 0usize;
        while pos < bytes.len() {
            let word_boundary = pos == 0
                || !(bytes[pos - 1].is_ascii_alphanumeric() || bytes[pos - 1] == b'_');
            if word_boundary && out[pos..].starts_with("def") {
                let mut cursor = pos + 3;
                let ws_start = cursor;
                while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
                    cursor += 1;
                }
                if cursor > ws_start && out[cursor..].starts_with(name) {
                    let after_name = cursor + name.len();
                    if out[after_name..].chars().next().is_some_and(char::is_whitespace) {
                        rebuilt.push_str(&out[pos..after_name]);
                        rebuilt.push_str("\n  (ops : WireOps)");
                        pos = after_name;
                        count += 1;
                        continue;
                    }
                }
            }
            let ch = out[pos..].chars().next().unwrap();
            rebuilt.push(ch);
            pos += ch.len_utf8();
        }
        require(count == 1, ctx, format!("unexpected def count ({count}) for {name}"))?;
        out = rebuilt;
    }

    let callers: &[(&str, usize)] = &[
        ("heat.enclosure.enclose_replay", 2),
        ("heat.enclosure.replay_totals", 1),
        ("heat.enclosure.finish_zero_port_certificate", 1),
        ("heat.enclosure.finish_certificate", 1),
        ("heat.enclosure.enclose_port_heat", 1),
        ("heat.enclosure.flow_energy_upper", 1),
        ("heat.forest.PortForest.seeded_witness", 1),
        ("heat.forest.PortForest.port_only", 1),
        ("heat.forest.check_witness", 1),
    ];
    for &(name, expected) in callers {
        let (next, count) = replace_call_sites(&out, name, " ops", true);
        require(count == expected, ctx, format!("unexpected caller count ({count} != {expected}) for {name}"))?;
        out = next;
    }

    // `closure.call_once` at start of indented line (not `def ...` and not already followed by `(ops`).
    let mut call_once_count = 0usize;
    let mut rebuilt = String::with_capacity(out.len() + 32);
    let mut line_offset = 0usize;
    for seg in out.split_inclusive('\n') {
        let trimmed = seg.trim_start_matches(' ');
        let indent = seg.len() - trimmed.len();
        if let Some(rest) = trimmed.strip_prefix(&closure_call)
            && rest.chars().next().is_some_and(char::is_whitespace)
            && !out[line_offset + indent + closure_call.len()..]
                .trim_start()
                .starts_with("(ops")
        {
            rebuilt.push_str(&seg[..indent]);
            rebuilt.push_str(&closure_call);
            rebuilt.push_str(" ops");
            rebuilt.push_str(rest);
            call_once_count += 1;
        } else {
            rebuilt.push_str(seg);
        }
        line_offset += seg.len();
    }
    require(call_once_count == 1, ctx, "unexpected caller count for closure.call_once")?;
    out = rebuilt;

    // Closure dictionary use: `<ws><closure><ws>replay_heat`.
    let mut dict_count = 0usize;
    let mut rebuilt = String::with_capacity(out.len() + 32);
    let mut line_offset = 0usize;
    for seg in out.split_inclusive('\n') {
        let trimmed = seg.trim_start_matches([' ', '\t']);
        let indent = seg.len() - trimmed.len();
        if let Some(rest) = trimmed.strip_prefix(closure)
            && rest.chars().next().is_some_and(char::is_whitespace)
            && out[line_offset + indent + closure.len()..]
                .trim_start()
                .starts_with("replay_heat")
        {
            rebuilt.push_str(&seg[..indent]);
            rebuilt.push('(');
            rebuilt.push_str(closure);
            rebuilt.push_str(" ops)");
            rebuilt.push_str(rest);
            dict_count += 1;
        } else {
            rebuilt.push_str(seg);
        }
        line_offset += seg.len();
    }
    require(dict_count == 1, ctx, "unexpected closure dictionary use")?;
    out = rebuilt;

    let face_access = "← circuit.Circuit.impl.faces circuit";
    require(out.matches(face_access).count() == 1, ctx, "unexpected face access")?;
    Ok(out.replace(face_access, "← MaxHeatWireSource.circuit.Circuit.impl.faces circuit"))
}

// ---------------------------------------------------------------------------
// heat-witness
// ---------------------------------------------------------------------------

const HEAT_WITNESS_BUILD: &str = "\
-- Generated by adapt-heat-witness.py from the checked native handoff.
import Max.Generated.HeatWitnessSource.Bindings

namespace MaxHeatWitnessSource

open Aeneas Aeneas.Std Result

def heat.forest.build_witness (ops : WitnessOps) (circuit : circuit.Circuit)
    (forest : heat.forest.Forest) (ports : Option (Slice U64))
    (seeds : Option state.CurrentState) : Result (HeatResult (alloc.vec.Vec sum.ExactSum)) := do
  let candidate ← ops.candidate circuit forest ports seeds
  let faces ← MaxHeatWireSource.circuit.Circuit.impl.faces circuit
  MaxHeatWireSource.heat.forest.accept_witness ops.wire faces ports candidate

end MaxHeatWitnessSource
";

pub(crate) fn run_heat_witness(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-heat-witness", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("heat_witness_native.llbc");
    let llbc_out = scratch.path().join("heat_witness_source.llbc");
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
                "crate::heat::forest::witness",
                "--start-from",
                "crate::heat::forest::_::seeded_witness",
                "--start-from",
                "crate::heat::forest::_::port_only",
                "--opaque",
                "crate::heat::forest::_::new",
                "--opaque",
                "crate::heat::forest::witness_candidate",
                "--opaque",
                "crate::heat::forest::check_witness",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    check_heat_witness_callees(&doc)?;
    let (build_id, accept_id) = validate_heat_witness(&doc)?;
    for id in [build_id, accept_id] {
        doc["translated"]["fun_decls"][id]["body"] = json!("Opaque");
        doc["translated"]["fun_decls"][id]["item_meta"]["opacity"] = json!("Opaque");
    }
    adapt_wire_words(&mut doc, None)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxHeatWitnessSource",
        "Max/Generated/HeatWitnessSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/HeatWitnessSource");
    let wire_types = fs::read_to_string(repo_root.join("proofs/Max/Generated/HeatWireSource/Types.lean"))
        .map_err(|e| e.to_string())?;
    let rescan_types = fs::read_to_string(repo_root.join("proofs/Max/Generated/RescanSource/Types.lean"))
        .map_err(|e| e.to_string())?;
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    let types = bind_heat_witness_types(&types_raw, &wire_types, &rescan_types)?;
    let funs = bind_heat_witness_funs(&funs_raw)?;

    check_or_write_file(
        repo_root,
        "Max/Generated/HeatWitnessSource/Build.lean",
        HEAT_WITNESS_BUILD.as_bytes(),
        write,
    )?;
    check_or_write_file(
        repo_root,
        "Max/Generated/HeatWitnessSource/Types.lean",
        types.as_bytes(),
        write,
    )?;
    check_or_write_file(
        repo_root,
        "Max/Generated/HeatWitnessSource/Funs.lean",
        funs.as_bytes(),
        write,
    )?;
    Ok(3)
}

fn empty_params() -> Value {
    json!({
        "regions": [], "types": [], "const_generics": [], "trait_clauses": [],
        "regions_outlive": [], "types_outlive": [], "trait_type_constraints": []
    })
}

fn inherent_owner(self_ty: Value) -> Value {
    json!({"Impl": {"Ty": {"params": empty_params(), "skip_binder": self_ty, "kind": "InherentImplBlock"}}})
}

fn erase_regions(node: &Value) -> Value {
    match node {
        Value::Array(items) => Value::Array(items.iter().map(erase_regions).collect()),
        Value::Object(map) => {
            if map.len() == 1 && map.contains_key("Ref") {
                let arr = map["Ref"].as_array().unwrap();
                return json!({"Ref": [null, erase_regions(&arr[1]), arr[2]]});
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                if k == "regions" {
                    out.insert(k.clone(), json!([]));
                } else {
                    out.insert(k.clone(), erase_regions(v));
                }
            }
            Value::Object(out)
        }
        other => other.clone(),
    }
}

fn check_heat_witness_callees(doc: &Value) -> Result<(), String> {
    let ctx = "heat forwarding capture";
    let ir = &doc["translated"];
    let types = ir["type_decls"].as_array().unwrap();
    let type_owner = |parts: &[&str]| -> Result<Value, String> {
        let d = by_exact_name(types, &named(parts), ctx)?;
        Ok(inherent_owner(adt_ty(json!({"Adt": d["def_id"]}), vec![])))
    };
    let forest_owner = type_owner(&["max", "heat", "forest", "Forest"])?;
    let circuit_owner = type_owner(&["max", "circuit", "Circuit"])?;

    let mut actual_accept = named(&["max", "heat", "forest"]);
    actual_accept.push(json!({"Ident": ["accept_witness", 0]}));
    let mut sub_accept = named(&["max", "heat", "forest"]);
    sub_accept.push(forest_owner.clone());
    sub_accept.push(json!({"Ident": ["accept_witness", 0]}));

    let mut actual_faces = named(&["max", "circuit"]);
    actual_faces.push(circuit_owner);
    actual_faces.push(json!({"Ident": ["faces", 0]}));
    let mut sub_faces = named(&["max", "circuit"]);
    sub_faces.push(forest_owner);
    sub_faces.push(json!({"Ident": ["faces", 0]}));

    for (actual, substitute) in [(actual_accept, sub_accept), (actual_faces, sub_faces)] {
        let mut changed = doc.clone();
        let cir = &mut changed["translated"];
        let def_id = by_exact_name(cir["fun_decls"].as_array().unwrap(), &actual, ctx)?["def_id"]
            .as_u64()
            .unwrap() as usize;
        cir["fun_decls"][def_id]["item_meta"]["name"] = Value::Array(substitute.clone());
        for entry in cir["item_names"].as_array_mut().unwrap() {
            if entry["key"] == json!({"Fun": def_id}) {
                entry["value"] = Value::Array(substitute.clone());
            }
        }
        require(
            validate_heat_witness(&changed).is_err(),
            ctx,
            "accepted same-signature substitute",
        )?;
    }
    Ok(())
}

fn validate_heat_witness(doc: &Value) -> Result<(usize, usize), String> {
    let ctx = "heat forwarding capture";
    let ir = &doc["translated"];
    require(doc["has_errors"] == false && ir["crate_name"] == "max", ctx, "expected clean Max capture")?;
    let funs = ir["fun_decls"].as_array().unwrap();
    let types = ir["type_decls"].as_array().unwrap();
    let traits = ir["trait_decls"].as_array().unwrap();
    let impls = ir["trait_impls"].as_array().unwrap();

    let adt_of = |parts: &[&str], args: Vec<Value>| -> Result<Value, String> {
        let d = by_exact_name(types, &named(parts), ctx)?;
        Ok(adt_ty(json!({"Adt": d["def_id"]}), args))
    };
    let sref = |ty: Value| json!({"Untagged": {"Ref": [null, ty, "Shared"]}});
    let sl = |ty: Value| json!({"Untagged": {"Slice": ty}});
    let opt = |ty: Value| adt_of(&["core", "option", "Option"], vec![ty]);
    let error = adt_of(&["max", "heat", "HeatCertificateError"], vec![])?;
    let ret = |ty: Value| adt_of(&["core", "result", "Result"], vec![ty, error.clone()]);

    let circuit_ty = adt_of(&["max", "circuit", "Circuit"], vec![])?;
    let circuit = sref(circuit_ty.clone());
    let forest = sref(adt_of(&["max", "heat", "forest", "Forest"], vec![])?);
    let ports = opt(sref(sl(f64_ty())))?;
    let seeds = opt(sref(adt_of(&["max", "state", "CurrentState"], vec![])?))?;
    let faces = sref(sl(adt_of(&["max", "circuit", "Face"], vec![])?));
    let sums = adt_of(&["alloc", "vec", "Vec"], vec![adt_of(&["max", "sum", "ExactSum"], vec![])?])?;
    let pair = adt_ty(json!("Tuple"), vec![sums.clone(), sums.clone()]);
    let proposal = ret(pair.clone())?;
    let returned = ret(sums)?;

    let build = by_exact_name(funs, &named(&["max", "heat", "forest", "build_witness"]), ctx)?;
    let candidate = by_exact_name(funs, &named(&["max", "heat", "forest", "witness_candidate"]), ctx)?;
    let accept = by_exact_name(funs, &named(&["max", "heat", "forest", "accept_witness"]), ctx)?;
    let mut access_name = named(&["max", "circuit"]);
    access_name.push(inherent_owner(circuit_ty));
    access_name.push(json!({"Ident": ["faces", 0]}));
    let access = by_exact_name(funs, &access_name, ctx)?;

    let inputs = vec![circuit.clone(), forest.clone(), ports.clone(), seeds.clone()];
    for (decl, args, out) in [
        (build, inputs.clone(), returned.clone()),
        (candidate, inputs.clone(), proposal.clone()),
        (access, vec![circuit.clone()], faces.clone()),
        (accept, vec![faces.clone(), ports.clone(), proposal.clone()], returned.clone()),
    ] {
        require(
            decl["item_meta"]["is_local"] == true && decl["src"] == "TopLevel",
            ctx,
            "unexpected origin",
        )?;
        require(
            erase_regions(&decl["signature"]) == function_type(args, out),
            ctx,
            "unexpected signature",
        )?;
    }
    require(
        build["body"].get("Structured").is_some()
            && access["body"].get("Structured").is_some()
            && accept["body"].get("Structured").is_some()
            && candidate["body"] == "Opaque",
        ctx,
        "expected compiled handoff and opaque forest search",
    )?;

    let destruct = by_exact_name(traits, &named(&["core", "marker", "Destruct"]), ctx)?;
    let res_params = vec![
        json!({"Untagged": {"TypeVar": {"Free": 0}}}),
        json!({"Untagged": {"TypeVar": {"Free": 1}}}),
    ];
    let destruct_res = json!({
        "id": destruct["def_id"],
        "generics": {"regions": [], "types": [adt_of(&["core", "result", "Result"], res_params)?], "const_generics": [], "trait_refs": []}
    });
    let drop_impls: Vec<&Value> = impls
        .iter()
        .filter(|im| !im.is_null() && im["impl_trait"] == destruct_res)
        .collect();
    require(drop_impls.len() == 1, ctx, "expected standard Result destruction")?;
    let drop_impl = drop_impls[0];
    let mut drop_owner = named(&["core", "result", "Result"]);
    drop_owner.push(json!({"Impl": {"Trait": drop_impl["def_id"]}}));
    require(
        drop_impl["item_meta"]["name"] == Value::Array(drop_owner.clone())
            && drop_impl["item_meta"]["is_local"] == false,
        ctx,
        "unexpected owner of Result destruction",
    )?;
    let mut drop_glue_name = drop_owner;
    drop_glue_name.push(json!({"Ident": ["drop_glue", 0]}));
    let drop_glue = by_exact_name(funs, &drop_glue_name, ctx)?;
    require(
        drop_impl["methods"][0]["skip_binder"]["id"] == drop_glue["def_id"]
            && drop_glue["body"] == "Opaque",
        ctx,
        "unexpected Result drop_glue",
    )?;

    let body = &build["body"]["Structured"];
    let locals = body["locals"]["locals"].as_array().unwrap();
    let expected_tys = vec![
        returned,
        inputs[0].clone(),
        inputs[1].clone(),
        inputs[2].clone(),
        inputs[3].clone(),
        proposal.clone(),
        circuit.clone(),
        forest,
        ports.clone(),
        seeds,
        faces.clone(),
        faces.clone(),
        circuit,
        ports,
        proposal,
    ];
    require(
        body["locals"]["arg_count"] == 4
            && locals.len() == expected_tys.len()
            && locals.iter().enumerate().all(|(i, l)| {
                l["index"].as_u64() == Some(i as u64) && erase_regions(&l["ty"]) == expected_tys[i]
            }),
        ctx,
        "unexpected typed locals in build_witness",
    )?;

    let local = |idx: usize| json!({"kind": {"Local": idx}, "ty": locals[idx]["ty"]});
    let instructions = |block: &Value| -> Result<Vec<Value>, String> {
        let mut code = Vec::new();
        for stmt in block["statements"].as_array().unwrap() {
            let kind = &stmt["kind"];
            if let Some(m) = kind.as_object()
                && m.len() == 1
                && m.keys().all(|k| k == "StorageLive" || k == "StorageDead")
            {
                let idx = m.values().next().unwrap().as_u64().unwrap_or(u64::MAX) as usize;
                require(idx < expected_tys.len(), ctx, "unexpected storage lifetime")?;
            } else {
                code.push(kind.clone());
            }
        }
        Ok(code)
    };
    let check_drop = |kind: &Value, idx: usize, unwinding: bool| -> Result<(), String> {
        let action = &kind["Drop"];
        let ptr = &action["fn_ptr"];
        require(
            action["place"] == local(idx)
                && action["kind"] == "Conditional"
                && ptr["kind"] == json!({"Fun": {"Regular": drop_glue["def_id"]}})
                && erase_regions(&ptr["generics"])
                    == json!({"regions": [], "types": [pair, error], "const_generics": [], "trait_refs": []}),
            ctx,
            "unexpected destruction in build_witness",
        )?;
        let follow = instructions(&action["on_unwind"])?;
        let exp = if unwinding {
            vec![json!({"Abort": "UnwindTerminate"})]
        } else {
            vec![json!("UnwindResume")]
        };
        require(follow == exp, ctx, "unexpected destructor unwind behavior")
    };
    let check_call = |kind: &Value, target: &Value, args: &[usize], dest: usize, drops: &[usize]| -> Result<(), String> {
        let call = &kind["Call"]["call"];
        let func = &call["func"]["Regular"];
        let expected_args: Vec<Value> = args.iter().map(|&i| json!({"Move": local(i)})).collect();
        require(
            func["kind"] == json!({"Fun": {"Regular": target["def_id"]}})
                && erase_regions(&func["generics"]) == empty_args()
                && call["args"] == Value::Array(expected_args)
                && call["dest"] == local(dest),
            ctx,
            "unexpected call arguments in build_witness",
        )?;
        let unwind = instructions(&kind["Call"]["on_unwind"])?;
        require(
            unwind.len() == drops.len() + 1 && unwind.last() == Some(&json!("UnwindResume")),
            ctx,
            "unexpected call unwind behavior",
        )?;
        for (act, &idx) in unwind[..drops.len()].iter().zip(drops) {
            check_drop(act, idx, true)?;
        }
        Ok(())
    };
    let copy_stmt = |dest: usize, src: usize, mode: &str| {
        json!({"Assign": [local(dest), {"Use": [{mode: local(src)}, "Yes"]}]})
    };
    let unit_ty = adt_ty(json!("Tuple"), vec![]);
    let usize_ty = json!({"Untagged": {"Literal": {"UInt": "Usize"}}});
    let reborrow = |dest: usize, src: usize| {
        let inner = &locals[src]["ty"]["Untagged"]["Ref"][1];
        let ptr = if expected_tys[src] == faces {
            json!({"Copy": {"kind": {"Projection": [local(src), "PtrMetadata"]}, "ty": usize_ty}})
        } else {
            json!({"Const": {"kind": {"Adt": [null, []]}, "ty": unit_ty}})
        };
        json!({"Assign": [local(dest), {"Ref": {
            "place": {"kind": {"Projection": [local(src), "Deref"]}, "ty": inner},
            "kind": "Shared",
            "ptr_metadata": ptr,
        }}]})
    };

    let code = instructions(&body["body"])?;
    require(
        code.len() == 14
            && code[0..4] == [reborrow(6, 1), reborrow(7, 2), copy_stmt(8, 3, "Copy"), copy_stmt(9, 4, "Copy")],
        ctx,
        "unexpected candidate input preparation",
    )?;
    check_call(&code[4], candidate, &[6, 7, 8, 9], 5, &[])?;
    require(
        code[5..7] == [json!({"Borrowck": {"FakeRead": local(5)}}), reborrow(12, 1)],
        ctx,
        "face lookup did not use original circuit",
    )?;
    check_call(&code[7], access, &[12], 11, &[5])?;
    require(
        code[8..11] == [reborrow(10, 11), copy_stmt(13, 3, "Copy"), copy_stmt(14, 5, "Move")],
        ctx,
        "acceptance did not receive original ports and candidate result",
    )?;
    check_call(&code[11], accept, &[10, 13, 14], 0, &[14, 5])?;
    check_drop(&code[12], 5, false)?;
    require(code[13] == "Return", ctx, "handoff does not return acceptance result directly")?;
    Ok((
        build["def_id"].as_u64().unwrap() as usize,
        accept["def_id"].as_u64().unwrap() as usize,
    ))
}

fn bind_heat_witness_types(source: &str, wire: &str, rescan: &str) -> Result<String, String> {
    let ctx = "heat forwarding capture";
    let mut out = source.replace("@[discriminant isize]\n", "");
    let mut names = Vec::new();
    for line in out.lines() {
        for kw in ["inductive ", "structure ", "def "] {
            if let Some(rest) = line.strip_prefix(kw)
                && let Some((name, _)) = rest.split_once(' ')
                && name
                    .bytes()
                    .all(|b| b.is_ascii_alphabetic() || b == b'_' || b == b'.')
            {
                names.push(name.to_owned());
            }
        }
    }
    for name in names {
        if name == "heat.forest.Incidences" {
            continue;
        }
        let block = lean_declaration_block(&out, &name, ctx)?.to_owned();
        let owner = if wire.contains(&format!("abbrev {name} :=")) {
            rescan
        } else {
            wire
        };
        let expected = lean_declaration_block(owner, &name, ctx)?;
        require(block == expected, ctx, format!("shared type disagrees for {name}"))?;
        out = out.replacen(&block, &format!("abbrev {name} := MaxHeatWireSource.{name}"), 1);
    }
    Ok(out.replacen("import Aeneas\n", "import Max.Generated.HeatWireSource.Types\n", 1))
}

fn bind_heat_witness_funs(source: &str) -> Result<String, String> {
    let ctx = "heat forwarding capture";
    let mut out = source.to_owned();
    let specs: &[(&str, usize)] = &[
        ("heat.forest.witness", 0),
        ("heat.forest.PortForest.seeded_witness", 0),
        ("heat.forest.PortForest.port_only", 0),
        ("heat.forest.build_witness", 3),
        ("heat.forest.Incidences.new", 1),
        ("heat.forest.Forest.new", 1),
    ];
    for &(name, calls) in specs {
        if calls == 0 {
            let head = format!("def {name}\n");
            require(out.matches(&head).count() == 1, ctx, format!("unexpected def for {name}"))?;
            out = out.replace(&head, &format!("{head}  (ops : WitnessOps)\n"));
        } else {
            let (next, count) = replace_call_sites(&out, name, " ops", false);
            require(count == calls, ctx, format!("unexpected caller count ({count} != {calls}) for {name}"))?;
            out = next;
        }
    }
    Ok(out.replacen(
        "import Max.Generated.HeatWitnessSource.FunsExternal\n",
        "import Max.Generated.HeatWitnessSource.Build\n",
        1,
    ))
}

// ---------------------------------------------------------------------------
// heat-dispatch
// ---------------------------------------------------------------------------

pub(crate) fn run_heat_dispatch(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-heat-dispatch", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("dispatch_float.llbc");
    let llbc_out = scratch.path().join("heat_dispatch_source.llbc");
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
                "crate::circuit::_::solve_potential_with_heat_certificate",
                "--start-from",
                "crate::circuit::_::solve_potential_with_port_heat_certificate",
                "--start-from-if-exists",
                "crate::heat::_::solve_potential_with_heat_certificate",
                "--start-from-if-exists",
                "crate::heat::_::solve_potential_with_port_heat_certificate",
                "--opaque",
                "crate::solve::_::solve_potential",
                "--opaque",
                "crate::circuit::_::solve_potential",
                "--opaque",
                "crate::heat::forest::witness",
                "--opaque",
                "crate::heat::forest::_::new",
                "--opaque",
                "crate::heat::enclosure::enclose",
                "--opaque",
                "crate::heat::enclosure::enclose_with_ports",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_heat_dispatch_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxHeatDispatchSource",
        "Max/Generated/HeatDispatchSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/HeatDispatchSource");
    let wire_types = fs::read_to_string(repo_root.join("proofs/Max/Generated/HeatWireSource/Types.lean"))
        .map_err(|e| e.to_string())?;
    let enc_types =
        fs::read_to_string(repo_root.join("proofs/Max/Generated/HeatEnclosureSource/Types.lean"))
            .map_err(|e| e.to_string())?;
    let rescan_types = fs::read_to_string(repo_root.join("proofs/Max/Generated/RescanSource/Types.lean"))
        .map_err(|e| e.to_string())?;
    let types_raw = fs::read_to_string(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    let types = bind_heat_dispatch_types(&types_raw, &wire_types, &enc_types, &rescan_types)?;
    let funs = bind_heat_dispatch_funs(&funs_raw)?;

    check_or_write_file(
        repo_root,
        "Max/Generated/HeatDispatchSource/Types.lean",
        types.as_bytes(),
        write,
    )?;
    check_or_write_file(
        repo_root,
        "Max/Generated/HeatDispatchSource/Funs.lean",
        funs.as_bytes(),
        write,
    )?;
    Ok(2)
}

fn adapt_heat_dispatch_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "public heat dispatch capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected clean Max capture")?;

    let cap = HeatCapture::new(ir);
    let circuit = TypeShape::nominal("max::circuit::Circuit");
    let port_forest = TypeShape::nominal("max::heat::forest::PortForest");
    let checked = TypeShape::nominal("max::heat::forest::CheckedWitness");
    let currents = TypeShape::shared(TypeShape::nominal("max::state::CurrentState"));
    let solution = TypeShape::nominal("max::solve::PotentialSolution");
    let inputs = TypeShape::nominal("max::solve::PotentialInputs");
    let solve_inputs = vec![
        TypeShape::shared(circuit.clone()),
        inputs.clone(),
        TypeShape::nominal("max::solve::SolveOptions"),
    ];
    let solve_err = TypeShape::nominal("max::solve::SolveError");
    let heat_err = TypeShape::nominal("max::heat::HeatCertificateError");
    let cert = TypeShape::result(TypeShape::nominal("max::heat::HeatCertificate"), heat_err.clone());
    let ports = TypeShape::shared(TypeShape::slice(TypeShape::lit("F64")));

    let root1 = cap.function(
        "max::heat::solve_potential_with_heat_certificate",
        &solve_inputs,
        &TypeShape::result(TypeShape::nominal("max::heat::HeatCheckedSolution"), solve_err.clone()),
        Some(&circuit),
        None,
        "Structured",
        None,
    )?;
    let root2 = cap.function(
        "max::heat::solve_potential_with_port_heat_certificate",
        &solve_inputs,
        &TypeShape::result(TypeShape::nominal("max::heat::HeatCheckedSolution"), solve_err.clone()),
        Some(&circuit),
        None,
        "Structured",
        None,
    )?;
    let scan_id = cap.function(
        "max::heat::first_nonzero_port",
        std::slice::from_ref(&ports),
        &TypeShape::option(TypeShape::lit("Usize")),
        None,
        None,
        "Structured",
        Some(2),
    )?;
    let zero_id = cap.function(
        "max::heat::certify_zero_port_heat",
        &[TypeShape::shared(circuit.clone()), inputs.clone(), TypeShape::shared(solution.clone())],
        &cert,
        Some(&circuit),
        None,
        "Structured",
        Some(2),
    )?;

    let ordered = ir["ordered_decls"].as_array().unwrap();
    for id in [root1, root2, scan_id, zero_id] {
        require(
            ordered.contains(&json!({"Fun": {"NonRec": id}})),
            ctx,
            "missing ordered native body",
        )?;
    }
    for id in [root1, root2] {
        require(
            ir["fun_decls"][id]["item_meta"]["attr_info"]["public"] == true,
            ctx,
            "expected public certificate entry point",
        )?;
    }

    let witness_id = cap.function(
        "max::heat::forest::witness",
        std::slice::from_ref(&currents),
        &TypeShape::result(checked.clone(), heat_err.clone()),
        None,
        None,
        "Opaque",
        Some(1),
    )?;
    let delegated = [
        witness_id,
        cap.function("max::solve::solve_potential", &solve_inputs, &TypeShape::result(solution.clone(), solve_err), Some(&circuit), None, "Opaque", Some(2))?,
        cap.function("max::heat::forest::new", &[currents.clone(), ports], &TypeShape::result(port_forest.clone(), heat_err), Some(&port_forest), None, "Opaque", Some(1))?,
        cap.function("max::heat::enclosure::enclose", &[inputs.clone(), TypeShape::shared(solution.clone()), checked], &cert, None, None, "Opaque", Some(1))?,
        cap.function("max::heat::enclosure::enclose_with_ports", &[inputs, TypeShape::shared(solution.clone()), port_forest], &cert, None, None, "Opaque", Some(1))?,
    ];
    let current_accessor = cap.function(
        "max::solve::currents",
        &[TypeShape::shared(solution.clone())],
        &currents,
        Some(&solution),
        None,
        "Structured",
        Some(2),
    )?;

    let comparator_id = ir["fun_decls"].as_array().unwrap().len();
    let mut comparator = ir["fun_decls"][witness_id].clone();
    comparator["def_id"] = json!(comparator_id);
    let comp_name = Value::Array(named(&["max", "heat", "dispatch_nonzero"]));
    let comp_short = Value::Array(named(&["dispatch_nonzero"]));
    comparator["item_meta"]["name"] = comp_name.clone();
    comparator["item_meta"]["attr_info"]["attributes"] = json!([]);
    comparator["item_meta"]["source_text"] = Value::Null;
    comparator["signature"]["inputs"] = json!([f64_ty()]);
    comparator["signature"]["output"] = bool_ty();
    if let Some(gen_map) = comparator["generics"].as_object_mut() {
        for v in gen_map.values_mut() {
            *v = json!([]);
        }
    }
    ir["item_names"]
        .as_array_mut()
        .unwrap()
        .push(json!({"key": {"Fun": comparator_id}, "value": comp_name}));
    ir["short_names"]
        .as_array_mut()
        .unwrap()
        .push(json!({"key": {"Fun": comparator_id}, "value": comp_short}));
    ir["fun_decls"].as_array_mut().unwrap().push(comparator);
    ir["ordered_decls"]
        .as_array_mut()
        .unwrap()
        .insert(0, json!({"Fun": {"NonRec": comparator_id}}));

    let mut approved: BTreeSet<usize> = delegated.into_iter().collect();
    approved.insert(scan_id);
    approved.insert(zero_id);
    approved.insert(current_accessor);

    let unwind_id = max_annotated_id(&ir["fun_decls"]) + 1;
    let funcs_snap = ir["fun_decls"].as_array().unwrap().clone();
    let mut replacements = 0usize;
    let mut comp_span: Option<Value> = None;

    for field in ["type_decls", "global_decls", "trait_decls", "trait_impls", "item_names"] {
        ir[field] = rewrite_hd_node(
            &ir[field],
            None,
            false,
            &funcs_snap,
            &approved,
            comparator_id,
            unwind_id,
            &mut replacements,
            &mut comp_span,
        )?;
    }
    let mut new_funs = Vec::with_capacity(funcs_snap.len());
    for (idx, decl) in ir["fun_decls"].as_array().unwrap().iter().enumerate() {
        new_funs.push(rewrite_hd_node(
            decl,
            None,
            idx == scan_id,
            &funcs_snap,
            &approved,
            comparator_id,
            unwind_id,
            &mut replacements,
            &mut comp_span,
        )?);
    }
    if let Some(sp) = comp_span {
        new_funs[comparator_id]["item_meta"]["span"] = sp;
    }
    ir["fun_decls"] = Value::Array(new_funs);
    require(
        replacements == 1,
        ctx,
        format!("expected one numeric zero comparison, found {replacements}"),
    )?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn rewrite_hd_node(
    node: &Value,
    span: Option<&Value>,
    in_scan: bool,
    funcs: &[Value],
    approved: &BTreeSet<usize>,
    comparator_id: usize,
    unwind_id: u64,
    replacements: &mut usize,
    comp_span: &mut Option<Value>,
) -> Result<Value, String> {
    let ctx = "public heat dispatch capture";
    let zero = json!({"Float": {"value": "0", "ty": "F64"}});
    if *node == f64_ty() {
        return Ok(u64_ty());
    }
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(rewrite_hd_node(
                    item,
                    span,
                    in_scan,
                    funcs,
                    approved,
                    comparator_id,
                    unwind_id,
                    replacements,
                    comp_span,
                )?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            let cur_span = map.get("span").or(span);
            require(!map.contains_key("Float"), ctx, "unexpected float type or literal")?;
            if let Some(assign) = map.get("Assign").and_then(Value::as_array)
                && has_float(node)
            {
                let (dest, expr) = (&assign[0], &assign[1]);
                if let Some(binop) = expr.get("BinaryOp").and_then(Value::as_array) {
                    let (op, left, right) = (&binop[0], &binop[1], &binop[2]);
                    let left_ty = left
                        .as_object()
                        .and_then(|m| m.values().next())
                        .map(|v| &v["ty"]);
                    let right_const = &right["Const"];
                    require(
                        in_scan
                            && *op == "Ne"
                            && left_ty == Some(&f64_ty())
                            && right_const["ty"] == f64_ty()
                            && right_const["kind"]["Literal"] == zero
                            && dest["ty"] == bool_ty(),
                        ctx,
                        "unexpected float operation",
                    )?;
                    *replacements += 1;
                    *comp_span = cur_span.cloned();
                    let rew_left = rewrite_hd_node(
                        left,
                        cur_span,
                        in_scan,
                        funcs,
                        approved,
                        comparator_id,
                        unwind_id,
                        replacements,
                        comp_span,
                    )?;
                    return Ok(json!({"Call": {
                        "call": {
                            "func": {"Regular": {"kind": {"Fun": {"Regular": comparator_id}}, "generics": empty_args()}},
                            "args": [rew_left],
                            "dest": dest,
                        },
                        "on_unwind": {"span": cur_span.cloned().unwrap_or(Value::Null), "id": unwind_id, "statements": []},
                    }}));
                }
                require(
                    expr.as_object()
                        .is_some_and(|m| m.keys().all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate"))),
                    ctx,
                    "unexpected float assignment",
                )?;
            }
            if let Some(call_wrap) = map.get("Call")
                && has_float(node)
            {
                let target = &call_wrap["call"]["func"]["Regular"]["kind"]["Fun"];
                let ident = target.get("Regular").and_then(Value::as_u64).map(|id| id as usize);
                let ok = *target == shared_slice_index()
                    || ident.is_some_and(|id| {
                        approved.contains(&id) || {
                            let nm = decl_ident_path(&funcs[id]);
                            let refs: Vec<&str> = nm.iter().map(String::as_str).collect();
                            matches!(
                                refs.as_slice(),
                                ["core", "result", "branch"]
                                    | ["core", "result", "from_residual"]
                                    | ["core", "slice", "len"]
                            )
                        }
                    });
                require(ok, ctx, format!("unexpected call on float carrier {target}"))?;
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(
                    k.clone(),
                    rewrite_hd_node(
                        v,
                        cur_span,
                        in_scan,
                        funcs,
                        approved,
                        comparator_id,
                        unwind_id,
                        replacements,
                        comp_span,
                    )?,
                );
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn bind_heat_dispatch_types(
    source: &str,
    wire: &str,
    enclosure: &str,
    rescan: &str,
) -> Result<String, String> {
    let ctx = "public heat dispatch capture";
    let marker = "@[discriminant isize]\n";
    require(source.matches(marker).count() == 9, ctx, "unexpected discriminant count")?;
    let mut out = source.replace(marker, "");
    let providers: &[(&str, &str, &[&str])] = &[
        (
            wire,
            "MaxHeatWireSource",
            &[
                "circuit.Circuit",
                "state.Power",
                "state.FaceState",
                "state.CurrentState",
                "solve.TrialAccounting",
                "solve.PotentialSolution",
                "heat.forest.CheckedWitness",
                "heat.forest.Parent",
                "heat.forest.Forest",
                "heat.forest.PortForest",
            ],
        ),
        (
            enclosure,
            "MaxHeatWireSource",
            &["solve.PotentialInputs", "heat.WattInterval", "heat.HeatCertificate"],
        ),
        (
            rescan,
            "MaxHeatWireSource",
            &[
                "circuit.Axis",
                "circuit.Node",
                "circuit.Face",
                "heat.HeatCertificateError",
                "sum.ExactSum",
                "sum.Representation",
                "sum.Wide",
            ],
        ),
        (rescan, "MaxRescanSource", &["error.Field", "error.Stage", "error.Error"]),
    ];
    for &(existing, shared_ns, names) in providers {
        for &name in names {
            let block = lean_declaration_block(&out, name, ctx)?.to_owned();
            let expected = lean_declaration_block(existing, name, ctx)?;
            require(block == expected, ctx, format!("shared type {name} disagrees"))?;
            require(out.matches(&block).count() == 1, ctx, format!("ambiguous type {name}"))?;
            out = out.replacen(&block, &format!("abbrev {name} := {shared_ns}.{name}"), 1);
        }
    }
    Ok(out.replacen("import Aeneas\n", "import Max.Generated.HeatWireSource.Types\n", 1))
}

fn bind_heat_dispatch_funs(source: &str) -> Result<String, String> {
    let ctx = "public heat dispatch capture";
    require(
        !source.to_ascii_lowercase().contains("discriminant"),
        ctx,
        "unexpected runtime discriminant operation",
    )?;
    let mut out = source.to_owned();
    for name in [
        "certify_zero_port_heat",
        "solve_potential_with_heat_certificate",
        "solve_potential_with_port_heat_certificate",
    ] {
        let sig = format!("def heat.Circuit.{name}\n");
        require(out.matches(&sig).count() == 1, ctx, format!("missing body {name}"))?;
        out = out.replace(&sig, &format!("{sig}  (ops : DispatchOps)\n"));
    }
    let callers: &[(&str, usize)] = &[
        ("solve.Circuit.solve_potential", 2),
        ("heat.Circuit.certify_zero_port_heat", 2),
        ("heat.enclosure.enclose", 1),
        ("heat.enclosure.enclose_with_ports", 1),
        ("heat.forest.witness", 1),
        ("heat.forest.PortForest.new", 1),
    ];
    for &(name, expected) in callers {
        let (next, found) = replace_call_sites(&out, name, " ops", true);
        require(found == expected, ctx, format!("unexpected call count ({found} != {expected}) for {name}"))?;
        out = next;
    }
    let ctor = "heat.HeatCertificateError.NonzeroPort";
    require(out.matches(ctor).count() == 1, ctx, "unexpected nonzero-port refusal")?;
    Ok(out.replace(ctor, &format!("MaxRescanSource.{ctor}")))
}
