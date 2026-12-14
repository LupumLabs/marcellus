//! Pure-Rust adapter for `whitney-annulus` (replaces `adapt-whitney-annulus.py`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use merci::capture::extract::{CharonArgs, run_aeneas_raw, run_charon_raw};
use merci::capture::toolchain::{ScratchDir, VerifiedToolchain};
use serde_json::{Value, json};

use crate::llbc::{check_or_write_file, empty_args, named, read_llbc, require, strip_trailing_blanks, write_llbc};
use crate::nonzero::{
    GETTER, NICHE, NONZERO, adt_indexed, check_getter, check_wrapper_repr, private_field,
    replace_lean_decl, type_var, uint_const, uint_scalar, unique_decl, visit_objects,
};
use crate::simple::MAX_RUSTC_FLAGS;

const CTX: &str = "Whitney annulus capture";
const RESULT: &[&str] = &["core", "result", "Result"];
const OPTION: &[&str] = &["core", "option", "Option"];
const CONVERT: &[&str] = &["core", "convert", "num", "try_from"];
const REMESH: &[&str] = &["max", "whitney_remesh"];
const WORD_KERNEL: &[&str] = &["max", "ellipsoid_curl", "kernel", "to_word"];
const VEC: &[&str] = &["alloc", "vec"];
const RESERVE_ERROR: &[&str] = &["alloc", "collections", "TryReserveError"];
const LEAN_RESERVE: &str = "alloc.vec.Vec.try_reserve_exact";
const RESERVATION: &str = "Max.WhitneyAnnulusPrimitives.ReservationOutcome";

fn bool_ty() -> Value {
    json!({"Untagged": {"Literal": "Bool"}})
}
fn i8_ty() -> Value {
    json!({"Untagged": {"Literal": {"Int": "I8"}}})
}
fn i64_ty() -> Value {
    json!({"Untagged": {"Literal": {"Int": "I64"}}})
}
fn i128_ty() -> Value {
    json!({"Untagged": {"Literal": {"Int": "I128"}}})
}
fn u64_ty() -> Value {
    uint_scalar(64)
}
fn isize_ty() -> Value {
    json!({"Untagged": {"Literal": {"Int": "Isize"}}})
}
fn usize_ty() -> Value {
    json!({"Untagged": {"Literal": {"UInt": "Usize"}}})
}
fn unit_ty() -> Value {
    json!({"Untagged": {"Adt": {"id": "Tuple", "generics": empty_args()}}})
}

pub(crate) fn run_whitney_annulus(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-whitney-annulus", false).map_err(|e| e.to_string())?;
    let llbc = scratch.path().join("whitney_annulus_source.llbc");
    let raw = scratch.path().join("raw");
    fs::create_dir_all(&raw).map_err(|e| e.to_string())?;

    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &llbc,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--start-from",
                "crate::whitney_remesh::_::verify_loop_time_edge",
                "--start-from",
                "crate::whitney_remesh::_::verify_harmonic_time_edge",
                "--start-from",
                "crate::whitney_remesh::annulus::_::apply",
                "--include",
                "core::num::nonzero",
                "--include",
                "core::num::niche_types",
                "--include",
                "core::convert::num",
                "--include",
                "core::option",
                "--include",
                "core::result::_::ok",
                "--remove-unused-clauses",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc)?;
    prepare_annulus(&mut doc, toolchain.rust_sysroot())?;
    write_llbc(&llbc, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc,
        &raw,
        "MaxWhitneyAnnulusSource",
        "Max/Generated",
        false,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = fs::read_to_string(raw.join("Max/Generated/WhitneyAnnulusSource.lean"))
        .map_err(|e| e.to_string())?;
    let bound = bind_annulus_lean(&extracted)?;
    check_or_write_file(
        repo_root,
        "Max/Generated/WhitneyAnnulusSource.lean",
        bound.as_bytes(),
        write,
    )?;
    Ok(1)
}

fn item_name(item: &Value) -> Vec<String> {
    item["item_meta"]["name"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .filter_map(|c| c.get("Ident").and_then(|a| a[0].as_str()).map(str::to_owned))
                .collect()
        })
        .unwrap_or_default()
}

fn name_matches(item: &Value, parts: &[&str]) -> bool {
    let actual = item_name(item);
    actual.len() == parts.len() && actual.iter().zip(parts).all(|(a, b)| a == b)
}

fn find<'a>(ir: &'a Value, table: &str, parts: &[&str]) -> Result<&'a Value, String> {
    unique_decl(
        ir[table].as_array().ok_or("missing table")?,
        |item| name_matches(item, parts),
        &parts.join("::"),
        CTX,
    )
}

fn source_lines(
    ir: &Value,
    decl: &Value,
    sysroot: &Path,
    relative: &str,
) -> Result<Vec<String>, String> {
    let meta = &decl["item_meta"];
    let span = &meta["span"];
    let location = &span["data"];
    let file_id = &location["file_id"];
    let expected = unique_decl(
        ir["files"].as_array().ok_or("missing files")?,
        |item| &item["id"] == file_id,
        relative,
        CTX,
    )?;
    let crate_part = relative.split('/').nth(1).unwrap_or("");
    require(
        span["generated_from_span"].is_null()
            && meta["is_local"] == false
            && expected["name"] == json!({"Local": format!("/rustc/{relative}")})
            && expected["crate_name"] == crate_part,
        CTX,
        format!("unexpected source of {}", item_name(decl).join("::")),
    )?;
    let path = sysroot.join("lib/rustlib/src/rust").join(relative);
    let content = fs::read_to_string(&path)
        .map_err(|e| format!("{CTX}: cannot read {}: {e}", path.display()))?;
    Ok(content.lines().map(str::to_owned).collect())
}

fn expect_source(
    ir: &Value,
    decl: &Value,
    sysroot: &Path,
    relative: &str,
    lines: &[&str],
) -> Result<(), String> {
    let line = decl["item_meta"]["span"]["data"]["beg"]["line"]
        .as_u64()
        .ok_or("missing span line")? as usize
        - 1;
    let source = source_lines(ir, decl, sysroot, relative)?;
    let slice_ok = source
        .get(line..line + lines.len())
        .is_some_and(|s| s.iter().zip(lines).all(|(a, b)| a == b));
    require(slice_ok, CTX, format!("unexpected pinned {relative} body"))
}

fn check_sig(decl: &Value, inputs: &[Value], output: &Value) -> Result<(), String> {
    require(
        decl["signature"]
            == json!({
                "is_unsafe": false,
                "abi": "Rust",
                "is_variadic": false,
                "inputs": inputs,
                "output": output,
            }),
        CTX,
        format!("unexpected signature of {}", item_name(decl).join("::")),
    )
}

fn local(index: usize, ty: &Value) -> Value {
    json!({"kind": {"Local": index}, "ty": ty})
}
fn copy(index: usize, ty: &Value) -> Value {
    json!({"Copy": local(index, ty)})
}
fn move_op(index: usize, ty: &Value) -> Value {
    json!({"Move": local(index, ty)})
}
fn assign(index: usize, ty: &Value, value: Value) -> Value {
    json!({"Assign": [local(index, ty), value]})
}
fn constructor(ty: &Value, variant: Option<usize>, operands: Vec<Value>) -> Value {
    json!({"Aggregate": [{"Adt": [ty["Untagged"]["Adt"], variant, null]}, operands]})
}

fn body_structured(decl: &Value) -> Result<&Value, String> {
    require(
        decl["item_meta"]["opacity"] == "Transparent" && decl["body"].get("Structured").is_some(),
        CTX,
        format!("expected a Rust body of {}", item_name(decl).join("::")),
    )?;
    Ok(&decl["body"]["Structured"])
}

fn body_locals(decl: &Value, arg_count: usize, types: &[Value]) -> Result<(), String> {
    let lv = &body_structured(decl)?["locals"];
    let locals = lv["locals"].as_array().ok_or("missing locals")?;
    let ok = lv["arg_count"].as_u64() == Some(arg_count as u64)
        && locals.len() == types.len()
        && locals
            .iter()
            .enumerate()
            .all(|(i, item)| item["index"].as_u64() == Some(i as u64) && item["ty"] == types[i]);
    require(ok, CTX, format!("unexpected locals of {}", item_name(decl).join("::")))
}

fn actions(block: &Value) -> Vec<&Value> {
    block["statements"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .map(|s| &s["kind"])
                .filter(|k| {
                    !k.as_object()
                        .is_some_and(|m| m.len() == 1 && (m.contains_key("StorageLive") || m.contains_key("StorageDead")))
                })
                .collect()
        })
        .unwrap_or_default()
}

fn direct_calls<'a>(
    ir: &'a Value,
    target: &Value,
    expected: usize,
) -> Result<Vec<(&'a Value, &'a Value, &'a Value)>, String> {
    let mut calls = Vec::new();
    let reference = json!({"Fun": {"Regular": target["def_id"]}});
    for caller in ir["fun_decls"].as_array().ok_or("missing fun_decls")? {
        if caller.is_null() {
            continue;
        }
        let mut nodes = Vec::new();
        visit_objects(&caller["body"], &mut nodes);
        let mut occurrences = BTreeSet::new();
        let mut direct = BTreeSet::new();
        for item in nodes {
            if item.get("kind") == Some(&reference) {
                occurrences.insert(item as *const Value as usize);
            }
            if let Some(call_obj) = item.get("Call") {
                let call = &call_obj["call"];
                if let Some(callee) = call["func"].get("Regular")
                    && callee.get("kind") == Some(&reference)
                {
                    direct.insert(callee as *const Value as usize);
                    calls.push((caller, callee, call));
                }
            }
        }
        require(
            direct == occurrences,
            CTX,
            format!("expected only direct calls of {}", item_name(target).join("::")),
        )?;
    }
    require(
        calls.len() == expected,
        CTX,
        format!("expected {expected} calls of {}", item_name(target).join("::")),
    )?;
    Ok(calls)
}

fn check_nonzero(ir: &Value, sysroot: &Path) -> Result<(usize, usize, usize), String> {
    let mut wrapper_path = NONZERO.to_vec();
    wrapper_path.push("NonZero");
    let (wrapper, field) = private_field(ir, &wrapper_path, CTX)?;
    require(
        *field == type_var("Free", json!(1)) && wrapper["item_meta"]["diagnostic_item"] == "NonZero",
        CTX,
        "unexpected NonZero representation",
    )?;
    check_wrapper_repr(ir, wrapper, sysroot, CTX)?;
    let wrapper_id = wrapper["def_id"].as_u64().unwrap() as usize;
    let getter_id = check_getter(ir, wrapper_id, CTX)?;
    let getter = &ir["fun_decls"][getter_id];

    let mut niche_path = NICHE.to_vec();
    niche_path.push("NonZeroU64Inner");
    let (niche, nfield) = private_field(ir, &niche_path, CTX)?;
    let range = json!({"Range": [uint_const(64, 1), uint_const(64, u64::MAX as u128)]});
    require(
        *nfield == json!({"Untagged": {"Pattern": [u64_ty(), range]}}),
        CTX,
        "unexpected U64 niche range",
    )?;
    let layout_ok = niche["layout"].as_array().is_some_and(|ls| {
        !ls.is_empty()
            && ls.iter().all(|l| {
                l["value"]["size"] == 8
                    && l["value"]["repr"]["transparent"] == true
                    && l["value"]["variant_layouts"]
                        == json!([{"field_offsets": [0], "tagger": [], "uninhabited": false}])
            })
    });
    require(layout_ok, CTX, "unexpected U64 niche layout")?;

    let mut new_path = NONZERO.to_vec();
    new_path.push("new");
    let new_fn = find(ir, "fun_decls", &new_path)?;
    let new_name = new_fn["item_meta"]["name"].as_array().ok_or("bad new name")?;
    let get_name = getter["item_meta"]["name"].as_array().ok_or("bad get name")?;
    require(
        new_name[..new_name.len() - 1] == get_name[..get_name.len() - 1]
            && new_fn["generics"] == getter["generics"]
            && new_fn["src"] == "TopLevel",
        CTX,
        "unexpected NonZero constructor identity",
    )?;

    let option = find(ir, "type_decls", OPTION)?;
    let repr = source_lines(ir, option, sysroot, "library/core/src/option.rs")?;
    let has_doc = repr.iter().any(|line| {
        let Some(rest) = line.strip_prefix("//! | [`num::NonZero*`] ") else {
            return false;
        };
        let rest = rest.trim_start_matches(' ');
        let Some(rest) = rest.strip_prefix("| always ") else {
            return false;
        };
        rest.trim_start_matches(' ') == "|"
    });
    let opt_variants: Vec<&str> = option["kind"]["Enum"]
        .as_array()
        .ok_or("bad Option")?
        .iter()
        .filter_map(|v| v["name"].as_str())
        .collect();
    require(
        has_doc && opt_variants == ["None", "Some"],
        CTX,
        "expected the standard Option NonZero zero-word representation",
    )?;

    expect_source(
        ir,
        new_fn,
        sysroot,
        "library/core/src/num/nonzero.rs",
        &[
            "    pub const fn new(n: T) -> Option<Self> {",
            "        // SAFETY: Memory layout optimization guarantees that `Option<NonZero<T>>` has",
            "        //         the same layout and size as `T`, with `0` representing `None`.",
            "        unsafe { intrinsics::transmute_unchecked(n) }",
            "    }",
        ],
    )?;

    let primitive = type_var("Free", json!(0));
    let wrapped = adt_indexed(wrapper_id, vec![primitive.clone(), type_var("Free", json!(1))]);
    let option_id = option["def_id"].as_u64().unwrap() as usize;
    let output = adt_indexed(option_id, vec![wrapped]);
    check_sig(new_fn, std::slice::from_ref(&primitive), &output)?;
    body_locals(new_fn, 1, &[output.clone(), primitive.clone()])?;
    let new_actions = actions(&body_structured(new_fn)?["body"]);
    let expected_new = [
        assign(
            0,
            &output,
            json!({"UnaryOp": [{"Cast": {"Transmute": [primitive, output]}}, copy(1, &primitive)]}),
        ),
        json!("Return"),
    ];
    require(
        new_actions.len() == expected_new.len()
            && new_actions.iter().zip(&expected_new).all(|(a, b)| *a == b),
        CTX,
        "expected the Rust constructor to transmute the argument",
    )?;

    let niche_id = niche["def_id"].as_u64().unwrap() as usize;
    let niche_type = adt_indexed(niche_id, vec![]);
    let concrete = adt_indexed(wrapper_id, vec![u64_ty(), niche_type.clone()]);
    let mut expected_generics = empty_args();
    expected_generics["types"] = Value::Array(vec![u64_ty(), niche_type]);
    for (decl, caller, arg_ty, res_ty) in [
        (getter, "word", concrete.clone(), u64_ty()),
        (new_fn, "encode", u64_ty(), adt_indexed(option_id, vec![concrete])),
    ] {
        let calls = direct_calls(ir, decl, 1)?;
        let (where_decl, callee, call) = calls[0];
        let mut caller_path = REMESH.to_vec();
        caller_path.push(caller);
        let args = call["args"].as_array().ok_or("missing args")?;
        let arg_ok = args.len() == 1
            && args[0].as_object().is_some_and(|m| {
                m.len() == 1
                    && (m.contains_key("Copy") || m.contains_key("Move"))
                    && m.values().next().unwrap()["ty"] == arg_ty
            });
        require(
            name_matches(where_decl, &caller_path)
                && where_decl["item_meta"]["name"] == Value::Array(named(&caller_path))
                && where_decl["item_meta"]["is_local"] == true
                && callee["generics"] == expected_generics
                && arg_ok
                && call["dest"]["ty"] == res_ty,
            CTX,
            format!("unexpected concrete {} call", item_name(decl).join("::")),
        )?;
    }

    Ok((niche_id, getter_id, new_fn["def_id"].as_u64().unwrap() as usize))
}

fn signed_i128(value: i128) -> Value {
    json!({"Const": {"kind": {"Literal": {"Scalar": {"Signed": ["I128", value.to_string()]}}}, "ty": i128_ty()}})
}

fn variant_id(decl: &Value, vname: &str) -> Result<usize, String> {
    let v = unique_decl(
        decl["kind"]["Enum"].as_array().ok_or("expected enum")?,
        |item| item["name"] == vname,
        vname,
        CTX,
    )?;
    Ok(v["id"].as_u64().unwrap() as usize)
}

fn match_arms<'a>(
    kind: &'a Value,
    value: &Value,
    variants: &[usize],
) -> Result<Vec<Vec<&'a Value>>, String> {
    let match_arr = kind
        .as_object()
        .and_then(|m| m.get("Switch"))
        .and_then(|s| s.get("Match"))
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{CTX}: expected a variant match"))?;
    let (subject, branches, otherwise) = (
        &match_arr[0],
        match_arr[1].as_array().ok_or("bad branches")?,
        &match_arr[2],
    );
    let expected_inds: Vec<Value> = variants.iter().map(|v| json!([v])).collect();
    let actual_inds: Vec<&Value> = branches.iter().map(|b| &b[0]).collect();
    require(
        subject == value
            && actual_inds.len() == expected_inds.len()
            && actual_inds.iter().zip(&expected_inds).all(|(a, b)| *a == b)
            && otherwise.is_null(),
        CTX,
        "unexpected variant match branches",
    )?;
    Ok(branches.iter().map(|b| actions(&b[1])).collect())
}

fn field_proj(value: &Value, owner: usize, vid: usize, idx: usize, ty: &Value) -> Value {
    json!({"kind": {"Projection": [value, {"Field": [{"Adt": [owner, vid]}, idx]}]}, "ty": ty})
}

fn is_drop(kind: &Value, value: &Value) -> bool {
    kind.get("Drop").and_then(|d| d.get("place")) == Some(value)
}

fn check_checked_cast(
    ir: &Value,
    sysroot: &Path,
    target: &str,
    ty: Value,
    low: i128,
    high: i128,
) -> Result<usize, String> {
    let failure = find(ir, "type_decls", &["core", "num", "error", "TryFromIntError"])?;
    let error = adt_indexed(failure["def_id"].as_u64().unwrap() as usize, vec![]);
    let error_kind = find(ir, "type_decls", &["core", "num", "error", "IntErrorKind"])?;
    let kind = adt_indexed(error_kind["def_id"].as_u64().unwrap() as usize, vec![]);
    let result = find(ir, "type_decls", RESULT)?;
    let output = adt_indexed(
        result["def_id"].as_u64().unwrap() as usize,
        vec![ty.clone(), error.clone()],
    );
    let decl = unique_decl(
        ir["fun_decls"].as_array().ok_or("missing fun_decls")?,
        |item| name_matches(item, CONVERT) && item["signature"]["output"] == output,
        &format!("i128 to {target} conversion"),
        CTX,
    )?;
    check_sig(decl, &[i128_ty()], &output)?;
    let any_gen = decl["generics"]
        .as_object()
        .is_some_and(|m| m.values().any(|v| v.as_array().is_some_and(|a| !a.is_empty())));
    require(!any_gen, CTX, format!("unexpected generic {target} cast"))?;

    let trait_decl = find(ir, "trait_decls", &["core", "convert", "TryFrom"])?;
    let impl_info = &decl["src"]["TraitImpl"];
    let mut g = empty_args();
    g["types"] = Value::Array(vec![ty.clone(), i128_ty(), error.clone()]);
    let trait_ref = json!({"id": trait_decl["def_id"], "generics": g});
    let impl_id = impl_info["impl_ref"]["id"].as_u64().unwrap() as usize;
    require(
        impl_info["trait_ref"] == trait_ref && ir["trait_impls"][impl_id]["impl_trait"] == trait_ref,
        CTX,
        format!("unexpected TryFrom implementation for {target}"),
    )?;

    expect_source(
        ir,
        decl,
        sysroot,
        "library/core/src/convert/num.rs",
        &[
            "            fn try_from(u: $source) -> Result<Self, Self::Error> {",
            "                let min = Self::MIN as $source;",
            "                let max = Self::MAX as $source;",
            "                if u < min {",
            "                    Err(TryFromIntError(IntErrorKind::NegOverflow))",
            "                } else if u > max {",
            "                    Err(TryFromIntError(IntErrorKind::PosOverflow))",
            "                } else {",
            "                    Ok(u as Self)",
            "                }",
            "            }",
        ],
    )?;
    body_locals(
        decl,
        1,
        &[
            output.clone(),
            i128_ty(),
            bool_ty(),
            bool_ty(),
            ty.clone(),
            kind.clone(),
            error.clone(),
            kind.clone(),
            error.clone(),
        ],
    )?;

    let err_v = variant_id(result, "Err")?;
    let ok_v = variant_id(result, "Ok")?;
    let reject = |err_variant: &str, tag: usize, wrapped: usize| -> Result<Vec<Value>, String> {
        let kv = variant_id(error_kind, err_variant)?;
        Ok(vec![
            assign(tag, &kind, constructor(&kind, Some(kv), vec![])),
            assign(wrapped, &error, constructor(&error, None, vec![move_op(tag, &kind)])),
            assign(0, &output, constructor(&output, Some(err_v), vec![move_op(wrapped, &error)])),
        ])
    };

    let original = actions(&body_structured(decl)?["body"]);
    let mut neg_tail = reject("NegOverflow", 5, 6)?;
    neg_tail.push(json!("Return"));
    require(
        original.len() == 6
            && *original[0] == assign(2, &bool_ty(), json!({"BinaryOp": ["Lt", copy(1, &i128_ty()), signed_i128(low)]}))
            && original[2..].iter().zip(&neg_tail).all(|(a, b)| *a == b),
        CTX,
        format!("changed lower bound or failure for {target}"),
    )?;

    let if1 = original[1]["Switch"]["If"].as_array().ok_or("bad If 1")?;
    let later = actions(&if1[2]);
    require(
        if1[0] == move_op(2, &bool_ty())
            && actions(&if1[1]).is_empty()
            && later.len() == 3
            && *later[0] == assign(3, &bool_ty(), json!({"BinaryOp": ["Gt", copy(1, &i128_ty()), signed_i128(high)]}))
            && *later[2] == "Return",
        CTX,
        format!("changed upper bound comparison for {target}"),
    )?;

    let if2 = later[1]["Switch"]["If"].as_array().ok_or("bad If 2")?;
    let cast = json!({"Cast": {"Scalar": [{"Int": "I128"}, ty["Untagged"]["Literal"]]}});
    let pos_rej = reject("PosOverflow", 7, 8)?;
    let inside_expected = [
        assign(4, &ty, json!({"UnaryOp": [cast, copy(1, &i128_ty())]})),
        assign(0, &output, constructor(&output, Some(ok_v), vec![move_op(4, &ty)])),
    ];
    let above_acts = actions(&if2[1]);
    let inside_acts = actions(&if2[2]);
    require(
        if2[0] == move_op(3, &bool_ty())
            && above_acts.len() == pos_rej.len()
            && above_acts.iter().zip(&pos_rej).all(|(a, b)| *a == b)
            && inside_acts.len() == inside_expected.len()
            && inside_acts.iter().zip(&inside_expected).all(|(a, b)| *a == b),
        CTX,
        format!("changed successful cast or upper-bound error for {target}"),
    )?;
    Ok(decl["def_id"].as_u64().unwrap() as usize)
}

fn check_error_erasure(ir: &Value, sysroot: &Path, conversions: &[usize]) -> Result<usize, String> {
    let result_ok = find(ir, "fun_decls", &["core", "result", "ok"])?;
    expect_source(
        ir,
        result_ok,
        sysroot,
        "library/core/src/result.rs",
        &[
            "    pub const fn ok(self) -> Option<T>",
            "    where",
            "        T: [const] Destruct,",
            "        E: [const] Destruct,",
            "    {",
            "        match self {",
            "            Ok(x) => Some(x),",
            "            Err(_) => None,",
            "        }",
            "    }",
        ],
    )?;
    let result = find(ir, "type_decls", RESULT)?;
    let option = find(ir, "type_decls", OPTION)?;
    let payload = type_var("Free", json!(0));
    let error = type_var("Free", json!(1));
    let result_id = result["def_id"].as_u64().unwrap() as usize;
    let option_id = option["def_id"].as_u64().unwrap() as usize;
    let input = adt_indexed(result_id, vec![payload.clone(), error]);
    let output = adt_indexed(option_id, vec![payload.clone()]);
    check_sig(result_ok, std::slice::from_ref(&input), &output)?;
    body_locals(result_ok, 1, &[output.clone(), input.clone(), payload.clone()])?;

    let input_place = local(1, &input);
    let tags = [variant_id(result, "Ok")?, variant_id(result, "Err")?];
    let stmts = actions(&body_structured(result_ok)?["body"]);
    require(stmts.len() == 3, CTX, "unexpected Result::ok body")?;
    let arms = match_arms(stmts[0], &input_place, &tags)?;
    let dropped_value = field_proj(&input_place, result_id, tags[0], 0, &payload);
    let exp_ok = [
        assign(2, &payload, json!({"Use": [{"Move": dropped_value}, "Yes"]})),
        assign(
            0,
            &output,
            constructor(&output, Some(variant_id(option, "Some")?), vec![copy(2, &payload)]),
        ),
    ];
    let exp_err = [assign(
        0,
        &output,
        constructor(&output, Some(variant_id(option, "None")?), vec![]),
    )];
    require(
        arms[0].len() == exp_ok.len()
            && arms[0].iter().zip(&exp_ok).all(|(a, b)| *a == b)
            && arms[1].len() == exp_err.len()
            && arms[1].iter().zip(&exp_err).all(|(a, b)| *a == b)
            && *stmts[2] == "Return",
        CTX,
        "unexpected Result::ok conversion",
    )?;
    let clean_arms = match_arms(stmts[1], &input_place, &tags)?;
    require(
        clean_arms[0].is_empty()
            && clean_arms[1].len() == 2
            && is_drop(clean_arms[1][0], &input_place)
            && *clean_arms[1][1] == "Return",
        CTX,
        "unexpected Result::ok cleanup",
    )?;

    let mut consumers: BTreeSet<usize> = BTreeSet::new();
    for &conv_id in conversions {
        let target = &ir["fun_decls"][conv_id];
        let calls = direct_calls(ir, target, 1)?;
        let (caller, callee, cast) = calls[0];
        require(
            name_matches(caller, WORD_KERNEL)
                && caller["item_meta"]["is_local"] == true
                && callee["generics"] == empty_args(),
            CTX,
            "unexpected checked cast call",
        )?;
        let local_body = &body_structured(caller)?["body"];
        let mut nodes = Vec::new();
        visit_objects(local_body, &mut nodes);
        let cast_ptr = cast as *const Value as usize;
        let mut following = Vec::new();
        for block in &nodes {
            if block.get("statements").is_none() {
                continue;
            }
            let stmts = actions(block);
            for win in stmts.windows(2) {
                if let Some(c) = win[0].get("Call").and_then(|x| x.get("call"))
                    && (c as *const Value as usize) == cast_ptr
                {
                    following.push(win[1]);
                }
            }
        }
        require(
            following.len() == 1 && following[0].get("Call").is_some(),
            CTX,
            "expected the immediate Result::ok call",
        )?;
        let consume = &following[0]["Call"]["call"];
        let dest_occurrences = nodes.iter().filter(|n| ***n == cast["dest"]).count();
        require(
            consume["func"]["Regular"]["kind"] == json!({"Fun": {"Regular": result_ok["def_id"]}})
                && consume["args"] == json!([{"Move": cast["dest"]}])
                && dest_occurrences == 2,
            CTX,
            "checked cast error must be consumed directly by Result::ok",
        )?;
        consumers.insert(consume as *const Value as usize);
    }
    let all_ok_calls: BTreeSet<usize> = direct_calls(ir, result_ok, 2)?
        .into_iter()
        .map(|(_, _, c)| c as *const Value as usize)
        .collect();
    require(
        consumers == all_ok_calls,
        CTX,
        "unexpected Result::ok consumer outside the checked casts",
    )?;
    Ok(result_ok["def_id"].as_u64().unwrap() as usize)
}

fn check_reservation(ir: &Value, sysroot: &Path) -> Result<(), String> {
    let mut new_path = VEC.to_vec();
    new_path.push("new");
    let mut res_path = VEC.to_vec();
    res_path.push("try_reserve_exact");
    let new_fn = find(ir, "fun_decls", &new_path)?;
    let reserve = find(ir, "fun_decls", &res_path)?;
    expect_source(
        ir,
        new_fn,
        sysroot,
        "library/alloc/src/vec/mod.rs",
        &[
            "    pub const fn new() -> Self {",
            "        Vec { buf: RawVec::new(), len: 0 }",
            "    }",
        ],
    )?;
    expect_source(
        ir,
        reserve,
        sysroot,
        "library/alloc/src/vec/mod.rs",
        &[
            "    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError> {",
            "        self.buf.try_reserve_exact(self.len, additional)",
            "    }",
        ],
    )?;
    require(
        reserve["body"] == "Opaque" && reserve["item_meta"]["opacity"] == "Foreign",
        CTX,
        "expected only a system reservation outcome at the allocator boundary",
    )?;

    let option = find(ir, "type_decls", OPTION)?;
    let result = find(ir, "type_decls", RESULT)?;
    let mut vec_ty_path = VEC.to_vec();
    vec_ty_path.push("Vec");
    let vec_decl = find(ir, "type_decls", &vec_ty_path)?;
    let error = adt_indexed(
        find(ir, "type_decls", RESERVE_ERROR)?["def_id"].as_u64().unwrap() as usize,
        vec![],
    );
    let global = adt_indexed(
        find(ir, "type_decls", &["alloc", "alloc", "Global"])?["def_id"].as_u64().unwrap() as usize,
        vec![],
    );
    let parameter = type_var("Free", json!(0));
    let storage = adt_indexed(
        vec_decl["def_id"].as_u64().unwrap() as usize,
        vec![parameter.clone()],
    );
    let output = adt_indexed(
        option["def_id"].as_u64().unwrap() as usize,
        vec![storage.clone()],
    );
    let status = adt_indexed(
        result["def_id"].as_u64().unwrap() as usize,
        vec![unit_ty(), error],
    );
    let borrowed = json!({"Untagged": {"Ref": [{"Body": 1}, storage, "Mut"]}});
    check_sig(new_fn, &[], &storage)?;
    check_sig(
        reserve,
        &[
            json!({"Untagged": {"Ref": [{"Var": {"Free": 0}}, storage, "Mut"]}}),
            usize_ty(),
        ],
        &status,
    )?;

    let calls = direct_calls(ir, reserve, 1)?;
    let (caller, callee, call) = calls[0];
    let mut caller_path = REMESH.to_vec();
    caller_path.push("reserve");
    let mut exp_gen = empty_args();
    exp_gen["regions"] = json!([{"Body": 3}]);
    exp_gen["types"] = Value::Array(vec![parameter.clone(), global]);
    require(
        caller["item_meta"]["name"] == Value::Array(named(&caller_path))
            && caller["item_meta"]["is_local"] == true
            && callee["generics"] == exp_gen
            && call["args"] == json!([move_op(4, &borrowed), move_op(5, &usize_ty())])
            && call["dest"] == local(3, &status),
        CTX,
        "unexpected exact reservation call",
    )?;
    check_sig(caller, &[usize_ty()], &output)?;
    body_locals(
        caller,
        1,
        &[
            output.clone(),
            usize_ty(),
            storage.clone(),
            status.clone(),
            borrowed.clone(),
            usize_ty(),
            storage.clone(),
        ],
    )?;

    let stmts = actions(&body_structured(caller)?["body"]);
    require(stmts.len() == 8, CTX, "unexpected reservation control flow")?;
    let mut new_gen = empty_args();
    new_gen["types"] = Value::Array(vec![parameter]);
    let exp_create = json!({
        "func": {"Regular": {"kind": {"Fun": {"Regular": new_fn["def_id"]}}, "generics": new_gen}},
        "args": [],
        "dest": local(2, &storage),
    });
    require(stmts[0]["Call"]["call"] == exp_create, CTX, "expected a freshly created empty vector")?;
    let exp_borrow = assign(
        4,
        &borrowed,
        json!({"Ref": {
            "place": local(2, &storage),
            "kind": "TwoPhaseMut",
            "ptr_metadata": {"Const": {"kind": {"Adt": [null, []]}, "ty": unit_ty()}},
        }}),
    );
    require(
        *stmts[1] == json!({"Borrowck": {"FakeRead": local(2, &storage)}})
            && *stmts[2] == exp_borrow
            && *stmts[3] == assign(5, &usize_ty(), json!({"Use": [copy(1, &usize_ty()), "Yes"]}))
            && (stmts[4]["Call"]["call"].as_object().map(|_| &stmts[4]["Call"]["call"] as *const Value as usize)
                == Some(call as *const Value as usize)),
        CTX,
        "reservation must receive the original capacity",
    )?;

    let arms = match_arms(
        stmts[5],
        &local(3, &status),
        &[variant_id(result, "Ok")?, variant_id(result, "Err")?],
    )?;
    let exp_succ_prefix = [
        assign(6, &storage, json!({"Use": [move_op(2, &storage), "Yes"]})),
        assign(
            0,
            &output,
            constructor(&output, Some(variant_id(option, "Some")?), vec![move_op(6, &storage)]),
        ),
    ];
    let exp_fail = [assign(
        0,
        &output,
        constructor(&output, Some(variant_id(option, "None")?), vec![]),
    )];
    require(
        arms[0].len() == 3
            && arms[0][..2].iter().zip(&exp_succ_prefix).all(|(a, b)| *a == b)
            && is_drop(arms[0][2], &local(6, &storage))
            && arms[1].len() == 1
            && *arms[1][0] == exp_fail[0]
            && is_drop(stmts[6], &local(2, &storage))
            && *stmts[7] == "Return",
        CTX,
        "reservation must return the original empty vector or erase only the allocator error",
    )
}

fn check_option_residual(ir: &Value, sysroot: &Path) -> Result<(), String> {
    let assume = find(ir, "fun_decls", &["core", "intrinsics", "assume"])?;
    expect_source(
        ir,
        assume,
        sysroot,
        "library/core/src/intrinsics/mod.rs",
        &[
            "pub const unsafe fn assume(b: bool) {",
            "    if !b {",
            "        // SAFETY: the caller must guarantee the argument is never `false`",
            "        unsafe { unreachable() }",
            "    }",
            "}",
        ],
    )?;
    require(
        assume["body"] == json!({"Intrinsic": {"name": "assume", "arg_names": ["b"]}})
            && assume["signature"]
                == json!({"is_unsafe": true, "abi": "Rust", "is_variadic": false, "inputs": [bool_ty()], "output": unit_ty()}),
        CTX,
        "unexpected assume intrinsic",
    )?;
    let option = find(ir, "type_decls", OPTION)?;
    let never = find(ir, "type_decls", &["core", "convert", "Infallible"])?;
    require(
        never["kind"] == json!({"Enum": []}) && variant_id(option, "None")? == 0,
        CTX,
        "expected the sole None residual value",
    )?;
    let option_id = option["def_id"].as_u64().unwrap() as usize;
    let never_id = never["def_id"].as_u64().unwrap() as usize;
    let residual = adt_indexed(option_id, vec![adt_indexed(never_id, vec![])]);
    let output = adt_indexed(option_id, vec![type_var("Free", json!(0))]);

    let calls = direct_calls(ir, assume, 1)?;
    let (caller, callee, call) = calls[0];
    require(
        name_matches(caller, &["core", "option", "from_residual"])
            && callee["generics"] == empty_args()
            && call["args"] == json!([move_op(3, &bool_ty())])
            && call["dest"] == local(4, &unit_ty()),
        CTX,
        "assume must occur only in Option's uninhabited residual branch",
    )?;
    check_sig(caller, std::slice::from_ref(&residual), &output)?;
    body_locals(
        caller,
        1,
        &[output.clone(), residual.clone(), isize_ty(), bool_ty(), unit_ty()],
    )?;
    let disc = json!({"Const": {"kind": {"Literal": {"Scalar": {"Signed": ["Isize", "0"]}}}, "ty": isize_ty()}});
    let stmts = actions(&body_structured(caller)?["body"]);
    let exp_prefix = [
        assign(2, &isize_ty(), json!({"Discriminant": local(1, &residual)})),
        assign(3, &bool_ty(), json!({"BinaryOp": ["Eq", copy(2, &isize_ty()), disc]})),
    ];
    let exp_suffix = [
        assign(0, &output, constructor(&output, Some(variant_id(option, "None")?), vec![])),
        json!("Return"),
    ];
    require(
        stmts.len() == 5
            && stmts[..2].iter().zip(&exp_prefix).all(|(a, b)| *a == b)
            && std::ptr::eq(&stmts[2]["Call"]["call"], call)
            && stmts[3..].iter().zip(&exp_suffix).all(|(a, b)| *a == b),
        CTX,
        "expected the exact residual discriminant check",
    )
}

fn check_widening(ir: &Value, sysroot: &Path) -> Result<(), String> {
    let decl = unique_decl(
        ir["fun_decls"].as_array().ok_or("missing fun_decls")?,
        |item| {
            name_matches(item, &["core", "convert", "num", "from"])
                && item["signature"]["inputs"] == json!([i8_ty()])
                && item["signature"]["output"] == i64_ty()
        },
        "signed widening i8 to i64",
        CTX,
    )?;
    let _ = source_lines(ir, decl, sysroot, "library/core/src/convert/num.rs")?;
    check_sig(decl, &[i8_ty()], &i64_ty())?;
    body_locals(decl, 1, &[i64_ty(), i8_ty()])?;
    let cast = json!({"Cast": {"Scalar": [{"Int": "I8"}, {"Int": "I64"}]}});
    let stmts = actions(&body_structured(decl)?["body"]);
    let exp = [
        assign(0, &i64_ty(), json!({"UnaryOp": [cast, copy(1, &i8_ty())]})),
        json!("Return"),
    ];
    require(
        stmts.len() == 2 && stmts.iter().zip(&exp).all(|(a, b)| *a == b),
        CTX,
        "expected the total signed scalar widening",
    )
}

fn check_rational(ir: &Value) -> Result<(), String> {
    let rational = find(ir, "type_decls", &["max", "ellipsoid_curl", "kernel", "Rational"])?;
    let fields = rational["kind"]["Struct"].as_array().ok_or("expected struct")?;
    let field_shapes: Vec<(&str, &Value, bool)> = fields
        .iter()
        .map(|f| {
            (
                f["name"].as_str().unwrap_or(""),
                &f["ty"],
                f["attr_info"]["public"].as_bool().unwrap_or(true),
            )
        })
        .collect();
    let layout_ok = rational["layout"].as_array().is_some_and(|ls| {
        !ls.is_empty()
            && ls.iter().all(|item| {
                item["value"]["size"] == 32
                    && item["value"]["align"] == 16
                    && item["value"]["variant_layouts"]
                        == json!([{"field_offsets": [0, 16], "tagger": [], "uninhabited": false}])
            })
    });
    require(
        rational["item_meta"]["is_local"] == true
            && rational["item_meta"]["opacity"] == "Transparent"
            && field_shapes == [("numerator", &i128_ty(), false), ("denominator", &i128_ty(), false)]
            && layout_ok,
        CTX,
        "unexpected original Rational fields or layout",
    )
}

fn prepare_annulus(doc: &mut Value, sysroot: &Path) -> Result<(), String> {
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(
        !has_errors && ir["crate_name"] == "max",
        CTX,
        "expected a clean Max capture",
    )?;
    let (niche_id, getter_id, new_id, conv_ids, ok_id) = {
        let (niche_id, getter_id, new_id) = check_nonzero(ir, sysroot)?;
        let conv_ids = vec![
            check_checked_cast(ir, sysroot, "i64", i64_ty(), i64::MIN as i128, i64::MAX as i128)?,
            check_checked_cast(ir, sysroot, "u64", u64_ty(), 0, u64::MAX as i128)?,
        ];
        let ok_id = check_error_erasure(ir, sysroot, &conv_ids)?;
        check_reservation(ir, sysroot)?;
        check_option_residual(ir, sysroot)?;
        check_widening(ir, sysroot)?;
        check_rational(ir)?;
        (niche_id, getter_id, new_id, conv_ids, ok_id)
    };

    ir["type_decls"][niche_id]["kind"] = json!("Opaque");
    ir["type_decls"][niche_id]["item_meta"]["opacity"] = json!("Foreign");
    for id in [getter_id, new_id, ok_id].into_iter().chain(conv_ids) {
        ir["fun_decls"][id]["body"] = json!("Opaque");
        ir["fun_decls"][id]["item_meta"]["opacity"] = json!("Foreign");
    }
    Ok(())
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.'
}

fn extract_ident_tokens(text: &str) -> BTreeSet<String> {
    let bytes = text.as_bytes();
    let mut out = BTreeSet::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if is_ident_char(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_ident_char(bytes[i]) {
                i += 1;
            }
            out.insert(text[start..i].to_owned());
        } else {
            i += 1;
        }
    }
    out
}

fn append_arg_to_calls(body: &str, threaded: &BTreeSet<String>) -> String {
    let bytes = body.as_bytes();
    let mut out = String::with_capacity(body.len() + 256);
    let mut i = 0usize;
    while i < bytes.len() {
        if is_ident_char(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_ident_char(bytes[i]) {
                i += 1;
            }
            let tok = &body[start..i];
            out.push_str(tok);
            if threaded.contains(tok) {
                out.push_str(" reservations");
            }
        } else {
            let ch = body[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn thread_reservations(source: &str) -> Result<String, String> {
    // Match lines starting with `def <name>` followed by whitespace.
    let mut defs: Vec<(usize, usize, String)> = Vec::new();
    let mut pos = 0usize;
    for seg in source.split_inclusive('\n') {
        if let Some(rest) = seg.strip_prefix("def") {
            let after_ws = rest.trim_start_matches([' ', '\t']);
            if after_ws.len() < rest.len() {
                let name_len = after_ws
                    .as_bytes()
                    .iter()
                    .take_while(|&&b| is_ident_char(b))
                    .count();
                if name_len > 0
                    && after_ws
                        .as_bytes()
                        .get(name_len)
                        .is_some_and(|b| b.is_ascii_whitespace())
                {
                    let ws_len = rest.len() - after_ws.len();
                    let head_end = pos + 3 + ws_len + name_len;
                    let name = after_ws[..name_len].to_owned();
                    defs.push((pos, head_end, name));
                }
            }
        }
        pos += seg.len();
    }

    let unique_names: BTreeSet<&str> = defs.iter().map(|(_, _, n)| n.as_str()).collect();
    require(
        !defs.is_empty() && unique_names.len() == defs.len(),
        CTX,
        "unexpected generated Lean definitions",
    )?;

    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (i, &(_, head_end, ref name)) in defs.iter().enumerate() {
        let end = defs.get(i + 1).map(|d| d.0).unwrap_or(source.len());
        let slice = &source[head_end..end];
        let (_, rhs) = slice
            .split_once(":=")
            .ok_or_else(|| format!("{CTX}: missing body of {name}"))?;
        let body = rhs.split_once("\n\n").map(|(b, _)| b).unwrap_or(rhs);
        calls.insert(name.clone(), extract_ident_tokens(body));
    }

    let reserve_callers: BTreeSet<&str> = calls
        .iter()
        .filter_map(|(owner, users)| users.contains(LEAN_RESERVE).then_some(owner.as_str()))
        .collect();
    let mut expected_callers = BTreeSet::new();
    expected_callers.insert("whitney_remesh.reserve");
    require(
        reserve_callers == expected_callers,
        CTX,
        "unexpected Lean call of try_reserve_exact",
    )?;

    let mut threaded: BTreeSet<String> = BTreeSet::new();
    threaded.insert(LEAN_RESERVE.to_owned());
    loop {
        let mut next = threaded.clone();
        for (owner, targets) in &calls {
            if !threaded.is_disjoint(targets) {
                next.insert(owner.clone());
            }
        }
        if next == threaded {
            break;
        }
        threaded = next;
    }
    require(
        threaded
            .iter()
            .all(|owner| owner == LEAN_RESERVE || owner.starts_with("whitney_remesh.")),
        CTX,
        "unexpected caller requiring reservation",
    )?;

    let mut out = String::with_capacity(source.len() + 1024);
    out.push_str(&source[..defs[0].0]);
    for (i, &(start, head_end, ref name)) in defs.iter().enumerate() {
        let end = defs.get(i + 1).map(|d| d.0).unwrap_or(source.len());
        out.push_str(&source[start..head_end]);
        let declaration = &source[head_end..end];
        if threaded.contains(name) {
            let (parameters, rhs) = declaration.split_once(":=").unwrap();
            let (definition, sep, rest) = match rhs.split_once("\n\n") {
                Some((d, r)) => (d, "\n\n", r),
                None => (rhs, "", ""),
            };
            out.push_str(&format!("\n  (reservations : {RESERVATION})"));
            out.push_str(parameters);
            out.push_str(":=");
            out.push_str(&append_arg_to_calls(definition, &threaded));
            out.push_str(sep);
            out.push_str(rest);
        } else {
            out.push_str(declaration);
        }
    }
    Ok(out)
}

fn lift_widening_binds(source: &str) -> Result<String, String> {
    let widening = "core.convert.num.FromI64I8.from";
    let calls = source.matches(widening).count();
    let mut lifted = 0usize;
    let mut out = String::with_capacity(source.len());
    for seg in source.split_inclusive('\n') {
        let trimmed_spaces = seg.trim_start_matches(' ');
        let leading_spaces = seg.len() - trimmed_spaces.len();
        if leading_spaces > 0
            && let Some(after_let) = trimmed_spaces.strip_prefix("let ")
        {
            let var_len = after_let
                .as_bytes()
                .iter()
                .take_while(|&&b| b.is_ascii_alphanumeric() || b == b'_')
                .count();
            if var_len > 0
                && let Some(after_arrow) = after_let[var_len..].strip_prefix(" ←")
            {
                let after_ws = after_arrow.trim_start_matches([' ', '\t', '\n', '\r']);
                if after_ws.len() < after_arrow.len()
                    && let Some(after_w) = after_ws.strip_prefix(widening)
                    && after_w
                        .as_bytes()
                        .first()
                        .is_none_or(|&b| !(b.is_ascii_alphanumeric() || b == b'_'))
                {
                    let arrow_pos = leading_spaces + 4 + var_len;
                    out.push_str(&seg[..arrow_pos]);
                    out.push_str(" :=");
                    out.push_str(after_arrow);
                    lifted += 1;
                    continue;
                }
            }
        }
        out.push_str(seg);
    }
    require(
        calls > 0 && lifted == calls,
        CTX,
        "expected all signed widenings in generated bind position",
    )?;
    Ok(out)
}

fn bind_annulus_lean(raw_source: &str) -> Result<String, String> {
    require(
        raw_source.matches("import Aeneas\n").count() == 1,
        CTX,
        "expected one Aeneas import",
    )?;
    let mut source = raw_source.replace(
        "import Aeneas\n",
        "import Max.Whitney.WhitneyAnnulusPrimitives\nimport Max.Generated.EllipsoidCurlSource\n",
    );
    source = replace_lean_decl(
        &source,
        "structure ellipsoid_curl.kernel.Rational where\n  numerator : Std.I128\n  denominator : Std.I128",
        "abbrev ellipsoid_curl.kernel.Rational :=\n  MaxEllipsoidCurlSource.ellipsoid_curl.kernel.Rational",
        CTX,
    )?;

    let niche = "core.num.niche_types.NonZeroU64Inner";
    let niche_attr = "@[rust_type \"core::num::niche_types::NonZeroU64Inner\"]";
    source = replace_lean_decl(
        &source,
        &format!("{niche_attr}\naxiom {niche} : Type"),
        &format!("{niche_attr}\nabbrev {niche} := Max.WhitneyAnnulusPrimitives.NonzeroWord"),
        CTX,
    )?;

    let constructor_name = format!("{}new", GETTER.strip_suffix("get").unwrap());
    let ctor_attr = format!("@[rust_fun \"{constructor_name}\"]");
    source = replace_lean_decl(
        &source,
        &format!(
            "{ctor_attr}
axiom core.num.nonzero.NonZero.new
  {{T : Type}} (Clause0_NonZeroInner : Type) :
  T → Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner))"
        ),
        &format!(
            "private class NonZeroWordOps (Inner : Type) (Word : outParam Type) where
  read : Inner → Word
  make : Word → Option Inner

private instance : NonZeroWordOps {niche} U64 where
  read := Subtype.val
  make := Max.WhitneyAnnulusPrimitives.nonzeroWord

{ctor_attr}
def core.num.nonzero.NonZero.new {{T : Type}} (Inner : Type) [NonZeroWordOps Inner T]
    (word : T) : Result (Option (core.num.nonzero.NonZero T Inner)) :=
  ok (NonZeroWordOps.make word)"
        ),
        CTX,
    )?;

    let get_attr = format!("@[rust_fun \"{GETTER}\"]");
    source = replace_lean_decl(
        &source,
        &format!(
            "{get_attr}
axiom core.num.nonzero.NonZero.get
  {{T : Type}} {{Clause0_NonZeroInner : Type}} :
  core.num.nonzero.NonZero T Clause0_NonZeroInner → Result T"
        ),
        &format!(
            "{get_attr}
def core.num.nonzero.NonZero.get {{T Inner : Type}} [NonZeroWordOps Inner T]
    (word : core.num.nonzero.NonZero T Inner) : Result T :=
  ok (NonZeroWordOps.read word)"
        ),
        CTX,
    )?;

    let err_ty = "core.num.error.TryFromIntError";
    for (target, lower) in [("I64", "i64"), ("U64", "u64")] {
        let method = format!("{target}.Insts.CoreConvertTryFromI128TryFromIntError.try_from");
        let attr = format!(
            "@[rust_fun\n  \"core::convert::num::{{core::convert::TryFrom<{lower}, i128, core::num::error::TryFromIntError>}}::try_from\"]"
        );
        source = replace_lean_decl(
            &source,
            &format!(
                "{attr}
axiom {method}
  :
  Std.I128 → Result (core.result.Result Std.{target}
    {err_ty})"
            ),
            &format!(
                "{attr}
def {method} (value : I128) : Result (core.result.Result {target} {err_ty}) :=
  ok (Max.WhitneyAnnulusPrimitives.narrow{target} value)"
            ),
            CTX,
        )?;
    }

    let ok_attr = "@[rust_fun \"core::result::{core::result::Result<@T, @E>}::ok\"]";
    source = replace_lean_decl(
        &source,
        &format!(
            "{ok_attr}
axiom core.result.Result.ok
  {{T : Type}} {{E : Type}} : core.result.Result T E → Result (Option T)"
        ),
        &format!(
            "{ok_attr}
def core.result.Result.ok {{T E : Type}} (value : core.result.Result T E) : Result (Option T) :=
  match value with
  | .Ok payload => Std.Result.ok (some payload)
  | .Err _ => Std.Result.ok none"
        ),
        CTX,
    )?;

    let assume_attr = "@[rust_fun \"core::intrinsics::assume\"]";
    source = replace_lean_decl(
        &source,
        &format!("{assume_attr}\naxiom core.intrinsics.assume : Bool → Result Unit"),
        &format!(
            "local instance : Discriminant (Option core.convert.Infallible) Isize where
  read_discriminant
    | none => 0#isize
    | some value => nomatch value

{assume_attr}
def core.intrinsics.assume (condition : Bool) : Result Unit :=
  if condition then ok () else fail .undef"
        ),
        CTX,
    )?;

    source = lift_widening_binds(&source)?;
    source = thread_reservations(&source)?;

    let res_err = "alloc.collections.TryReserveError";
    let res_err_attr = "@[rust_type \"alloc::collections::TryReserveError\"]";
    source = replace_lean_decl(
        &source,
        &format!("{res_err_attr}\naxiom {res_err} : Type"),
        &format!("{res_err_attr}\nabbrev {res_err} := Unit"),
        CTX,
    )?;
    let res_attr = "@[rust_fun \"alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact\"]";
    source = replace_lean_decl(
        &source,
        &format!(
            "{res_attr}
axiom {LEAN_RESERVE}
  {{T : Type}} (A : Type) :
  alloc.vec.Vec T → Std.Usize → Result ((core.result.Result Unit
    {res_err}) × (alloc.vec.Vec T))"
        ),
        &format!(
            "def {LEAN_RESERVE}
    (reservations : {RESERVATION}) {{T : Type}} (_allocator : Type)
    (values : alloc.vec.Vec T) (size : Usize) :
    Result ((core.result.Result Unit {res_err}) × alloc.vec.Vec T) :=
  ok (reservations T size, values)"
        ),
        CTX,
    )?;

    Ok(strip_trailing_blanks(&source))
}
