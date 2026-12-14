//! Pure-Rust adapters for `box-transfer`, `axis`, `steady`, and `resistance-patch`.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use merci::capture::extract::{CharonArgs, run_aeneas_raw, run_charon_raw};
use merci::capture::toolchain::{ScratchDir, VerifiedToolchain};
use serde_json::{Map, Value, json};

use crate::llbc::{
    bool_ty, check_or_write_file, decl_ident_path, decl_name_eq, f64_ty, named, read_llbc,
    remove_fun_decl, require, shared_array_index, shared_slice_index, strip_trailing_blanks,
    u64_ty, unsigned_scalar, word_types, write_llbc,
};

pub(crate) const MAX_RUSTC_FLAGS: &[&str] = &[
    "--cfg",
    "feature=\"cert\"",
    "--cfg",
    "feature=\"cert-curl\"",
    "--cfg",
    "feature=\"cert-whitney\"",
    "--cfg",
    "feature=\"cert-euler\"",
    "--cfg",
    "feature=\"cert-fracture\"",
    "--cfg",
    "feature=\"cert-circuit\"",
];

/// Runs the `box-transfer` capture and binds its allocation outcomes.
pub(crate) fn run_box_transfer(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-box-transfer", false).map_err(|e| e.to_string())?;
    let llbc = scratch.path().join("box_transfer_source.llbc");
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
                "crate::transfer::_::new",
                "--start-from",
                "crate::transfer::_::coefficient_numerator",
                "--start-from",
                "crate::transfer::_::voltage",
                "--start-from",
                "crate::transfer::_::weak_load",
                "--opaque",
                "crate::transfer::transfer_zeros",
                "--include",
                "core::option::{impl core::ops::try_trait::Try for core::option::Option<_>}::branch",
                "--include",
                "core::option::{impl core::ops::try_trait::FromResidual<_> for core::option::Option<_>}::from_residual",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    run_aeneas_raw(
        toolchain,
        &llbc,
        &raw,
        "MaxBoxTransferSource",
        "Max/Generated/BoxTransferSource",
        true,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = raw.join("Max/Generated/BoxTransferSource");
    let types = fs::read(extracted.join("Types.lean")).map_err(|e| e.to_string())?;
    let funs_raw = fs::read_to_string(extracted.join("Funs.lean")).map_err(|e| e.to_string())?;
    let funs = adapt_box_transfer_funs(&funs_raw)?;

    check_or_write_file(repo_root, "Max/Generated/BoxTransferSource/Types.lean", &types, write)?;
    check_or_write_file(
        repo_root,
        "Max/Generated/BoxTransferSource/Funs.lean",
        funs.as_bytes(),
        write,
    )?;
    Ok(2)
}

fn adapt_box_transfer_funs(source: &str) -> Result<String, String> {
    let edits: &[(&str, &str, usize)] = &[
        (
            "def transfer.measures\n",
            "def transfer.measures\n  (allocation : Bool × Bool)\n",
            1,
        ),
        (
            "transfer.transfer_zeros core.clone.CloneU64 i3 0#u64",
            "transfer.zeroed allocation.1 i3 0#u64",
            1,
        ),
        (
            "transfer.transfer_zeros core.clone.CloneU64 i7 0#u64",
            "transfer.zeroed allocation.2 i7 0#u64",
            1,
        ),
        (
            "def transfer.registrations\n",
            "def transfer.registrations\n  (allocate : Bool)\n",
            1,
        ),
        (
            "alloc.vec.Vec.try_reserve_exact Global (alloc.vec.Vec.new\n      transfer.BoxIndex) count",
            "MaxAccumulatorSource.reserveExact allocate Global (alloc.vec.Vec.new\n      transfer.BoxIndex) count",
            1,
        ),
        (
            "def transfer.BoxTransfer.width_scaled\n",
            "def transfer.BoxTransfer.width_scaled\n  (allocation : ConstructorAllocations)\n",
            1,
        ),
        (
            "transfer.BoxTransfer.width_scaled ",
            "transfer.BoxTransfer.width_scaled allocation ",
            2,
        ),
        (
            "def transfer.BoxTransfer.matching_grid\n",
            "def transfer.BoxTransfer.matching_grid\n  (allocation : ConstructorAllocations)\n",
            1,
        ),
        (
            "transfer.BoxTransfer.matching_grid i i1 i2",
            "transfer.BoxTransfer.matching_grid allocation i i1 i2",
            1,
        ),
        (
            "def transfer.BoxTransfer.new\n",
            "def transfer.BoxTransfer.new\n  (allocation : ConstructorAllocations)\n",
            1,
        ),
        (
            "transfer.registrations\n                                (Array.make 3#usize [ cnx, cny, cnz ]) true",
            "transfer.registrations allocation.faces\n                                (Array.make 3#usize [ cnx, cny, cnz ]) true",
            1,
        ),
        (
            "transfer.registrations\n                                  (Array.make 3#usize [ fnx, fny, fnz ]) false",
            "transfer.registrations allocation.edges\n                                  (Array.make 3#usize [ fnx, fny, fnz ]) false",
            1,
        ),
        (
            "transfer.measures cx fx",
            "transfer.measures (allocation.tables circuit.Axis.X) cx fx",
            1,
        ),
        (
            "transfer.measures cy fy",
            "transfer.measures (allocation.tables circuit.Axis.Y) cy fy",
            1,
        ),
        (
            "transfer.measures cz fz",
            "transfer.measures (allocation.tables circuit.Axis.Z) cz fz",
            1,
        ),
        (
            "def transfer.BoxTransfer.apply\n",
            "def transfer.BoxTransfer.apply\n  (allocate : Bool)\n",
            1,
        ),
        (
            "transfer.transfer_zeros core.clone.CloneI128 length 0#i128",
            "transfer.zeroed allocate length 0#i128",
            1,
        ),
        (
            "def transfer.BoxTransfer.voltage\n",
            "def transfer.BoxTransfer.voltage\n  (allocate : Bool)\n",
            1,
        ),
        (
            "def transfer.BoxTransfer.weak_load\n",
            "def transfer.BoxTransfer.weak_load\n  (allocate : Bool)\n",
            1,
        ),
        (
            "transfer.BoxTransfer.apply self ",
            "transfer.BoxTransfer.apply allocate self ",
            2,
        ),
    ];
    let mut out = source.to_owned();
    for (original, replacement, expected) in edits {
        let count = out.matches(original).count();
        require(
            count == *expected,
            "box transfer capture",
            format!("unexpected uses ({count} != {expected}) of {}", original.trim()),
        )?;
        out = out.replace(original, replacement);
    }
    Ok(out)
}

/// Runs the `axis` capture (`Axis::cross` binary64-to-word lowering).
pub(crate) fn run_axis(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-axis", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("axis_cross_float.llbc");
    let llbc_out = scratch.path().join("axis_cross_source.llbc");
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
                "crate::circuit::_::cross",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_axis_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxAxisCrossSource",
        "Max/Generated",
        false,
        false,
    )
    .map_err(|e| e.to_string())?;

    let lean = fs::read(raw.join("Max/Generated/AxisCrossSource.lean")).map_err(|e| e.to_string())?;
    check_or_write_file(repo_root, "Max/Generated/AxisCrossSource.lean", &lean, write)?;
    Ok(1)
}

fn adapt_axis_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "Axis::cross capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;
    let type_len = ir["type_decls"].as_array().map_or(0, Vec::len);
    let fun_len = ir["fun_decls"].as_array().map_or(0, Vec::len);
    require(
        type_len == 1
            && fun_len == 1
            && ir["global_decls"].as_array().is_some_and(Vec::is_empty)
            && ir["trait_decls"].as_array().is_some_and(Vec::is_empty)
            && ir["trait_impls"].as_array().is_some_and(Vec::is_empty),
        ctx,
        "expected just Axis and its cross method",
    )?;

    let axis = ir["type_decls"][0].clone();
    let ordered_expected = json!([
        {"Type": {"NonRec": axis["def_id"]}},
        {"Fun": {"NonRec": ir["fun_decls"][0]["def_id"]}},
    ]);
    require(
        ir["ordered_decls"] == ordered_expected,
        ctx,
        "expected Axis and cross in the emitted declaration order",
    )?;
    let cross = &mut ir["fun_decls"][0];
    let module = named(&["max", "circuit"]);
    let mut axis_name = module.clone();
    axis_name.push(json!({"Ident": ["Axis", 0]}));
    require(axis["item_meta"]["name"] == Value::Array(axis_name), ctx, "expected circuit::Axis")?;

    let method = cross["item_meta"]["name"]
        .as_array()
        .ok_or_else(|| format!("{ctx}: missing method name"))?;
    require(
        method.len() == 4
            && method[..2] == module[..]
            && method[3] == json!({"Ident": ["cross", 0]}),
        ctx,
        "expected circuit::Axis::cross",
    )?;

    let variants = axis["kind"]["Enum"]
        .as_array()
        .ok_or_else(|| format!("{ctx}: expected Enum Axis"))?;
    let expected_names = ["X", "Y", "Z"];
    require(variants.len() == 3, ctx, "expected 3 Axis variants")?;
    for (idx, (v, expected_name)) in variants.iter().zip(expected_names).enumerate() {
        require(
            v["name"] == expected_name
                && v["fields"].as_array().is_some_and(Vec::is_empty)
                && v["discriminant"] == json!({"Scalar": {"Signed": ["Isize", idx.to_string()]}}),
            ctx,
            "expected fieldless Axis variants in X, Y, Z order",
        )?;
    }

    let signature = cross["signature"].clone();
    let inputs = signature["inputs"]
        .as_array()
        .ok_or_else(|| format!("{ctx}: missing inputs"))?;
    require(inputs.len() == 2, ctx, "expected 2 inputs")?;
    let axis_arg = &inputs[0];
    let lanes = &inputs[1];
    let length_three = json!({
        "kind": {"Literal": unsigned_scalar("Usize", 3)},
        "ty": {"Untagged": {"Literal": {"UInt": "Usize"}}},
    });
    let expected_lanes = json!({"Untagged": {"Array": [f64_ty(), length_three]}});
    require(
        method[2]["Impl"]["Ty"]["skip_binder"] == *axis_arg
            && axis_arg["Untagged"]["Adt"]["id"] == json!({"Adt": axis["def_id"]})
            && *lanes == expected_lanes
            && signature["output"] == expected_lanes,
        ctx,
        "expected Axis::cross(self, [f64; 3]) -> [f64; 3]",
    )?;

    let mut positive_zero = 0usize;
    let mut negation = 0usize;
    let new_sig = adapt_axis_node(&signature, &mut positive_zero, &mut negation)?;
    let new_body = adapt_axis_node(&cross["body"], &mut positive_zero, &mut negation)?;
    cross["signature"] = new_sig;
    cross["body"] = new_body;
    require(
        positive_zero == 3 && negation == 3,
        ctx,
        format!("unexpected primitive counts (zero={positive_zero}, neg={negation})"),
    )?;
    Ok(())
}

fn adapt_axis_node(
    node: &Value,
    positive_zero: &mut usize,
    negation: &mut usize,
) -> Result<Value, String> {
    let ctx = "Axis::cross capture";
    match node {
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(adapt_axis_node(item, positive_zero, negation)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            if let Some(assign) = map.get("Assign") {
                let rvalue = assign
                    .as_array()
                    .and_then(|a| a.get(1))
                    .and_then(Value::as_object)
                    .ok_or_else(|| format!("{ctx}: malformed Assign"))?;
                require(
                    rvalue.len() == 1
                        && rvalue
                            .keys()
                            .all(|k| matches!(k.as_str(), "Use" | "Ref" | "Aggregate" | "UnaryOp")),
                    ctx,
                    "unsupported assignment",
                )?;
            }
            if let Some(call) = map.get("Call") {
                let kind = &call["call"]["func"]["Regular"]["kind"];
                require(
                    *kind == json!({"Fun": shared_array_index()}),
                    ctx,
                    "unsupported call beyond shared array indexing",
                )?;
            }
            if map.contains_key("Float") {
                if *node == json!({"Float": "F64"}) {
                    return Ok(json!({"UInt": "U64"}));
                }
                require(
                    *node == json!({"Float": {"value": "0", "ty": "F64"}}),
                    ctx,
                    "unsupported float literal or type",
                )?;
                *positive_zero += 1;
                return Ok(unsigned_scalar("U64", 0));
            }
            if let Some(unary) = map.get("UnaryOp") {
                let arr = unary
                    .as_array()
                    .ok_or_else(|| format!("{ctx}: malformed UnaryOp"))?;
                require(arr.len() == 2, ctx, "malformed UnaryOp arity")?;
                let op = &arr[0];
                let operand = &arr[1];
                let place = operand.get("Move").or_else(|| operand.get("Copy"));
                require(
                    *op == json!({"Neg": "Wrap"})
                        && place.is_some_and(|p| p["ty"] == f64_ty()),
                    ctx,
                    "expected unary negation on an f64 lane",
                )?;
                *negation += 1;
                let mask = json!({
                    "Const": {
                        "kind": {"Literal": unsigned_scalar("U64", 1u128 << 63)},
                        "ty": u64_ty(),
                    }
                });
                let adapted = adapt_axis_node(operand, positive_zero, negation)?;
                return Ok(json!({"BinaryOp": ["BitXor", adapted, mask]}));
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), adapt_axis_node(v, positive_zero, negation)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

/// Runs the `steady` capture (`state::first_unsteady_row` binary64-to-word lowering).
pub(crate) fn run_steady(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-steady", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("steady_row_float.llbc");
    let llbc_out = scratch.path().join("steady_row_source.llbc");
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
                "crate::state::first_unsteady_row",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_steady_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxSteadyRowSource",
        "Max/Generated",
        false,
        false,
    )
    .map_err(|e| e.to_string())?;

    let lean = fs::read(raw.join("Max/Generated/SteadyRowSource.lean")).map_err(|e| e.to_string())?;
    check_or_write_file(repo_root, "Max/Generated/SteadyRowSource.lean", &lean, write)?;
    Ok(1)
}

fn shared_slice(region: u64, element: Value) -> Value {
    json!({"Untagged": {"Ref": [
        {"Var": {"Free": region}}, {"Untagged": {"Slice": element}}, "Shared"
    ]}})
}

fn adapt_steady_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "steady row capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;
    let funs = ir["fun_decls"]
        .as_array()
        .ok_or_else(|| format!("{ctx}: missing fun_decls"))?;
    require(funs.len() == 4, ctx, "unexpected declarations in the steady scan capture")?;

    let length = funs[1].clone();
    let bits = funs[2].clone();
    let mask = funs[3].clone();
    let scan_name = named(&["max", "state", "first_unsteady_row"]);
    let mut mask_name = scan_name.clone();
    mask_name.push(json!({"Ident": ["MAGNITUDE", 0]}));
    require(funs[0]["item_meta"]["name"] == Value::Array(scan_name), ctx, "expected state::first_unsteady_row")?;
    require(mask["item_meta"]["name"] == Value::Array(mask_name), ctx, "expected the magnitude mask")?;

    for (decl, module, method) in [(&length, "slice", "len"), (&bits, "f64", "to_bits")] {
        let name = decl["item_meta"]["name"]
            .as_array()
            .ok_or_else(|| format!("{ctx}: missing decl name"))?;
        require(
            name.len() == 4
                && name[..2] == named(&["core", module])[..]
                && name[3..] == named(&[method])[..]
                && decl["body"] == "Opaque",
            ctx,
            format!("expected core::{module}::{method}"),
        )?;
    }
    require(
        bits["signature"]["inputs"] == json!([f64_ty()])
            && bits["signature"]["output"] == u64_ty()
            && bits["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"] == f64_ty(),
        ctx,
        "expected the binary64 bit reinterpretation",
    )?;

    let scan = &mut ir["fun_decls"][0];
    let inputs = scan["signature"]["inputs"]
        .as_array()
        .ok_or_else(|| format!("{ctx}: missing scan inputs"))?;
    require(
        inputs.len() == 3
            && inputs[0] == shared_slice(0, f64_ty())
            && inputs[1] == shared_slice(1, bool_ty())
            && inputs[2] == u64_ty(),
        ctx,
        "expected a shared binary64 slice, tie flags and a tolerance word",
    )?;
    require(
        word_types(&scan["signature"]["output"], ctx)? == scan["signature"]["output"],
        ctx,
        "unexpected floating result",
    )?;

    let bits_id = bits["def_id"].as_u64().ok_or("missing bits def_id")? as usize;
    let length_id = length["def_id"].as_u64().ok_or("missing length def_id")? as usize;
    let mut reinterpretations = 0usize;
    adapt_steady_block(
        &mut scan["body"]["Structured"]["body"],
        bits_id,
        length_id,
        &mut reinterpretations,
    )?;
    require(
        reinterpretations == 1,
        ctx,
        "expected exactly one to_bits call in the scan",
    )?;
    scan["signature"] = word_types(&scan["signature"], ctx)?;
    scan["body"]["Structured"]["locals"] = word_types(&scan["body"]["Structured"]["locals"], ctx)?;
    remove_fun_decl(ir, bits_id, ctx)?;
    Ok(())
}

fn adapt_steady_block(
    block: &mut Value,
    bits_id: usize,
    length_id: usize,
    reinterpretations: &mut usize,
) -> Result<(), String> {
    let ctx = "steady row capture";
    let statements = block["statements"]
        .as_array_mut()
        .ok_or_else(|| format!("{ctx}: missing statements"))?;
    for stmt in statements {
        let kind = stmt
            .get_mut("kind")
            .ok_or_else(|| format!("{ctx}: missing kind"))?;
        if let Some(loop_block) = kind.get_mut("Loop") {
            adapt_steady_block(loop_block, bits_id, length_id, reinterpretations)?;
        } else if let Some(sw) = kind.get_mut("Switch") {
            let arr = sw["If"]
                .as_array_mut()
                .ok_or_else(|| format!("{ctx}: expected Switch.If"))?;
            require(
                word_types(&arr[0], ctx)? == arr[0],
                ctx,
                "unexpected floating branch condition",
            )?;
            let (yes_slice, no_slice) = arr.split_at_mut(2);
            adapt_steady_block(&mut yes_slice[1], bits_id, length_id, reinterpretations)?;
            adapt_steady_block(&mut no_slice[0], bits_id, length_id, reinterpretations)?;
        } else if kind.get("Call").is_some() {
            let call = kind["Call"]["call"].clone();
            let target = &call["func"]["Regular"]["kind"]["Fun"];
            if *target == json!({"Regular": bits_id}) {
                let args = call["args"]
                    .as_array()
                    .ok_or_else(|| format!("{ctx}: missing call args"))?;
                require(args.len() == 1, ctx, "expected 1 to_bits arg")?;
                let operand = &args[0];
                let place = operand.get("Move").or_else(|| operand.get("Copy"));
                require(
                    place.is_some_and(|p| p["ty"] == f64_ty()) && call["dest"]["ty"] == u64_ty(),
                    ctx,
                    "expected to_bits on one binary64 word",
                )?;
                *kind = json!({"Assign": [call["dest"], {"Use": [word_types(operand, ctx)?, "Yes"]}]});
                *reinterpretations += 1;
            } else {
                require(
                    *target == shared_slice_index() || *target == json!({"Regular": length_id}),
                    ctx,
                    "unexpected call beyond shared slice length and indexing",
                )?;
                adapt_steady_block(
                    &mut kind["Call"]["on_unwind"],
                    bits_id,
                    length_id,
                    reinterpretations,
                )?;
                kind["Call"]["call"] = word_types(&call, ctx)?;
            }
        } else if kind.get("Assign").is_some() {
            let rewritten = word_types(kind, ctx)?;
            if rewritten != *kind {
                let value = &kind["Assign"][1];
                let copy = value
                    .get("Use")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .and_then(Value::as_object)
                    .is_some_and(|o| o.keys().all(|k| k == "Copy" || k == "Move"));
                let shared = value
                    .get("Ref")
                    .and_then(|r| r.get("kind"))
                    .is_some_and(|k| k == "Shared");
                require(
                    copy || shared,
                    ctx,
                    "unexpected floating operation beyond copying or shared borrowing",
                )?;
                *kind = rewritten;
            }
        } else {
            require(
                word_types(kind, ctx)? == *kind,
                ctx,
                "unexpected use of a binary64 value",
            )?;
        }
    }
    Ok(())
}

/// Runs the `resistance-patch` capture (word storage + allocation outcome).
pub(crate) fn run_resistance_patch(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-resistance-patch", false).map_err(|e| e.to_string())?;
    let llbc_in = scratch.path().join("resistance_patch_float.llbc");
    let llbc_out = scratch.path().join("resistance_patch_source.llbc");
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
                "crate::resistance_patch::admit_original",
                "--start-from",
                "crate::circuit::_::prepare_resistance_patch",
                "--opaque",
                "crate::error::zeros",
                "--start-from",
                "crate::resistance_patch::_::verify",
                "--start-from",
                "crate::resistance_patch::_::current",
                "--start-from",
                "crate::resistance_patch::_::potential",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc_in)?;
    adapt_resistance_patch_llbc(&mut doc)?;
    write_llbc(&llbc_out, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc_out,
        &raw,
        "MaxResistancePatchSource",
        "Max/Generated",
        false,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = fs::read_to_string(raw.join("Max/Generated/ResistancePatchSource.lean"))
        .map_err(|e| e.to_string())?;
    let adapted = strip_trailing_blanks(&adapt_resistance_patch_allocation(&extracted)?);
    check_or_write_file(
        repo_root,
        "Max/Generated/ResistancePatchSource.lean",
        adapted.as_bytes(),
        write,
    )?;
    Ok(1)
}

fn adapt_resistance_patch_llbc(doc: &mut Value) -> Result<(), String> {
    let ctx = "resistance patch capture";
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(!has_errors && ir["crate_name"] == "max", ctx, "expected a clean Max capture")?;

    let funs = ir["fun_decls"]
        .as_array()
        .ok_or_else(|| format!("{ctx}: missing fun_decls"))?;
    let mut bits_id: Option<usize> = None;
    let mut allowed_ids: BTreeSet<usize> = BTreeSet::new();
    for decl in funs.iter().filter(|d| !d.is_null()) {
        let id = decl["def_id"].as_u64().ok_or("missing def_id")? as usize;
        if decl_name_eq(decl, &["core", "f64", "to_bits"]) {
            require(bits_id.is_none(), ctx, "expected one to_bits declaration")?;
            require(
                decl["body"] == "Opaque"
                    && decl["signature"]["inputs"] == json!([f64_ty()])
                    && decl["signature"]["output"] == u64_ty(),
                ctx,
                "expected f64::to_bits(f64) -> u64",
            )?;
            bits_id = Some(id);
        }
        if decl_name_eq(decl, &["alloc", "vec", "deref"])
            || decl_name_eq(decl, &["alloc", "vec", "len"])
            || decl_name_eq(decl, &["core", "slice", "len"])
            || decl_name_eq(decl, &["max", "resistance_patch", "kernel", "check_faces"])
            || decl_name_eq(decl, &["max", "resistance_patch", "kernel", "admit"])
        {
            allowed_ids.insert(id);
        }
    }
    let bits_id = bits_id.ok_or_else(|| format!("{ctx}: missing core::f64::to_bits"))?;

    let mut conversions = 0usize;
    let funs_mut = ir["fun_decls"].as_array_mut().unwrap();
    for decl in funs_mut.iter_mut() {
        if decl.is_null() || decl["def_id"].as_u64() == Some(bits_id as u64) {
            continue;
        }
        let caller = decl_ident_path(decl);
        if decl["body"] != "Opaque" {
            adapt_rp_block(
                &mut decl["body"]["Structured"]["body"],
                &caller,
                bits_id,
                &allowed_ids,
                &mut conversions,
            )?;
            decl["body"]["Structured"]["locals"] =
                word_types(&decl["body"]["Structured"]["locals"], ctx)?;
        }
        decl["signature"] = word_types(&decl["signature"], ctx)?;
    }
    require(
        conversions == 1,
        ctx,
        "expected one original conductance bit read",
    )?;
    remove_fun_decl(ir, bits_id, ctx)?;
    require(
        word_types(&ir["global_decls"], ctx)? == ir["global_decls"],
        ctx,
        "unexpected floating global",
    )?;
    for key in ["type_decls", "trait_decls", "trait_impls", "item_names", "short_names"] {
        ir[key] = word_types(&ir[key], ctx)?;
    }
    Ok(())
}

fn adapt_rp_nested(
    node: &mut Value,
    caller: &[String],
    bits_id: usize,
    allowed_ids: &BTreeSet<usize>,
    conversions: &mut usize,
) -> Result<(), String> {
    match node {
        Value::Array(items) => {
            for item in items {
                adapt_rp_nested(item, caller, bits_id, allowed_ids, conversions)?;
            }
        }
        Value::Object(map) => {
            if map.contains_key("statements") {
                adapt_rp_block(node, caller, bits_id, allowed_ids, conversions)?;
            } else {
                for v in map.values_mut() {
                    adapt_rp_nested(v, caller, bits_id, allowed_ids, conversions)?;
                }
            }
        }
        _ => {}
    }
    Ok(())
}

fn adapt_rp_block(
    block: &mut Value,
    caller: &[String],
    bits_id: usize,
    allowed_ids: &BTreeSet<usize>,
    conversions: &mut usize,
) -> Result<(), String> {
    let ctx = "resistance patch capture";
    let statements = block["statements"]
        .as_array_mut()
        .ok_or_else(|| format!("{ctx}: missing statements"))?;
    for stmt in statements {
        let Some(kind) = stmt.get_mut("kind") else {
            continue;
        };
        if !kind.is_object() {
            continue;
        }
        if let Some(loop_block) = kind.get_mut("Loop") {
            adapt_rp_block(loop_block, caller, bits_id, allowed_ids, conversions)?;
        } else if kind.get("Switch").is_some() {
            adapt_rp_nested(
                &mut kind["Switch"],
                caller,
                bits_id,
                allowed_ids,
                conversions,
            )?;
            require(word_types(kind, ctx)? == *kind, ctx, "unexpected float in switch")?;
        } else if kind.get("Call").is_some() {
            let call = kind["Call"]["call"].clone();
            let target = call["func"]
                .get("Regular")
                .and_then(|r| r.get("kind"))
                .and_then(|k| k.get("Fun"));
            if target == Some(&json!({"Regular": bits_id})) {
                let args = call["args"]
                    .as_array()
                    .ok_or_else(|| format!("{ctx}: missing args"))?;
                require(args.len() == 1, ctx, "expected 1 arg to to_bits")?;
                let operand = &args[0];
                let place = operand.get("Move").or_else(|| operand.get("Copy"));
                let expected_caller = ["max", "resistance_patch", "kernel", "check_faces"];
                let caller_ok = caller.len() == expected_caller.len()
                    && caller.iter().zip(expected_caller).all(|(a, b)| a == b);
                require(
                    caller_ok
                        && place.is_some_and(|p| p["ty"] == f64_ty())
                        && call["dest"]["ty"] == u64_ty(),
                    ctx,
                    "unexpected to_bits argument or call site",
                )?;
                *kind = json!({"Assign": [call["dest"], {"Use": [word_types(operand, ctx)?, "Yes"]}]});
                *conversions += 1;
            } else {
                let rewritten = word_types(&call, ctx)?;
                let target_allowed = target == Some(&shared_slice_index())
                    || target
                        .and_then(|t| t.get("Regular"))
                        .and_then(Value::as_u64)
                        .is_some_and(|id| allowed_ids.contains(&(id as usize)));
                require(
                    rewritten == call || target_allowed,
                    ctx,
                    "unexpected call over a float word",
                )?;
                kind["Call"]["call"] = rewritten;
                adapt_rp_block(
                    &mut kind["Call"]["on_unwind"],
                    caller,
                    bits_id,
                    allowed_ids,
                    conversions,
                )?;
            }
        } else if kind.get("Assign").is_some() {
            let rewritten = word_types(kind, ctx)?;
            if rewritten != *kind {
                let value = &kind["Assign"][1];
                let copy = value
                    .get("Use")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .and_then(Value::as_object)
                    .is_some_and(|o| o.keys().all(|k| k == "Copy" || k == "Move"));
                let shared = value
                    .get("Ref")
                    .and_then(|r| r.get("kind"))
                    .is_some_and(|k| k == "Shared");
                require(copy || shared, ctx, "unexpected operation on a float word")?;
                *kind = rewritten;
            }
        } else {
            require(
                word_types(kind, ctx)? == *kind,
                ctx,
                "unexpected float word effect",
            )?;
        }
    }
    Ok(())
}

fn adapt_resistance_patch_allocation(source: &str) -> Result<String, String> {
    let ctx = "resistance patch capture";
    let marker = "/-- [max::error::zeros]:";
    let allocator = "axiom error.zeros\n  {T : Type} (corecloneCloneInst : core.clone.Clone T) :\n  Std.Usize → T → Result (core.result.Result (alloc.vec.Vec T) error.Error)\n\n";
    require(
        source.matches(marker).count() == 1 && source.matches("error.zeros").count() == 2,
        ctx,
        "expected a single allocation declaration and use",
    )?;
    let start = source.find(marker).unwrap();
    let end = source[start..]
        .find("\n\n")
        .map(|off| start + off + 2)
        .ok_or_else(|| format!("{ctx}: unterminated allocator declaration"))?;
    require(
        source[start..end].ends_with(allocator),
        ctx,
        "unexpected allocation declaration",
    )?;
    let mut out = format!("{}{}", &source[..start], &source[end..]);

    let fn_marker = "def circuit.Circuit.prepare_resistance_patch\n";
    let call = "    let r1 ← error.zeros core.clone.CloneI128 cells 0#i128\n";
    require(
        out.matches(fn_marker).count() == 1 && out.matches(call).count() == 1,
        ctx,
        "unexpected allocation call signature",
    )?;
    let fstart = out.find(fn_marker).unwrap();
    let fend = out[fstart..]
        .find("\n\n")
        .map(|off| fstart + off)
        .unwrap_or(out.len());
    let method = &out[fstart..fend];
    require(
        method.contains("  let cells := alloc.vec.Vec.len self.volumes\n")
            && method.contains(&format!("  | core.result.Result.Ok _ =>\n{call}")),
        ctx,
        "expected public preparation to allocate original rows after preflight",
    )?;
    out = out.replace(
        fn_marker,
        &format!(
            "{fn_marker}  (allocation : core.result.Result (alloc.vec.Vec Std.I128) error.Error)\n"
        ),
    );
    Ok(out.replace(call, "    let r1 := allocation\n"))
}
