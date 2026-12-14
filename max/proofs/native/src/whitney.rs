//! Pure-Rust adapters for `ledger-step`, `switched-quadratic-read`, and
//! `whitney-verdict` (replaces `adapt-switched-quadratic-read.py` and
//! `adapt-whitney-verdict.py`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use merci::capture::extract::{CharonArgs, run_aeneas_raw, run_charon_raw};
use merci::capture::toolchain::{ScratchDir, VerifiedToolchain};
use serde_json::{Value, json};

use crate::llbc::{
    by_exact_name, check_or_write_file, empty_args, named, read_llbc, require,
    strip_trailing_blanks, write_llbc,
};
use crate::nonzero::{
    LEDGER_STEP_PROFILE, SWITCHED_QUADRATIC_PROFILE, WHITNEY_VERDICT_PROFILE, bind_nonzero_lean,
    prepare_nonzero,
};
use crate::simple::MAX_RUSTC_FLAGS;
use crate::whitney_wiring::validate_whitney_wiring;

// ---------------------------------------------------------------------------
// ledger-step
// ---------------------------------------------------------------------------

pub(crate) fn run_ledger_step(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-ledger-step", false).map_err(|e| e.to_string())?;
    let llbc = scratch.path().join("ledger_step_source.llbc");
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
                "crate::ledger_step::verify",
                "--start-from",
                "crate::ledger_step::_::coefficient",
                "--start-from",
                "crate::ledger_step::_::dimension",
                "--start-from",
                "crate::ledger_step::_::step",
                "--include",
                "core::num::nonzero",
                "--include",
                "core::num::niche_types",
                "--remove-unused-clauses",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc)?;
    prepare_nonzero(&mut doc, toolchain.rust_sysroot(), &LEDGER_STEP_PROFILE)?;
    write_llbc(&llbc, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc,
        &raw,
        "MaxLedgerStepSource",
        "Max/Generated",
        false,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = fs::read_to_string(raw.join("Max/Generated/LedgerStepSource.lean"))
        .map_err(|e| e.to_string())?;
    let bound = strip_trailing_blanks(&bind_nonzero_lean(&extracted, &LEDGER_STEP_PROFILE)?);
    check_or_write_file(repo_root, "Max/Generated/LedgerStepSource.lean", bound.as_bytes(), write)?;
    Ok(1)
}

// ---------------------------------------------------------------------------
// switched-quadratic-read
// ---------------------------------------------------------------------------

const SQR_MODULE: &str = "switched_quadratic_read";
const SQR_CTX: &str = "Switched quadratic read capture";

struct ScanSpec {
    name: &'static str,
    step: &'static str,
    params: &'static [(&'static str, &'static str)],
    slice_args: &'static [usize],
}

const SCANS: &[ScanSpec] = &[
    ScanSpec {
        name: "check_generator_shapes",
        step: "check_generator_shape_step",
        params: &[
            ("generators", "Slice ledger_step.Square"),
            ("width", "Std.Usize"),
        ],
        slice_args: &[1],
    },
    ScanSpec {
        name: "check_action_shapes",
        step: "check_action_shape_step",
        params: &[
            ("actions", "Slice ledger_step.Square"),
            ("width", "Std.Usize"),
        ],
        slice_args: &[1],
    },
    ScanSpec {
        name: "check_modes",
        step: "check_mode_step",
        params: &[
            ("columns", "ledger_step.Vector"),
            ("dimensions", "(Std.Usize × Std.Usize)"),
            ("generators", "Slice ledger_step.Square"),
            ("actions", "Slice ledger_step.Square"),
        ],
        slice_args: &[3, 4],
    },
];

pub(crate) fn run_switched_quadratic_read(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-sqr", false).map_err(|e| e.to_string())?;
    let llbc = scratch.path().join("switched_quadratic_read_source.llbc");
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
                "crate::switched_quadratic_read::verify",
                "--start-from",
                "crate::switched_quadratic_read::_::model",
                "--start-from",
                "crate::switched_quadratic_read::_::basis",
                "--include",
                "core::num::nonzero",
                "--include",
                "core::num::niche_types",
                "--remove-unused-clauses",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&llbc)?;
    prepare_switched_quadratic(&mut doc)?;
    prepare_nonzero(&mut doc, toolchain.rust_sysroot(), &SWITCHED_QUADRATIC_PROFILE)?;
    write_llbc(&llbc, &doc)?;

    run_aeneas_raw(
        toolchain,
        &llbc,
        &raw,
        "MaxSwitchedQuadraticReadSource",
        "Max/Generated",
        false,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = fs::read_to_string(raw.join("Max/Generated/SwitchedQuadraticReadSource.lean"))
        .map_err(|e| e.to_string())?;
    let with_nonzero = bind_nonzero_lean(&extracted, &SWITCHED_QUADRATIC_PROFILE)?;
    let bound = strip_trailing_blanks(&bind_switched_quadratic_lean(&with_nonzero)?);
    check_or_write_file(
        repo_root,
        "Max/Generated/SwitchedQuadraticReadSource.lean",
        bound.as_bytes(),
        write,
    )?;
    Ok(1)
}

fn sqr_adt(id: Value, types: Vec<Value>, regions: Vec<Value>) -> Value {
    json!({"Untagged": {"Adt": {
        "id": id,
        "generics": {
            "regions": regions,
            "types": types,
            "const_generics": [],
            "trait_refs": [],
        },
    }}})
}

fn sqr_usize() -> Value {
    json!({"Untagged": {"Literal": {"UInt": "Usize"}}})
}

fn sqr_sig(inputs: Vec<Value>, output: Value) -> Value {
    json!({
        "is_unsafe": false,
        "abi": "Rust",
        "is_variadic": false,
        "inputs": inputs,
        "output": output,
    })
}

fn sqr_statements(block: &Value) -> Vec<&Value> {
    block["statements"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .map(|s| &s["kind"])
                .filter(|item| {
                    let Some(m) = item.as_object() else {
                        return true;
                    };
                    if m.len() == 1 && (m.contains_key("StorageLive") || m.contains_key("StorageDead")) {
                        return false;
                    }
                    if m.len() == 1
                        && let Some(b) = m.get("Borrowck").and_then(Value::as_object)
                        && b.len() == 1
                        && b.contains_key("FakeRead")
                    {
                        return false;
                    }
                    true
                })
                .collect()
        })
        .unwrap_or_default()
}

fn is_local(place: &Value, index: usize) -> bool {
    place["kind"] == json!({"Local": index})
}

fn is_projection(place: &Value, index: usize, field: &Value) -> bool {
    let Some(m) = place["kind"].as_object() else {
        return false;
    };
    m.len() == 1
        && m.get("Projection")
            .and_then(Value::as_array)
            .is_some_and(|arr| arr.len() == 2 && is_local(&arr[0], index) && arr[1] == *field)
}

fn read_place(operand: &Value) -> Result<&Value, String> {
    let m = operand.as_object().ok_or_else(|| format!("{SQR_CTX}: expected a place operand"))?;
    require(
        m.len() == 1 && (m.contains_key("Copy") || m.contains_key("Move")),
        SQR_CTX,
        "expected a place operand",
    )?;
    Ok(m.values().next().unwrap())
}

fn const_usize(val: usize) -> Value {
    json!({"Const": {"ty": sqr_usize(), "kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", val.to_string()]}}}}})
}

fn assignment<'a>(stmt: &'a Value, index: usize, op: &str) -> Result<&'a Value, String> {
    let m = stmt
        .as_object()
        .filter(|m| m.len() == 1 && m.contains_key("Assign"))
        .ok_or_else(|| format!("{SQR_CTX}: expected assignment to local {index}"))?;
    let arr = m["Assign"].as_array().ok_or("bad Assign")?;
    let val_map = arr[1].as_object().ok_or("bad assign rhs")?;
    require(
        is_local(&arr[0], index) && val_map.len() == 1 && val_map.contains_key(op),
        SQR_CTX,
        format!("unexpected assignment to local {index}"),
    )?;
    Ok(&val_map[op])
}

fn copied(stmt: &Value, dest: usize, src: usize) -> Result<(), String> {
    let arr = assignment(stmt, dest, "Use")?.as_array().ok_or("bad Use")?;
    require(
        arr[1] == "Yes" && is_local(read_place(&arr[0])?, src),
        SQR_CTX,
        "unexpected local copy",
    )
}

fn reborrowed(stmt: &Value, dest: usize, src: usize) -> Result<(), String> {
    let r = assignment(stmt, dest, "Ref")?;
    require(
        r["kind"] == "Shared"
            && is_projection(&r["place"], src, &json!("Deref"))
            && is_projection(read_place(&r["ptr_metadata"])?, src, &json!("PtrMetadata")),
        SQR_CTX,
        "expected a shared reborrow of the same slice",
    )
}

fn check_sqr_call<'a>(
    stmt: &'a Value,
    dest: usize,
    args: &[usize],
    callee_id: u64,
) -> Result<&'a Value, String> {
    let call_obj = stmt
        .as_object()
        .filter(|m| m.len() == 1)
        .and_then(|m| m.get("Call"))
        .ok_or_else(|| format!("{SQR_CTX}: expected a call"))?;
    let call_data = &call_obj["call"];
    let callee = &call_data["func"]["Regular"];
    let actual_args = call_data["args"].as_array().ok_or("missing args")?;
    let args_ok = actual_args.len() == args.len()
        && actual_args
            .iter()
            .zip(args)
            .all(|(v, &idx)| read_place(v).is_ok_and(|p| is_local(p, idx)));
    let unw = sqr_statements(&call_obj["on_unwind"]);
    require(
        callee["kind"] == json!({"Fun": {"Regular": callee_id}})
            && is_local(&call_data["dest"], dest)
            && args_ok
            && unw.len() == 1
            && *unw[0] == "UnwindResume",
        SQR_CTX,
        "unexpected callee, argument, result or unwind path",
    )?;
    Ok(&callee["generics"])
}

fn validate_scan(ir: &Value, scan: &ScanSpec) -> Result<usize, String> {
    let fns = ir["fun_decls"].as_array().ok_or("missing fun_decls")?;
    let types = ir["type_decls"].as_array().ok_or("missing type_decls")?;
    let fn_decl = by_exact_name(fns, &named(&["max", SQR_MODULE, scan.name]), SQR_CTX)?;
    let step_decl = by_exact_name(fns, &named(&["max", SQR_MODULE, scan.step]), SQR_CTX)?;
    for d in [fn_decl, step_decl] {
        require(
            d["item_meta"]["is_local"] == true && d["item_meta"]["opacity"] == "Transparent",
            SQR_CTX,
            "expected a transparent local Rust function",
        )?;
    }

    let option = by_exact_name(types, &named(&["core", "option", "Option"]), SQR_CTX)?;
    let variants: Vec<(&str, usize)> = option["kind"]["Enum"]
        .as_array()
        .ok_or("expected Option enum")?
        .iter()
        .map(|v| {
            (
                v["name"].as_str().unwrap_or(""),
                v["fields"].as_array().map(Vec::len).unwrap_or(0),
            )
        })
        .collect();
    require(variants == [("None", 0), ("Some", 1)], SQR_CTX, "unexpected Option variants")?;

    let result_id = by_exact_name(types, &named(&["core", "result", "Result"]), SQR_CTX)?["def_id"].clone();
    let err_id = by_exact_name(types, &named(&["max", SQR_MODULE, "Error"]), SQR_CTX)?["def_id"].clone();
    let result = sqr_adt(
        json!({"Adt": result_id}),
        vec![
            sqr_adt(json!("Tuple"), vec![], vec![]),
            sqr_adt(json!({"Adt": err_id}), vec![], vec![]),
        ],
        vec![],
    );
    let region = json!({"Var": {"Free": 0}});
    let square_id = by_exact_name(types, &named(&["max", "ledger_step", "Square"]), SQR_CTX)?["def_id"].clone();
    let square = sqr_adt(json!({"Adt": square_id}), vec![], vec![region.clone()]);
    let table_list = json!({"Untagged": {"Ref": [region, {"Untagged": {"Slice": square}}, "Shared"]}});

    let inputs = if scan.params.len() == 2 {
        vec![table_list, sqr_usize()]
    } else {
        let vec_id = by_exact_name(types, &named(&["max", "ledger_step", "Vector"]), SQR_CTX)?["def_id"].clone();
        let vector = sqr_adt(json!({"Adt": vec_id}), vec![], vec![region.clone()]);
        vec![
            vector,
            sqr_adt(json!("Tuple"), vec![sqr_usize(), sqr_usize()], vec![]),
            table_list.clone(),
            table_list,
        ]
    };
    let mut step_inputs = inputs.clone();
    step_inputs.push(sqr_usize());
    step_inputs.push(sqr_usize());
    let option_id = option["def_id"].as_u64().unwrap();
    let step_output = sqr_adt(json!({"Adt": option_id}), vec![result.clone()], vec![]);
    require(
        fn_decl["signature"] == sqr_sig(inputs.clone(), result)
            && step_decl["signature"] == sqr_sig(step_inputs, step_output),
        SQR_CTX,
        "unexpected scan or step signature",
    )?;

    let n = inputs.len();
    let body = &fn_decl["body"]["Structured"];
    require(body["locals"]["arg_count"].as_u64() == Some(n as u64), SQR_CTX, "unexpected scan arity")?;
    let stmts = sqr_statements(&body["body"]);
    require(stmts.len() == 7, SQR_CTX, "unexpected scan prelude, loop or return")?;
    let (count, borrowed, index, step_out) = (n + 1, n + 2, n + 3, n + 4);
    reborrowed(stmts[0], borrowed, scan.slice_args[0])?;

    let slice_pref = named(&["core", "slice"]);
    let len_suf = named(&["len"]);
    let lengths: Vec<&Value> = fns
        .iter()
        .filter(|d| {
            !d.is_null()
                && d["item_meta"]["is_local"] == false
                && d["item_meta"]["name"]
                    .as_array()
                    .is_some_and(|p| p.len() == 4 && p[..2] == slice_pref[..] && p[3..] == len_suf[..])
        })
        .collect();
    require(lengths.len() == 1, SQR_CTX, "expected the core slice length operation")?;
    let length = lengths[0];
    let elem = json!({"Untagged": {"TypeVar": {"Free": 0}}});
    let slice_ty = json!({"Untagged": {"Ref": [region, {"Untagged": {"Slice": elem}}, "Shared"]}});
    let owner = &length["item_meta"]["name"][2]["Impl"]["Ty"];
    let bound_elem = json!({"Untagged": {"TypeVar": {"Bound": [0, 0]}}});
    require(
        owner["kind"] == "InherentImplBlock"
            && owner["skip_binder"] == json!({"Untagged": {"Slice": bound_elem}})
            && length["signature"] == sqr_sig(vec![slice_ty], sqr_usize()),
        SQR_CTX,
        "unexpected slice length owner or signature",
    )?;
    let len_generics = check_sqr_call(stmts[1], count, &[borrowed], length["def_id"].as_u64().unwrap())?;
    let actual_elem = len_generics["types"].as_array().ok_or("missing len type args")?;
    require(
        actual_elem.len() == 1
            && actual_elem[0]["Untagged"]["Adt"]["id"] == square["Untagged"]["Adt"]["id"]
            && len_generics["const_generics"].as_array().is_some_and(Vec::is_empty)
            && len_generics["trait_refs"].as_array().is_some_and(Vec::is_empty),
        SQR_CTX,
        "unexpected slice element type",
    )?;
    require(
        *assignment(stmts[2], index, "Use")? == json!([const_usize(0), "Yes"]),
        SQR_CTX,
        "the scan must start at zero",
    )?;

    let loop_body = stmts[3]
        .as_object()
        .filter(|m| m.len() == 1)
        .and_then(|m| m.get("Loop"))
        .ok_or_else(|| format!("{SQR_CTX}: expected one loop"))?;
    let loop_stmts = sqr_statements(loop_body);
    require(loop_stmts.len() == n + 7, SQR_CTX, "unexpected loop operations")?;
    let first_arg = step_out + 1;
    for arg in 1..=n {
        if scan.slice_args.contains(&arg) {
            reborrowed(loop_stmts[arg - 1], first_arg + arg - 1, arg)?;
        } else {
            copied(loop_stmts[arg - 1], first_arg + arg - 1, arg)?;
        }
    }
    copied(loop_stmts[n], first_arg + n, count)?;
    copied(loop_stmts[n + 1], first_arg + n + 1, index)?;
    let args: Vec<usize> = (first_arg..first_arg + n + 2).collect();
    let step_generics = check_sqr_call(
        loop_stmts[n + 2],
        step_out,
        &args,
        step_decl["def_id"].as_u64().unwrap(),
    )?;
    require(
        ["types", "const_generics", "trait_refs"]
            .iter()
            .all(|k| step_generics[k].as_array().is_some_and(Vec::is_empty)),
        SQR_CTX,
        "unexpected step generics",
    )?;

    let match_arr = loop_stmts[n + 3]
        .as_object()
        .filter(|m| m.len() == 1)
        .and_then(|m| m.get("Switch"))
        .and_then(Value::as_object)
        .filter(|m| m.len() == 1)
        .and_then(|m| m.get("Match"))
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{SQR_CTX}: expected Option match"))?;
    let (choice, branches, otherwise) = (
        &match_arr[0],
        match_arr[1].as_array().ok_or("bad branches")?,
        &match_arr[2],
    );
    let br_stmts = if branches.len() == 1 {
        sqr_statements(&branches[0][1])
    } else {
        vec![]
    };
    require(
        is_local(choice, step_out)
            && choice["ty"] == step_decl["signature"]["output"]
            && branches.len() == 1
            && branches[0][0] == json!([1])
            && br_stmts.len() == 1
            && *br_stmts[0] == json!({"Break": 0})
            && sqr_statements(otherwise).is_empty(),
        SQR_CTX,
        "Some must stop and None must continue",
    )?;
    let (verdict, next_index) = (first_arg + n + 2, first_arg + n + 3);
    let binop = assignment(loop_stmts[n + 4], next_index, "BinaryOp")?
        .as_array()
        .ok_or("bad binop")?;
    require(
        binop[0] == json!({"Add": "Panic"})
            && is_local(read_place(&binop[1])?, index)
            && binop[2] == const_usize(1),
        SQR_CTX,
        "expected checked index increment by one",
    )?;
    copied(loop_stmts[n + 5], index, next_index)?;
    require(
        *loop_stmts[n + 6] == json!({"Continue": 0}),
        SQR_CTX,
        "expected continuation of the scan",
    )?;
    let val_use = assignment(stmts[4], verdict, "Use")?.as_array().ok_or("bad Use")?;
    require(
        val_use[1] == "Yes"
            && is_projection(
                read_place(&val_use[0])?,
                step_out,
                &json!({"Field": [{"Adt": [option_id, 1]}, 0]}),
            ),
        SQR_CTX,
        "expected the Some payload",
    )?;
    copied(stmts[5], 0, verdict)?;
    require(*stmts[6] == "Return", SQR_CTX, "expected to return the step verdict")?;
    Ok(fn_decl["def_id"].as_u64().unwrap() as usize)
}

fn prepare_switched_quadratic(doc: &mut Value) -> Result<(), String> {
    let has_errors = doc["has_errors"].as_bool().unwrap_or(true);
    let ir = &mut doc["translated"];
    require(
        !has_errors && ir["crate_name"] == "max",
        SQR_CTX,
        "expected a clean Max capture",
    )?;
    let ids: Vec<usize> = SCANS
        .iter()
        .map(|scan| validate_scan(ir, scan))
        .collect::<Result<_, _>>()?;
    for id in ids {
        ir["fun_decls"][id]["body"] = json!("Opaque");
        ir["fun_decls"][id]["item_meta"]["opacity"] = json!("Opaque");
    }
    Ok(())
}

fn take_sqr_definition(source: &str, name: &str) -> Result<(String, String), String> {
    let prefix = format!("/-- [max::{SQR_MODULE}::{name}]:");
    let mut matches: Vec<(usize, usize)> = Vec::new();
    let mut offset = 0usize;
    let lines: Vec<(usize, &str)> = source
        .split_inclusive('\n')
        .map(|s| {
            let start = offset;
            offset += s.len();
            (start, s)
        })
        .collect();
    for (idx, &(start, line)) in lines.iter().enumerate() {
        if line.starts_with(&prefix) {
            let mut end = source.len();
            for &(next_start, next_line) in &lines[idx + 1..] {
                if next_line.starts_with("/-- ")
                    || next_line.starts_with("end MaxSwitchedQuadraticReadSource")
                {
                    end = next_start;
                    break;
                }
            }
            matches.push((start, end));
        }
    }
    require(
        matches.len() == 1,
        SQR_CTX,
        format!("expected one emitted declaration of {name}"),
    )?;
    let (start, end) = matches[0];
    let mut remaining = String::with_capacity(source.len());
    remaining.push_str(&source[..start]);
    remaining.push_str(&source[end..]);
    Ok((remaining, source[start..end].to_owned()))
}

fn bind_switched_quadratic_lean(source: &str) -> Result<String, String> {
    let mut cur = source.to_owned();
    let mut scans = Vec::new();
    for scan in SCANS {
        let (next, stub) = take_sqr_definition(&cur, scan.name)?;
        cur = next;
        let (comment, decl) = stub
            .split_once("-/")
            .ok_or_else(|| format!("{SQR_CTX}: missing doc comment end for {}", scan.name))?;
        let types = scan
            .params
            .iter()
            .map(|(_, k)| format!("{k} →"))
            .collect::<Vec<_>>()
            .join(" ");
        let expected = format!(
            "axiom {SQR_MODULE}.{} : {types} Result (core.result.Result Unit {SQR_MODULE}.Error)",
            scan.name
        );
        require(
            decl.split_whitespace().eq(expected.split_whitespace()),
            SQR_CTX,
            format!("unexpected Lean type for {}", scan.name),
        )?;
        let args = scan
            .params
            .iter()
            .map(|(n, _)| *n)
            .collect::<Vec<_>>()
            .join(" ");
        let params = scan
            .params
            .iter()
            .map(|(n, k)| format!("({n} : {k})"))
            .collect::<Vec<_>>()
            .join(" ");
        let table = scan.params[scan.slice_args[0] - 1].0;
        scans.push(format!(
            "{comment}-/
def {SQR_MODULE}.{}
    {params} :
    Result (core.result.Result Unit {SQR_MODULE}.Error) :=
  let count := Slice.len {table}
  {SQR_MODULE}.scan_loop ({SQR_MODULE}.{} {args} count) 0#usize",
            scan.name, scan.step
        ));
    }

    let mut callers = Vec::new();
    for name in ["check_actions", "check_shapes", "verify"] {
        let (next, decl) = take_sqr_definition(&cur, name)?;
        cur = next;
        callers.push(decl.trim_end().to_owned());
    }
    let end_marker = "end MaxSwitchedQuadraticReadSource";
    let (prefix, end) = cur
        .rsplit_once(end_marker)
        .ok_or_else(|| format!("{SQR_CTX}: missing namespace end"))?;
    require(
        end.trim().is_empty(),
        SQR_CTX,
        "unexpected definitions outside the capture namespace",
    )?;

    let loop_code = format!(
        "-- Shared implementation of the three validated Rust loops.
def {SQR_MODULE}.scan_loop.body
    (step : Usize → Result (Option (core.result.Result Unit {SQR_MODULE}.Error)))
    (index : Usize) : Result (ControlFlow Usize (core.result.Result Unit {SQR_MODULE}.Error)) := do
  let verdict ← step index
  match verdict with
  | some result => ok (done result)
  | none =>
    let next ← index + 1#usize
    ok (cont next)

def {SQR_MODULE}.scan_loop
    (step : Usize → Result (Option (core.result.Result Unit {SQR_MODULE}.Error)))
    (index : Usize) : Result (core.result.Result Unit {SQR_MODULE}.Error) :=
  loop ({SQR_MODULE}.scan_loop.body step) index"
    );

    let mut parts: Vec<String> = Vec::new();
    parts.push(prefix.trim_end().to_owned());
    parts.push(loop_code);
    parts.extend(scans);
    parts.extend(callers);
    parts.push(end_marker.to_owned());
    Ok(format!("{}\n", parts.join("\n\n")))
}

// ---------------------------------------------------------------------------
// whitney-verdict
// ---------------------------------------------------------------------------

const WV_NS: &str = "MaxWhitneyVerdictSource";
const WV_SHARED_NS: &str = "MaxEllipsoidCurlSource";
const WV_SHARED_PREFIXES: &[&str] = &["ellipsoid_curl.kernel.", "patch_curl.chain.kernel."];
const WV_UNUSED_DISCRIMINANTS: &[&str] = &[
    "patch_curl.PatchSide",
    "patch_curl.chain.error.WhitneyPatchChainCheck",
    "patch_curl.chain.error.WhitneyPatchChainError",
    "patch_curl.chain.error.WhitneyPatchChainVector",
    "patch_curl.chain.incidence.Side",
    "patch_curl.chain.verdict.PrimalFailure",
    "patch_curl.chain.verdict.AdjointFailure",
    "patch_curl.chain.witness.Rows",
    "patch_curl.chart.WhitneyChartIdentity",
    "patch_curl.chart.WhitneyPort",
    "patch_curl.geometry.WhitneyGeometryError",
    "patch_curl.graph.WhitneyPatchGraphError",
    "patch_curl.tree.WhitneyPatchTreeError",
    "tetrahedral.TetraMesh",
    "tetrahedral.TetraTransferError",
];

pub(crate) fn run_whitney_verdict(
    repo_root: &Path,
    toolchain: &VerifiedToolchain,
    write: bool,
) -> Result<usize, String> {
    let scratch = ScratchDir::create("max-whitney-verdict", false).map_err(|e| e.to_string())?;
    let wiring_llbc = scratch.path().join("whitney_wiring.llbc");
    let verdict_llbc = scratch.path().join("whitney_verdict_source.llbc");
    let raw = scratch.path().join("raw");
    fs::create_dir_all(&raw).map_err(|e| e.to_string())?;

    // Step 1: check native witness wiring callers.
    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &wiring_llbc,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--no-dedup-serialized-ast",
                "--remove-unused-clauses",
                "--start-from",
                "crate::patch_curl::chain::_::check_primal",
                "--start-from",
                "crate::patch_curl::chain::_::check_adjoint",
                "--start-from",
                "crate::patch_curl::tree::_::check_primal",
                "--start-from",
                "crate::patch_curl::tree::_::check_adjoint",
                "--start-from",
                "crate::patch_curl::graph::_::check_primal",
                "--start-from",
                "crate::patch_curl::graph::_::check_adjoint",
                "--opaque",
                "crate::patch_curl::chain::witness::primal",
                "--opaque",
                "crate::patch_curl::chain::witness::adjoint",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;
    let wiring_doc = read_llbc(&wiring_llbc)?;
    validate_whitney_wiring(&wiring_doc)?;

    // Step 2: extract verdict LLBC + adapt NonZero + run Aeneas.
    run_charon_raw(
        toolchain,
        &CharonArgs {
            cwd: repo_root,
            entry_file: Path::new("src/lib.rs"),
            llbc_path: &verdict_llbc,
            crate_name: "max",
            edition: "2024",
            charon_flags: &[
                "--start-from",
                "crate::patch_curl::chain::witness::primal",
                "--start-from",
                "crate::patch_curl::chain::witness::adjoint",
                "--start-from",
                "{impl crate::patch_curl::chain::witness::WordRow for _}::words",
                "--start-from",
                "crate::patch_curl::chain::incidence::populate",
                "--start-from",
                "crate::patch_curl::tree::witness_result",
                "--start-from",
                "crate::patch_curl::graph::witness_result",
                "--include",
                "core::num::nonzero",
                "--include",
                "core::num::niche_types",
                "--remove-unused-clauses",
                "--no-dedup-serialized-ast",
            ],
            rustc_flags: MAX_RUSTC_FLAGS,
        },
    )
    .map_err(|e| e.to_string())?;

    let mut doc = read_llbc(&verdict_llbc)?;
    prepare_nonzero(&mut doc, toolchain.rust_sysroot(), &WHITNEY_VERDICT_PROFILE)?;
    write_llbc(&verdict_llbc, &doc)?;

    run_aeneas_raw(
        toolchain,
        &verdict_llbc,
        &raw,
        WV_NS,
        "Max/Generated",
        false,
        false,
    )
    .map_err(|e| e.to_string())?;

    let extracted = fs::read_to_string(raw.join("Max/Generated/WhitneyVerdictSource.lean"))
        .map_err(|e| e.to_string())?;
    let with_nonzero = bind_nonzero_lean(&extracted, &WHITNEY_VERDICT_PROFILE)?;
    let shared = fs::read_to_string(repo_root.join("proofs/Max/Generated/EllipsoidCurlSource.lean"))
        .map_err(|e| e.to_string())?;
    let adapted = adapt_whitney_verdict_lean(&with_nonzero, &shared)?;
    check_or_write_file(
        repo_root,
        "Max/Generated/WhitneyVerdictSource.lean",
        adapted.as_bytes(),
        write,
    )?;
    Ok(1)
}

fn normalize_wv_wrapping(source: &str) -> String {
    let mut out = source.to_owned();
    let calls = [
        "    let divisor ← ellipsoid_curl.kernel.gcd self.denominator other.denominator",
        "  let i ← patch_curl.geometry.kernel.replacement_volume6 vertices 0#usize point",
        "  let a1 ← patch_curl.geometry.kernel.point_weights vertices signed_volume6 p0",
        "  let a2 ← patch_curl.geometry.kernel.point_weights vertices signed_volume6 p1",
        "  let a3 ← patch_curl.geometry.kernel.point_weights vertices signed_volume6 p2",
        "  let a4 ← patch_curl.geometry.kernel.point_weights vertices signed_volume6 p3",
    ];
    for call in calls {
        if let Some((left, right)) = call.split_once(" ← ") {
            let indent_len = left.len() - left.trim_start_matches(' ').len();
            let indent = &left[..indent_len];
            let wrapped = format!("\n{left} ←\n{indent}  {right}\n");
            let single = format!("\n{call}\n");
            out = out.replace(&wrapped, &single);
        }
    }
    out.replace(
        "    let remainder1 ←\n      if remainder < 0#i128\n      then -. remainder\n      else ok remainder\n",
        "    let remainder1 ← if remainder < 0#i128\n                     then -. remainder\n                     else ok remainder\n",
    )
}

fn is_decl_comment(line: &str) -> bool {
    let Some(rest) = line.strip_prefix("/-- ") else {
        return false;
    };
    let rest = rest
        .strip_prefix("Trait declaration: ")
        .or_else(|| rest.strip_prefix("Trait implementation: "))
        .unwrap_or(rest);
    rest.starts_with("[max::") || rest.starts_with("[core::")
}

fn parse_wv_capture(
    raw_source: &str,
    namespace: &str,
) -> Result<(String, Vec<(String, String)>), String> {
    let ctx = "whitney-verdict";
    let source = normalize_wv_wrapping(&strip_trailing_blanks(raw_source));
    let header = format!("\nnamespace {namespace}\n\n");
    let footer = format!("\nend {namespace}\n");
    require(
        source.matches(&header).count() == 1 && source.ends_with(&footer),
        ctx,
        format!("{namespace}: unexpected namespace"),
    )?;
    let trimmed = &source[..source.len() - footer.len()];
    let (preamble, body) = trimmed.split_once(&header).unwrap();

    let mut offsets = Vec::new();
    let mut pos = 0usize;
    for seg in body.split_inclusive('\n') {
        if is_decl_comment(seg) {
            offsets.push(pos);
        }
        pos += seg.len();
    }
    require(
        !offsets.is_empty() && offsets[0] == 0,
        ctx,
        format!("{namespace}: unexpected declarations"),
    )?;

    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut decls: Vec<(String, String)> = Vec::new();
    for (i, &start) in offsets.iter().enumerate() {
        let end = offsets.get(i + 1).copied().unwrap_or(body.len());
        let block = body[start..end].trim_end();
        let mut names = Vec::new();
        for line in block.lines() {
            for kw in ["abbrev ", "def ", "structure ", "inductive "] {
                if let Some(rest) = line.strip_prefix(kw) {
                    let ident: String = rest
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                        .collect();
                    if !ident.is_empty() {
                        names.push(ident);
                    }
                }
            }
        }
        require(
            names.len() == 1 && seen.insert(names[0].clone()),
            ctx,
            format!(
                "{namespace}: unexpected declaration at {}",
                block.lines().next().unwrap_or("")
            ),
        )?;
        decls.push((names.into_iter().next().unwrap(), block.to_owned()));
    }
    Ok((preamble.to_owned(), decls))
}

fn adapt_whitney_verdict_lean(verdict_src: &str, shared_src: &str) -> Result<String, String> {
    let ctx = "whitney-verdict";
    let (preamble, verdict) = parse_wv_capture(verdict_src, WV_NS)?;
    let (_, shared_list) = parse_wv_capture(shared_src, WV_SHARED_NS)?;
    let shared: BTreeMap<String, String> = shared_list.into_iter().collect();

    let unused: BTreeSet<&str> = WV_UNUSED_DISCRIMINANTS.iter().copied().collect();
    let discriminant = "@[discriminant isize]\n";
    let mut own = Vec::new();
    for (name, mut block) in verdict {
        if WV_SHARED_PREFIXES.iter().any(|p| name.starts_with(p)) {
            require(
                shared.get(&name).is_some_and(|s| s == &block),
                ctx,
                format!("shared capture disagrees on {name}"),
            )?;
        } else {
            if unused.contains(name.as_str()) {
                require(
                    block.matches(discriminant).count() == 1,
                    ctx,
                    format!("unexpected discriminant declaration for {name}"),
                )?;
                block = block.replace(discriminant, "");
            }
            require(
                !block.contains("discriminant"),
                ctx,
                format!("unexpected use of a discriminant in {name}"),
            )?;
            if name == "patch_curl.chain.witness.allocate" {
                let call = "ReserveInst.«reserve» storage capacity";
                require(
                    block.matches(call).count() == 1,
                    ctx,
                    "unexpected allocation call",
                )?;
                block = block.replace(call, "ReserveInst.«reserve» (T := T) storage capacity");
            }
            own.push(block);
        }
    }
    require(
        preamble.matches("import Aeneas\n").count() == 1,
        ctx,
        "unexpected imports",
    )?;
    let preamble = preamble.replace("import Aeneas\n", "import Max.Generated.EllipsoidCurlSource\n");
    Ok(format!(
        "{preamble}\nnamespace {WV_NS}\n\nopen {WV_SHARED_NS}\n\n{}\n\nend {WV_NS}\n",
        own.join("\n\n")
    ))
}

// Keep `empty_args` used if needed in future expansions.
#[allow(dead_code)]
fn _keep_empty_args() -> Value {
    empty_args()
}
