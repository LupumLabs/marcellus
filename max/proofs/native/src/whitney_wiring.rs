//! Pure-Rust validator for native callers of the Whitney witness verifier
//! (replaces `check-whitney-witness-wiring.py`).

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Map, Value, json};

use crate::llbc::{named, require};

const PATCH: &[&str] = &["max", "patch_curl"];
const CHAIN: &[&str] = &["max", "patch_curl", "chain"];
const WITNESS: &[&str] = &["max", "patch_curl", "chain", "witness"];
const FROZEN: &[&str] = &["max", "frozen_work"];
const VEC: &[&str] = &["alloc", "vec", "Vec"];

const CTX: &str = "Whitney witness wiring";

fn generics(types: Vec<Value>, constants: Vec<Value>, traits: Vec<Value>) -> Value {
    json!({
        "regions": [],
        "types": types,
        "const_generics": constants,
        "trait_refs": traits,
    })
}

fn adt(id: Value, types: Vec<Value>) -> Value {
    json!({"Untagged": {"Adt": {"id": id, "generics": generics(types, vec![], vec![])}}})
}

fn ref_ty(inner: Value, kind: &str) -> Value {
    json!({"Untagged": {"Ref": [null, inner, kind]}})
}

fn slice_ty(inner: Value) -> Value {
    json!({"Untagged": {"Slice": inner}})
}

fn type_var(index: usize) -> Value {
    json!({"Untagged": {"TypeVar": {"Free": index}}})
}

fn unit_ty() -> Value {
    adt(json!("Tuple"), vec![])
}

fn usize_ty() -> Value {
    json!({"Untagged": {"Literal": {"UInt": "Usize"}}})
}

fn zero_const() -> Value {
    json!({
        "kind": {"Literal": {"Scalar": {"Unsigned": ["Usize", "0"]}}},
        "ty": usize_ty(),
    })
}

fn no_metadata() -> Value {
    json!({"Const": {"kind": {"Adt": [null, []]}, "ty": unit_ty()}})
}

fn without_regions(node: &Value) -> Value {
    match node {
        Value::Array(items) => Value::Array(items.iter().map(without_regions).collect()),
        Value::Object(map) => {
            if map.len() == 1
                && let Some(Value::Array(arr)) = map.get("Ref")
                && arr.len() == 3
            {
                return json!({"Ref": [null, without_regions(&arr[1]), arr[2].clone()]});
            }
            let mut out = Map::with_capacity(map.len());
            for (k, v) in map {
                if k == "regions" {
                    out.insert(k.clone(), json!([]));
                } else {
                    out.insert(k.clone(), without_regions(v));
                }
            }
            Value::Object(out)
        }
        other => other.clone(),
    }
}

fn unique<'a>(
    decls: &'a [Value],
    pred: impl Fn(&Value) -> bool,
    label: &str,
) -> Result<&'a Value, String> {
    let found: Vec<&Value> = decls.iter().filter(|d| !d.is_null() && pred(d)).collect();
    require(found.len() == 1, CTX, format!("expected one declaration of {label}"))?;
    Ok(found[0])
}

fn concat_path(prefix: &[&str], tail: &[&str]) -> Vec<&'static str> {
    let _ = (prefix, tail);
    Vec::new()
}

fn join_path<'a>(prefix: &[&'a str], tail: &[&'a str]) -> Vec<&'a str> {
    let mut out = Vec::with_capacity(prefix.len() + tail.len());
    out.extend_from_slice(prefix);
    out.extend_from_slice(tail);
    out
}

struct Capture<'a> {
    ir: &'a Value,
}

impl<'a> Capture<'a> {
    fn new(raw: &'a Value) -> Result<Self, String> {
        let ir = &raw["translated"];
        require(
            raw["has_errors"] == false && ir["crate_name"] == "max",
            CTX,
            "expected a clean Max capture",
        )?;
        Ok(Self { ir })
    }

    fn named(&self, table: &str, path: &[&str]) -> Result<&'a Value, String> {
        let target = Value::Array(named(path));
        unique(
            self.ir[table].as_array().ok_or("missing table")?,
            |item| item["item_meta"]["name"] == target,
            &path.join("::"),
        )
    }

    fn nominal_type(&self, path: &[&str], types: Vec<Value>) -> Result<Value, String> {
        let decl = self.named("type_decls", path)?;
        Ok(adt(json!({"Adt": decl["def_id"]}), types))
    }

    fn function(
        &self,
        path: &[&str],
        owner: Option<&Value>,
        opaque: bool,
    ) -> Result<&'a Value, String> {
        let expected_full = Value::Array(named(path));
        let prefix = named(&path[..path.len() - 1]);
        let suffix = named(&path[path.len() - 1..]);
        let decl = unique(
            self.ir["fun_decls"].as_array().ok_or("missing fun_decls")?,
            |d| {
                let Some(actual) = d["item_meta"]["name"].as_array() else {
                    return false;
                };
                match owner {
                    None => d["item_meta"]["name"] == expected_full,
                    Some(own) => {
                        if actual.len() < 2 {
                            return false;
                        }
                        let impl_ty = &actual[actual.len() - 2]["Impl"]["Ty"];
                        actual[..actual.len() - 2] == prefix[..]
                            && actual[actual.len() - 1..] == suffix[..]
                            && impl_ty["kind"] == "InherentImplBlock"
                            && without_regions(&impl_ty["skip_binder"]) == *own
                    }
                }
            },
            &path.join("::"),
        )?;
        let label = path.join("::");
        let body_ok = if opaque {
            decl["body"] == "Opaque"
        } else {
            decl["body"].get("Structured").is_some()
        };
        require(
            decl["item_meta"]["is_local"] == (path[0] == "max")
                && decl["src"] == "TopLevel"
                && body_ok,
            CTX,
            format!("unexpected body or origin for {label}"),
        )?;
        Ok(decl)
    }

    fn trait_impl(
        &self,
        module: &[&str],
        trait_path: &[&str],
        implementor_types: Vec<Value>,
    ) -> Result<&'a Value, String> {
        let trait_id = self.named("trait_decls", trait_path)?["def_id"].clone();
        let expected = json!({"id": trait_id, "generics": generics(implementor_types, vec![], vec![])});
        let impl_decl = unique(
            self.ir["trait_impls"].as_array().ok_or("missing trait_impls")?,
            |cand| without_regions(&cand["impl_trait"]) == expected,
            &format!("{} implementation", trait_path.join("::")),
        )?;
        let own = impl_decl["def_id"].clone();
        let mut expected_name = named(module);
        expected_name.push(json!({"Impl": {"Trait": own}}));
        require(
            impl_decl["item_meta"]["name"] == Value::Array(expected_name)
                && impl_decl["item_meta"]["is_local"] == (module[0] == "max"),
            CTX,
            format!("unexpected trait implementation owner for {}", module.join("::")),
        )?;
        Ok(impl_decl)
    }

    fn trait_method(&self, impl_decl: &Value, method: &str) -> Result<&'a Value, String> {
        let methods = impl_decl["methods"].as_array().ok_or("missing impl methods")?;
        require(methods.len() == 1, CTX, format!("expected one method for {method}"))?;
        let id = methods[0]["skip_binder"]["id"].as_u64().ok_or("missing method id")? as usize;
        let callee = &self.ir["fun_decls"][id];
        let mut expected_name = impl_decl["item_meta"]["name"]
            .as_array()
            .ok_or("missing impl name")?
            .clone();
        expected_name.extend(named(&[method]));
        require(
            callee["item_meta"]["name"] == Value::Array(expected_name)
                && callee["item_meta"]["is_local"] == impl_decl["item_meta"]["is_local"]
                && callee["src"]["TraitImpl"]["impl_ref"]["id"] == impl_decl["def_id"],
            CTX,
            format!("unexpected implementation of {method}"),
        )?;
        Ok(callee)
    }

    fn fields(&self, ty: &Value, variant: Option<usize>) -> Result<(Option<String>, &'a [Value]), String> {
        if *ty == unit_ty() {
            require(variant.is_none(), CTX, "unexpected unit variant")?;
            return Ok((None, &[]));
        }
        let adt_id = ty["Untagged"]["Adt"]["id"]["Adt"]
            .as_u64()
            .ok_or("missing adt id")? as usize;
        let decl = &self.ir["type_decls"][adt_id];
        match variant {
            None => Ok((
                None,
                decl["kind"]["Struct"]
                    .as_array()
                    .ok_or("expected struct")?
                    .as_slice(),
            )),
            Some(v) => {
                let def = &decl["kind"]["Enum"][v];
                Ok((
                    def["name"].as_str().map(str::to_owned),
                    def["fields"].as_array().ok_or("expected enum fields")?.as_slice(),
                ))
            }
        }
    }

    fn field_type(&self, ty: &Value, field: &Value) -> Result<Value, String> {
        let field_ty = without_regions(&field["ty"]);
        if let Some(tv) = field_ty["Untagged"].get("TypeVar") {
            let idx = tv["Free"].as_u64().ok_or("expected free type var")? as usize;
            return Ok(ty["Untagged"]["Adt"]["generics"]["types"][idx].clone());
        }
        Ok(field_ty)
    }

    fn variant(&self, ty: &Value, wanted: &str) -> Result<usize, String> {
        let adt_id = ty["Untagged"]["Adt"]["id"]["Adt"]
            .as_u64()
            .ok_or("missing adt id")? as usize;
        let variants = self.ir["type_decls"][adt_id]["kind"]["Enum"]
            .as_array()
            .ok_or("expected enum")?;
        let choices: Vec<usize> = variants
            .iter()
            .enumerate()
            .filter_map(|(i, v)| (v["name"] == wanted).then_some(i))
            .collect();
        require(choices.len() == 1, CTX, format!("expected one {wanted} variant"))?;
        Ok(choices[0])
    }
}

fn check_sig(decl: &Value, inputs: &[Value], output: &Value, is_unsafe: bool) -> Result<(), String> {
    require(
        without_regions(&decl["signature"])
            == json!({
                "is_unsafe": is_unsafe,
                "abi": "Rust",
                "is_variadic": false,
                "inputs": inputs,
                "output": output,
            }),
        CTX,
        "unexpected forwarding signature",
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Origin {
    Argument(usize, Vec<String>),
    Returned(usize),
    EmptyBlocks,
    Heap,
    Unit,
    VariantField(Box<Origin>, String),
    Variant(Value, String, Vec<Origin>),
}

fn arg_origin(index: usize, fields: &[&str]) -> Origin {
    Origin::Argument(index, fields.iter().map(|s| (*s).to_owned()).collect())
}

fn regular(decl: &Value, types: Vec<Value>, traits: Vec<Value>) -> Value {
    json!({
        "Regular": {
            "kind": {"Fun": {"Regular": decl["def_id"]}},
            "generics": generics(types, vec![], traits),
        }
    })
}

fn trait_proof(impl_decl: &Value) -> Value {
    json!({
        "Untagged": {
            "kind": {"TraitImpl": {"id": impl_decl["def_id"], "generics": generics(vec![], vec![], vec![])}},
            "trait_decl_ref": {
                "regions": [],
                "skip_binder": without_regions(&impl_decl["impl_trait"]),
            },
        }
    })
}

struct ExpectedCall {
    pointer: Value,
    arguments: Vec<(Value, Origin)>,
    output: Value,
    unwind: Value,
}

impl ExpectedCall {
    fn new(pointer: Value, arguments: Vec<(Value, Origin)>, output: Value) -> Self {
        Self {
            pointer,
            arguments,
            output,
            unwind: json!("UnwindResume"),
        }
    }

    fn with_unwind(mut self, unwind: Value) -> Self {
        self.unwind = unwind;
        self
    }
}

struct Forwarding<'a> {
    capture: &'a Capture<'a>,
    inputs: Vec<Value>,
    heap: Value,
    empty_array: Option<Value>,
    body: &'a Value,
    types: Vec<Value>,
}

impl<'a> Forwarding<'a> {
    fn new(
        capture: &'a Capture<'a>,
        function: &'a Value,
        inputs: Vec<Value>,
        output: Value,
        heap: Value,
        empty_array: Option<Value>,
    ) -> Result<Self, String> {
        let body = function["body"]
            .get("Structured")
            .ok_or("expected structured forwarding body")?;
        let locals = body["locals"]["locals"].as_array().ok_or("missing locals")?;
        let types: Vec<Value> = locals.iter().map(|l| without_regions(&l["ty"])).collect();
        let indices_ok = locals
            .iter()
            .enumerate()
            .all(|(i, l)| l["index"].as_u64() == Some(i as u64));
        let mut expected_prefix = Vec::with_capacity(inputs.len() + 1);
        expected_prefix.push(output.clone());
        expected_prefix.extend(inputs.iter().cloned());
        require(
            body["locals"]["arg_count"].as_u64() == Some(inputs.len() as u64)
                && indices_ok
                && types.len() >= expected_prefix.len()
                && types[..expected_prefix.len()] == expected_prefix[..],
            CTX,
            "unexpected forwarding locals",
        )?;
        check_sig(function, &inputs, &output, false)?;
        Ok(Self {
            capture,
            inputs,
            heap,
            empty_array,
            body,
            types,
        })
    }

    fn instructions<'b>(&self, block: &'b Value) -> Result<Vec<&'b Value>, String> {
        let mut out = Vec::new();
        for stmt in block["statements"].as_array().ok_or("missing statements")? {
            let kind = &stmt["kind"];
            if let Some(m) = kind.as_object()
                && m.len() == 1
                && (m.contains_key("StorageLive") || m.contains_key("StorageDead"))
            {
                let idx = m.values().next().unwrap().as_u64().ok_or("bad storage local")? as usize;
                require(idx < self.types.len(), CTX, "unexpected storage local")?;
            } else {
                out.push(kind);
            }
        }
        Ok(out)
    }

    fn place(
        &self,
        place: &Value,
        values: &BTreeMap<usize, Origin>,
        branch: Option<(&Origin, usize)>,
    ) -> Result<(Value, Origin), String> {
        let kind = place["kind"].as_object().ok_or("missing place kind")?;
        let actual = without_regions(&place["ty"]);
        if kind.len() == 1 && kind.contains_key("Local") {
            let idx = kind["Local"].as_u64().ok_or("bad local")? as usize;
            let origin = values
                .get(&idx)
                .ok_or_else(|| format!("{CTX}: unexpected local read"))?;
            require(actual == self.types[idx], CTX, "unexpected local read")?;
            return Ok((actual, origin.clone()));
        }
        require(
            kind.len() == 1 && kind.contains_key("Projection"),
            CTX,
            "unexpected place",
        )?;
        let proj = kind["Projection"].as_array().ok_or("bad projection")?;
        let (base, projector) = (&proj[0], &proj[1]);
        let (owner, origin) = self.place(base, values, branch)?;
        if *projector == "Deref" {
            require(
                owner == ref_ty(actual.clone(), "Shared") || owner == ref_ty(actual.clone(), "Mut"),
                CTX,
                "unexpected dereference type",
            )?;
            return Ok((actual, origin));
        }
        let field_arr = projector
            .as_object()
            .filter(|m| m.len() == 1)
            .and_then(|m| m.get("Field"))
            .and_then(Value::as_array)
            .ok_or_else(|| format!("{CTX}: unexpected projection"))?;
        let adt_pair = field_arr[0]["Adt"].as_array().ok_or("bad field adt")?;
        let adt_index = adt_pair[0].as_u64().ok_or("bad adt idx")?;
        let variant = adt_pair[1].as_u64().map(|v| v as usize);
        let field_idx = field_arr[1].as_u64().ok_or("bad field idx")? as usize;
        require(
            owner["Untagged"]["Adt"]["id"] == json!({"Adt": adt_index}),
            CTX,
            "unexpected field owner",
        )?;
        let (variant_name, fields) = self.capture.fields(&owner, variant)?;
        let field = &fields[field_idx];
        require(
            actual == self.capture.field_type(&owner, field)?,
            CTX,
            "unexpected field type",
        )?;
        if let Some(v) = variant {
            require(
                branch.is_some_and(|(bo, bv)| *bo == origin && bv == v) && field_idx == 0,
                CTX,
                "unexpected variant projection",
            )?;
            Ok((
                actual,
                Origin::VariantField(Box::new(origin), variant_name.unwrap_or_default()),
            ))
        } else {
            let fname = field["name"].as_str().unwrap_or_default().to_owned();
            match origin {
                Origin::Argument(i, mut fs) => {
                    fs.push(fname);
                    Ok((actual, Origin::Argument(i, fs)))
                }
                _ => Err(format!("{CTX}: unexpected struct field projection origin")),
            }
        }
    }

    fn operand(
        &self,
        operand: &Value,
        values: &BTreeMap<usize, Origin>,
        branch: Option<(&Origin, usize)>,
    ) -> Result<(Value, Origin), String> {
        let map = operand.as_object().ok_or("bad operand")?;
        require(
            map.len() == 1 && (map.contains_key("Copy") || map.contains_key("Move")),
            CTX,
            "expected a copied or moved place",
        )?;
        self.place(map.values().next().unwrap(), values, branch)
    }

    fn read(
        &self,
        expression: &Value,
        output: &Value,
        values: &BTreeMap<usize, Origin>,
        branch: Option<(&Origin, usize)>,
    ) -> Result<Origin, String> {
        let map = expression.as_object().ok_or("bad expression")?;
        if map.len() == 1 && map.contains_key("Use") {
            let arr = map["Use"].as_array().ok_or("bad Use")?;
            let (ty, origin) = self.operand(&arr[0], values, branch)?;
            require(arr[1] == "Yes" && ty == *output, CTX, "unexpected forwarded assignment")?;
            return Ok(origin);
        }
        if map.len() == 1 && map.contains_key("Ref") {
            let borrow = &map["Ref"];
            let place = &borrow["place"];
            let (ty, origin) = self.place(place, values, branch)?;
            let mode = borrow["kind"].as_str().unwrap_or("");
            require(
                mode == "Shared" || (matches!(mode, "Mut" | "TwoPhaseMut") && ty == self.heap),
                CTX,
                "unexpected borrow",
            )?;
            let expected_ref = ref_ty(ty.clone(), if mode == "Shared" { "Shared" } else { "Mut" });
            require(*output == expected_ref, CTX, "unexpected borrow type")?;
            let metadata = if ty["Untagged"].get("Slice").is_some() {
                let proj = place["kind"]["Projection"].as_array().ok_or("bad slice ref")?;
                require(proj[1] == "Deref", CTX, "unexpected slice reborrow")?;
                json!({"Copy": {"kind": {"Projection": [proj[0].clone(), "PtrMetadata"]}, "ty": usize_ty()}})
            } else {
                no_metadata()
            };
            require(
                without_regions(&borrow["ptr_metadata"]) == without_regions(&metadata),
                CTX,
                "slice or thin reference metadata differs",
            )?;
            return Ok(origin);
        }
        require(
            map.len() == 1 && map.contains_key("Aggregate"),
            CTX,
            "unexpected forwarding expression",
        )?;
        let agg_arr = map["Aggregate"].as_array().ok_or("bad Aggregate")?;
        let agg = agg_arr[0].as_object().ok_or("bad aggregate kind")?;
        let children = agg_arr[1].as_array().ok_or("bad aggregate children")?;
        if agg.len() == 1 && agg.contains_key("Array") {
            let empty_arr = self
                .empty_array
                .as_ref()
                .ok_or_else(|| format!("{CTX}: unexpected array aggregate"))?;
            require(
                output == empty_arr
                    && agg["Array"] == empty_arr["Untagged"]["Array"]
                    && children.is_empty(),
                CTX,
                "expected the empty block array",
            )?;
            return Ok(Origin::EmptyBlocks);
        }
        require(
            agg.len() == 1 && agg.contains_key("Adt"),
            CTX,
            "unexpected aggregate",
        )?;
        let adt_arr = agg["Adt"].as_array().ok_or("bad Adt agg")?;
        let (instance, variant, union_field) = (&adt_arr[0], &adt_arr[1], &adt_arr[2]);
        require(
            union_field.is_null() && without_regions(instance) == output["Untagged"]["Adt"],
            CTX,
            "unexpected aggregate type",
        )?;
        if *output == self.heap || *output == unit_ty() {
            require(
                variant.is_null() && children.is_empty(),
                CTX,
                "expected an empty Heap or unit",
            )?;
            return Ok(if *output == self.heap {
                Origin::Heap
            } else {
                Origin::Unit
            });
        }
        let v_idx = variant
            .as_u64()
            .filter(|_| branch.is_some())
            .ok_or_else(|| format!("{CTX}: unexpected constructed value"))? as usize;
        let (variant_name, fields) = self.capture.fields(output, Some(v_idx))?;
        let mut member_tys = Vec::with_capacity(children.len());
        let mut member_origins = Vec::with_capacity(children.len());
        for child in children {
            let (ty, orig) = self.operand(child, values, branch)?;
            member_tys.push(ty);
            member_origins.push(orig);
        }
        let expected_tys: Vec<Value> = fields
            .iter()
            .map(|f| self.capture.field_type(output, f))
            .collect::<Result<_, _>>()?;
        require(member_tys == expected_tys, CTX, "unexpected variant members")?;
        Ok(Origin::Variant(
            output.clone(),
            variant_name.unwrap_or_default(),
            member_origins,
        ))
    }

    fn run(
        &self,
        instructions: &[&Value],
        calls: &[ExpectedCall],
        expected: &Origin,
        branch: Option<(&Origin, usize)>,
    ) -> Result<(), String> {
        let mut values: BTreeMap<usize, Origin> = (1..=self.inputs.len())
            .map(|i| (i, Origin::Argument(i, vec![])))
            .collect();
        let mut called = 0usize;
        require(
            !instructions.is_empty() && *instructions[instructions.len() - 1] == "Return",
            CTX,
            "expected one final return",
        )?;
        for &stmt in &instructions[..instructions.len() - 1] {
            let map = stmt
                .as_object()
                .ok_or_else(|| format!("{CTX}: unexpected forwarding control flow"))?;
            let (dest, origin) = if map.len() == 1 && map.contains_key("Assign") {
                let arr = map["Assign"].as_array().ok_or("bad Assign")?;
                let origin = self.read(&arr[1], &without_regions(&arr[0]["ty"]), &values, branch)?;
                (&arr[0], origin)
            } else if map.len() == 1 && map.contains_key("Call") {
                require(called < calls.len(), CTX, "unexpected extra call")?;
                let wanted = &calls[called];
                let call_obj = &map["Call"];
                let app = &call_obj["call"];
                let dest = &app["dest"];
                let actual: Vec<(Value, Origin)> = app["args"]
                    .as_array()
                    .ok_or("missing args")?
                    .iter()
                    .map(|a| self.operand(a, &values, branch))
                    .collect::<Result<_, _>>()?;
                require(
                    without_regions(&app["func"]) == wanted.pointer
                        && actual == wanted.arguments
                        && without_regions(&dest["ty"]) == wanted.output,
                    CTX,
                    format!("unexpected wiring at call {}", called + 1),
                )?;
                let unwinds = self.instructions(&call_obj["on_unwind"])?;
                require(
                    unwinds.len() == 1 && *unwinds[0] == wanted.unwind,
                    CTX,
                    "unexpected call unwind path",
                )?;
                let origin = Origin::Returned(called);
                called += 1;
                (dest, origin)
            } else {
                return Err(format!(
                    "{CTX}: unexpected forwarding instruction {:?}",
                    map.keys().collect::<Vec<_>>()
                ));
            };
            let dest_kind = dest["kind"].as_object().ok_or("bad dest kind")?;
            require(
                dest_kind.len() == 1 && dest_kind.contains_key("Local"),
                CTX,
                "expected assignment to a local",
            )?;
            let index = dest_kind["Local"].as_u64().ok_or("bad dest local")? as usize;
            require(
                !values.contains_key(&index) && without_regions(&dest["ty"]) == self.types[index],
                CTX,
                "unexpected forwarding write",
            )?;
            values.insert(index, origin);
        }
        require(
            called == calls.len() && values.get(&0) == Some(expected),
            CTX,
            "unexpected returned value or call sequence",
        )
    }

    fn check(&self, calls: &[ExpectedCall], expected: &Origin) -> Result<(), String> {
        let instrs = self.instructions(&self.body["body"])?;
        self.run(&instrs, calls, expected, None)
    }

    fn check_wrapper(
        &self,
        inner_result: &Value,
        outer_result: &Value,
        outer_error: &Value,
    ) -> Result<(), String> {
        let instrs = self.instructions(&self.body["body"])?;
        let switch = instrs
            .first()
            .and_then(|s| s.as_object())
            .filter(|m| m.len() == 1)
            .and_then(|m| m.get("Switch"))
            .ok_or_else(|| format!("{CTX}: expected a result match"))?;
        let match_arr = switch["Match"].as_array().ok_or("bad Match")?;
        let (place, arms, otherwise) = (&match_arr[0], match_arr[1].as_array().ok_or("bad arms")?, &match_arr[2]);
        let ok = self.capture.variant(inner_result, "Ok")?;
        let err = self.capture.variant(inner_result, "Err")?;
        let arm_variants: Vec<&Value> = arms.iter().map(|a| &a[0]).collect();
        require(
            place["kind"] == json!({"Local": 1})
                && without_regions(&place["ty"]) == *inner_result
                && arm_variants == [&json!([ok]), &json!([err])]
                && otherwise.is_null(),
            CTX,
            "expected an exhaustive match on the forwarded result",
        )?;
        require(
            self.instructions(&arms[0][1])?.is_empty(),
            CTX,
            "unexpected success branch",
        )?;
        let arg1 = arg_origin(1, &[]);
        self.run(
            &instrs[1..],
            &[],
            &Origin::Variant(outer_result.clone(), "Ok".into(), vec![Origin::Unit]),
            Some((&arg1, ok)),
        )?;
        let source_error = Origin::VariantField(Box::new(arg1.clone()), "Err".into());
        let public_error = Origin::Variant(outer_error.clone(), "Patches".into(), vec![source_error]);
        let failure = self.instructions(&arms[1][1])?;
        self.run(
            &failure,
            &[],
            &Origin::Variant(outer_result.clone(), "Err".into(), vec![public_error]),
            Some((&arg1, err)),
        )
    }
}

fn reservation_steps(body: &Forwarding<'_>, block: &Value) -> Result<Vec<Value>, String> {
    let mut steps = Vec::new();
    for step in body.instructions(block)? {
        let mut owned = step.clone();
        if let Some(m) = step.as_object()
            && m.len() == 1
        {
            if let Some(tag) = m.keys().next().filter(|k| matches!(k.as_str(), "Call" | "Drop")) {
                let mut inner = m[tag].clone();
                let unw = reservation_steps(body, &m[tag]["on_unwind"])?;
                inner["on_unwind"] = Value::Array(unw);
                owned = json!({ tag: inner });
            } else if m.contains_key("Switch") {
                let match_arr = m["Switch"]["Match"].as_array().ok_or("bad switch")?;
                require(match_arr[2].is_null(), CTX, "unexpected reservation fallback")?;
                let mut branches = Vec::new();
                for arm in match_arr[1].as_array().ok_or("bad arms")? {
                    branches.push(json!([arm[0].clone(), reservation_steps(body, &arm[1])?]));
                }
                owned = json!({"Switch": {"Match": [match_arr[0].clone(), branches, null]}});
            }
        }
        steps.push(without_regions(&owned));
    }
    Ok(steps)
}

fn check_native_reserve(
    capture: &Capture<'_>,
    heap: &Value,
    heap_reserve: &Value,
) -> Result<(), String> {
    let matrix_reserve = capture.function(&join_path(PATCH, &["matrix", "reserve"]), None, false)?;
    let element = type_var(0);
    let vector = capture.nominal_type(VEC, vec![element.clone()])?;
    let global_allocator = capture.nominal_type(&["alloc", "alloc", "Global"], vec![])?;
    let std_result = &["core", "result", "Result"];
    let reserve_error = capture.nominal_type(&["alloc", "collections", "TryReserveError"], vec![])?;
    let table_error = capture.nominal_type(&join_path(PATCH, &["matrix", "TableError"]), vec![])?;
    let status = capture.nominal_type(std_result, vec![unit_ty(), reserve_error])?;
    let matrix_result = capture.nominal_type(std_result, vec![vector.clone(), table_error.clone()])?;
    let heap_result = capture.nominal_type(std_result, vec![vector.clone(), unit_ty()])?;
    let vector_owner = capture.nominal_type(
        VEC,
        vec![json!({"Untagged": {"TypeVar": {"Bound": [0, 0]}}})],
    )?;
    let vec_new = capture.function(&["alloc", "vec", "new"], Some(&vector_owner), true)?;
    let vec_reserve = capture.function(&["alloc", "vec", "try_reserve_exact"], Some(&vector_owner), true)?;
    check_sig(vec_new, &[], &vector, false)?;
    check_sig(vec_reserve, &[ref_ty(vector.clone(), "Mut"), usize_ty()], &status, false)?;

    let destruct = &["core", "marker", "Destruct"];
    let vector_drop = capture.trait_method(
        capture.trait_impl(VEC, destruct, vec![vector.clone()])?,
        "drop_glue",
    )?;
    let generic_result = capture.nominal_type(std_result, vec![type_var(0), type_var(1)])?;
    let result_drop = capture.trait_method(
        capture.trait_impl(std_result, destruct, vec![generic_result.clone()])?,
        "drop_glue",
    )?;
    check_sig(vector_drop, &[ref_ty(vector.clone(), "Mut")], &unit_ty(), true)?;
    check_sig(result_drop, &[ref_ty(generic_result, "Mut")], &unit_ty(), true)?;
    require(
        vector_drop["body"] == "Opaque" && result_drop["body"] == "Opaque",
        CTX,
        "unexpected std drop glue",
    )?;

    let place = |index: usize, ty: &Value| json!({"kind": {"Local": index}, "ty": ty});
    let transfer = |dest: &Value, src: &Value, mode: &str| {
        json!({"Assign": [dest, {"Use": [{mode: src}, "Yes"]}]})
    };
    let construct = |dest: &Value, fields: &[Value], variant: Option<&str>| -> Result<Value, String> {
        let dest_ty = &dest["ty"];
        let v_idx = match variant {
            None => Value::Null,
            Some(name) => json!(capture.variant(dest_ty, name)?),
        };
        let agg = json!({"Adt": [dest_ty["Untagged"]["Adt"], v_idx, null]});
        let ops: Vec<Value> = fields.iter().map(|f| json!({"Move": f})).collect();
        Ok(json!({"Assign": [dest, {"Aggregate": [agg, ops]}]}))
    };
    let call_node = |callee: &Value, type_args: Vec<Value>, dest: &Value, args: &[Value], unwind: Vec<Value>| {
        let ops: Vec<Value> = args.iter().map(|a| json!({"Move": a})).collect();
        json!({"Call": {
            "call": {"func": regular(callee, type_args, vec![]), "dest": dest, "args": ops},
            "on_unwind": unwind,
        }})
    };
    let drop_node = |val: &Value, ptr: &Value, unwind: Vec<Value>| {
        json!({"Drop": {"place": val, "fn_ptr": ptr["Regular"], "kind": "Conditional", "on_unwind": unwind}})
    };
    let match_result = |scrut: &Value, ok_b: Vec<Value>, err_b: Vec<Value>| -> Result<Value, String> {
        let ok = capture.variant(&scrut["ty"], "Ok")?;
        let err = capture.variant(&scrut["ty"], "Err")?;
        Ok(json!({"Switch": {"Match": [scrut, [[[ok], ok_b], [[err], err_b]], null]}}))
    };

    let vector_drop_ptr = regular(vector_drop, vec![element.clone(), global_allocator.clone()], vec![]);
    let result_drop_ptr = regular(result_drop, vec![vector.clone(), table_error.clone()], vec![]);
    let terminate = vec![json!({"Abort": "UnwindTerminate"})];

    // matrix::reserve
    let matrix_return = place(0, &matrix_result);
    let size = place(1, &usize_ty());
    let fresh = place(2, &vector);
    let reserve_status = place(3, &status);
    let fresh_borrow = place(4, &ref_ty(vector.clone(), "Mut"));
    let requested = place(5, &usize_ty());
    let reserved = place(6, &vector);
    let allocation_error = place(7, &table_error);
    let release_fresh = drop_node(&fresh, &vector_drop_ptr, vec![json!("UnwindResume")]);
    let unwind_fresh = vec![drop_node(&fresh, &vector_drop_ptr, terminate.clone()), json!("UnwindResume")];
    let expected_matrix = vec![
        call_node(vec_new, vec![element.clone()], &fresh, &[], vec![json!("UnwindResume")]),
        json!({"Borrowck": {"FakeRead": fresh}}),
        json!({"Assign": [fresh_borrow, {"Ref": {"place": fresh, "kind": "TwoPhaseMut", "ptr_metadata": no_metadata()}}]}),
        transfer(&requested, &size, "Copy"),
        call_node(
            vec_reserve,
            vec![element.clone(), global_allocator],
            &reserve_status,
            &[fresh_borrow, requested],
            unwind_fresh.clone(),
        ),
        match_result(
            &reserve_status,
            vec![
                transfer(&reserved, &fresh, "Move"),
                construct(&matrix_return, std::slice::from_ref(&reserved), Some("Ok"))?,
                drop_node(&reserved, &vector_drop_ptr, unwind_fresh),
            ],
            vec![
                construct(&allocation_error, &[], Some("Allocation"))?,
                construct(&matrix_return, &[allocation_error], Some("Err"))?,
            ],
        )?,
        release_fresh,
        json!("Return"),
    ];
    let body = Forwarding::new(
        capture,
        matrix_reserve,
        vec![usize_ty()],
        matrix_result.clone(),
        heap.clone(),
        None,
    )?;
    require(
        reservation_steps(&body, &body.body["body"])? == expected_matrix,
        CTX,
        "unexpected native matrix::reserve body",
    )?;

    // Heap::reserve
    let heap_return = place(0, &heap_result);
    let capacity = place(2, &usize_ty());
    let matrix_status = place(3, &matrix_result);
    let requested = place(4, &usize_ty());
    let values = place(5, &vector);
    let success_vec = place(6, &vector);
    let failure_unit = place(7, &unit_ty());
    let ok_variant = capture.variant(&matrix_result, "Ok")?;
    let result_id = matrix_result["Untagged"]["Adt"]["id"]["Adt"].clone();
    let payload = json!({
        "kind": {"Projection": [matrix_status, {"Field": [{"Adt": [result_id, ok_variant]}, 0]}]},
        "ty": vector,
    });
    let release_status = drop_node(&matrix_status, &result_drop_ptr, vec![json!("UnwindResume")]);
    let unwind_status = vec![
        drop_node(&matrix_status, &result_drop_ptr, terminate.clone()),
        json!("UnwindResume"),
    ];
    let mut unwind_values = vec![drop_node(&values, &vector_drop_ptr, terminate)];
    unwind_values.extend(unwind_status.iter().cloned());
    let expected_heap = vec![
        transfer(&requested, &capacity, "Copy"),
        call_node(
            matrix_reserve,
            vec![element],
            &matrix_status,
            &[requested],
            vec![json!("UnwindResume")],
        ),
        match_result(
            &matrix_status,
            vec![
                transfer(&values, &payload, "Move"),
                transfer(&success_vec, &values, "Move"),
                construct(&heap_return, std::slice::from_ref(&success_vec), Some("Ok"))?,
                drop_node(&success_vec, &vector_drop_ptr, unwind_values),
                drop_node(&values, &vector_drop_ptr, unwind_status),
            ],
            vec![
                construct(&failure_unit, &[], None)?,
                construct(&heap_return, &[failure_unit], Some("Err"))?,
            ],
        )?,
        release_status,
        json!("Return"),
    ];
    let body = Forwarding::new(
        capture,
        heap_reserve,
        vec![ref_ty(heap.clone(), "Mut"), usize_ty()],
        heap_result,
        heap.clone(),
        None,
    )?;
    require(
        reservation_steps(&body, &body.body["body"])? == expected_heap,
        CTX,
        "unexpected native Heap::reserve body",
    )
}

pub(crate) fn validate_whitney_wiring(raw: &Value) -> Result<(), String> {
    let _ = concat_path;
    let capture = Capture::new(raw)?;
    let heap = capture.nominal_type(&join_path(WITNESS, &["Heap"]), vec![])?;
    let block = capture.nominal_type(&join_path(PATCH, &["Block"]), vec![])?;
    let empty_array = json!({"Untagged": {"Array": [block, zero_const()]}});
    let charts = ref_ty(slice_ty(block.clone()), "Shared");
    let vec_block = capture.nominal_type(VEC, vec![block.clone()])?;
    let topology = capture.nominal_type(&join_path(CHAIN, &["Topology"]), vec![])?;
    let receipt = capture.nominal_type(&join_path(FROZEN, &["FrozenWorkReceipt"]), vec![])?;
    let moments = capture.nominal_type(&join_path(FROZEN, &["FrozenWorkCoordinates"]), vec![])?;
    let budget = capture.nominal_type(&["max", "curl_budget", "SquaredCurlBudget"], vec![])?;
    let word = capture.nominal_type(&["max", "ellipsoid_curl", "RationalValue"], vec![])?;
    let words = ref_ty(slice_ty(word), "Shared");
    let rows = ref_ty(slice_ty(words.clone()), "Shared");
    let chain_error = capture.nominal_type(
        &join_path(CHAIN, &["error", "WhitneyPatchChainError"]),
        vec![],
    )?;

    let mk_result = |err: Value| capture.nominal_type(&["core", "result", "Result"], vec![unit_ty(), err]);
    let inner_result = mk_result(chain_error)?;

    let heap_impl = capture.trait_impl(WITNESS, &join_path(WITNESS, &["Reserve"]), vec![heap.clone()])?;
    let row_impl = capture.trait_impl(WITNESS, &join_path(WITNESS, &["WordRow"]), vec![words.clone()])?;
    let heap_reserve = capture.trait_method(heap_impl, "reserve")?;
    check_native_reserve(&capture, &heap, heap_reserve)?;
    capture.trait_method(row_impl, "words")?;
    let proofs = vec![trait_proof(heap_impl), trait_proof(row_impl)];

    let element = type_var(0);
    let vec_elem = capture.nominal_type(VEC, vec![element.clone()])?;
    let deref_impl = capture.trait_impl(
        &["alloc", "vec"],
        &["core", "ops", "deref", "Deref"],
        vec![vec_elem.clone(), slice_ty(element.clone())],
    )?;
    let deref = capture.trait_method(deref_impl, "deref")?;
    check_sig(
        deref,
        &[ref_ty(vec_elem, "Shared")],
        &ref_ty(slice_ty(element), "Shared"),
        false,
    )?;
    let deref_ptr = regular(
        deref,
        vec![block.clone(), capture.nominal_type(&["alloc", "alloc", "Global"], vec![])?],
        vec![],
    );
    let empty_ptr = json!({
        "Regular": {
            "kind": {"Fun": {"Builtin": "ArrayToSliceShared"}},
            "generics": generics(vec![block], vec![zero_const()], vec![]),
        }
    });

    let access = capture.function(&join_path(FROZEN, &["moments"]), Some(&receipt), false)?;
    Forwarding::new(
        &capture,
        access,
        vec![ref_ty(receipt.clone(), "Shared")],
        moments.clone(),
        heap.clone(),
        Some(empty_array.clone()),
    )?
    .check(&[], &arg_origin(1, &["moments"]))
    .map_err(|e| format!("FrozenWorkReceipt::moments: {e}"))?;

    let mut checked_methods: BTreeSet<u64> = BTreeSet::new();
    for adjoint in [false, true] {
        let action = if adjoint { "adjoint" } else { "primal" };
        let witness = capture.function(&join_path(WITNESS, &[action]), None, true)?;
        let mut w_inputs = vec![
            ref_ty(type_var(0), "Mut"),
            ref_ty(topology.clone(), "Shared"),
            charts.clone(),
            moments.clone(),
            budget.clone(),
            ref_ty(slice_ty(type_var(1)), "Shared"),
        ];
        if adjoint {
            w_inputs.push(words.clone());
            w_inputs.push(ref_ty(slice_ty(type_var(1)), "Shared"));
        }
        check_sig(witness, &w_inputs, &inner_result, false)?;
        let witness_ptr = regular(witness, vec![heap.clone(), words.clone()], proofs.clone());
        let inner_data: Vec<Value> = if adjoint {
            vec![rows.clone(), words.clone(), rows.clone()]
        } else {
            vec![rows.clone()]
        };
        let public_method = format!("check_{action}");

        for (reduced, owner_name, storage_field) in [
            (false, "SeamSystem", "seams"),
            (true, "SeamCharts", "charts"),
        ] {
            let owner = capture.nominal_type(&join_path(CHAIN, &[owner_name]), vec![])?;
            let inner = capture.function(
                &join_path(CHAIN, &[public_method.as_str()]),
                Some(&owner),
                false,
            )?;
            checked_methods.insert(inner["def_id"].as_u64().unwrap());
            let chart_input = if reduced {
                ExpectedCall::new(
                    deref_ptr.clone(),
                    vec![(ref_ty(vec_block.clone(), "Shared"), arg_origin(1, &["reduced"]))],
                    charts.clone(),
                )
            } else {
                ExpectedCall::new(
                    empty_ptr.clone(),
                    vec![(ref_ty(empty_array.clone(), "Shared"), Origin::EmptyBlocks)],
                    charts.clone(),
                )
                .with_unwind(json!({"Abort": "UndefinedBehavior"}))
            };
            let receipt_fields: &[&str] = if reduced { &["system", "receipt"] } else { &["receipt"] };
            let topo_fields: &[&str] = if reduced { &["system", "topology"] } else { &["topology"] };
            let receipt_input = ExpectedCall::new(
                regular(access, vec![], vec![]),
                vec![(ref_ty(receipt.clone(), "Shared"), arg_origin(1, receipt_fields))],
                moments.clone(),
            );
            let mut verify_args = vec![
                (ref_ty(heap.clone(), "Mut"), Origin::Heap),
                (ref_ty(topology.clone(), "Shared"), arg_origin(1, topo_fields)),
                (charts.clone(), Origin::Returned(0)),
                (moments.clone(), Origin::Returned(1)),
                (budget.clone(), arg_origin(2, &[])),
            ];
            for (idx, arg_ty) in inner_data.iter().enumerate() {
                verify_args.push((arg_ty.clone(), arg_origin(idx + 3, &[])));
            }
            let verify = ExpectedCall::new(witness_ptr.clone(), verify_args, inner_result.clone());
            let mut inner_inputs = vec![ref_ty(owner.clone(), "Shared"), budget.clone()];
            inner_inputs.extend(inner_data.iter().cloned());
            Forwarding::new(
                &capture,
                inner,
                inner_inputs,
                inner_result.clone(),
                heap.clone(),
                Some(empty_array.clone()),
            )?
            .check(&[chart_input, receipt_input, verify], &Origin::Returned(2))
            .map_err(|e| format!("{owner_name}::{public_method}: {e}"))?;

            for (family, label) in [("chain", "Chain"), ("tree", "Tree"), ("graph", "Graph")] {
                let module = join_path(PATCH, &[family]);
                let public_type = format!(
                    "WhitneyPatch{label}{}",
                    if reduced { "Charts" } else { "CurlSystem" }
                );
                let public = capture.nominal_type(&join_path(&module, &[public_type.as_str()]), vec![])?;
                let method = capture.function(
                    &join_path(&module, &[public_method.as_str()]),
                    Some(&public),
                    false,
                )?;
                checked_methods.insert(method["def_id"].as_u64().unwrap());

                let mut call_args = vec![
                    (ref_ty(owner.clone(), "Shared"), arg_origin(1, &[storage_field])),
                    (budget.clone(), arg_origin(2, &[])),
                ];
                let data = if adjoint {
                    let adj_name = format!("WhitneyPatch{label}Adjoint");
                    let adj_ty = capture.nominal_type(&join_path(&module, &[adj_name.as_str()]), vec![])?;
                    for (arg_ty, field) in inner_data
                        .iter()
                        .zip(["field", "work_multipliers", "reactions"])
                    {
                        call_args.push((arg_ty.clone(), arg_origin(3, &[field])));
                    }
                    adj_ty
                } else {
                    call_args.push((rows.clone(), arg_origin(3, &[])));
                    rows.clone()
                };
                let mut calls = vec![ExpectedCall::new(
                    regular(inner, vec![], vec![]),
                    call_args,
                    inner_result.clone(),
                )];
                let output = if family != "chain" {
                    let err_name = format!("WhitneyPatch{label}Error");
                    let err_ty = capture.nominal_type(&join_path(&module, &[err_name.as_str()]), vec![])?;
                    let out_ty = mk_result(err_ty.clone())?;
                    let mapper = capture.function(&join_path(&module, &["witness_result"]), None, false)?;
                    calls.push(ExpectedCall::new(
                        regular(mapper, vec![], vec![]),
                        vec![(inner_result.clone(), Origin::Returned(0))],
                        out_ty.clone(),
                    ));
                    if !adjoint && !reduced {
                        Forwarding::new(
                            &capture,
                            mapper,
                            vec![inner_result.clone()],
                            out_ty.clone(),
                            heap.clone(),
                            Some(empty_array.clone()),
                        )?
                        .check_wrapper(&inner_result, &out_ty, &err_ty)
                        .map_err(|e| format!("{public_type}::{public_method}: {e}"))?;
                    }
                    out_ty
                } else {
                    inner_result.clone()
                };
                let last_ret = Origin::Returned(calls.len() - 1);
                Forwarding::new(
                    &capture,
                    method,
                    vec![ref_ty(public, "Shared"), budget.clone(), data],
                    output,
                    heap.clone(),
                    Some(empty_array.clone()),
                )?
                .check(&calls, &last_ret)
                .map_err(|e| format!("{public_type}::{public_method}: {e}"))?;
            }
        }
    }

    let modules = [
        named(&["max", "patch_curl", "chain"]),
        named(&["max", "patch_curl", "tree"]),
        named(&["max", "patch_curl", "graph"]),
    ];
    let primal_suf = named(&["check_primal"]);
    let adjoint_suf = named(&["check_adjoint"]);
    let mut captured_methods: BTreeSet<u64> = BTreeSet::new();
    for decl in capture.ir["fun_decls"].as_array().ok_or("missing fun_decls")? {
        if decl.is_null() {
            continue;
        }
        let Some(p) = decl["item_meta"]["name"].as_array() else {
            continue;
        };
        if p.len() >= 4
            && modules.iter().any(|m| p[..3] == m[..])
            && (p[p.len() - 1..] == primal_suf[..] || p[p.len() - 1..] == adjoint_suf[..])
        {
            captured_methods.insert(decl["def_id"].as_u64().unwrap());
        }
    }
    require(
        captured_methods == checked_methods,
        CTX,
        "unexpected additional witness forwarding method",
    )
}
