//! Typed Rust identity checker for heat-family Charon captures.
//!
//! Replaces `heat-charon-identity.py`: forgets lifetime names while verifying
//! owners, mutability, type arguments, trait implementations, and exact call
//! counts before any handwritten Lean semantics are bound.

use std::collections::BTreeMap;

use serde_json::Value;

use crate::llbc::{decl_ident_path, named, require};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum TypeShape {
    Adt(String, Vec<TypeShape>),
    Tuple(Vec<TypeShape>),
    Ref(String, Box<TypeShape>),
    Slice(Box<TypeShape>),
    Array(Box<TypeShape>, usize),
    TypeVar(String, Vec<u64>),
    Literal(String),
}

impl TypeShape {
    pub(crate) fn adt(name: &str, args: Vec<TypeShape>) -> Self {
        Self::Adt(name.to_owned(), args)
    }

    pub(crate) fn nominal(name: &str) -> Self {
        Self::Adt(name.to_owned(), Vec::new())
    }

    pub(crate) fn option(inner: TypeShape) -> Self {
        Self::adt("core::option::Option", vec![inner])
    }

    pub(crate) fn result(ok: TypeShape, err: TypeShape) -> Self {
        Self::adt("core::result::Result", vec![ok, err])
    }

    pub(crate) fn shared(inner: TypeShape) -> Self {
        Self::Ref("Shared".to_owned(), Box::new(inner))
    }

    pub(crate) fn mut_ref(inner: TypeShape) -> Self {
        Self::Ref("Mut".to_owned(), Box::new(inner))
    }

    pub(crate) fn slice(inner: TypeShape) -> Self {
        Self::Slice(Box::new(inner))
    }

    pub(crate) fn array(inner: TypeShape, len: usize) -> Self {
        Self::Array(Box::new(inner), len)
    }

    pub(crate) fn tuple(items: Vec<TypeShape>) -> Self {
        Self::Tuple(items)
    }

    pub(crate) fn lit(name: &str) -> Self {
        Self::Literal(name.to_owned())
    }

    pub(crate) fn free(idx: u64) -> Self {
        Self::TypeVar("Free".to_owned(), vec![idx])
    }

    pub(crate) fn bound(a: u64, b: u64) -> Self {
        Self::TypeVar("Bound".to_owned(), vec![a, b])
    }
}

pub(crate) struct HeatCapture<'a> {
    ir: &'a Value,
    calls: BTreeMap<usize, usize>,
}

impl<'a> HeatCapture<'a> {
    pub(crate) fn new(ir: &'a Value) -> Self {
        let mut calls = BTreeMap::new();
        if let Some(funs) = ir["fun_decls"].as_array() {
            for decl in funs.iter().filter(|d| !d.is_null()) {
                collect_calls(&decl["body"], &mut calls);
            }
        }
        Self { ir, calls }
    }

    pub(crate) fn nominal(&self, table: &str, ident: usize) -> Result<String, String> {
        let ctx = "heat capture identity";
        let parts = self.ir[table][ident]["item_meta"]["name"]
            .as_array()
            .ok_or_else(|| format!("{ctx}: missing name for {table}[{ident}]"))?;
        let names = decl_ident_path(&self.ir[table][ident]);
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        require(
            *parts == named(&refs),
            ctx,
            format!("unexpected nominal identity {parts:?}"),
        )?;
        Ok(names.join("::"))
    }

    pub(crate) fn type_shape(&self, ty: &Value) -> Result<TypeShape, String> {
        let ctx = "heat capture identity";
        let raw = ty
            .get("Untagged")
            .and_then(Value::as_object)
            .ok_or_else(|| format!("{ctx}: expected Untagged type"))?;
        if let Some(data) = raw.get("Adt") {
            let args = &data["generics"];
            require(
                args["const_generics"].as_array().is_some_and(Vec::is_empty)
                    && args["trait_refs"].as_array().is_some_and(Vec::is_empty),
                ctx,
                "unexpected ADT arguments",
            )?;
            let mut types = Vec::new();
            for arg in args["types"].as_array().unwrap() {
                types.push(self.type_shape(arg)?);
            }
            if data["id"] == "Tuple" {
                return Ok(TypeShape::Tuple(types));
            }
            let id = data["id"]["Adt"]
                .as_u64()
                .ok_or_else(|| format!("{ctx}: missing Adt id"))? as usize;
            return Ok(TypeShape::Adt(self.nominal("type_decls", id)?, types));
        }
        if let Some(arr) = raw.get("Ref").and_then(Value::as_array) {
            let inner = self.type_shape(&arr[1])?;
            let mutability = arr[2].as_str().unwrap_or("").to_owned();
            return Ok(TypeShape::Ref(mutability, Box::new(inner)));
        }
        if let Some(inner) = raw.get("Slice") {
            return Ok(TypeShape::Slice(Box::new(self.type_shape(inner)?)));
        }
        if let Some(arr) = raw.get("Array").and_then(Value::as_array) {
            let inner = self.type_shape(&arr[0])?;
            let unsigned = arr[1]["kind"]["Literal"]["Scalar"]["Unsigned"]
                .as_array()
                .ok_or_else(|| format!("{ctx}: unexpected array length"))?;
            require(unsigned[0] == "Usize", ctx, "unexpected array length type")?;
            let len: usize = unsigned[1]
                .as_str()
                .and_then(|s| s.parse().ok())
                .ok_or_else(|| format!("{ctx}: invalid array length"))?;
            return Ok(TypeShape::Array(Box::new(inner), len));
        }
        if let Some(tv) = raw.get("TypeVar").and_then(Value::as_object) {
            let (k, v) = tv.iter().next().unwrap();
            let nums = match v {
                Value::Array(a) => a.iter().filter_map(Value::as_u64).collect(),
                Value::Number(n) => vec![n.as_u64().unwrap_or(0)],
                _ => Vec::new(),
            };
            return Ok(TypeShape::TypeVar(k.clone(), nums));
        }
        let lit = raw
            .get("Literal")
            .ok_or_else(|| format!("{ctx}: unsupported type shape {raw:?}"))?;
        let name = match lit {
            Value::Object(m) => m
                .values()
                .next()
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned(),
            Value::String(s) => s.clone(),
            _ => String::new(),
        };
        Ok(TypeShape::Literal(name))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn function(
        &self,
        path: &str,
        inputs: &[TypeShape],
        output: &TypeShape,
        owner: Option<&TypeShape>,
        trait_spec: Option<(&str, &[TypeShape])>,
        body_kind: &str,
        expected_calls: Option<usize>,
    ) -> Result<usize, String> {
        let ctx = "heat capture identity";
        let parts: Vec<&str> = path.split("::").collect();
        let plain = named(&parts);
        let funs = self.ir["fun_decls"].as_array().ok_or("missing fun_decls")?;
        let matches: Vec<&Value> = funs
            .iter()
            .filter(|d| {
                !d.is_null() && {
                    let idents = decl_ident_path(d);
                    idents.len() == parts.len() && idents.iter().zip(&parts).all(|(a, b)| a == b)
                }
            })
            .collect();
        require(matches.len() == 1, ctx, format!("expected one declaration of {path}"))?;
        let decl = matches[0];
        let name = decl["item_meta"]["name"].as_array().unwrap();
        if owner.is_none() && trait_spec.is_none() {
            require(*name == plain, ctx, format!("expected free function {path}"))?;
        } else {
            require(
                name.len() >= 2
                    && name[..name.len() - 2] == plain[..plain.len() - 1]
                    && name[name.len() - 1] == plain[plain.len() - 1],
                ctx,
                format!("unexpected method path for {path}"),
            )?;
            let impl_part = &name[name.len() - 2]["Impl"];
            if let Some((trait_path, trait_args)) = trait_spec {
                let trait_id = impl_part["Trait"]
                    .as_u64()
                    .ok_or_else(|| format!("{ctx}: expected {trait_path} method {path}"))?
                    as usize;
                let info = &self.ir["trait_impls"][trait_id]["impl_trait"];
                let decl_id = info["id"].as_u64().unwrap() as usize;
                let mut got_args = Vec::new();
                for arg in info["generics"]["types"].as_array().unwrap() {
                    got_args.push(self.type_shape(arg)?);
                }
                require(
                    self.nominal("trait_decls", decl_id)? == trait_path && got_args == trait_args,
                    ctx,
                    format!("unexpected trait impl for {path}"),
                )?;
            } else if let Some(expected_owner) = owner {
                let inherent = &impl_part["Ty"];
                require(
                    inherent["kind"] == "InherentImplBlock"
                        && self.type_shape(&inherent["skip_binder"])? == *expected_owner,
                    ctx,
                    format!("unexpected inherent owner for {path}"),
                )?;
            }
        }
        let crate_name = self.ir["crate_name"].as_str().unwrap_or("");
        let body_ok = if body_kind == "Opaque" {
            decl["body"] == "Opaque"
        } else {
            decl["body"].get(body_kind).is_some()
        };
        require(
            decl["item_meta"]["is_local"] == (parts[0] == crate_name) && body_ok,
            ctx,
            format!("unexpected declaration body for {path}"),
        )?;

        let sig = &decl["signature"];
        let mut got_inputs = Vec::new();
        for arg in sig["inputs"].as_array().unwrap() {
            got_inputs.push(self.type_shape(arg)?);
        }
        let got_output = self.type_shape(&sig["output"])?;
        require(
            sig["is_unsafe"] == false
                && sig["abi"] == "Rust"
                && sig["is_variadic"] == false
                && got_inputs == inputs
                && got_output == *output,
            ctx,
            format!("unexpected signature for {path}"),
        )?;
        let def_id = decl["def_id"].as_u64().unwrap() as usize;
        if let Some(exp) = expected_calls {
            let got = self.calls.get(&def_id).copied().unwrap_or(0);
            require(got == exp, ctx, format!("unexpected call count ({got} != {exp}) for {path}"))?;
        }
        Ok(def_id)
    }
}

fn collect_calls(node: &Value, counts: &mut BTreeMap<usize, usize>) {
    match node {
        Value::Array(items) => {
            for item in items {
                collect_calls(item, counts);
            }
        }
        Value::Object(map) => {
            if let Some(call) = map.get("Call")
                && let Some(id) = call["call"]["func"]
                    .get("Regular")
                    .and_then(|r| r.get("kind"))
                    .and_then(|k| k.get("Fun"))
                    .and_then(|f| f.get("Regular"))
                    .and_then(Value::as_u64)
            {
                *counts.entry(id as usize).or_insert(0) += 1;
            }
            for v in map.values() {
                collect_calls(v, counts);
            }
        }
        _ => {}
    }
}
