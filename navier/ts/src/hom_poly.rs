//! Signed-magnitude Bernstein controls and fixed-width checks.

use navier_arith::hom_poly::{
    self as hom, DEG12_SLOTS, HOM_COEFF_SLOTS, HOM_POLY_ZERO, HomPoly, HomPolyResult, HomStatus,
    I256,
};
use neon::{prelude::*, types::JsBigInt};

use crate::{
    Boxed, Native,
    convert::{array, uint, unsigned128},
};

type Poly = Boxed<HomPoly>;

fn word(cx: &mut Cx, n: Handle<JsBigInt>) -> NeonResult<I256> {
    let mut limbs = [0; 4];
    let (sign, len) = n.read_digits_le(cx, &mut limbs);
    if len > limbs.len() {
        return cx.throw_range_error("coefficient magnitude exceeds 256 bits");
    }
    Ok(I256 {
        negative: sign == JsBigInt::NEGATIVE,
        limbs,
    })
}

fn magnitude(cx: &mut FunctionContext, i: usize) -> NeonResult<[u64; 4]> {
    let n = cx.argument(i)?;
    let value = word(cx, n)?;
    if value.negative {
        return cx.throw_range_error("expected unsigned 256-bit integer");
    }
    Ok(value.limbs)
}

fn controls(cx: &mut FunctionContext, cap: usize) -> NeonResult<Vec<I256>> {
    let input = cx.argument::<JsArray>(0)?;
    let len = array(cx, input, "controls", cap)?;
    (0..len as u32)
        .map(|i| {
            let n = input.prop(cx, i).get()?;
            word(cx, n)
        })
        .collect()
}

fn output<'a>(cx: &mut Cx<'a>, values: &[I256]) -> JsResult<'a, JsArray> {
    let out = JsArray::new(cx, values.len());
    for (i, v) in values.iter().enumerate() {
        let sign = if v.negative {
            JsBigInt::NEGATIVE
        } else {
            JsBigInt::POSITIVE
        };
        let n = JsBigInt::from_digits_le(cx, sign, &v.limbs);
        out.prop(cx, i as u32).set(n)?;
    }
    Ok(out)
}

fn status(s: HomStatus) -> &'static str {
    match s {
        HomStatus::Ok => "ok",
        HomStatus::InvalidDegree => "invalid_degree",
        HomStatus::InvalidWord => "invalid_word",
        HomStatus::InvalidScale => "invalid_scale",
        HomStatus::WidthLimit => "width_limit",
        HomStatus::SignFailed => "sign_failed",
        HomStatus::EqualityFailed => "equality_failed",
        HomStatus::BracketFailed => "bracket_failed",
    }
}

fn check(cx: &mut Cx, op: &str, s: HomStatus) -> NeonResult<()> {
    if s != HomStatus::Ok {
        return cx.throw_range_error(format!("{op} failed: {}", status(s)));
    }
    Ok(())
}

fn poly<'a>(cx: &mut Cx<'a>, op: &str, result: HomPolyResult) -> JsResult<'a, Poly> {
    check(cx, op, result.status)?;
    Ok(cx.boxed(Native(result.poly)))
}

fn verdict<'a>(cx: &mut Cx<'a>, s: HomStatus) -> JsResult<'a, JsObject> {
    let out = cx.empty_object();
    out.prop(cx, "ok").set(s == HomStatus::Ok)?;
    out.prop(cx, "status").set(status(s))?;
    Ok(out)
}

fn new_poly(mut cx: FunctionContext) -> JsResult<Poly> {
    let coeffs = controls(&mut cx, HOM_COEFF_SLOTS)?;
    if coeffs.is_empty() {
        return cx.throw_range_error("coeffs cannot be empty");
    }
    let mut p = HOM_POLY_ZERO;
    p.degree = coeffs.len() - 1;
    p.coeffs[..coeffs.len()].copy_from_slice(&coeffs);
    Ok(cx.boxed(Native(p)))
}

fn add(mut cx: FunctionContext) -> JsResult<Poly> {
    let a = cx.argument::<Poly>(0)?;
    let b = cx.argument::<Poly>(1)?;
    let left = cx.argument(2)?;
    let right = cx.argument(3)?;
    let result = hom::hom_add_aligned(&a.0, word(&mut cx, left)?, &b.0, word(&mut cx, right)?);
    poly(&mut cx, "add", result)
}

fn halves(mut cx: FunctionContext) -> JsResult<JsArray> {
    let Ok(values) = controls(&mut cx, DEG12_SLOTS)?.try_into() else {
        return cx.throw_range_error("expected exactly 13 controls");
    };
    let result = hom::de_casteljau_halves_deg12(values);
    check(&mut cx, "deCasteljauHalvesDeg12", result.status)?;
    let out = JsArray::new(&mut cx, 2);
    let left = output(&mut cx, &result.left)?;
    let right = output(&mut cx, &result.right)?;
    out.prop(&mut cx, 0).set(left)?;
    out.prop(&mut cx, 1).set(right)?;
    Ok(out)
}

fn bracket(mut cx: FunctionContext) -> JsResult<JsObject> {
    let s = hom::check_outward_dyadic_bracket(
        magnitude(&mut cx, 0)?,
        magnitude(&mut cx, 1)?,
        uint(&mut cx, 2, "shift")?,
        magnitude(&mut cx, 3)?,
        magnitude(&mut cx, 4)?,
    );
    verdict(&mut cx, s)
}

fn contraction(mut cx: FunctionContext) -> JsResult<JsObject> {
    let mut input = |i, field| {
        let n = cx.argument(i)?;
        unsigned128(&mut cx, n, field)
    };
    let y = input(0, "y")?;
    let z1 = input(1, "z1")?;
    let z2 = input(2, "z2")?;
    let r = input(3, "r")?;
    let s = hom::check_radii_polynomial_contraction(y, z1, z2, r, uint(&mut cx, 4, "gridShift")?);
    verdict(&mut cx, s)
}

pub fn register(cx: &mut ModuleContext) -> NeonResult<()> {
    cx.export_function("homPoly", new_poly)?;
    cx.export_function("degree", |mut cx| {
        let p = cx.argument::<Poly>(0)?;
        Ok(cx.number(p.0.degree as u32))
    })?;
    cx.export_function("coeffs", |mut cx| {
        let p = cx.argument::<Poly>(0)?;
        output(&mut cx, &p.0.coeffs[..=p.0.degree])
    })?;
    cx.export_function("controlsNonneg", |mut cx| {
        let p = cx.argument::<Poly>(0)?;
        verdict(&mut cx, hom::hom_controls_nonneg(&p.0))
    })?;
    cx.export_function("controlsPositive", |mut cx| {
        let p = cx.argument::<Poly>(0)?;
        verdict(&mut cx, hom::hom_controls_positive(&p.0))
    })?;
    cx.export_function("elevateOne", |mut cx| {
        let p = cx.argument::<Poly>(0)?;
        poly(&mut cx, "elevateOne", hom::hom_elevate_one(&p.0))
    })?;
    cx.export_function("elevate", |mut cx| {
        let p = cx.argument::<Poly>(0)?;
        let target = uint(&mut cx, 1, "targetDegree")? as usize;
        poly(&mut cx, "elevate", hom::hom_elevate(&p.0, target))
    })?;
    cx.export_function("add", add)?;
    cx.export_function("mul", |mut cx| {
        let a = cx.argument::<Poly>(0)?;
        let b = cx.argument::<Poly>(1)?;
        poly(&mut cx, "mul", hom::hom_mul(&a.0, &b.0))
    })?;
    cx.export_function("deriv", |mut cx| {
        let p = cx.argument::<Poly>(0)?;
        poly(&mut cx, "deriv", hom::hom_deriv(&p.0))
    })?;
    cx.export_function("wronskian", |mut cx| {
        let a = cx.argument::<Poly>(0)?;
        let b = cx.argument::<Poly>(1)?;
        poly(&mut cx, "wronskian", hom::hom_wronskian(&a.0, &b.0))
    })?;
    cx.export_function("equalsPoly", |mut cx| {
        let a = cx.argument::<Poly>(0)?;
        let b = cx.argument::<Poly>(1)?;
        verdict(&mut cx, hom::hom_equal(&a.0, &b.0))
    })?;
    cx.export_function("deCasteljauHalvesDeg12", halves)?;
    cx.export_function("checkOutwardDyadicBracket", bracket)?;
    cx.export_function("checkRadiiPolynomialContraction", contraction)
}
