//! Exact two-slab action benchmarks.

use navier_action::{benchmarks, producer::ProducerError};
use navier_core::WorkBudget;
use neon::{prelude::*, types::JsBigInt};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;

use crate::{
    convert::{signed, tag, uint},
    worker,
};

fn integer<'a>(cx: &mut Cx<'a>, n: &BigInt) -> Handle<'a, JsBigInt> {
    let (sign, digits) = n.to_u64_digits();
    let sign = if sign == Sign::Minus {
        JsBigInt::NEGATIVE
    } else {
        JsBigInt::POSITIVE
    };
    JsBigInt::from_digits_le(cx, sign, &digits)
}

fn rational<'a>(cx: &mut Cx<'a>, value: &BigRational) -> JsResult<'a, JsObject> {
    let out = cx.empty_object();
    let numerator = integer(cx, value.numer());
    let denominator = integer(cx, value.denom());
    out.prop(cx, "numerator").set(numerator)?;
    out.prop(cx, "denominator").set(denominator)?;
    Ok(out)
}

enum Benchmark {
    ForcedJump,
    AnisotropicCorner,
    TwoCellStopping,
    Radial { degree: usize, quant_den: i128 },
}

pub fn certify(mut cx: FunctionContext) -> JsResult<JsPromise> {
    let permit = worker::Permit::acquire(&mut cx)?;
    let name = cx.argument(0)?;
    let name = tag(&mut cx, name)?;
    let degree = cx.argument::<JsValue>(1)?;
    let den = cx.argument::<JsValue>(2)?;
    let benchmark = match name.as_str() {
        "one_cell_radial" => Benchmark::Radial {
            degree: if degree.is_a::<JsUndefined, _>(&mut cx) {
                6
            } else {
                uint(&mut cx, 1, "degree")? as usize
            },
            quant_den: if den.is_a::<JsUndefined, _>(&mut cx) {
                10_000
            } else {
                let value = den.downcast_or_throw(&mut cx)?;
                signed(&mut cx, value, "quantDen")?
            },
        },
        _ if !degree.is_a::<JsUndefined, _>(&mut cx) || !den.is_a::<JsUndefined, _>(&mut cx) => {
            return cx.throw_range_error("only one_cell_radial accepts degree or quantDen");
        }
        "forced_jump" => Benchmark::ForcedJump,
        "anisotropic_corner" => Benchmark::AnisotropicCorner,
        "two_cell_stopping" => Benchmark::TwoCellStopping,
        _ => return cx.throw_range_error("unknown action benchmark"),
    };
    permit.schedule(
        &mut cx,
        move || {
            let budget = WorkBudget::UNBOUNDED;
            match benchmark {
                Benchmark::ForcedJump => benchmarks::run_forced_jump(budget),
                Benchmark::AnisotropicCorner => benchmarks::run_anisotropic_corner(budget),
                Benchmark::TwoCellStopping => benchmarks::run_two_cell_stopping(budget),
                Benchmark::Radial { degree, quant_den } => {
                    benchmarks::run_one_cell_radial(degree, quant_den, budget)
                }
            }
        },
        move |mut cx, result| {
            let (bracket, dual, primal) = match result {
                Ok(value) => value,
                Err(e @ (ProducerError::InvalidInput(_) | ProducerError::Model(_))) => {
                    return cx.throw_range_error(format!("invalid benchmark input: {e}"));
                }
                Err(e) => return cx.throw_error(format!("certification failed: {e}")),
            };
            let lower = bracket.lower().price();
            let upper = bracket.upper().action();
            let id: String = bracket
                .lower()
                .model_id()
                .as_bytes()
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            let out = cx.empty_object();
            out.prop(&mut cx, "name").set(name)?;
            out.prop(&mut cx, "modelIdHex").set(id)?;
            out.prop(&mut cx, "lower")
                .set_with(|cx| rational(cx, lower))?;
            out.prop(&mut cx, "upper")
                .set_with(|cx| rational(cx, upper))?;
            out.prop(&mut cx, "gap")
                .set_with(|cx| rational(cx, &(upper - lower)))?;
            out.prop(&mut cx, "dualSignChecks")
                .set(bracket.lower().sign_checks() as f64)?;
            out.prop(&mut cx, "primalSignChecks")
                .set(bracket.upper().sign_checks() as f64)?;
            out.prop(&mut cx, "dualReadWords")
                .set_with(|cx| JsBigInt::from_u64(cx, dual.read_words))?;
            out.prop(&mut cx, "primalReadWords")
                .set_with(|cx| JsBigInt::from_u64(cx, primal.read_words))?;
            Ok(out)
        },
    )
}
