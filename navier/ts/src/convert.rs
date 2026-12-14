//! Lossless, bounded conversion at the Node-API boundary.

use neon::{prelude::*, types::JsBigInt};

pub fn number(cx: &mut FunctionContext, index: usize) -> NeonResult<f64> {
    Ok(cx.argument::<JsNumber>(index)?.value(cx))
}

pub fn count(cx: &mut Cx, value: f64, field: &str) -> NeonResult<u32> {
    if value.fract() != 0.0 || !(0.0..=u32::MAX as f64).contains(&value) {
        return cx.throw_range_error(format!("{field} must be an unsigned 32-bit integer"));
    }
    Ok(value as u32)
}

pub fn uint(cx: &mut FunctionContext, index: usize, field: &str) -> NeonResult<u32> {
    let value = number(cx, index)?;
    count(cx, value, field)
}

pub fn tag(cx: &mut Cx, value: Handle<JsString>) -> NeonResult<String> {
    if value.size_utf16(cx) > 32 {
        return cx.throw_range_error("unknown tag");
    }
    Ok(value.value(cx))
}

pub fn array<'a>(
    cx: &mut Cx<'a>,
    values: Handle<'a, JsArray>,
    field: &str,
    cap: usize,
) -> NeonResult<usize> {
    let len = values.len(cx) as usize;
    if len > cap {
        return cx.throw_range_error(format!("{field} exceeds {cap} entries"));
    }
    Ok(len)
}

// Node-API returns numeric words, least significant first, on either byte order.
fn magnitude128(cx: &mut Cx, n: Handle<JsBigInt>, field: &str) -> NeonResult<(bool, u128)> {
    let mut words = [0; 2];
    let (sign, len) = n.read_digits_le(cx, &mut words);
    if len > words.len() {
        return cx.throw_range_error(format!("{field} magnitude exceeds 128 bits"));
    }
    let [low, high] = words;
    let magnitude = u128::from(low) | (u128::from(high) << 64);
    Ok((sign == JsBigInt::NEGATIVE, magnitude))
}

pub fn signed(cx: &mut Cx, n: Handle<JsBigInt>, field: &str) -> NeonResult<i128> {
    let (negative, magnitude) = magnitude128(cx, n, field)?;
    if negative && magnitude == i128::MIN.unsigned_abs() {
        return Ok(i128::MIN);
    }
    let Ok(value) = i128::try_from(magnitude) else {
        return cx.throw_range_error(format!("{field} must fit i128"));
    };
    Ok(if negative { -value } else { value })
}

pub fn unsigned128(cx: &mut Cx, n: Handle<JsBigInt>, field: &str) -> NeonResult<u128> {
    match magnitude128(cx, n, field)? {
        (true, _) => cx.throw_range_error(format!("{field} must fit u128")),
        (false, magnitude) => Ok(magnitude),
    }
}

pub fn unsigned(cx: &mut Cx, n: Handle<JsBigInt>, field: &str) -> NeonResult<u64> {
    n.to_u64(cx)
        .or_else(|_| cx.throw_range_error(format!("{field} must fit u64")))
}
