use rust_decimal::Decimal;

/// Scale a signed `Decimal` to an exact `i128` at `target_scale >= value.scale()`,
/// returning `None` if `target_scale < value.scale()` or scaling overflows `i128`.
pub(crate) fn decimal_to_scaled_i128(value: Decimal, target_scale: u32) -> Option<i128> {
    let shift = target_scale.checked_sub(value.scale())?;
    let factor = 10_i128.checked_pow(shift)?;
    value.mantissa().checked_mul(factor)
}

/// Scale a non-negative `Decimal` to an exact `u128` at `target_scale >= value.scale()`,
/// returning `None` if `value` is negative, `target_scale < value.scale()`, or
/// scaling overflows `u128`.
pub(crate) fn decimal_to_scaled_u128(value: Decimal, target_scale: u32) -> Option<u128> {
    let scaled = decimal_to_scaled_i128(value, target_scale)?;
    u128::try_from(scaled).ok()
}

/// Exact result scale of `rust_decimal::Decimal` `checked_add` / `checked_sub`
/// (`lhs +/- rhs`), preserving `rust_decimal`'s zero-operand fast paths.
pub(crate) fn decimal_add_sub_scale(lhs: Decimal, rhs: Decimal) -> u32 {
    if lhs.is_zero() {
        rhs.scale()
    } else if rhs.is_zero() {
        lhs.scale()
    } else {
        lhs.scale().max(rhs.scale())
    }
}

/// Rescale a signed `i128` from `source_scale` down to an exact `target_scale <= source_scale`
/// without rounding, preserving `target_scale` in the returned `Decimal`.
pub(crate) fn scaled_i128_to_decimal_at_scale(
    value: i128,
    source_scale: u32,
    target_scale: u32,
) -> Option<Decimal> {
    let drop = source_scale.checked_sub(target_scale)?;
    let factor = 10_i128.checked_pow(drop)?;
    if value % factor != 0 {
        return None;
    }
    Decimal::try_from_i128_with_scale(value / factor, target_scale).ok()
}

/// Rescale an unsigned `u128` from `source_scale` down to an exact `target_scale <= source_scale`
/// without rounding, preserving `target_scale` in the returned `Decimal`.
pub(crate) fn scaled_u128_to_decimal_at_scale(
    value: u128,
    source_scale: u32,
    target_scale: u32,
) -> Option<Decimal> {
    let drop = source_scale.checked_sub(target_scale)?;
    let factor = 10_u128.checked_pow(drop)?;
    if !value.is_multiple_of(factor) {
        return None;
    }
    let signed = i128::try_from(value / factor).ok()?;
    Decimal::try_from_i128_with_scale(signed, target_scale).ok()
}

/// Convert a signed `i128` at `source_scale` to a trailing-zero-normalized
/// `Decimal` (matching `Money::checked_sum` and `exact_scaled_biguint_to_decimal`).
pub(crate) fn scaled_i128_to_normalized_decimal(
    mut value: i128,
    mut scale: u32,
) -> Option<Decimal> {
    while scale > 0 && value % 10 == 0 {
        value /= 10;
        scale -= 1;
    }
    Decimal::try_from_i128_with_scale(value, scale).ok()
}

/// Convert an unsigned `u128` at `source_scale` to a trailing-zero-normalized
/// `Decimal`.
pub(crate) fn scaled_u128_to_normalized_decimal(
    mut value: u128,
    mut scale: u32,
) -> Option<Decimal> {
    while scale > 0 && value.is_multiple_of(10) {
        value /= 10;
        scale -= 1;
    }
    let signed = i128::try_from(value).ok()?;
    Decimal::try_from_i128_with_scale(signed, scale).ok()
}

/// Convert a non-negative `Decimal` into an exact `(num, den)` pair of `u128`
/// where `den = 10^scale`.
pub(crate) fn non_negative_decimal_to_u128_rational(value: Decimal) -> Option<(u128, u128)> {
    if value.is_sign_negative() {
        return None;
    }
    let num = u128::try_from(value.mantissa()).ok()?;
    let den = 10_u128.checked_pow(value.scale())?;
    Some((num, den))
}
