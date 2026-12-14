use std::cmp::Ordering;

/// Compare the product and target magnitudes of finite binary64 words.
pub(super) fn compare_magnitudes(left_bits: u64, right_bits: u64, target_bits: u64) -> Ordering {
    let (left_significand, left_exponent) = magnitude_parts(left_bits);
    let (right_significand, right_exponent) = magnitude_parts(right_bits);
    let product = left_significand * right_significand;
    let (target, target_exponent) = magnitude_parts(target_bits);
    if product == 0 || target == 0 {
        return product.cmp(&target);
    }
    let product_shift = product.leading_zeros();
    let target_shift = target.leading_zeros();
    // Scale the target from 2^-1074 to 2^-2148 units, then compensate for
    // moving each leading bit to bit 127 before comparing the significands.
    let product_power = left_exponent + right_exponent + 127 - product_shift;
    let target_power = target_exponent + 1074 + 127 - target_shift;
    match product_power.cmp(&target_power) {
        Ordering::Equal => (product << product_shift).cmp(&(target << target_shift)),
        order => order,
    }
}

// Magnitudes are a significand times a power of two in minimum-subnormal units.
fn magnitude_parts(bits: u64) -> (u128, u32) {
    let exponent = ((bits >> 52) & 0x7ff) as u32;
    let fraction = u128::from(bits & ((1 << 52) - 1));
    if exponent == 0 {
        (fraction, 0)
    } else {
        ((1 << 52) + fraction, exponent - 1)
    }
}

/// Check finite endpoints of a nonnegative finite radicand using exact squares.
pub(super) fn brackets_square_root(lower_bits: u64, upper_bits: u64, radicand_bits: u64) -> bool {
    const NEGATIVE_ZERO_BITS: u64 = 1 << 63;
    // Accept either sign of zero in the upper endpoint.
    if upper_bits > NEGATIVE_ZERO_BITS {
        return false;
    }
    !matches!(
        compare_magnitudes(lower_bits, lower_bits, radicand_bits),
        Ordering::Greater
    ) && !matches!(
        compare_magnitudes(upper_bits, upper_bits, radicand_bits),
        Ordering::Less
    )
}
