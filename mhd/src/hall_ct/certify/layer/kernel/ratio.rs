//! Validate a rational enclosure of a live scaled reciprocal.

use super::{Number, integer, le};

const LIMIT: u128 = 1 << 96;

/// Check low / den ≤ scale / x ≤ high / den, in the u64 height range.
pub(crate) fn check(x: Number, scale: u64, low: u128, high: u128, den: u128) -> bool {
    if x.coefficient <= 0 || scale == 0 || den == 0 || den > LIMIT {
        return false;
    }
    // Compare to u64::MAX * den without forming the potentially wide product.
    if high == 0 || high > i128::MAX as u128 || (high - 1) / den >= u64::MAX as u128 {
        return false;
    }
    if x.exponent < 0 {
        if low != high || x.coefficient != den as i128 {
            return false;
        }
        let shifted = Number {
            coefficient: high as i128,
            exponent: x.exponent,
        };
        let target = integer(scale as i128);
        return le(shifted, target) && le(target, shifted);
    }
    if high != scale as u128 {
        return false;
    }
    let divisor = integer(den as i128);
    if low == 0 {
        // For x at least 2^96 the exact denominator can exceed the budget.
        return den == LIMIT && le(divisor, x);
    }
    low == high && le(x, divisor) && le(divisor, x)
}
