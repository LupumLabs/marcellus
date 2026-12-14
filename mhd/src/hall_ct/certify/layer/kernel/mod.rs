//! Exact physical checks on decoded binary64 values.

pub(crate) mod number;

pub(crate) mod geometry;

use number::{Number, le, mul};

fn integer(coefficient: i128) -> Number {
    Number {
        coefficient,
        exponent: 0,
    }
}

pub(crate) fn exact(unit: Number, code: i32, physical: Number) -> bool {
    let Some(expected) = mul(unit, integer(i128::from(code))) else {
        return false;
    };
    le(physical, expected) && le(expected, physical)
}

/// The physical input must be exact. Only the candidate endpoint may move.
pub(crate) fn axis(
    unit: Number,
    initial: i32,
    trial: i32,
    allowance: u32,
    before: Number,
    after: Number,
) -> bool {
    if !exact(unit, initial, before) {
        return false;
    }
    let endpoint = 2 * i128::from(trial) - i128::from(initial);
    let width = allowance as i128;
    let Some(lo) = mul(unit, integer(endpoint - width)) else {
        return false;
    };
    let Some(hi) = mul(unit, integer(endpoint + width)) else {
        return false;
    };
    le(lo, after) && le(after, hi)
}

/// Check the floor and ceiling of scale / x by exact cross multiplication.
/// Adjacent endpoints are valid only when neither product equals the scale.
#[allow(dead_code)] // Extracted baseline for the prefix refinement theorem.
pub(crate) fn reciprocal(x: Number, scale: u64, lower: u64, upper: u64) -> bool {
    if x.coefficient <= 0 || scale == 0 || lower > upper {
        return false;
    }
    let target = integer(scale as i128);
    let Some(lo) = mul(integer(lower as i128), x) else {
        return false;
    };
    if lower == upper {
        return le(lo, target) && le(target, lo);
    }
    if upper - lower != 1 {
        return false;
    }
    let Some(hi) = mul(integer(upper as i128), x) else {
        return false;
    };
    !le(target, lo) && !le(hi, target)
}

#[cfg(test)]
mod reciprocal_tests;

pub(crate) mod ratio;
