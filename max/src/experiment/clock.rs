//! Sampling on a uniform time grid, in exact ratios of binary64 seconds.

/// A nonnegative finite magnitude in units of the least subnormal.
pub(super) fn parts(bits: u64) -> (u64, u64) {
    const HIDDEN: u64 = 1 << 52;
    let exponent = bits / HIDDEN;
    if exponent == 0 {
        (bits, 0)
    } else {
        (HIDDEN + bits % HIDDEN, exponent - 1)
    }
}

/// Last sample at or before the midpoint between steps n and n + 1.
/// Rounding a quotient of seconds in binary64 could cross that boundary.
pub(super) fn through(n: u64, dt: u64, period: u64) -> u64 {
    let (width, scale) = parts(dt);
    let (spacing, power) = parts(period);
    // The period is at least dt. The numerator has at most 107 bits
    // for n <= 2^53, and the final count of intervals is at most n.
    let shift = power - scale + 1;
    intervals(n, width, spacing, shift)
}

fn intervals(n: u64, width: u64, spacing: u64, shift: u64) -> u64 {
    if shift >= 128 {
        return 0;
    }
    let numerator = u128::from(2 * n + 1) * u128::from(width);
    ((numerator / u128::from(spacing)) >> shift) as u64
}

pub(super) fn sample(n: u64, dt: u64, period: u64) -> Option<u64> {
    let index = through(n, dt, period);
    if n == 0 || through(n - 1, dt, period) < index {
        Some(index)
    } else {
        None
    }
}
