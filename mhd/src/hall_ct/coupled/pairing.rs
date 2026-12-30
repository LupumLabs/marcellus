//! Integer rounding and work decisions for NativeCt replay.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Adjustment {
    Raise,
    Lower,
    Keep,
}

pub(crate) fn adjust(
    odd: bool,
    above: bool,
    upper_tie: bool,
    below: bool,
    lower_tie: bool,
) -> Adjustment {
    if above || (odd && upper_tie) {
        Adjustment::Raise
    } else if below || (odd && lower_tie) {
        Adjustment::Lower
    } else {
        Adjustment::Keep
    }
}

fn cancel(x: i128, y: i128) -> bool {
    match x.checked_add(y) {
        Some(sum) => sum == 0,
        None => false,
    }
}

fn exchange(edge: i128, magnetic: i128, lorentz: i128) -> bool {
    edge == magnetic && cancel(magnetic, lorentz)
}

fn dissipation(loss: i128, work: i128) -> bool {
    loss >= 0 && cancel(loss, work)
}

pub(crate) fn paired(
    ideal: (i128, i128, i128),
    resistive: (i128, i128),
    pressure: (i128, i128),
    viscous: (i128, i128),
) -> bool {
    exchange(ideal.0, ideal.1, ideal.2)
        && dissipation(resistive.0, resistive.1)
        && pressure.0 == pressure.1
        && dissipation(viscous.0, viscous.1)
}

// Truncation gives a signed remainder of magnitude less than one unit.
// Move by at most one count, preserving the error in the same integer units.
fn nearest(n: i128, d: i128) -> (i128, i128) {
    let q = n / d;
    let r = n % d;
    let twice = 2 * r;
    match adjust(q % 2 != 0, twice > d, twice == d, twice < -d, twice == -d) {
        Adjustment::Raise => (q + 1, d - r),
        Adjustment::Lower => (q - 1, d + r),
        Adjustment::Keep => (q, if r < 0 { -r } else { r }),
    }
}

/// Inputs are finite binary64 splits with a strictly positive unit.
/// Return the nearest count (ties to even) and the exact unsigned residual split.
fn quantize(m: i64, s: u32, unit: i64, scale: u32) -> Option<(i16, u64, u32)> {
    // A positive shift implies a significand in [2^52, 2^53).
    if s > scale + 16 {
        return None;
    }
    if scale > s + 1 {
        let residual = if m < 0 { -m } else { m };
        return Some((0, residual as u64, s));
    }
    // The numerator fits 69 magnitude bits. The divisor is below 2^54,
    // so the nearest residual is exactly representable with 53 bits.
    let (n, d, shift) = if s >= scale {
        ((m as i128) * (1_i128 << (s - scale)), unit as i128, scale)
    } else {
        (m as i128, 2 * unit as i128, s)
    };
    let (q, residual) = nearest(n, d);
    // Keep the signed range checks explicit in the extracted kernel.
    #[allow(clippy::manual_range_contains)]
    if q < -32768 || q > 32767 {
        None
    } else {
        Some((q as i16, residual as u64, shift))
    }
}

// Normalize to the hidden bit unless the exponent runs out first.
// The residual has at most 53 bits and shift is at most 2045.
fn residual_bits(r: u64, shift: u32) -> u64 {
    if r == 0 {
        return 0;
    }
    let room = r.leading_zeros() - 11;
    let left = if shift < room { shift } else { room };
    // For normals the leading bit supplies one unit of biased exponent.
    ((shift - left) as u64) * (1 << 52) + (r << left)
}

/// Nearest-even count and exact unsigned binary64 error word.
#[allow(clippy::manual_map)] // Keep both branches first-order in the extracted kernel.
pub(crate) fn quantize_bits(m: i64, s: u32, unit: i64, scale: u32) -> Option<(i16, u64)> {
    match quantize(m, s, unit, scale) {
        Some((q, r, shift)) => Some((q, residual_bits(r, shift))),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;

    use super::residual_bits;
    use crate::binary64::units;

    #[test]
    fn residual_preserves_every_leading_bit_and_exponent_in_subnormal_units() {
        for shift in 0..=2045 {
            assert_eq!(residual_bits(0, shift), 0);
            for k in 0..53 {
                for r in [1u64 << k, (2u64 << k) - 1] {
                    let value = f64::from_bits(residual_bits(r, shift));
                    assert!(value.is_finite());
                    assert_eq!(units(value), BigInt::from(r) << shift);
                }
            }
        }
    }
}
