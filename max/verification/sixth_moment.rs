//! Exact cube comparison for nonnegative sixth-moment bounds.
#![forbid(unsafe_code)]

/// A nonnegative ratio scaled by an integral power of two.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Ratio {
    /// Numerator of the fraction, which may be zero.
    pub numerator: u16,
    /// Denominator of the fraction, which must be positive.
    pub denominator: u16,
    /// Exponent of the power of two multiplying the fraction.
    pub exponent: i8,
}

/// Result of checking a sixth-moment cube inequality.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// The supplied bounds satisfy the cube inequality.
    Certified,
    /// The supplied ratios are valid and the cube inequality fails.
    Insufficient,
    /// At least one denominator is zero.
    InvalidRatio,
}

fn times_square(coefficient: u16, base: u16) -> u128 {
    let base = base as u128;
    (coefficient as u128) * base * base
}

// Compare lhs * 2^difference with rhs without widening either word.
fn shifted_le(lhs: u128, rhs: u128, difference: i16) -> bool {
    if lhs == 0 {
        return true;
    }
    if rhs == 0 || difference >= 128 {
        return false;
    }
    if difference <= -128 {
        return true;
    }
    if difference >= 0 {
        lhs <= (rhs >> (difference as u32))
    } else {
        // For positive lhs, lhs <= rhs * 2^s iff floor((lhs - 1) / 2^s) < rhs.
        ((lhs - 1) >> ((-difference) as u32)) < rhs
    }
}

/// Checks `moment * volume^2 <= alpha^3` in exact arithmetic.
pub fn check_cube(moment: Ratio, volume: Ratio, alpha: Ratio) -> Verdict {
    if moment.denominator == 0 || volume.denominator == 0 || alpha.denominator == 0 {
        return Verdict::InvalidRatio;
    }

    // Each cross-product has six 16-bit factors and fits in 96 bits.
    let lhs = times_square(moment.numerator, volume.numerator)
        * times_square(alpha.denominator, alpha.denominator);
    let rhs = times_square(alpha.numerator, alpha.numerator)
        * times_square(moment.denominator, volume.denominator);
    let difference =
        (moment.exponent as i16) + 2 * (volume.exponent as i16) - 3 * (alpha.exponent as i16);

    if shifted_le(lhs, rhs, difference) {
        Verdict::Certified
    } else {
        Verdict::Insufficient
    }
}
