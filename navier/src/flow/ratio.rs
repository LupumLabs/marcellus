//! Ratios whose finite inputs may have unrepresentable intermediate sums.

mod search;

use navier_core::staggered::ExactSum;

/// Two exactly representable pieces cover every count, including those above 2^53.
pub(super) fn weighted(sum: &ExactSum, n: u64) -> ExactSum {
    let mut result = ExactSum::ZERO;
    result.add_scaled_exact(f64::from(n as u32), sum, 1.0);
    if n >> 32 != 0 {
        result.add_scaled_exact((n >> 32) as f64, sum, 4294967296.0);
    }
    result
}

/// Divide finite sums with a nonzero denominator. The wall and probe
/// inputs leave room in ExactSum for one more finite factor and a half.
pub(super) fn quotient(numerator: ExactSum, denominator: &ExactSum) -> f64 {
    let sign = numerator.sign();
    if denominator.sign() == 0 || !numerator.is_finite() {
        return f64::NAN;
    }
    if sign == 0 {
        return 0.0;
    }
    let direction = f64::from(sign * denominator.sign());
    // The sign of sign(N) * (N - direction * D * x) compares |N| with |D| * x.
    let last = f64::MAX.to_bits();
    let lo = search::floor(last, |bits| {
        let mut residual = numerator;
        residual.add_scaled_exact(-direction, denominator, f64::from_bits(bits));
        residual.sign() * sign >= 0
    });

    let mut residual = numerator;
    if lo == last {
        // Halfway between MAX and the unrepresentable next power of two.
        const HALF_ULP: f64 = f64::from_bits((1023 + 970) << 52);
        residual.add_scaled_exact(-direction, denominator, f64::MAX);
        residual.add_scaled_exact(-direction, denominator, HALF_ULP);
    } else {
        // Keep each half exact, even below the least subnormal.
        residual.add_scaled_exact(-0.5 * direction, denominator, f64::from_bits(lo));
        residual.add_scaled_exact(-0.5 * direction, denominator, f64::from_bits(lo + 1));
    }
    direction * f64::from_bits(search::nearest(lo, residual.sign() * sign))
}
