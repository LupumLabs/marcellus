use core::num::NonZeroU32;
use core::ops::{AddAssign, Mul};

mod normalize;
#[cfg(test)]
mod tests;

use normalize::{EXPONENT, POWER_OF_ZERO};

/// A binary64 significand with a separate exponent bounded by `±2^20`.
/// Scaling past these limits saturates to signed infinity or signed zero.
/// Ordinary arithmetic still rounds each operation. The three-rate reduction
/// rounds only once, after weighting and scaling the stored inputs.
#[derive(Debug, Clone, Copy)]
pub(super) struct Wide {
    /// In `[1, 2)` or `(-2, -1]`, unless zero or nonfinite.
    digits: f64,
    power: i32,
}

impl Wide {
    pub(super) const ZERO: Self = Self {
        digits: 0.0,
        power: POWER_OF_ZERO,
    };

    #[inline]
    pub(super) fn new(x: f64, power: i64) -> Self {
        let (digits, power) = normalize::split(x.to_bits(), power);
        Self {
            digits: f64::from_bits(digits),
            power,
        }
    }

    pub(super) fn to_f64(self) -> f64 {
        let near = |power: i32| power.clamp(-1022, 1023);
        // The first product is exact, so a subnormal result rounds once.
        let first = near(self.power);
        self.digits * two_to(first) * two_to(near(self.power - first))
    }

    /// For finite inputs, round `(sum_i weights[i] * terms[i]) * scale / divisor`
    /// once to nearest, with ties to even.
    pub(super) fn weighted_total_3(
        terms: [Self; 3],
        weights: [u32; 3],
        scale: f64,
        divisor: NonZeroU32,
    ) -> f64 {
        // Propagate any non-finite input via IEEE-754 composition before integer extraction.
        let mut nf_sum: Option<f64> = None;
        for (term, weight) in terms.into_iter().zip(weights) {
            if !term.digits.is_finite() {
                let contrib = f64::from(weight) * term.digits;
                nf_sum = Some(match nf_sum {
                    Some(prev) => prev + contrib,
                    None => contrib,
                });
            }
        }
        if let Some(nf) = nf_sum {
            return (nf * scale) / f64::from(divisor.get());
        }

        let terms = terms.map(|x| (x.digits.to_bits(), x.power));
        super::sum::round_rates(terms, weights, scale, divisor)
    }
}

impl From<f64> for Wide {
    fn from(x: f64) -> Self {
        Self::new(x, 0)
    }
}

impl Mul<f64> for Wide {
    type Output = Self;

    #[inline]
    fn mul(self, x: f64) -> Self {
        self * Self::from(x)
    }
}

impl Mul for Wide {
    type Output = Self;

    #[inline]
    fn mul(self, x: Self) -> Self {
        // split ignores the exponent for a zero or nonfinite product.
        Self::new(
            self.digits * x.digits,
            i64::from(self.power) + i64::from(x.power),
        )
    }
}

impl AddAssign for Wide {
    #[inline]
    fn add_assign(&mut self, other: Self) {
        if !self.digits.is_finite() || !other.digits.is_finite() {
            *self = Self::new(self.digits + other.digits, 0);
            return;
        }
        if self.digits == 0.0 {
            if other.digits == 0.0 {
                *self = Self::new(self.digits + other.digits, 0);
            } else {
                *self = other;
            }
            return;
        }
        if other.digits == 0.0 {
            return;
        }
        let (large, shifted, power) = normalize::align(
            (self.digits.to_bits(), self.power),
            (other.digits.to_bits(), other.power),
        );
        *self = Self::new(f64::from_bits(large) + f64::from_bits(shifted), power);
    }
}

/// The largest power of two up to `|x|`, or the smallest normal number if that is
/// larger. A division by it is exact unless it underflows.
pub(super) fn binade(x: f64) -> f64 {
    two_to(exponent(x).max(-1022))
}

/// Of a normal number. Smaller ones have -1023, nonfinite ones 1024.
fn exponent(x: f64) -> i32 {
    ((x.to_bits() & EXPONENT) >> 52) as i32 - 1023
}

/// For exponents of normal numbers.
fn two_to(exponent: i32) -> f64 {
    f64::from_bits(((1023 + exponent) as u64) << 52)
}
