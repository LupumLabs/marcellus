//! Exact upper words: their outward sum, their decimal rounded up, and the
//! words of a binary64 bound. Canonical words are those of `RadiusWordsV1`:
//! zero is `(0, 0)`, a positive value has its top significand bit set.

use crate::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;
use core::fmt;

/// Significant decimal digits of a presented radius.
pub(super) const DIGITS: u32 = 4;

#[cfg(any(test, feature = "tube"))]
const TOP: u64 = 1 << 63;

/// `ceil(x / 2^shift)`.
fn ceil_shift(x: u128, shift: u32) -> u128 {
    if shift >= 128 {
        u128::from(x != 0)
    } else {
        let q = x >> shift;
        if q << shift == x { q } else { q + 1 }
    }
}

/// `ceil(s 2^e / 10^q)` when every intermediate fits in 128 bits. For
/// positive integers `ceil(ceil(a / b) / c) = ceil(a / (b c))`, so the
/// division by `10^q` and by `2^-e` may run one after the other.
fn scaled(s: u64, e: i32, q: i32) -> Option<u128> {
    let mut value = u128::from(s);
    if e > 0 {
        if e > 64 {
            return None;
        }
        value <<= e;
    }
    if q >= 0 {
        value = value.div_ceil(10_u128.checked_pow(q.unsigned_abs())?);
    } else {
        value = value.checked_mul(10_u128.checked_pow(q.unsigned_abs())?)?;
    }
    Some(if e < 0 {
        ceil_shift(value, e.unsigned_abs())
    } else {
        value
    })
}

/// The least `m 10^q >= s 2^e` with `m` of exactly [`DIGITS`] digits, or
/// `None` outside the 128-bit range (below about `1e-16` or above `1e38`).
fn rounded_up(words: RadiusWordsV1) -> Option<(u128, i32)> {
    let (s, e) = (words.significand, words.exponent);
    let low = 10_u128.pow(DIGITS - 1);
    let high = 10_u128.pow(DIGITS);
    // floor(log10 2^(63 + e)) is the decimal exponent or one below it.
    let estimate = (i64::from(e) + 63) * 30_103;
    let mut q = i32::try_from(estimate.div_euclid(100_000)).ok()? - (DIGITS as i32 - 1);
    for _ in 0..4 {
        let m = scaled(s, e, q)?;
        if m >= high {
            q += 1;
        } else if m < low {
            q -= 1;
        } else {
            return Some((m, q));
        }
    }
    None
}

/// Canonical words presented rounded up to [`DIGITS`] significant
/// decimals, `0` for zero, or exactly as `s * 2^e` outside the range.
pub(super) struct Upward(pub(super) RadiusWordsV1);

impl fmt::Display for Upward {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let words = self.0;
        if words.significand == 0 {
            return f.write_str("0");
        }
        match rounded_up(words) {
            Some((m, q)) => {
                let scale = 10_u128.pow(DIGITS - 1);
                let exponent = q + DIGITS as i32 - 1;
                let (lead, rest) = (m / scale, m % scale);
                write!(
                    f,
                    "{lead}.{rest:0width$}e{exponent}",
                    width = (DIGITS - 1) as usize
                )
            }
            None => write!(f, "{} * 2^{}", words.significand, words.exponent),
        }
    }
}

/// Canonical words of `t 2^e` rounded up to 64 significant bits, `t > 0`.
fn normalised(t: u128, e: i32) -> RadiusWordsV1 {
    let shift = 64 - t.leading_zeros().min(64);
    let mut significand = ceil_shift(t, shift);
    let mut exponent = e + shift as i32;
    if significand >> 64 != 0 {
        significand >>= 1;
        exponent += 1;
    }
    let lead = significand.leading_zeros() - 64;
    RadiusWordsV1 {
        significand: (significand << lead) as u64,
        exponent: exponent - lead as i32,
    }
}

/// An upper word of the exact sum of two canonical words.
pub(super) fn sum_up(a: RadiusWordsV1, b: RadiusWordsV1) -> RadiusWordsV1 {
    if a.significand == 0 {
        return b;
    }
    if b.significand == 0 {
        return a;
    }
    let (big, small) = if a.exponent >= b.exponent {
        (a, b)
    } else {
        (b, a)
    };
    // Both below 2^127 at the unit 2^(big.exponent - 63); the bits of the
    // smaller word shifted out raise the sum by one unit.
    let gap = (big.exponent - small.exponent).unsigned_abs();
    let wide = u128::from(small.significand) << 63;
    let (aligned, lost) = if gap >= 128 {
        (0, true)
    } else {
        let aligned = wide >> gap;
        (aligned, aligned << gap != wide)
    };
    let total = (u128::from(big.significand) << 63) + aligned + u128::from(lost);
    normalised(total, big.exponent - 63)
}

/// The canonical words of a finite nonnegative binary64 value, exactly;
/// `None` for a negative, infinite or NaN word. Only the tube's reading
/// presents a binary64 radius.
#[cfg(any(test, feature = "tube"))]
pub(super) fn of_f64(value: f64) -> Option<RadiusWordsV1> {
    if !value.is_finite() || (value.is_sign_negative() && value != 0.0) {
        return None;
    }
    if value == 0.0 {
        return Some(RadiusWordsV1::ZERO);
    }
    let bits = value.to_bits();
    let field = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1 << 52) - 1);
    let (mantissa, exponent) = if field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), field - 1075)
    };
    let lead = mantissa.leading_zeros();
    debug_assert!(mantissa << lead >= TOP);
    Some(RadiusWordsV1 {
        significand: mantissa << lead,
        exponent: exponent - lead as i32,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::string::ToString;

    fn words(value: f64) -> RadiusWordsV1 {
        of_f64(value).unwrap()
    }

    #[test]
    fn decimals_round_up_to_four_digits() {
        let shown = |value: f64| Upward(words(value)).to_string();
        assert_eq!(shown(0.0), "0");
        assert_eq!(shown(1.0), "1.000e0");
        assert_eq!(shown(1e-3), "1.001e-3");
        assert_eq!(shown(0.125), "1.250e-1");
        assert_eq!(shown(9999.5), "1.000e4");
        assert_eq!(shown(123_456.0), "1.235e5");
        assert_eq!(shown(1.235e-4), "1.235e-4");
        // A value just above a four-digit decimal reads the next one.
        assert_eq!(shown(f64::from_bits(1.5_f64.to_bits() + 1)), "1.501e0");
        assert_eq!(
            Upward(RadiusWordsV1 {
                significand: TOP,
                exponent: -200
            })
            .to_string(),
            "9223372036854775808 * 2^-200"
        );
    }

    #[test]
    fn sums_are_outward_and_exact_when_representable() {
        let sum = |a: f64, b: f64| sum_up(words(a), words(b));
        assert_eq!(sum(0.5, 0.25), words(0.75));
        assert_eq!(sum(0.0, 3.0), words(3.0));
        assert_eq!(sum(1.0, 1.0), words(2.0));
        // 1 + 2^-80 needs 81 bits: the sum is the next word above 1.
        let tiny = RadiusWordsV1 {
            significand: TOP,
            exponent: -143,
        };
        let one = words(1.0);
        let up = sum_up(one, tiny);
        assert_eq!(up.exponent, one.exponent);
        assert_eq!(up.significand, one.significand + 1);
        // A word far below the other still raises it by one unit.
        let far = RadiusWordsV1 {
            significand: TOP,
            exponent: -900,
        };
        assert_eq!(sum_up(far, one).significand, one.significand + 1);
        // Carry into a new top bit.
        let max = RadiusWordsV1 {
            significand: u64::MAX,
            exponent: 0,
        };
        let carried = sum_up(max, max);
        assert_eq!((carried.significand, carried.exponent), (u64::MAX, 1));
    }

    #[test]
    fn binary64_words_are_exact() {
        for value in [1.0, 0.1, 5e-324, f64::MAX, 3.0e-310] {
            let w = words(value);
            assert!(w.significand >= TOP);
            let back = (w.significand as f64) * 2f64.powi(w.exponent);
            if value > 1e-300 && value < 1e300 {
                assert_eq!(back, value);
            }
        }
        assert_eq!(of_f64(-1.0), None);
        assert_eq!(of_f64(f64::INFINITY), None);
        assert_eq!(of_f64(-0.0), Some(RadiusWordsV1::ZERO));
    }
}
