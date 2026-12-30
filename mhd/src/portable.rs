//! Elementary functions built only from operations that IEEE 754 defines exactly.
//!
//! IEEE 754 fixes the results of `+`, `-`, `*`, `/` and `sqrt`. It does not fix `sin`, `hypot`
//! or `ln_1p`, which come from the platform math library and differ in the last bits. Solver
//! proposals, observations and policy features use the versions here, so their results
//! do not depend on the target. `clippy.toml` rejects the platform versions, and the crate does
//! not build for x87 arithmetic, which rounds twice.
//!
//! Accuracy is a few units in the last place, except for the norm of a long vector. Nothing here
//! decides acceptance.

use std::{
    f64::consts::{FRAC_PI_2, FRAC_PI_4, PI, TAU},
    iter,
};

/// Sine and cosine of `turns * 2 * pi`.
pub(crate) fn sin_cos_turns(turns: f64) -> (f64, f64) {
    let t = turns - turns.round();
    let q = (t * 4.0).round();
    let u = t - q * 0.25;
    let x = u * TAU;
    let x2 = x * x;
    let s = x
        * (1.0
            - x2 / 6.0
                * (1.0
                    - x2 / 20.0
                        * (1.0
                            - x2 / 42.0
                                * (1.0
                                    - x2 / 72.0
                                        * (1.0
                                            - x2 / 110.0
                                                * (1.0 - x2 / 156.0 * (1.0 - x2 / 210.0)))))));
    let c = 1.0
        - x2 / 2.0
            * (1.0
                - x2 / 12.0
                    * (1.0
                        - x2 / 30.0
                            * (1.0
                                - x2 / 56.0
                                    * (1.0
                                        - x2 / 90.0
                                            * (1.0
                                                - x2 / 132.0
                                                    * (1.0 - x2 / 182.0 * (1.0 - x2 / 240.0)))))));
    match (q as i32).rem_euclid(4) {
        0 => (s, c),
        1 => (c, -s),
        2 => (-s, -c),
        _ => (-c, s),
    }
}

/// Euclidean norm. The relative error grows with the length. Only a result outside the `f64`
/// range overflows or underflows.
pub(crate) fn norm(values: &[f64]) -> f64 {
    const UP: f64 = f64::from_bits((1023 + 600) << 52);
    const DOWN: f64 = f64::from_bits((1023 - 600) << 52);
    let sum = values.iter().fold(0.0, |sum, x| sum + x * x);
    // Inside this window, no square overflowed and any lost to underflow is negligible.
    if sum.is_nan() || (1e-270..=1e300).contains(&sum) {
        return sum.sqrt();
    }
    let peak = values.iter().fold(0.0_f64, |m, x| m.max(x.abs()));
    if peak == 0.0 || peak.is_infinite() {
        return peak;
    }
    let (scale, back) = if peak > 1.0 { (DOWN, UP) } else { (UP, DOWN) };
    // Carry the rounding errors. A plain sum can round up past the largest finite square.
    let (mut sum, mut lost) = (0.0_f64, 0.0_f64);
    for x in values {
        let y = x * scale;
        let square = y * y;
        let next = sum + square;
        // Both terms are nonnegative, so the larger one loses nothing in this difference.
        let (large, small) = if sum >= square {
            (sum, square)
        } else {
            (square, sum)
        };
        lost += y.mul_add(y, -square) + (small - (next - large));
        sum = next;
    }
    let root = (sum + lost).sqrt();
    let residual = root.mul_add(-root, sum) + lost;
    let norm = (root + residual / (2.0 * root)) * back;
    if norm < f64::MAX {
        return norm;
    }
    // The error above can cross the overflow boundary, so decide it exactly.
    if norm_overflows(values) {
        f64::INFINITY
    } else {
        f64::MAX
    }
}

/// Whether the exact norm of finite values reaches the midpoint of `f64::MAX` and 2^1024, which
/// rounds to infinity. Compares squares as integers in units of 2^-2148, without allocating.
fn norm_overflows(values: &[f64]) -> bool {
    // One square has at most 4196 bits. The other bits hold the carries of any slice.
    let mut sum = [0_u64; 67];
    for x in values {
        let bits = x.abs().to_bits();
        let (exponent, fraction) = ((bits >> 52) as usize, bits & ((1 << 52) - 1));
        let hidden = u64::from(exponent != 0) << 52;
        let square = u128::from(fraction | hidden).pow(2);
        add_shifted(&mut sum, square, 2 * exponent.saturating_sub(1));
    }
    let mut boundary = [0; 67];
    add_shifted(&mut boundary, ((1_u128 << 54) - 1).pow(2), 2 * 2044);
    sum.iter().rev().ge(boundary.iter().rev())
}

/// Add `value * 2^shift` to a little-endian integer that has room for the result.
fn add_shifted(sum: &mut [u64], value: u128, shift: usize) {
    let (limb, bit) = (shift / 64, shift % 64);
    let low = u128::from(value as u64) << bit;
    let high = (low >> 64) + ((value >> 64) << bit);
    let mut carry = false;
    let words = [low as u64, high as u64, (high >> 64) as u64];
    for (s, word) in sum[limb..]
        .iter_mut()
        .zip(words.into_iter().chain(iter::repeat(0)))
    {
        (*s, carry) = s.carrying_add(word, carry);
    }
    debug_assert!(!carry);
}

/// Angle of the finite point `(x, y)` in `[-pi, pi]`. The origin gives zero.
pub(crate) fn atan2(y: f64, x: f64) -> f64 {
    const PI_LOW: f64 = 1.2246467991473532e-16;
    let (a, b) = (y.abs(), x.abs());
    if a == 0.0 && b == 0.0 {
        return 0.0;
    }
    let first = if a <= b {
        atan_unit(a / b)
    } else {
        FRAC_PI_2 - (atan_unit(b / a) - 0.5 * PI_LOW)
    };
    let angle = if x < 0.0 {
        PI - (first - PI_LOW)
    } else {
        first
    };
    angle.copysign(y)
}

/// Arctangent on `[0, 1]`, reduced to at most 1/16 around a multiple of 1/8.
fn atan_unit(t: f64) -> f64 {
    // atan(k / 8)
    const TABLE: [f64; 9] = [
        0.0,
        0.12435499454676144,
        0.24497866312686414,
        0.35877067027057225,
        0.4636476090008061,
        0.5585993153435624,
        0.6435011087932844,
        0.7188299996216245,
        FRAC_PI_4,
    ];
    let k = (t * 8.0).round();
    let c = k / 8.0;
    let r = (t - c) / (1.0 + t * c);
    let z = r * r;
    let tail = [15.0, 13.0, 11.0, 9.0, 7.0, 5.0, 3.0]
        .iter()
        .fold(0.0, |sum, d| z * (1.0 / d - sum));
    TABLE[k as usize] + (r - r * tail)
}

#[cfg(any(test, feature = "rlvr"))]
/// Natural logarithm of `1 + x` for finite `x >= 0`.
pub(crate) fn ln_1p(x: f64) -> f64 {
    use std::f64::consts::SQRT_2;
    // ln 2 = HIGH + LOW, where e * HIGH is exact for every exponent e.
    const HIGH: f64 = 0.6931471803691238;
    const LOW: f64 = 1.9082149292705877e-10;
    debug_assert!(x >= 0.0 && x.is_finite());
    if x < SQRT_2 - 1.0 {
        return ln_near_one(x);
    }
    let u = 1.0 + x;
    let lost = if x >= 1.0 {
        1.0 - (u - x)
    } else {
        x - (u - 1.0)
    };
    let mut e = i32::from((u.to_bits() >> 52) as u16) - 1023;
    let mut m = f64::from_bits((u.to_bits() & ((1 << 52) - 1)) | (1023 << 52));
    if m > SQRT_2 {
        m *= 0.5;
        e += 1;
    }
    let e = f64::from(e);
    e * HIGH + (ln_near_one(m - 1.0) + (e * LOW + lost / u))
}

#[cfg(any(test, feature = "rlvr"))]
/// `ln(1 + f)` for `1 + f` between `sqrt(1/2)` and `sqrt(2)`, as `2 atanh(f / (2 + f))`.
fn ln_near_one(f: f64) -> f64 {
    let s = f / (2.0 + f);
    let z = s * s;
    let tail = (1..=11)
        .rev()
        .fold(0.0, |sum, k| z * (1.0 / f64::from(2 * k + 1) + sum));
    // f - s * f equals 2s and keeps the leading term exact.
    f - s * (f - 2.0 * tail)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary64::units;
    use num_bigint::BigInt;
    use proptest::prelude::*;

    fn ulps(a: f64, b: f64) -> u64 {
        assert!(a.is_finite() && b.is_finite(), "{a} {b}");
        if a == b {
            0
        } else {
            assert_eq!(a.is_sign_negative(), b.is_sign_negative(), "{a} {b}");
            a.to_bits().abs_diff(b.to_bits())
        }
    }

    // These bits must hold on every platform. A change here changes stored episodes.
    #[test]
    fn reference_bits() {
        let mut hash = crate::sha256::Sha256::new();
        for i in 0..4096_u32 {
            let x = f64::from(i) / 512.0;
            let y = f64::from(i.wrapping_mul(2_654_435_761) >> 12) / 1024.0;
            let (s, c) = sin_cos_turns(x);
            for v in [
                s,
                c,
                norm(&[x, y, 1.0]),
                atan2(x - 4.0, y - 512.0),
                ln_1p(y),
            ] {
                hash.update(&v.to_bits().to_le_bytes());
            }
        }
        let digest: String = hash.finalize()[..8]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(digest, "53f3fe8b0022d00e");
    }

    #[test]
    fn exact_and_extreme_values() {
        assert_eq!(norm(&[3.0, 4.0]), 5.0);
        assert_eq!(norm(&[]), 0.0);
        assert_eq!(norm(&[0.0, -0.0]), 0.0);
        assert_eq!(
            norm(&[3.0 * f64::from_bits(1), 4.0 * f64::from_bits(1)]),
            5.0 * f64::from_bits(1)
        );
        assert_eq!(norm(&[f64::MAX, 0.0]), f64::MAX);
        assert_eq!(norm(&[f64::MAX, f64::MAX]), f64::INFINITY);
        assert_eq!(norm(&[f64::NEG_INFINITY, 1.0]), f64::INFINITY);
        assert!(norm(&[f64::NAN, 1.0]).is_nan());
        assert!(norm(&[f64::NAN, 0.0]).is_nan());

        assert_eq!(atan2(0.0, 1.0).to_bits(), 0.0_f64.to_bits());
        assert_eq!(atan2(0.0, -1.0), PI);
        assert_eq!(atan2(1.0, 0.0), FRAC_PI_2);
        assert_eq!(atan2(-1.0, 0.0), -FRAC_PI_2);
        assert_eq!(atan2(1.0, 1.0), FRAC_PI_2 / 2.0);
        assert_eq!(atan2(0.0, 0.0), 0.0);

        assert_eq!(ln_1p(0.0), 0.0);
        assert_eq!(ln_1p(f64::from_bits(1)), f64::from_bits(1));
        assert_eq!(ln_1p(1.0), std::f64::consts::LN_2);
        // ln(f64::MAX), correctly rounded.
        assert_eq!(ln_1p(f64::MAX).to_bits(), 0x4086_2e42_fefa_39ef);
    }

    // A plain sum of these scaled squares rounds up far enough to overflow the result.
    #[test]
    fn norm_of_a_long_vector_reaches_the_largest_values() {
        let x = f64::from_bits(0x7fb2_79a7_4590_3314);
        assert!(ulps(norm(&[x; 192]), f64::from_bits(0x7fef_ffff_ffff_fff2)) <= 1);
        assert_eq!(norm(&[f64::MAX / 32.0; 1024]), f64::MAX);
        assert_eq!(norm(&[f64::MAX / 32.0; 1025]), f64::INFINITY);
        // The exact norm crosses the overflow boundary at y = sqrt(2) * 2^997.
        let edge = std::f64::consts::SQRT_2 * f64::from_bits((1023 + 997) << 52);
        assert_eq!(norm(&[f64::MAX, edge * (1.0 - 1e-9)]), f64::MAX);
        assert_eq!(norm(&[f64::MAX, edge * (1.0 + 1e-9)]), f64::INFINITY);
        // Rounding alone puts this one above the boundary.
        let below = [0x7fef_ffff_ffff_ff72, 0x7e87_ca6e_e329_9d81].map(f64::from_bits);
        assert_eq!(norm(&below), f64::MAX);
    }

    /// Whether the squared norm is within `ulps` units of the exact sum of squares.
    fn squares_agree(values: &[f64], ulps: u32) -> bool {
        let square = |x: f64| units(x).pow(2);
        let exact: BigInt = values.iter().map(|&x| square(x)).sum();
        let gap = square(norm(values)) - &exact;
        (gap.magnitude() << 52_u32) <= exact.magnitude() * ulps
    }

    proptest! {
        #[test]
        fn norm_of_a_long_vector_is_accurate(
            values in prop::collection::vec(-1.0..1.0_f64, 1..400),
            exponent in prop::sample::select(vec![-900, 0, 900]),
        ) {
            let scale = 2.0_f64.powi(exponent);
            let scaled: Vec<f64> = values.iter().map(|x| x * scale).collect();
            // A plain sum of n squares can lose n units. The other scales use the careful sum.
            let ulps = if exponent == 0 { values.len() as u32 + 4 } else { 4 };
            prop_assert!(squares_agree(&scaled, ulps));
        }

        #[test]
        fn norm_is_accurate(x in any::<f64>(), y in any::<f64>()) {
            prop_assume!(x.is_finite() && y.is_finite());
            let (ours, reference) = (norm(&[x, y]), x.hypot(y));
            prop_assert!(ours == reference || ulps(ours, reference) <= 2, "{ours} {reference}");
        }

        // The second value puts the exact norm within a few units of the overflow boundary.
        #[test]
        fn norm_overflows_exactly_at_the_boundary(below in 1_u64..1 << 20, near in -64_i64..64) {
            let x = f64::from_bits(f64::MAX.to_bits() - below);
            let boundary = (BigInt::from((1_u64 << 54) - 1) << 2044_u32).pow(2);
            let y = (&boundary - units(x).pow(2)).sqrt();
            let shift = y.bits() - 53;
            let mantissa = u64::try_from(y >> shift).unwrap().wrapping_add_signed(near);
            let y = mantissa as f64 * f64::from_bits((shift + 1023 - 1074) << 52);
            let fits = units(x).pow(2) + units(y).pow(2) < boundary;
            prop_assert_eq!(norm(&[x, y]), if fits { f64::MAX } else { f64::INFINITY });
            prop_assert_eq!(norm(&[y, -x]), norm(&[x, y]));
        }

        #[test]
        fn atan2_is_accurate(y in -1e3..1e3_f64, x in -1e3..1e3_f64) {
            prop_assert!(ulps(atan2(y, x), y.atan2(x)) <= 3);
        }

        #[test]
        fn ln_1p_is_accurate(e in -1074..1023_i32, m in 1.0..2.0_f64) {
            let x = m * 2.0_f64.powi(e / 2) * 2.0_f64.powi(e - e / 2);
            prop_assert!(ulps(ln_1p(x), x.ln_1p()) <= 3);
        }
    }
}
