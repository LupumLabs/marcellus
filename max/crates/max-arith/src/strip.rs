//! Exact squared-height cutoffs for two and three spherical harmonic layers.

/// Outcome for the meridians and a closed equatorial strip.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum StripVerdict {
    /// Zero denominator or squared height outside [0, 1].
    InvalidWidth,
    /// The requested layers achieve a strict outer margin and all required prefix signs.
    Feasible,
    /// No choice of positive degrees works for the requested number of layers.
    Excluded,
}

/// Decide quartic plus sextic separation at squared height `numerator / denominator`.
///
/// On the unit sphere, the sum must be strictly positive on the meridians
/// (xy = 0) and the strip z² ≤ numerator / denominator. The lower layer must
/// be nonnegative on the strip and at the poles. Four and six attain the full
/// range for any two positive degrees. The fraction need not be reduced.
///
/// ```
/// use max_arith::{StripVerdict, quartic_sextic_strip};
///
/// assert_eq!(quartic_sextic_strip(1, 10), StripVerdict::Feasible);
/// assert_eq!(quartic_sextic_strip(1, 9), StripVerdict::Excluded);
/// ```
pub fn quartic_sextic_strip(numerator: u32, denominator: u32) -> StripVerdict {
    if denominator == 0 || numerator > denominator {
        return StripVerdict::InvalidWidth;
    }
    let n = u128::from(numerator);
    let d = u128::from(denominator);
    // The transition polynomial changes sign again outside the bracket.
    if 9 * n > d {
        return StripVerdict::Excluded;
    }

    // Clear d⁴ before comparing. With 9n ≤ d, both sides fit below 2¹²⁸.
    let left = d * d * d * (d - 8 * n);
    let right = n * n * (10 * d * d + n * (56 * d - 105 * n));
    if left > right {
        StripVerdict::Feasible
    } else {
        StripVerdict::Excluded
    }
}

/// Decide three-layer separation at squared height `numerator / denominator`.
///
/// The sum must be strictly positive on both meridians (xy = 0) and the
/// closed strip z² ≤ numerator / denominator on the unit sphere. In increasing
/// degree order, the first layer and the first two layers together must each
/// be nonnegative on the strip and at the poles. Degrees four, six and eight
/// attain the optimum over all triples. The fraction need not be reduced.
///
/// ```
/// use max_arith::{StripVerdict, three_layer_strip};
///
/// assert_eq!(three_layer_strip(3, 26), StripVerdict::Feasible);
/// assert_eq!(three_layer_strip(29, 250), StripVerdict::Excluded);
/// ```
pub fn three_layer_strip(numerator: u32, denominator: u32) -> StripVerdict {
    if denominator == 0 || numerator > denominator {
        return StripVerdict::InvalidWidth;
    }
    let n = u128::from(numerator);
    let d = u128::from(denominator);
    // The first quartic zero lies below 1/8. Its sign reverses again near the pole.
    if 8 * n > d {
        return StripVerdict::Excluded;
    }
    // Clear the denominator of P₄(z). Each side is below 38 · 2⁶⁴.
    if 35 * n * n + 3 * d * d >= 30 * n * d {
        StripVerdict::Feasible
    } else {
        StripVerdict::Excluded
    }
}

#[cfg(test)]
mod tests {
    use super::{StripVerdict::*, quartic_sextic_strip as test, three_layer_strip};

    #[test]
    fn closed_domain_and_second_sign_change() {
        assert_eq!(test(0, 0), InvalidWidth);
        assert_eq!(test(1, 0), InvalidWidth);
        assert_eq!(test(u32::MAX, u32::MAX - 1), InvalidWidth);
        assert_eq!(test(0, u32::MAX), Feasible);
        assert_eq!(test(u32::MAX, u32::MAX), Excluded);
    }

    #[test]
    fn neighboring_ticks_at_full_precision() {
        assert_eq!(test(10_479_809, 100_000_000), Feasible);
        assert_eq!(test(10_479_810, 100_000_000), Excluded);
        assert_eq!(test(450_104_395, u32::MAX), Feasible);
        assert_eq!(test(450_104_396, u32::MAX), Excluded);
    }

    #[test]
    fn scaling_preserves_the_decision() {
        for d in 1..=256 {
            let scale = u32::MAX / d;
            for n in 0..=d {
                let x = i64::from(n);
                let y = i64::from(d);
                let delta = 105 * x.pow(4)
                    - 56 * x.pow(3) * y
                    - 10 * x.pow(2) * y.pow(2)
                    - 8 * x * y.pow(3)
                    + y.pow(4);
                let expected = if 9 * n <= d && delta > 0 {
                    Feasible
                } else {
                    Excluded
                };
                assert_eq!(test(n * scale, d * scale), expected);
            }
        }
    }

    #[test]
    fn triple_domain_and_adjacent_ticks() {
        assert_eq!(three_layer_strip(0, 0), InvalidWidth);
        assert_eq!(three_layer_strip(1, 0), InvalidWidth);
        assert_eq!(three_layer_strip(u32::MAX, u32::MAX - 1), InvalidWidth);
        assert_eq!(three_layer_strip(0, u32::MAX), Feasible);
        assert_eq!(three_layer_strip(496_442_857, u32::MAX), Feasible);
        assert_eq!(three_layer_strip(496_442_858, u32::MAX), Excluded);
        assert_eq!(three_layer_strip(1, 8), Excluded);
        assert_eq!(three_layer_strip(u32::MAX, u32::MAX), Excluded);
    }

    #[test]
    fn extra_layer_reaches_beyond_one_ninth() {
        for (n, d) in [(1, 9), (3, 26)] {
            assert_eq!(test(n, d), Excluded);
            assert_eq!(three_layer_strip(n, d), Feasible);
        }
        assert_eq!(three_layer_strip(29, 250), Excluded);
    }

    #[test]
    fn triple_matches_smaller_radical_root_after_scaling() {
        for d in 1..=256 {
            let scale = u32::MAX / d;
            for n in 0..=d {
                let gap = 15 * i64::from(d) - 35 * i64::from(n);
                let expected = if gap >= 0 && gap * gap >= 120 * i64::from(d).pow(2) {
                    Feasible
                } else {
                    Excluded
                };
                assert_eq!(three_layer_strip(n * scale, d * scale), expected);
            }
        }
    }
}
