//! Exact bounded inner products and low-dimensional semidefinite checks.

use crate::rational::Rational;

/// Exact inner product of two equal-length `i64` slices in `i128`.
///
/// Returns `None` if `left.len() != right.len()` or if accumulation overflows
/// `i128`.
#[must_use]
pub const fn checked_dot_i64(left: &[i64], right: &[i64]) -> Option<i128> {
    if left.len() != right.len() {
        return None;
    }
    let mut sum: i128 = 0;
    let mut i = 0;
    while i < left.len() {
        let term = (left[i] as i128) * (right[i] as i128);
        let Some(next) = sum.checked_add(term) else {
            return None;
        };
        sum = next;
        i += 1;
    }
    Some(sum)
}

/// Exact inner product of two equal-length [`Rational`] slices.
///
/// Returns `None` if `left.len() != right.len()` or if any product or sum
/// overflows `i128`.
#[must_use]
pub const fn checked_dot_rational(left: &[Rational], right: &[Rational]) -> Option<Rational> {
    if left.len() != right.len() {
        return None;
    }
    let mut sum = Rational::ZERO;
    let mut i = 0;
    while i < left.len() {
        let Some(term) = left[i].checked_mul(right[i]) else {
            return None;
        };
        let Some(next) = sum.checked_add(term) else {
            return None;
        };
        sum = next;
        i += 1;
    }
    Some(sum)
}

/// Exact positive-semidefinite test for the symmetric 2x2 matrix
/// `[[a, b], [b, c]]`.
///
/// Returns `Some(true)` iff `a >= 0`, `c >= 0`, and `a * c >= b * b`, and
/// `None` if exact arithmetic overflows `i128`.
#[must_use]
pub const fn is_psd_2x2(a: Rational, b: Rational, c: Rational) -> Option<bool> {
    if a.is_negative() || c.is_negative() {
        return Some(false);
    }
    let Some(diag) = a.checked_mul(c) else {
        return None;
    };
    let Some(off_sq) = b.checked_mul(b) else {
        return None;
    };
    diag.checked_ge(off_sq)
}

/// Strict positive definiteness of `[[a, b], [b, c]]` in a common positive unit.
///
/// Each widened product has magnitude at most 2¹²⁶.
#[must_use]
pub const fn is_pd_2x2_i64(a: i64, b: i64, c: i64) -> bool {
    a > 0 && c > 0 && (a as i128) * (c as i128) > (b as i128) * (b as i128)
}

/// Exact strict positive-definite test for the symmetric 2x2 matrix
/// `[[a, b], [b, c]]`.
///
/// Returns `Some(true)` iff `a > 0`, `c > 0`, and `a * c > b * b`, and
/// `None` if exact arithmetic overflows `i128`.
#[must_use]
pub const fn is_pd_2x2(a: Rational, b: Rational, c: Rational) -> Option<bool> {
    if !a.is_positive() || !c.is_positive() {
        return Some(false);
    }
    let Some(diag) = a.checked_mul(c) else {
        return None;
    };
    let Some(off_sq) = b.checked_mul(b) else {
        return None;
    };
    diag.checked_gt(off_sq)
}

/// Exact rank-one terminal gain slack check `gain * dissipation >= defect^2`
/// with nonnegative `gain` and `dissipation`.
///
/// Returns `Some(false)` immediately if `gain < 0` or `dissipation < 0`, and
/// `None` if exact arithmetic overflows `i128`.
#[must_use]
pub const fn gain_slack_nonneg(
    gain: Rational,
    dissipation: Rational,
    defect: Rational,
) -> Option<bool> {
    if gain.is_negative() || dissipation.is_negative() {
        return Some(false);
    }
    let Some(budget) = gain.checked_mul(dissipation) else {
        return None;
    };
    let Some(defect_sq) = defect.checked_mul(defect) else {
        return None;
    };
    budget.checked_ge(defect_sq)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dot_i64_exact_and_mismatch() {
        assert_eq!(checked_dot_i64(&[], &[]), Some(0));
        assert_eq!(checked_dot_i64(&[2, -3, 5], &[4, 7, -1]), Some(-18));
        assert_eq!(checked_dot_i64(&[1, 2], &[1]), None);
        // Overflow in accumulation fails closed.
        let big = [i64::MIN, i64::MIN, i64::MIN];
        assert_eq!(checked_dot_i64(&big, &big), None);
    }

    #[test]
    fn dot_rational_exact_and_mismatch() {
        let a = [
            Rational::from_word(1, 2).unwrap(),
            Rational::from_word(-2, 3).unwrap(),
        ];
        let b = [
            Rational::from_word(4, 5).unwrap(),
            Rational::from_word(3, 4).unwrap(),
        ];
        assert_eq!(checked_dot_rational(&a, &b), Rational::from_word(-1, 10));
        assert_eq!(checked_dot_rational(&a, &b[..1]), None);
    }

    #[test]
    fn psd_and_pd_2x2_boundaries() {
        let two = Rational::from_int(2);
        let one = Rational::ONE;
        let half = Rational::from_word(1, 2).unwrap();
        let neg = Rational::from_int(-1);

        // Rank-1 singular PSD: [[2, 1], [1, 1/2]] has det == 0.
        assert_eq!(is_psd_2x2(two, one, half), Some(true));
        assert_eq!(is_pd_2x2(two, one, half), Some(false));
        // Strictly PD: [[2, 1], [1, 1]].
        assert_eq!(is_psd_2x2(two, one, one), Some(true));
        assert_eq!(is_pd_2x2(two, one, one), Some(true));
        // Indefinite: [[1/2, 1], [1, 1/2]].
        assert_eq!(is_psd_2x2(half, one, half), Some(false));
        // Negative diagonal rejected even when a * c >= b^2.
        assert_eq!(is_psd_2x2(neg, Rational::ZERO, neg), Some(false));
        // Zero matrix is PSD but not PD.
        assert_eq!(
            is_psd_2x2(Rational::ZERO, Rational::ZERO, Rational::ZERO),
            Some(true)
        );
        assert_eq!(
            is_pd_2x2(Rational::ZERO, Rational::ZERO, Rational::ZERO),
            Some(false)
        );
    }

    #[test]
    fn common_unit_pd_at_full_width_and_sextactic_conic() {
        let n = i64::MAX;
        assert!(is_pd_2x2_i64(n, 1 - n, n));
        assert!(!is_pd_2x2_i64(n, -n, n));
        assert!(!is_pd_2x2_i64(n, i64::MIN, n));
        assert!(!is_pd_2x2_i64(i64::MIN, 0, i64::MIN));
        assert!(!is_pd_2x2_i64(1, -49, 1));
    }

    #[test]
    fn common_unit_pd_matches_rationals() {
        for a in -6..=6 {
            for b in -6..=6 {
                for c in -6..=6 {
                    let scaled = |x: i64| Rational::from_word(x, 7).unwrap();
                    assert_eq!(
                        Some(is_pd_2x2_i64(a, b, c)),
                        is_pd_2x2(scaled(a), scaled(b), scaled(c))
                    );
                }
            }
        }
    }

    #[test]
    fn gain_slack_exact_and_singular() {
        let c = Rational::from_int(3);
        // Zero dissipation requires zero defect.
        assert_eq!(
            gain_slack_nonneg(c, Rational::ZERO, Rational::ZERO),
            Some(true)
        );
        assert_eq!(
            gain_slack_nonneg(c, Rational::ZERO, Rational::ONE),
            Some(false)
        );
        // Sharp equality: 3 * (1/3) == 1^2.
        assert_eq!(
            gain_slack_nonneg(c, Rational::from_word(1, 3).unwrap(), Rational::ONE),
            Some(true)
        );
    }
}
