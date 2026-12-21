//! Exact strip tests and support bounds for spherical harmonic moments.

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

/// Separation for harmonic balance through degree eight with radial multipliers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum RadialVerdict {
    /// Squared width outside [0, 1] or undefined. Checked first.
    InvalidWidth,
    /// Squared radius outside (0, 1] or undefined.
    InvalidRadius,
    /// A strict separator excludes every supported nonnegative rule.
    Safe,
    /// No certificate applies. This gives no existence claim.
    Unknown,
    /// A supported rule balances all harmonics through degree eight.
    Bad,
}

/// Test squared width `width_num / width_den` at squared radius `q = q_num / q_den`.
///
/// Unit directions (x, y, z) satisfy z² ≤ width or, outside the strip,
/// xy = 0 on the outer shell and z² = 1 on the inner. Nonnegative weights
/// sum to one across both shells. Either shell may be empty.
///
/// Widths through 1/5 + q/1000 are safe. At physical half radius (q = 1/4),
/// widths through 1/4 are safe and a nine-orbit rule proves badness from
/// 25159/100000 inclusive. Fractions need not be reduced.
///
/// ```
/// use max_arith::{RadialVerdict, radial_strip};
///
/// assert_eq!(radial_strip(1, 4, 1, 4), RadialVerdict::Safe);
/// assert_eq!(radial_strip(1, 4, 1, 2), RadialVerdict::Unknown);
/// assert_eq!(radial_strip(63, 250, 1, 4), RadialVerdict::Bad);
/// ```
pub fn radial_strip(width_num: u32, width_den: u32, q_num: u32, q_den: u32) -> RadialVerdict {
    if width_den == 0 || width_num > width_den {
        return RadialVerdict::InvalidWidth;
    }
    if q_num == 0 || q_num > q_den {
        return RadialVerdict::InvalidRadius;
    }
    let n = u128::from(width_num);
    let d = u128::from(width_den);
    let a = u128::from(q_num);
    let b = u128::from(q_den);
    // Clearing both denominators costs at most 1000 times a product of two words.
    let half_radius = 4 * a == b;
    if 1000 * n * b <= (200 * b + a) * d || (half_radius && 4 * n <= d) {
        RadialVerdict::Safe
    } else if half_radius && 100_000 * n >= 25_159 * d {
        RadialVerdict::Bad
    } else {
        RadialVerdict::Unknown
    }
}

/// A root of a Legendre polynomial, counted from the largest root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LegendreNode {
    order: u32,
    rank_from_right: u32,
}

impl LegendreNode {
    /// Degree of the polynomial.
    pub const fn order(self) -> u32 {
        self.order
    }

    /// One for the largest root, up to the order for the smallest root.
    pub const fn rank_from_right(self) -> u32 {
        self.rank_from_right
    }
}

/// Lower bound on the largest projection of an active direction onto any unit axis.
///
/// The finite probability on the unit sphere in ℝ³ must annihilate every harmonic
/// of degree strictly above `free_through` through `degree` inclusive. This
/// selects the bounding root symbolically. It does not check moments or apply
/// to the separate shells of a radially balanced rule without that hypothesis.
///
/// Returns `None` for an empty degree band.
///
/// ```
/// use max_arith::spectral_gap_node;
///
/// let node = spectral_gap_node(80, 8).unwrap();
/// assert_eq!((node.order(), node.rank_from_right()), (44, 9));
/// ```
#[must_use]
pub fn spectral_gap_node(degree: u32, free_through: u32) -> Option<LegendreNode> {
    if free_through >= degree {
        return None;
    }
    // ceil((degree + free_through) / 2) without overflowing the sum.
    Some(LegendreNode {
        order: degree - (degree - free_through) / 2,
        rank_from_right: free_through + 1,
    })
}

/// Convert a uniform Legendre moment tolerance to a square-test error factor.
///
/// For a finite probability on the unit two-sphere, let x be the projection
/// onto a fixed unit axis and f a polynomial in x. Use Legendre Pⱼ(1) = 1.
/// Suppose each Pⱼ(x) moment above `free_through` through `degree` has
/// magnitude at most ε. Truncating the projected density at `free_through`
/// changes the mean of f² by at most this factor times ε times the uniform
/// mean of f², for 2 deg(f) ≤ `degree`. For (b − x)f² use an additional
/// factor 1 + |b| and require 2 deg(f) + 1 ≤ `degree`.
///
/// Returns `None` for an empty band. The caller supplies the moment bounds.
///
/// ```
/// use max_arith::spectral_residual_weight;
///
/// assert_eq!(spectral_residual_weight(80, 8), Some(6480));
/// ```
#[must_use]
pub fn spectral_residual_weight(degree: u32, free_through: u32) -> Option<u64> {
    if free_through >= degree {
        return None;
    }
    let d = u64::from(degree);
    let m = u64::from(free_through);
    // Sum of 2j + 1 over m < j ≤ d. The unfactored (d + 1)² can exceed u64.
    Some((d - m) * (d + m + 2))
}

/// Select the Gaussian node for a noisy band of Legendre moments.
///
/// Let m = `free_through`, q = `stride`, and N be the returned order.
/// For a finite probability on the unit two-sphere, project onto a fixed
/// unit axis. Let R be the sum of (2j + 1) times the absolute projected
/// Pⱼ moment over m < j ≤ `degree`, with Pⱼ(1) = 1. If
///
/// ```text
/// 2 R binom(2m, m) (32 N²)^m < (m!)² q^(2m),
/// ```
///
/// some positive-weight projection is at least **2a − 1**, where a is
/// the selected root. Larger strides relax the precision requirement for
/// m > 0 at the cost of a weaker bound. The caller checks the inequality.
/// If a ≤ 0 the resulting projection bound is vacuous.
///
/// Returns `None` for an empty band, zero stride, or insufficient nodes.
///
/// ```
/// use max_arith::spectral_buffered_node;
///
/// let node = spectral_buffered_node(80, 2, 2).unwrap();
/// assert_eq!((node.order(), node.rank_from_right()), (41, 7));
/// ```
#[must_use]
pub fn spectral_buffered_node(degree: u32, free_through: u32, stride: u32) -> Option<LegendreNode> {
    if stride == 0 {
        return None;
    }
    // Explicit matching keeps the captured computation free of opaque Try calls.
    let (Some(node), Some(skipped)) = (
        spectral_gap_node(degree, free_through),
        free_through.checked_mul(stride),
    ) else {
        return None;
    };
    // A constant density costs one extra node for the quadratic error bound.
    let extra = if free_through == 0 { 1 } else { skipped };
    match node.rank_from_right.checked_add(extra) {
        Some(rank_from_right) if rank_from_right <= node.order => Some(LegendreNode {
            rank_from_right,
            ..node
        }),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        RadialVerdict, radial_strip, spectral_buffered_node, spectral_gap_node,
        spectral_residual_weight,
    };
    use super::{StripVerdict::*, quartic_sextic_strip as test, three_layer_strip};
    use crate::is_pd_2x2_i64;

    #[test]
    fn common_cap_contact_at_full_scale() {
        // r = 5/11, b = 1/5. At equality the two physical masses are 1/12 and 11/12.
        let k = i64::MAX / 75;
        assert!(!is_pd_2x2_i64(75 * k, 15 * k, 3 * k));
        assert!(is_pd_2x2_i64(75 * k, 15 * k - 1, 3 * k));
        assert!(!is_pd_2x2_i64(75 * k, 15 * k + 1, 3 * k));
    }

    #[test]
    fn common_cap_block_matches_the_equatorial_weight() {
        // r = a/c and b = n/d. The witness needs a nonnegative weight at x = 0.
        for c in 1_i64..=32 {
            for a in 1..=c {
                for d in 1..=32 {
                    for n in 0..=d {
                        let excluded = is_pd_2x2_i64(3 * a * d, 3 * a * n, a * d - 2 * c * n);
                        let surplus = 2 * c * n * d + 3 * a * n * n - a * d * d;
                        assert_eq!(excluded, surplus < 0, "r = {a}/{c}, b = {n}/{d}");
                    }
                }
            }
        }
    }

    #[test]
    fn residual_weight_counts_only_measured_rows() {
        for d in 0..=128 {
            for m in 0..=d + 1 {
                let sum = (m + 1..=d).map(|j| 2 * u64::from(j) + 1).sum::<u64>();
                assert_eq!(spectral_residual_weight(d, m), (m < d).then_some(sum));
            }
        }
    }

    #[test]
    fn residual_weight_reaches_the_last_word() {
        let d = u32::MAX;
        assert_eq!(spectral_residual_weight(d, 0), Some(u64::MAX));
        assert_eq!(spectral_residual_weight(d, d), None);
        assert_eq!(
            spectral_residual_weight(d, d - 1),
            Some(2 * u64::from(d) + 1)
        );
    }

    #[test]
    fn buffered_rank_needs_enough_nodes() {
        assert_eq!(spectral_buffered_node(1, 0, 1), None);
        assert_eq!(
            spectral_buffered_node(3, 0, u32::MAX)
                .unwrap()
                .rank_from_right(),
            2
        );
        assert_eq!(spectral_buffered_node(80, 8, 0), None);
        assert_eq!(spectral_buffered_node(8, 8, 1), None);
        assert_eq!(spectral_buffered_node(80, 8, 5), None);
        assert_eq!(spectral_buffered_node(u32::MAX, 2, u32::MAX), None);
        assert_eq!(spectral_buffered_node(u32::MAX, 1, u32::MAX), None);
    }

    #[test]
    fn buffered_rank_matches_the_two_count_bounds() {
        for d in (1..=64).chain([u32::MAX - 1, u32::MAX]) {
            for m in (0..d.min(64)).chain([d - 1, d / 2]) {
                let n = (u64::from(d) + u64::from(m)).div_ceil(2);
                for q in (1..=8).chain([u32::MAX]) {
                    let rank = u64::from(m.max(1)) + u64::from(m) * u64::from(q) + 1;
                    let node = spectral_buffered_node(d, m, q);
                    assert_eq!(
                        node.map(|a| (u64::from(a.order()), u64::from(a.rank_from_right()))),
                        (rank <= n).then_some((n, rank))
                    );
                }
            }
        }
    }

    #[test]
    fn empty_and_single_row_gaps() {
        assert_eq!(spectral_gap_node(0, 0), None);
        assert_eq!(spectral_gap_node(4, 5), None);
        assert_eq!(spectral_gap_node(u32::MAX, u32::MAX), None);
        let last = spectral_gap_node(u32::MAX, u32::MAX - 1).unwrap();
        assert_eq!(last.order(), u32::MAX);
        assert_eq!(last.rank_from_right(), last.order());
    }

    #[test]
    fn root_rank_and_quadrature_precision() {
        for degree in (1..=128).chain([u32::MAX - 1, u32::MAX]) {
            for m in (0..degree.min(128)).chain([degree - 1, degree / 2]) {
                let node = spectral_gap_node(degree, m).unwrap();
                assert_eq!(node.rank_from_right(), m + 1);
                assert!(node.rank_from_right() <= node.order());
                let precision = 2 * u64::from(node.order()) - 1;
                let total = u64::from(degree) + u64::from(m);
                assert!((total - 1..=total).contains(&precision));
            }
        }
    }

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

    #[test]
    fn radial_domain_precedes_any_certificate() {
        use RadialVerdict::*;
        assert_eq!(radial_strip(0, 0, 0, 0), InvalidWidth);
        assert_eq!(radial_strip(2, 1, 1, 4), InvalidWidth);
        for (a, b) in [(0, 0), (0, 1), (1, 0), (u32::MAX, u32::MAX - 1)] {
            assert_eq!(radial_strip(0, 1, a, b), InvalidRadius);
        }
    }

    #[test]
    fn radial_endpoints_and_neighboring_ticks() {
        use RadialVerdict::*;
        let max = u32::MAX;
        assert_eq!(radial_strip(1, 5, 1, max), Safe);
        assert_eq!(three_layer_strip(1, 5), Excluded);
        assert_eq!(radial_strip(201, 1000, max, max), Safe);
        assert_eq!(radial_strip(201, 1000, max - 1, max), Unknown);
        assert_eq!(radial_strip(max, max, max, max), Unknown);
        let k = max / 4;
        assert_eq!(radial_strip(k, 4 * k, k, 4 * k), Safe);
        assert_eq!(radial_strip(k + 1, 4 * k, k, 4 * k), Unknown);
        assert_eq!(radial_strip(k, 4 * k, k, 4 * k + 1), Unknown);
    }

    #[test]
    fn half_radius_rule_includes_the_closed_edge() {
        use RadialVerdict::*;
        assert_eq!(radial_strip(5031, 20000, 1, 4), Unknown);
        assert_eq!(radial_strip(63, 250, 1, 4), Bad);
        assert_eq!(radial_strip(u32::MAX, u32::MAX, 1, 4), Bad);
        let k = u32::MAX / 4;
        for scale in [1, u32::MAX / 100_000] {
            let d = 100_000 * scale;
            let n = 25_159 * scale;
            assert_eq!(radial_strip(n - 1, d, k, 4 * k), Unknown);
            assert_eq!(radial_strip(n, d, k, 4 * k), Bad);
            assert_eq!(radial_strip(n + 1, d, k, 4 * k), Bad);
            assert_eq!(radial_strip(n, d, k, 4 * k - 1), Unknown);
            assert_eq!(radial_strip(n, d, k, 4 * k + 1), Unknown);
        }
    }

    #[test]
    fn rescaling_preserves_the_moving_boundary() {
        for b in 1..=64 {
            for a in 1..=b {
                let d = 1000 * b;
                let n = 200 * b + a;
                let width_scale = u32::MAX / d;
                let radius_scale = u32::MAX / b;
                for i in [n - 1, n, n + 1] {
                    let expected = if i <= n || 4 * a == b {
                        RadialVerdict::Safe
                    } else {
                        RadialVerdict::Unknown
                    };
                    assert_eq!(
                        radial_strip(
                            i * width_scale,
                            d * width_scale,
                            a * radius_scale,
                            b * radius_scale
                        ),
                        expected
                    );
                }
            }
        }
    }
}
