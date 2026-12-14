//! Necessary moment bounds for nonnegative two-radius rules in ℝ³
//! with harmonic balance through at least degree two.

/// Physical masses and inner moments in one common positive unit.
///
/// Use unit directions in ℝ³, nonnegative weights of total mass one
/// across both shells, and relative inner radius 0 < r ≤ 1. Write z
/// for the dot product of a direction with a fixed unit axis. The caller
/// supplies exact sums for the same directions and weights, without rounding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AxialResidual {
    /// Outer mass.
    pub outer_mass: u32,
    /// Inner mass.
    pub inner_mass: u32,
    /// Absolute value of the inner sum of r z, taken after summation.
    pub abs_inner_first: u32,
    /// Inner sum of Tᵣ(3z²) = 1 − r² + 3r²z², including the constant layer.
    pub inner_triple_second: u32,
}

/// First obstruction to degree-two harmonic balance under the
/// [two-radius assumptions](AxialResidual).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum AxialVerdict {
    /// The implied integral of z² is negative.
    NegativeSquare,
    /// The implied integral of 1 − z² is negative.
    OutsideSphere,
    /// The outer degree-one moment matrix has negative determinant.
    NegativeVariance,
    /// These constraints hold. A positive rule may still be impossible.
    Inconclusive,
}

impl AxialResidual {
    /// Test all squares of affine functions of z and the constraint 1 − z² ≥ 0.
    ///
    /// An obstruction excludes nonnegative rules in ℝ³ with 0 < r ≤ 1
    /// requiring harmonic balance through at least degree two. Degree-one
    /// balance alone fixes only the first moment. For example, opposite
    /// axial sites at radii 1 and 1/2 with masses 1/3 and 2/3 cancel
    /// every linear harmonic but fail the quadratic test.
    ///
    /// ```
    /// use max_arith::{AxialResidual, AxialVerdict};
    ///
    /// let poles = AxialResidual {
    ///     outer_mass: 1,
    ///     inner_mass: 2,
    ///     abs_inner_first: 1,
    ///     inner_triple_second: 3,
    /// };
    /// assert_eq!(poles.test(), AxialVerdict::NegativeVariance);
    /// ```
    ///
    /// Degree-two balance fixes the outer first moment up to sign and
    /// the triple second moment by subtraction. Widen before adding.
    /// Each product is below 2⁶⁶, including at the word limits.
    pub fn test(self) -> AxialVerdict {
        let outer = u128::from(self.outer_mass);
        let total = outer + u128::from(self.inner_mass);
        let inner_square = u128::from(self.inner_triple_second);
        if inner_square > total {
            return AxialVerdict::NegativeSquare;
        }
        let outer_square = total - inner_square;
        if outer_square > 3 * outer {
            return AxialVerdict::OutsideSphere;
        }
        let first = u128::from(self.abs_inner_first);
        if 3 * first * first > outer * outer_square {
            AxialVerdict::NegativeVariance
        } else {
            AxialVerdict::Inconclusive
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AxialResidual, AxialVerdict, AxialVerdict::*};

    fn test(outer: u32, inner: u32, first: u32, square: u32) -> AxialVerdict {
        AxialResidual {
            outer_mass: outer,
            inner_mass: inner,
            abs_inner_first: first,
            inner_triple_second: square,
        }
        .test()
    }

    #[test]
    fn product_matching_misses_a_negative_square() {
        // cubic at r = 1/2. Both poles give Tᵣ(3z²) = 3/2.
        let (north, south) = (2264, 14104);
        let mass = north + south;
        assert_eq!(
            test(17515 - mass, mass, (south - north) / 2, 3 * mass / 2),
            NegativeSquare
        );
    }

    #[test]
    fn scalar_radial_model_fails_only_after_centering() {
        // at r = 1/32 with all inner mass at the north pole.
        let mass = 3_899_392;
        let square = mass + 2 * (mass / 1024);
        assert_eq!(test(26_975, mass, 0, square), Inconclusive);
        assert_eq!(test(26_975, mass, mass / 32, square), NegativeVariance);
    }

    #[test]
    fn low_moments_do_not_certify_a_rule() {
        // nonzonal adversary, r = 1/10 and c = 1/2.
        let mass = 6859 * 400;
        assert_eq!(
            test(7920 * 400 - mass, mass, mass / 20, 6859 * 399),
            Inconclusive
        );
        // Represented eighteen-site rule, along any axis.
        assert_eq!(test(1, 169, 0, 169), Inconclusive);
    }

    #[test]
    fn sharp_at_support_and_word_boundaries() {
        let m = u32::MAX;
        assert_eq!(test(0, 0, 0, 0), Inconclusive);
        assert_eq!(test(0, m, 0, m), Inconclusive);
        assert_eq!(test(0, m, 1, m), NegativeVariance);
        assert_eq!(test(0, m, 0, m - 1), OutsideSphere);
        assert_eq!(test(m, m, m, 0), NegativeVariance);
        assert_eq!(test(m, m, 0, 0), Inconclusive);
        let a = m / 2;
        assert_eq!(test(a, 2 * a, a, 0), Inconclusive);
        assert_eq!(test(a, 2 * a, a + 1, 0), NegativeVariance);
        assert_eq!(test(a, 2 * a + 1, a, 0), OutsideSphere);
    }
}
