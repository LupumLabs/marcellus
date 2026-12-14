//! Deterministic verifier for nonnegative rational invariant-box orbit covers.
//!
//! Given a square nonnegative rational step matrix `A`, nonnegative upper box
//! corner `u`, anchor `a`, and diagonal retention weight `alpha`, if:
//! 1. `0 < alpha < 1`,
//! 2. `0 <= a_i <= u_i` for every coordinate `i`,
//! 3. `A_{ij} >= 0` for all `i, j` and `A_{ii} >= alpha` for every `i`, and
//! 4. `(A u)_i <= u_i` for every row `i`,
//!
//! then `(A - alpha I) / (1 - alpha)` is nonnegative and maps the box `[0, u]`
//! into itself, so every power `A^t a` (`t >= 0`) lies in `[0, u]` and retains
//! positive weight `alpha^t` at `a` with the residual in the convex hull of the
//! box corners.

use core::fmt;

use crate::rational::Rational;

/// Proof-carrying summary returned only after all invariant-box checks succeed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedOrbitBox {
    dimension: usize,
    weight: Rational,
}

impl VerifiedOrbitBox {
    /// Checked coordinate dimension (`>= 1`).
    #[must_use]
    pub const fn dimension(self) -> usize {
        self.dimension
    }

    /// Checked diagonal retention floor `alpha` satisfying `0 < alpha < 1`.
    #[must_use]
    pub const fn weight(self) -> Rational {
        self.weight
    }
}

/// Deterministic failure reason from [`verify_orbit_box`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrbitBoxError {
    /// Dimension must be at least 1.
    EmptyDimension,
    /// `step` slice length did not equal `dimension * dimension`.
    StepLength {
        /// Expected row-major length (`dimension * dimension`).
        expected: usize,
        /// Supplied slice length.
        actual: usize,
    },
    /// `upper` slice length did not equal `dimension`.
    UpperLength {
        /// Expected length.
        expected: usize,
        /// Supplied slice length.
        actual: usize,
    },
    /// `anchor` slice length did not equal `dimension`.
    AnchorLength {
        /// Expected length.
        expected: usize,
        /// Supplied slice length.
        actual: usize,
    },
    /// Retention weight `alpha` failed `0 < alpha < 1`.
    WeightOutOfRange,
    /// Upper box coordinate `upper[index]` was negative.
    NegativeUpper {
        /// First failing coordinate index.
        index: usize,
    },
    /// Anchor coordinate `anchor[index]` fell outside `[0, upper[index]]`.
    AnchorOutOfBox {
        /// First failing coordinate index.
        index: usize,
    },
    /// Step matrix entry `A[row, col]` was negative.
    NegativeStepEntry {
        /// First failing row index.
        row: usize,
        /// First failing column index.
        col: usize,
    },
    /// Diagonal entry `A[index, index]` was strictly below `weight`.
    DiagonalBelowWeight {
        /// First failing diagonal index.
        index: usize,
    },
    /// Row image `(A u)[row]` strictly exceeded `upper[row]`.
    RowExceedsUpper {
        /// First failing row index.
        row: usize,
    },
    /// Exact bounded arithmetic overflowed during verification.
    Overflow,
}

impl fmt::Display for OrbitBoxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyDimension => write!(f, "orbit box dimension must be positive"),
            Self::StepLength { expected, actual } => {
                write!(
                    f,
                    "step matrix length {actual} does not match expected {expected}"
                )
            }
            Self::UpperLength { expected, actual } => {
                write!(
                    f,
                    "upper corner length {actual} does not match expected {expected}"
                )
            }
            Self::AnchorLength { expected, actual } => {
                write!(
                    f,
                    "anchor length {actual} does not match expected {expected}"
                )
            }
            Self::WeightOutOfRange => write!(f, "retention weight must satisfy 0 < alpha < 1"),
            Self::NegativeUpper { index } => {
                write!(f, "upper box coordinate {index} is negative")
            }
            Self::AnchorOutOfBox { index } => {
                write!(
                    f,
                    "anchor coordinate {index} lies outside [0, upper[{index}]]"
                )
            }
            Self::NegativeStepEntry { row, col } => {
                write!(f, "step matrix entry ({row}, {col}) is negative")
            }
            Self::DiagonalBelowWeight { index } => {
                write!(
                    f,
                    "step matrix diagonal ({index}, {index}) is below retention weight"
                )
            }
            Self::RowExceedsUpper { row } => {
                write!(f, "row image (A * u)[{row}] exceeds upper[{row}]")
            }
            Self::Overflow => write!(f, "exact bounded arithmetic overflowed"),
        }
    }
}

/// Deterministically verify a rational invariant-box orbit certificate.
///
/// Checks are performed in fixed order: dimensions, retention weight
/// `0 < weight < 1`, upper-corner nonnegativity, anchor box containment,
/// row-by-row matrix nonnegativity and diagonal retention `A[i, i] >= weight`,
/// and finally row-by-row invariance `(A u)[i] <= u[i]`.
pub fn verify_orbit_box(
    dimension: usize,
    step: &[Rational],
    upper: &[Rational],
    anchor: &[Rational],
    weight: Rational,
) -> Result<VerifiedOrbitBox, OrbitBoxError> {
    if dimension == 0 {
        return Err(OrbitBoxError::EmptyDimension);
    }
    let Some(expected_step) = dimension.checked_mul(dimension) else {
        return Err(OrbitBoxError::Overflow);
    };
    if step.len() != expected_step {
        return Err(OrbitBoxError::StepLength {
            expected: expected_step,
            actual: step.len(),
        });
    }
    if upper.len() != dimension {
        return Err(OrbitBoxError::UpperLength {
            expected: dimension,
            actual: upper.len(),
        });
    }
    if anchor.len() != dimension {
        return Err(OrbitBoxError::AnchorLength {
            expected: dimension,
            actual: anchor.len(),
        });
    }

    let weight_lt_one = match weight.checked_lt(Rational::ONE) {
        Some(v) => v,
        None => return Err(OrbitBoxError::Overflow),
    };
    if !weight.is_positive() || !weight_lt_one {
        return Err(OrbitBoxError::WeightOutOfRange);
    }

    check_upper_nonneg(dimension, upper)?;
    check_anchor_in_box(dimension, upper, anchor)?;
    check_step_entries(dimension, step, weight)?;
    check_all_rows(dimension, step, upper)?;

    Ok(VerifiedOrbitBox { dimension, weight })
}

fn check_upper_nonneg(dimension: usize, upper: &[Rational]) -> Result<(), OrbitBoxError> {
    let mut i = 0;
    while i < dimension {
        if upper[i].is_negative() {
            return Err(OrbitBoxError::NegativeUpper { index: i });
        }
        i += 1;
    }
    Ok(())
}

fn check_anchor_in_box(
    dimension: usize,
    upper: &[Rational],
    anchor: &[Rational],
) -> Result<(), OrbitBoxError> {
    let mut i = 0;
    while i < dimension {
        let anchor_le_upper = match anchor[i].checked_le(upper[i]) {
            Some(v) => v,
            None => return Err(OrbitBoxError::Overflow),
        };
        if anchor[i].is_negative() || !anchor_le_upper {
            return Err(OrbitBoxError::AnchorOutOfBox { index: i });
        }
        i += 1;
    }
    Ok(())
}

fn check_step_entries(
    dimension: usize,
    step: &[Rational],
    weight: Rational,
) -> Result<(), OrbitBoxError> {
    let total = step.len();
    let mut idx = 0;
    while idx < total {
        let row = idx / dimension;
        let col = idx % dimension;
        let entry = step[idx];
        if entry.is_negative() {
            return Err(OrbitBoxError::NegativeStepEntry { row, col });
        }
        if row == col {
            let diag_ge = match entry.checked_ge(weight) {
                Some(v) => v,
                None => return Err(OrbitBoxError::Overflow),
            };
            if !diag_ge {
                return Err(OrbitBoxError::DiagonalBelowWeight { index: row });
            }
        }
        idx += 1;
    }
    Ok(())
}

fn check_all_rows(
    dimension: usize,
    step: &[Rational],
    upper: &[Rational],
) -> Result<(), OrbitBoxError> {
    let mut row = 0;
    while row < dimension {
        check_orbit_row(dimension, row, step, upper)?;
        row += 1;
    }
    Ok(())
}

fn check_orbit_row(
    dimension: usize,
    row: usize,
    step: &[Rational],
    upper: &[Rational],
) -> Result<(), OrbitBoxError> {
    let mut row_sum = Rational::ZERO;
    let mut col = 0;
    while col < dimension {
        let entry = step[row * dimension + col];
        let Some(term) = entry.checked_mul(upper[col]) else {
            return Err(OrbitBoxError::Overflow);
        };
        let Some(next_sum) = row_sum.checked_add(term) else {
            return Err(OrbitBoxError::Overflow);
        };
        row_sum = next_sum;
        col += 1;
    }
    let row_ok = match row_sum.checked_le(upper[row]) {
        Some(v) => v,
        None => return Err(OrbitBoxError::Overflow),
    };
    if !row_ok {
        return Err(OrbitBoxError::RowExceedsUpper { row });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: u64) -> Rational {
        Rational::from_word(n, d).unwrap()
    }

    fn cluster_step(mu: Rational, e: Rational) -> [Rational; 9] {
        let plus = mu.checked_add(e).unwrap();
        let minus = mu.checked_sub(e).unwrap();
        let z = Rational::ZERO;
        [plus, e, z, e, minus, z, z, z, mu]
    }

    #[test]
    fn coalescing_pair_unit_box_succeeds() {
        let mu = q(1, 2);
        let alpha = q(1, 4);
        let anchor = [Rational::ONE, Rational::ZERO, Rational::ONE];
        let unit = [Rational::ONE, Rational::ONE, Rational::ONE];
        for num in [0_i64, 1, 2, 4] {
            let e = q(num, 16);
            let step = cluster_step(mu, e);
            let verified = verify_orbit_box(3, &step, &unit, &anchor, alpha).unwrap();
            assert_eq!(verified.dimension(), 3);
            assert_eq!(verified.weight(), alpha);
        }
    }

    #[test]
    fn slow_damping_unit_box_fails_and_scaled_box_succeeds() {
        // mu = 1 - d, e = 2d/3 with d = 1/4: unit box fails row 0, corner (2, 1, 1) binds.
        let d = q(1, 4);
        let mu = Rational::ONE.checked_sub(d).unwrap();
        let e = q(2, 3).checked_mul(d).unwrap();
        let step = cluster_step(mu, e);
        let alpha = q(1, 4);
        let anchor = [Rational::ONE, Rational::ZERO, Rational::ONE];

        let unit = [Rational::ONE, Rational::ONE, Rational::ONE];
        assert_eq!(
            verify_orbit_box(3, &step, &unit, &anchor, alpha),
            Err(OrbitBoxError::RowExceedsUpper { row: 0 })
        );

        let scaled = [Rational::from_int(2), Rational::ONE, Rational::ONE];
        assert!(verify_orbit_box(3, &step, &scaled, &anchor, alpha).is_ok());
    }

    #[test]
    fn rejects_invalid_weight_anchor_and_matrix_entries() {
        let id = [Rational::ONE];
        let u = [Rational::ONE];
        let a = [Rational::ONE];
        assert_eq!(
            verify_orbit_box(0, &[], &[], &[], q(1, 2)),
            Err(OrbitBoxError::EmptyDimension)
        );
        assert_eq!(
            verify_orbit_box(1, &id, &u, &a, Rational::ZERO),
            Err(OrbitBoxError::WeightOutOfRange)
        );
        assert_eq!(
            verify_orbit_box(1, &id, &u, &a, Rational::ONE),
            Err(OrbitBoxError::WeightOutOfRange)
        );
        assert_eq!(
            verify_orbit_box(1, &id, &[q(-1, 1)], &a, q(1, 2)),
            Err(OrbitBoxError::NegativeUpper { index: 0 })
        );
        assert_eq!(
            verify_orbit_box(1, &id, &u, &[q(2, 1)], q(1, 2)),
            Err(OrbitBoxError::AnchorOutOfBox { index: 0 })
        );
        assert_eq!(
            verify_orbit_box(1, &[q(-1, 2)], &u, &a, q(1, 2)),
            Err(OrbitBoxError::NegativeStepEntry { row: 0, col: 0 })
        );
        assert_eq!(
            verify_orbit_box(1, &[q(1, 4)], &u, &a, q(1, 2)),
            Err(OrbitBoxError::DiagonalBelowWeight { index: 0 })
        );
    }

    #[test]
    fn upper_nonnegativity_precedes_anchor_containment() {
        let id = [Rational::ONE, Rational::ZERO, Rational::ZERO, Rational::ONE];
        let upper = [Rational::ONE, Rational::from_int(-1)];
        let anchor = [Rational::from_int(2), Rational::ZERO];
        assert_eq!(
            verify_orbit_box(2, &id, &upper, &anchor, q(1, 2)),
            Err(OrbitBoxError::NegativeUpper { index: 1 })
        );
    }

    #[test]
    fn matrix_entry_checks_precede_row_invariance_checks() {
        // Row 0 violates (A u)[0] <= u[0], while row 1 has a negative entry.
        // Entry/diagonal checks must finish across all rows before row sums fail.
        let step = [
            Rational::from_int(2),
            Rational::ZERO,
            Rational::ZERO,
            Rational::from_int(-1),
        ];
        let upper = [Rational::ONE, Rational::ONE];
        let anchor = [Rational::ZERO, Rational::ZERO];
        assert_eq!(
            verify_orbit_box(2, &step, &upper, &anchor, q(1, 2)),
            Err(OrbitBoxError::NegativeStepEntry { row: 1, col: 1 })
        );

        // Similarly, a low diagonal in row 1 beats a row-sum excess in row 0.
        let low_diag = [
            Rational::from_int(2),
            Rational::ZERO,
            Rational::ZERO,
            q(1, 4),
        ];
        assert_eq!(
            verify_orbit_box(2, &low_diag, &upper, &anchor, q(1, 2)),
            Err(OrbitBoxError::DiagonalBelowWeight { index: 1 })
        );
    }

    #[test]
    fn rejects_mismatched_lengths_and_arithmetic_overflow() {
        let half = q(1, 2);
        let one = Rational::ONE;
        let zero = Rational::ZERO;
        assert_eq!(
            verify_orbit_box(usize::MAX, &[], &[], &[], half),
            Err(OrbitBoxError::Overflow)
        );
        assert_eq!(
            verify_orbit_box(2, &[one, zero, zero], &[one, one], &[zero, zero], half),
            Err(OrbitBoxError::StepLength {
                expected: 4,
                actual: 3,
            })
        );
        assert_eq!(
            verify_orbit_box(2, &[one, zero, zero, one], &[one], &[zero, zero], half),
            Err(OrbitBoxError::UpperLength {
                expected: 2,
                actual: 1,
            })
        );
        assert_eq!(
            verify_orbit_box(2, &[one, zero, zero, one], &[one, one], &[zero], half),
            Err(OrbitBoxError::AnchorLength {
                expected: 2,
                actual: 1,
            })
        );

        // Valid shape, nonnegativity, and diagonal pass; row multiplication overflows i128.
        let huge = Rational::new(i128::MAX, 1).unwrap();
        assert_eq!(
            verify_orbit_box(1, &[huge], &[Rational::from_int(2)], &[zero], half),
            Err(OrbitBoxError::Overflow)
        );

        // Valid shape and products succeed; row accumulation (i128::MAX + 1) overflows i128.
        assert_eq!(
            verify_orbit_box(2, &[one, one, zero, one], &[huge, one], &[zero, zero], half),
            Err(OrbitBoxError::Overflow)
        );
    }
}
