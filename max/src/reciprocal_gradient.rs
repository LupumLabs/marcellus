use std::{fmt, num::NonZeroU32};

mod kernel;

use kernel::Verdict;

const MAX_DIMENSION: usize = 64;

/// A positive rational multiplier on one squared affine residual.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GradientDefectWeight {
    /// Positive numerator of the row weight.
    pub numerator: u64,
    /// Positive denominator of the row weight.
    pub denominator: u64,
}

/// One block of denominator-cleared affine residuals `L F - b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GradientDefectRows<'a> {
    /// Row-major coefficients of `L` in the common signed edge order.
    pub coefficients: &'a [i32],
    /// Right-hand sides `b`. This length is the number of rows.
    pub rhs: &'a [i32],
    /// Positive weights in row order, including any scale from clearing row denominators.
    pub weights: &'a [GradientDefectWeight],
}

/// Claimed residual and weighted residual numerators for one block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GradientDefectResidual<'a> {
    /// Numerators of `L F - b` over the candidate edge denominator.
    pub numerators: &'a [i32],
    /// Numerators of the weighted residuals over both witness denominators.
    pub weighted_numerators: &'a [i64],
}

/// A rational edge matrix and its claimed residual data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GradientDefectWitness<'a> {
    /// Candidate edge numerators in the registered column order.
    pub edge_numerators: &'a [i64],
    /// Common denominator of the edge matrix and unweighted residuals.
    pub edge_denominator: NonZeroU32,
    /// Claimed forward residuals.
    pub forward: GradientDefectResidual<'a>,
    /// Claimed reverse residuals.
    pub reverse: GradientDefectResidual<'a>,
    /// Additional common denominator of the weighted residuals.
    pub weight_denominator: NonZeroU32,
}

/// The exact minimum of the weighted sum of squared residuals.
#[derive(Clone, Copy, Debug)]
pub struct GradientDefectMinimum {
    numerator: u128,
    denominator: u128,
}

impl GradientDefectMinimum {
    /// Return the numerator of the unreduced minimum.
    pub const fn numerator(&self) -> u128 {
        self.numerator
    }

    /// Return the positive denominator of the unreduced minimum.
    pub const fn denominator(&self) -> u128 {
        self.denominator
    }
}

/// Which residual block a diagnostic refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GradientDefectBlock {
    /// Forward residuals.
    Forward,
    /// Reverse residuals.
    Reverse,
}

/// Refusal to register a residual system or verify a proposed minimum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GradientDefectError {
    /// The number of columns exceeds 64.
    ColumnLimit {
        /// Supplied number of columns.
        actual: usize,
    },
    /// The number of rows in a block exceeds 64.
    RowLimit {
        /// Block with too many rows.
        block: GradientDefectBlock,
        /// Supplied number of rows.
        actual: usize,
    },
    /// A coefficient table does not have one entry per column in each row.
    CoefficientShape {
        /// Block with the wrong table length.
        block: GradientDefectBlock,
        /// Expected number of coefficients.
        expected: usize,
        /// Supplied number of coefficients.
        actual: usize,
    },
    /// A registered weight table does not have one entry per row.
    WeightShape {
        /// Block with the wrong number of weights.
        block: GradientDefectBlock,
        /// Expected number of weights.
        expected: usize,
        /// Supplied number of weights.
        actual: usize,
    },
    /// A registered weight has a zero numerator or denominator.
    InvalidWeight {
        /// Block with the invalid weight.
        block: GradientDefectBlock,
        /// Zero-based row index in the block.
        row: usize,
    },
    /// The candidate edge vector does not have one entry per column.
    EdgeShape {
        /// Expected number of numerators.
        expected: usize,
        /// Supplied number of numerators.
        actual: usize,
    },
    /// A residual numerator vector does not have one entry per row.
    ResidualShape {
        /// Block with the wrong number of numerators.
        block: GradientDefectBlock,
        /// Expected number of numerators.
        expected: usize,
        /// Supplied number of numerators.
        actual: usize,
    },
    /// A weighted residual numerator vector does not have one entry per row.
    WeightedResidualShape {
        /// Block with the wrong number of numerators.
        block: GradientDefectBlock,
        /// Expected number of numerators.
        expected: usize,
        /// Supplied number of numerators.
        actual: usize,
    },
    /// A claimed residual differs from the registered affine residual.
    ResidualMismatch {
        /// Block with the mismatching residual.
        block: GradientDefectBlock,
        /// Zero-based row index in the block.
        row: usize,
    },
    /// A claimed weighted residual differs from the residual times its registered weight.
    WeightMismatch {
        /// Block with the mismatching weighted residual.
        block: GradientDefectBlock,
        /// Zero-based row index in the block.
        row: usize,
    },
    /// A column of the joint normal equations is nonzero.
    NonzeroNormalColumn {
        /// Zero-based index in the common column order.
        column: usize,
    },
}

impl fmt::Display for GradientDefectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ColumnLimit { actual } => write!(
                f,
                "reciprocal gradient supports at most {MAX_DIMENSION} columns, received {actual}"
            ),
            Self::RowLimit { block, actual } => write!(
                f,
                "{block:?} supports at most {MAX_DIMENSION} rows, received {actual}"
            ),
            Self::CoefficientShape {
                block,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} {block:?} coefficients, received {actual}"
            ),
            Self::WeightShape {
                block,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} {block:?} weights, received {actual}"
            ),
            Self::InvalidWeight { block, row } => {
                write!(f, "weight in {block:?} row {row} must be positive")
            }
            Self::EdgeShape { expected, actual } => {
                write!(f, "expected {expected} edge numerators, received {actual}")
            }
            Self::ResidualShape {
                block,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} {block:?} residual numerators, received {actual}"
            ),
            Self::WeightedResidualShape {
                block,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} {block:?} weighted residual numerators, received {actual}"
            ),
            Self::ResidualMismatch { block, row } => {
                write!(f, "residual mismatch in {block:?} row {row}")
            }
            Self::WeightMismatch { block, row } => {
                write!(f, "weighted residual mismatch in {block:?} row {row}")
            }
            Self::NonzeroNormalColumn { column } => {
                write!(f, "joint normal equation is nonzero at column {column}")
            }
        }
    }
}

impl std::error::Error for GradientDefectError {}

/// A registered pair of exact reciprocal gradient residual blocks.
///
/// The caller assembles the residual tables, weights, and common signed edge
/// order from its meshes. The certified minimum applies to these tables.
#[derive(Debug)]
pub struct ReciprocalGradientSystem<'a> {
    columns: usize,
    forward: GradientDefectRows<'a>,
    reverse: GradientDefectRows<'a>,
}

impl<'a> ReciprocalGradientSystem<'a> {
    /// Register borrowed residual blocks with at most 64 columns and 64 rows per block.
    ///
    /// Zero columns and empty blocks are valid. Each block must supply a
    /// rectangular coefficient table and one positive weight per row.
    pub fn new(
        columns: usize,
        forward: GradientDefectRows<'a>,
        reverse: GradientDefectRows<'a>,
    ) -> Result<Self, GradientDefectError> {
        if columns > MAX_DIMENSION {
            return Err(GradientDefectError::ColumnLimit { actual: columns });
        }
        let blocks = [
            (GradientDefectBlock::Forward, forward),
            (GradientDefectBlock::Reverse, reverse),
        ];
        for (block, rows) in blocks {
            let actual = rows.rhs.len();
            if actual > MAX_DIMENSION {
                return Err(GradientDefectError::RowLimit { block, actual });
            }
        }
        for (block, rows) in blocks {
            let expected = rows.rhs.len() * columns;
            let actual = rows.coefficients.len();
            if actual != expected {
                return Err(GradientDefectError::CoefficientShape {
                    block,
                    expected,
                    actual,
                });
            }
            let expected = rows.rhs.len();
            let actual = rows.weights.len();
            if actual != expected {
                return Err(GradientDefectError::WeightShape {
                    block,
                    expected,
                    actual,
                });
            }
        }
        for (block, rows) in blocks {
            for (row, weight) in rows.weights.iter().enumerate() {
                if weight.numerator == 0 || weight.denominator == 0 {
                    return Err(GradientDefectError::InvalidWeight { block, row });
                }
            }
        }
        Ok(Self {
            columns,
            forward,
            reverse,
        })
    }

    /// Verify an exact global minimum of the joint weighted sum of squared residuals.
    ///
    /// The candidate `F = x / d` supplies `r = L x - d b` and weighted
    /// numerators `z` with `w r = z / lambda`. Here `d` is the edge denominator
    /// and `lambda` is the weight denominator. After checking these equalities
    /// in forward-then-reverse order at each stage, the verifier checks that
    /// `L^T z = 0` across both blocks and returns `sum(r z) / (d^2 lambda)`.
    pub fn check_minimum(
        &self,
        witness: GradientDefectWitness<'_>,
    ) -> Result<GradientDefectMinimum, GradientDefectError> {
        if witness.edge_numerators.len() != self.columns {
            return Err(GradientDefectError::EdgeShape {
                expected: self.columns,
                actual: witness.edge_numerators.len(),
            });
        }
        for (block, expected, residual) in [
            (
                GradientDefectBlock::Forward,
                self.forward.rhs.len(),
                witness.forward,
            ),
            (
                GradientDefectBlock::Reverse,
                self.reverse.rhs.len(),
                witness.reverse,
            ),
        ] {
            let actual = residual.numerators.len();
            if actual != expected {
                return Err(GradientDefectError::ResidualShape {
                    block,
                    expected,
                    actual,
                });
            }
            let actual = residual.weighted_numerators.len();
            if actual != expected {
                return Err(GradientDefectError::WeightedResidualShape {
                    block,
                    expected,
                    actual,
                });
            }
        }
        let candidate = kernel::Candidate {
            edge_numerators: witness.edge_numerators,
            edge_denominator: witness.edge_denominator.get(),
            forward: witness.forward,
            reverse: witness.reverse,
            weight_denominator: witness.weight_denominator.get(),
        };
        match kernel::verify(self.columns, &self.forward, &self.reverse, &candidate) {
            Verdict::ResidualMismatch(block, row) => {
                Err(GradientDefectError::ResidualMismatch { block, row })
            }
            Verdict::WeightMismatch(block, row) => {
                Err(GradientDefectError::WeightMismatch { block, row })
            }
            Verdict::NonzeroNormalColumn(column) => {
                Err(GradientDefectError::NonzeroNormalColumn { column })
            }
            Verdict::Minimum(numerator, denominator) => Ok(GradientDefectMinimum {
                numerator,
                denominator,
            }),
        }
    }
}
