use std::{fmt, num::NonZeroU64};

pub(crate) mod kernel;

use kernel::{DualFailure, PrimalFailure};

const MAX_DIMENSION: usize = 64;

/// One block of denominator-cleared equations with a common column order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkCurlRows<'a> {
    /// Coefficients in row-major order, with one entry per column in each row.
    pub coefficients: &'a [i32],
    /// Right-hand sides in row order. This length is the number of rows.
    pub rhs: &'a [i32],
}

/// Which equations of a work/curl system a diagnostic refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkCurlBlock {
    /// Work equations.
    Work,
    /// Curl equations.
    Curl,
}

/// Refusal to register work/curl equations or verify a proposed certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkCurlError {
    /// The number of columns exceeds 64.
    ColumnLimit {
        /// Supplied number of columns.
        actual: usize,
    },
    /// The number of rows in a block exceeds 64.
    RowLimit {
        /// Block with too many rows.
        block: WorkCurlBlock,
        /// Supplied number of rows.
        actual: usize,
    },
    /// A coefficient table does not have one entry per column in each row.
    CoefficientShape {
        /// Block with the wrong table length.
        block: WorkCurlBlock,
        /// Expected number of coefficients.
        expected: usize,
        /// Supplied number of coefficients.
        actual: usize,
    },
    /// The primal numerator vector does not have one entry per column.
    PrimalShape {
        /// Expected number of numerators.
        expected: usize,
        /// Supplied number of numerators.
        actual: usize,
    },
    /// A dual weight vector does not have one entry per row.
    DualShape {
        /// Block with the wrong number of weights.
        block: WorkCurlBlock,
        /// Expected number of weights.
        expected: usize,
        /// Supplied number of weights.
        actual: usize,
    },
    /// The first row that the primal certificate fails to satisfy.
    PrimalMismatch {
        /// Block containing the mismatching row.
        block: WorkCurlBlock,
        /// Zero-based index in the block.
        row: usize,
    },
    /// The first column whose weighted sum is nonzero.
    DualNonzeroColumn {
        /// Zero-based index in the common column order.
        column: usize,
    },
    /// The weighted sum of the right-hand sides is zero.
    DualZeroPairing,
}

impl fmt::Display for WorkCurlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ColumnLimit { actual } => write!(
                f,
                "work/curl supports at most {MAX_DIMENSION} columns, received {actual}"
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
            Self::PrimalShape { expected, actual } => write!(
                f,
                "expected {expected} primal numerators, received {actual}"
            ),
            Self::DualShape {
                block,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} {block:?} dual weights, received {actual}"
            ),
            Self::PrimalMismatch { block, row } => {
                write!(f, "primal certificate fails to satisfy {block:?} row {row}")
            }
            Self::DualNonzeroColumn { column } => {
                write!(f, "dual certificate leaves column {column} nonzero")
            }
            Self::DualZeroPairing => {
                f.write_str("dual certificate has zero right-hand-side pairing")
            }
        }
    }
}

impl std::error::Error for WorkCurlError {}

/// A registered pair of exact work and curl equation blocks.
///
/// Certificate verdicts apply to the supplied coefficient and right-hand-side
/// tables. The caller supplies any equations assembled from its mesh.
#[derive(Debug)]
pub struct WorkCurlSystem<'a> {
    columns: usize,
    work: WorkCurlRows<'a>,
    curl: WorkCurlRows<'a>,
}

impl<'a> WorkCurlSystem<'a> {
    /// Register two borrowed blocks with at most 64 columns and 64 rows per block.
    ///
    /// Zero columns and empty blocks are valid. Each block must supply exactly
    /// its row count times the common column count coefficients.
    pub fn new(
        columns: usize,
        work: WorkCurlRows<'a>,
        curl: WorkCurlRows<'a>,
    ) -> Result<Self, WorkCurlError> {
        if columns > MAX_DIMENSION {
            return Err(WorkCurlError::ColumnLimit { actual: columns });
        }
        let blocks = [(WorkCurlBlock::Work, work), (WorkCurlBlock::Curl, curl)];
        for (block, rows) in blocks {
            let actual = rows.rhs.len();
            if actual > MAX_DIMENSION {
                return Err(WorkCurlError::RowLimit { block, actual });
            }
        }
        for (block, rows) in blocks {
            let expected = rows.rhs.len() * columns;
            let actual = rows.coefficients.len();
            if actual != expected {
                return Err(WorkCurlError::CoefficientShape {
                    block,
                    expected,
                    actual,
                });
            }
        }
        Ok(Self {
            columns,
            work,
            curl,
        })
    }

    /// Verify that the rational vector satisfies every registered equation.
    ///
    /// Each rational entry is its numerator divided by the same positive
    /// denominator. A row mismatch reports the first one in work-then-curl order.
    pub fn check_primal(
        &self,
        numerators: &[i64],
        denominator: NonZeroU64,
    ) -> Result<(), WorkCurlError> {
        if numerators.len() != self.columns {
            return Err(WorkCurlError::PrimalShape {
                expected: self.columns,
                actual: numerators.len(),
            });
        }
        match kernel::primal_failure(
            self.columns,
            &self.work,
            &self.curl,
            numerators,
            denominator.get(),
        ) {
            Some(PrimalFailure::Work(row)) => Err(WorkCurlError::PrimalMismatch {
                block: WorkCurlBlock::Work,
                row,
            }),
            Some(PrimalFailure::Curl(row)) => Err(WorkCurlError::PrimalMismatch {
                block: WorkCurlBlock::Curl,
                row,
            }),
            None => Ok(()),
        }
    }

    /// Verify that integer row weights certify inconsistency of the equations.
    ///
    /// The weighted sum across the two blocks must vanish at every column
    /// and give a nonzero right-hand side.
    pub fn check_dual(
        &self,
        work_weights: &[i64],
        curl_weights: &[i64],
    ) -> Result<(), WorkCurlError> {
        for (block, expected, actual) in [
            (WorkCurlBlock::Work, self.work.rhs.len(), work_weights.len()),
            (WorkCurlBlock::Curl, self.curl.rhs.len(), curl_weights.len()),
        ] {
            if actual != expected {
                return Err(WorkCurlError::DualShape {
                    block,
                    expected,
                    actual,
                });
            }
        }
        match kernel::dual_failure(
            self.columns,
            &self.work,
            &self.curl,
            work_weights,
            curl_weights,
        ) {
            Some(DualFailure::NonzeroColumn(column)) => {
                Err(WorkCurlError::DualNonzeroColumn { column })
            }
            Some(DualFailure::ZeroPairing) => Err(WorkCurlError::DualZeroPairing),
            None => Ok(()),
        }
    }
}
