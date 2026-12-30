use std::{fmt, num::NonZeroU32};

use crate::replay::curl::{WorkCurlBlock, WorkCurlRows};

mod kernel;
mod receipt;

use kernel::{BudgetAdjointFailure, BudgetPrimalFailure};
pub use receipt::{ReceiptCurlBudgetError, ReceiptCurlBudgetSystem};

const MAX_DIMENSION: usize = 64;

/// An exact nonnegative upper limit on squared curl in the registered metric.
#[derive(Clone, Copy, Debug)]
pub struct SquaredCurlBudget {
    /// Numerator of the squared limit.
    pub numerator: u32,
    /// Denominator of the squared limit.
    pub denominator: NonZeroU32,
}

/// A factored curl Gram in the common signed edge order.
///
/// For curl component rows `C`, weights `w`, and denominator `m`,
/// the squared energy of `v` is `sum(w[i] * (C v)[i]^2) / m`.
#[derive(Clone, Copy, Debug)]
pub struct CurlBudgetMetric<'a> {
    /// Row-major curl component coefficients, one entry per edge in each row.
    pub coefficients: &'a [i32],
    /// Strictly positive weight numerators, one per component row.
    pub weights: &'a [u32],
    /// Common denominator of the weights.
    pub denominator: NonZeroU32,
}

/// A feasible-work candidate with its claimed exact curl components.
#[derive(Clone, Copy, Debug)]
pub struct CurlBudgetPrimal<'a> {
    /// Edge numerators in the common column order.
    pub edge_numerators: &'a [i64],
    /// Common denominator for the edge and curl numerators.
    pub denominator: NonZeroU32,
    /// Curl component numerators in metric row order.
    pub curl_numerators: &'a [i32],
}

/// An integral lift and signed multiplier for a quantitative lower bound.
///
/// The checker verifies `r = C q` and `C^T diag(w) r = T^T y`, where `q`
/// is the lift, `T` is the cleared work table, and `y` is the multiplier.
/// The multiplier in the physical pairing is `y / m`.
#[derive(Clone, Copy, Debug)]
pub struct CurlBudgetAdjoint<'a> {
    /// Lift `q` in the common edge order.
    pub lift: &'a [i64],
    /// Image `r` in metric row order.
    pub curl_image: &'a [i32],
    /// Multiplier `y` in cleared work row order.
    pub work_multipliers: &'a [i64],
}

/// The witness vector referred to by a shape error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CurlBudgetVector {
    /// Primal edge numerators.
    PrimalEdges,
    /// Primal curl numerators.
    PrimalCurl,
    /// Adjoint lift.
    AdjointLift,
    /// Adjoint curl image.
    AdjointCurl,
    /// Adjoint work multipliers.
    WorkMultipliers,
}

/// Refusal to register the system or establish a conclusion from the witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CurlBudgetError {
    /// The column count exceeds 64.
    ColumnLimit {
        /// Supplied column count.
        actual: usize,
    },
    /// A row count exceeds 64.
    RowLimit {
        /// Table with too many rows.
        block: WorkCurlBlock,
        /// Supplied row count.
        actual: usize,
    },
    /// A table does not match its declared dimensions.
    CoefficientShape {
        /// Table with the wrong length.
        block: WorkCurlBlock,
        /// Expected number of entries.
        expected: usize,
        /// Supplied number of entries.
        actual: usize,
    },
    /// A curl component has a zero weight.
    ZeroWeight {
        /// Index in metric row order.
        row: usize,
    },
    /// A witness vector has the wrong length.
    WitnessShape {
        /// Vector with the wrong length.
        vector: CurlBudgetVector,
        /// Expected number of entries.
        expected: usize,
        /// Supplied number of entries.
        actual: usize,
    },
    /// The primal fails a signed work equation.
    PrimalWorkMismatch {
        /// First failing work row.
        row: usize,
    },
    /// The claimed curl image fails an exact component equation.
    CurlImageMismatch {
        /// First failing curl row.
        row: usize,
    },
    /// The adjoint fails equilibrium on an edge.
    UnbalancedColumn {
        /// First failing column.
        column: usize,
    },
    /// The adjoint gives zero squared curl.
    ZeroAdjointEnergy,
    /// A budget comparison exceeds the signed 128-bit product range.
    ComparisonOutOfRange,
    /// The proposed primal has squared curl above the limit.
    PrimalExceedsBudget,
    /// The adjoint's lower bound is at or below the limit.
    AdjointDoesNotExclude,
}

impl fmt::Display for CurlBudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ColumnLimit { actual } => write!(
                f,
                "curl budget supports at most {MAX_DIMENSION} columns, received {actual}"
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
            Self::ZeroWeight { row } => write!(f, "curl metric weight at row {row} is zero"),
            Self::WitnessShape {
                vector,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} {vector:?} entries, received {actual}"
            ),
            Self::PrimalWorkMismatch { row } => write!(f, "primal fails signed work row {row}"),
            Self::CurlImageMismatch { row } => write!(f, "curl image differs at metric row {row}"),
            Self::UnbalancedColumn { column } => {
                write!(f, "adjoint fails equilibrium at column {column}")
            }
            Self::ZeroAdjointEnergy => f.write_str("adjoint curl energy is zero"),
            Self::ComparisonOutOfRange => f.write_str("curl budget products exceed i128 range"),
            Self::PrimalExceedsBudget => f.write_str("primal curl energy exceeds the budget"),
            Self::AdjointDoesNotExclude => f.write_str("adjoint lower bound is at or below budget"),
        }
    }
}

impl std::error::Error for CurlBudgetError {}

/// Registered signed work equations and a positive diagonal curl metric.
///
/// Conclusions apply to these supplied tables. Geometry assembly binds the
/// signed work rows and factored Gram to a physical instance.
#[derive(Debug)]
pub struct CurlBudgetSystem<'a> {
    columns: usize,
    work: WorkCurlRows<'a>,
    metric: kernel::Metric<'a>,
}

impl<'a> CurlBudgetSystem<'a> {
    /// Register at most 64 columns and 64 rows per table. Empty tables are valid.
    pub fn new(
        columns: usize,
        work: WorkCurlRows<'a>,
        metric: CurlBudgetMetric<'a>,
    ) -> Result<Self, CurlBudgetError> {
        let metric = register_tables(columns, work.rhs.len(), work.coefficients.len(), metric)?;
        Ok(Self {
            columns,
            work,
            metric,
        })
    }

    /// Certify that the supplied primal satisfies the work and meets the budget.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        witness: CurlBudgetPrimal<'_>,
    ) -> Result<(), CurlBudgetError> {
        check_shape(
            CurlBudgetVector::PrimalEdges,
            self.columns,
            witness.edge_numerators.len(),
        )?;
        check_shape(
            CurlBudgetVector::PrimalCurl,
            self.metric.weights.len(),
            witness.curl_numerators.len(),
        )?;
        let primal = kernel::Primal {
            edge_numerators: witness.edge_numerators,
            denominator: witness.denominator.get(),
            curl_numerators: witness.curl_numerators,
        };
        match kernel::primal_failure(
            self.columns,
            &self.work,
            &self.metric,
            &primal,
            budget.into(),
        ) {
            None => Ok(()),
            Some(BudgetPrimalFailure::Work(row)) => {
                Err(CurlBudgetError::PrimalWorkMismatch { row })
            }
            Some(BudgetPrimalFailure::Curl(row)) => Err(CurlBudgetError::CurlImageMismatch { row }),
            Some(BudgetPrimalFailure::ComparisonOutOfRange) => {
                Err(CurlBudgetError::ComparisonOutOfRange)
            }
            Some(BudgetPrimalFailure::OverBudget) => Err(CurlBudgetError::PrimalExceedsBudget),
        }
    }

    /// Certify that every field satisfying the work has squared curl above the budget.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: CurlBudgetAdjoint<'_>,
    ) -> Result<(), CurlBudgetError> {
        check_shape(
            CurlBudgetVector::AdjointLift,
            self.columns,
            witness.lift.len(),
        )?;
        check_shape(
            CurlBudgetVector::AdjointCurl,
            self.metric.weights.len(),
            witness.curl_image.len(),
        )?;
        check_shape(
            CurlBudgetVector::WorkMultipliers,
            self.work.rhs.len(),
            witness.work_multipliers.len(),
        )?;
        let adjoint = kernel::Adjoint {
            lift: witness.lift,
            curl_image: witness.curl_image,
            work_multipliers: witness.work_multipliers,
        };
        match kernel::adjoint_failure(
            self.columns,
            &self.work,
            &self.metric,
            &adjoint,
            budget.into(),
        ) {
            None => Ok(()),
            Some(BudgetAdjointFailure::Curl(row)) => {
                Err(CurlBudgetError::CurlImageMismatch { row })
            }
            Some(BudgetAdjointFailure::Unbalanced(column)) => {
                Err(CurlBudgetError::UnbalancedColumn { column })
            }
            Some(BudgetAdjointFailure::ZeroEnergy) => Err(CurlBudgetError::ZeroAdjointEnergy),
            Some(BudgetAdjointFailure::ComparisonOutOfRange) => {
                Err(CurlBudgetError::ComparisonOutOfRange)
            }
            Some(BudgetAdjointFailure::DoesNotExclude) => {
                Err(CurlBudgetError::AdjointDoesNotExclude)
            }
        }
    }
}

fn register_tables(
    columns: usize,
    work_rows: usize,
    work_entries: usize,
    metric: CurlBudgetMetric<'_>,
) -> Result<kernel::Metric<'_>, CurlBudgetError> {
    if columns > MAX_DIMENSION {
        return Err(CurlBudgetError::ColumnLimit { actual: columns });
    }
    let tables = [
        (WorkCurlBlock::Work, work_rows, work_entries),
        (
            WorkCurlBlock::Curl,
            metric.weights.len(),
            metric.coefficients.len(),
        ),
    ];
    for (block, rows, entries) in tables {
        if rows > MAX_DIMENSION {
            return Err(CurlBudgetError::RowLimit {
                block,
                actual: rows,
            });
        }
        let expected = columns * rows;
        if entries != expected {
            return Err(CurlBudgetError::CoefficientShape {
                block,
                expected,
                actual: entries,
            });
        }
    }
    if let Some(row) = metric.weights.iter().position(|&weight| weight == 0) {
        return Err(CurlBudgetError::ZeroWeight { row });
    }
    Ok(kernel::Metric {
        coefficients: metric.coefficients,
        weights: metric.weights,
        denominator: metric.denominator.get(),
    })
}

impl From<SquaredCurlBudget> for kernel::Threshold {
    fn from(budget: SquaredCurlBudget) -> Self {
        Self {
            numerator: budget.numerator,
            denominator: budget.denominator.get(),
        }
    }
}

fn check_shape(
    vector: CurlBudgetVector,
    expected: usize,
    actual: usize,
) -> Result<(), CurlBudgetError> {
    if expected == actual {
        Ok(())
    } else {
        Err(CurlBudgetError::WitnessShape {
            vector,
            expected,
            actual,
        })
    }
}
