use std::{fmt, num::NonZeroU32};

use crate::replay::curl::{FrozenWorkReceipt, FrozenWorkSource, WorkCurlRows};

use super::{
    CurlBudgetAdjoint, CurlBudgetError, CurlBudgetMetric, CurlBudgetPrimal, CurlBudgetSystem,
    MAX_DIMENSION, SquaredCurlBudget, register_tables,
};

mod kernel;

use kernel::ReceiptRhsClearing;

/// Failure to register a curl-budget system from a frozen receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptCurlBudgetError {
    /// The receipt belongs to a different source registration.
    ForeignReceipt,
    /// There must be one clearing scale for each frozen moment.
    RowScaleShape {
        /// Number of frozen moments.
        expected: usize,
        /// Supplied number of clearing scales.
        actual: usize,
    },
    /// The scale leaves a fractional right-hand side.
    FractionalRhs {
        /// First affected work row.
        row: usize,
    },
    /// The scaled moment is outside the signed 32-bit word range.
    RhsOutOfRange {
        /// First affected work row.
        row: usize,
    },
    /// The target tables fail curl-budget registration.
    CurlBudget(CurlBudgetError),
}

impl fmt::Display for ReceiptCurlBudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignReceipt => {
                f.write_str("receipt belongs to a different source registration")
            }
            Self::RowScaleShape { expected, actual } => {
                write!(f, "expected {expected} work row scales, received {actual}")
            }
            Self::FractionalRhs { row } => write!(f, "work row {row} leaves a fractional RHS"),
            Self::RhsOutOfRange { row } => write!(f, "work row {row} RHS exceeds i32 range"),
            Self::CurlBudget(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for ReceiptCurlBudgetError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::CurlBudget(error) => Some(error),
            _ => None,
        }
    }
}

/// A curl-budget system whose signed work comes from one frozen receipt.
///
/// The caller supplies the assembled target work in the receipt's declared
/// test order. Each row's scale multiplies both its coefficients and its
/// original moment. The system owns the cleared right-hand sides.
#[derive(Debug)]
pub struct ReceiptCurlBudgetSystem<'a> {
    columns: usize,
    work_coefficients: &'a [i32],
    rhs: [i32; MAX_DIMENSION],
    metric: super::kernel::Metric<'a>,
    receipt: FrozenWorkReceipt<'a>,
}

impl<'a> ReceiptCurlBudgetSystem<'a> {
    /// Register a target with the signed moments of the expected original source.
    ///
    /// Supply the target work coefficients in row-major order after multiplying
    /// each physical row by its positive `row_scales` entry. The work and curl
    /// tables share the target column order. Every scaled moment must be an
    /// exact `i32` right-hand side.
    pub fn new(
        source: &'a FrozenWorkSource<'a>,
        receipt: FrozenWorkReceipt<'a>,
        columns: usize,
        work_coefficients: &'a [i32],
        row_scales: &[NonZeroU32],
        metric: CurlBudgetMetric<'a>,
    ) -> Result<Self, ReceiptCurlBudgetError> {
        if !receipt.belongs_to(source) {
            return Err(ReceiptCurlBudgetError::ForeignReceipt);
        }
        let moments = receipt.moments();
        let rows = moments.numerators.len();
        if row_scales.len() != rows {
            return Err(ReceiptCurlBudgetError::RowScaleShape {
                expected: rows,
                actual: row_scales.len(),
            });
        }
        let metric = register_tables(columns, rows, work_coefficients.len(), metric)
            .map_err(ReceiptCurlBudgetError::CurlBudget)?;
        let mut rhs = [0; MAX_DIMENSION];
        for (row, (&moment, &scale)) in moments.numerators.iter().zip(row_scales).enumerate() {
            rhs[row] = match kernel::clear_rhs(moment, moments.denominator.get(), scale.get()) {
                ReceiptRhsClearing::Cleared(value) => value,
                ReceiptRhsClearing::Inexact => {
                    return Err(ReceiptCurlBudgetError::FractionalRhs { row });
                }
                ReceiptRhsClearing::OutOfRange => {
                    return Err(ReceiptCurlBudgetError::RhsOutOfRange { row });
                }
            };
        }
        Ok(Self {
            columns,
            work_coefficients,
            rhs,
            metric,
            receipt,
        })
    }

    /// Return the receipt whose original moments supply every work row.
    pub const fn receipt(&self) -> FrozenWorkReceipt<'a> {
        self.receipt
    }

    /// Borrow the integer right-hand sides in the declared test order.
    pub fn cleared_rhs(&self) -> &[i32] {
        &self.rhs[..self.receipt.moments().numerators.len()]
    }

    /// Check that the primal realizes the original signed work within the budget.
    pub fn check_primal(
        &self,
        budget: SquaredCurlBudget,
        witness: CurlBudgetPrimal<'_>,
    ) -> Result<(), CurlBudgetError> {
        self.system().check_primal(budget, witness)
    }

    /// Check that every target realizing the original signed work exceeds the budget.
    pub fn check_adjoint(
        &self,
        budget: SquaredCurlBudget,
        witness: CurlBudgetAdjoint<'_>,
    ) -> Result<(), CurlBudgetError> {
        self.system().check_adjoint(budget, witness)
    }

    fn system(&self) -> CurlBudgetSystem<'_> {
        CurlBudgetSystem {
            columns: self.columns,
            work: WorkCurlRows {
                coefficients: self.work_coefficients,
                rhs: self.cleared_rhs(),
            },
            metric: self.metric,
        }
    }
}
