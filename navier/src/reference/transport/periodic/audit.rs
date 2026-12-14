//! Owned arithmetic discrepancy for the rounded reference derivative.

use super::{Derivative, Overflow, assemble};
use crate::reference::{
    Register,
    operations::FiniteBinary64,
    rhs::{AuditBudget, AuditError, Words},
};

mod affine;
mod endpoint;
#[cfg(feature = "simulation")]
pub mod polygon;
pub use affine::{
    AffineBound, AffineResidual, EndpointAssessment, EndpointBound, EndpointBudget,
    EndpointConclusion, EndpointError, EndpointField, EndpointLimit, EndpointLimitError,
};
#[cfg(feature = "simulation")]
pub use affine::{
    CellGuardBound, CellGuardBudget, CellGuardConclusion, CellGuardError, CellGuardField,
};
#[cfg(feature = "simulation")]
use affine::{guard_below, guard_finite};
pub use endpoint::{EndpointAuditError, EndpointReport};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuditedError {
    Overflow(Overflow),
    Audit(AuditError),
}

/// Exact L1 discrepancy from the stored-rate operator is `numerator / 2^2148`.
///
/// Owns the audited words. A positive discrepancy grants no tolerance approval
/// or bound against unrounded physical parameters.
#[derive(Debug)]
pub struct Audit {
    source: [u64; 64],
    derivative: [u64; 64],
    cells: usize,
    right_rate: u64,
    left_rate: u64,
    numerator: Register<66>,
}

impl Audit {
    /// Reserves one additional audit to bound the entire affine reconstruction.
    pub fn affine(&self, budget: &mut AuditBudget) -> Result<AffineResidual<'_>, AuditError> {
        affine::evaluate(self, budget)
    }

    pub fn words(&self) -> Words<'_> {
        Words {
            source: &self.source[..self.cells],
            derivative: &self.derivative[..self.cells],
            right_rate: self.right_rate,
            left_rate: self.left_rate,
        }
    }

    pub fn numerator(&self) -> &Register<66> {
        &self.numerator
    }
}

/// The finite derivative stays paired with its audit until consumed.
#[derive(Debug)]
pub struct AuditedDerivative {
    values: Derivative,
    audit: Audit,
}

impl AuditedDerivative {
    pub fn values(&self) -> &[FiniteBinary64] {
        self.values.values()
    }

    pub fn audit(&self) -> &Audit {
        &self.audit
    }

    /// The audit retains its captured words after separation.
    pub fn into_parts(self) -> (Derivative, Audit) {
        (self.values, self.audit)
    }
}

fn capture(source: &[FiniteBinary64], derivative: &[FiniteBinary64]) -> ([u64; 64], [u64; 64]) {
    let mut source_words = [0; 64];
    let mut derivative_words = [0; 64];
    let mut cell = 0;
    while cell < source.len() {
        source_words[cell] = source[cell].to_bits();
        derivative_words[cell] = derivative[cell].to_bits();
        cell += 1;
    }
    (source_words, derivative_words)
}

pub(super) fn evaluate(
    source: &[FiniteBinary64],
    right_rate: FiniteBinary64,
    left_rate: FiniteBinary64,
    budget: &mut AuditBudget,
) -> Result<AuditedDerivative, AuditedError> {
    let attempt = match budget.charge() {
        Ok(attempt) => attempt,
        Err(error) => return Err(AuditedError::Audit(error)),
    };
    let values = match assemble(source, right_rate, left_rate) {
        Ok(values) => values,
        Err(error) => return Err(AuditedError::Overflow(error)),
    };
    let (source_words, derivative_words) = capture(source, values.values());
    let cells = source.len();
    let right_rate = right_rate.to_bits();
    let left_rate = left_rate.to_bits();
    let residual = match attempt.evaluate(Words {
        source: &source_words[..cells],
        derivative: &derivative_words[..cells],
        right_rate,
        left_rate,
    }) {
        Ok(residual) => residual,
        Err(error) => return Err(AuditedError::Audit(error)),
    };
    let numerator = residual.numerator().clone();
    let audit = Audit {
        source: source_words,
        derivative: derivative_words,
        cells,
        right_rate,
        left_rate,
        numerator,
    };
    Ok(AuditedDerivative { values, audit })
}

pub(super) fn assess_endpoint(
    model: &super::Periodic<'_>,
    candidate: &[u64],
    duration: crate::reference::duration::Duration,
    limit: EndpointLimit,
    rhs_budget: &mut AuditBudget,
    endpoint_budget: &mut EndpointBudget,
) -> Result<EndpointReport, EndpointAuditError> {
    endpoint::assess(
        model,
        candidate,
        duration,
        limit,
        rhs_budget,
        endpoint_budget,
    )
}
