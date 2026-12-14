use super::PeriodicTransport;
use crate::{
    NumericalError,
    reference::{
        duration::Duration,
        operations::FiniteBinary64,
        rhs::AuditBudget,
        transport::periodic::{
            InputError, Periodic,
            audit::{EndpointAuditError, EndpointBudget, EndpointLimit, EndpointReport},
        },
    },
};

#[derive(Debug, thiserror::Error)]
pub enum EndpointAssessmentError {
    #[error(transparent)]
    Numerical(#[from] NumericalError),
    #[error("endpoint reference input refused: {0:?}")]
    Input(InputError),
    #[error("endpoint reference audit refused: {0:?}")]
    Audit(EndpointAuditError),
}

/// Captures native words before entering the integer reference calculation.
#[allow(clippy::manual_range_contains)] // Keep bounded admission in scalar lowering.
pub(super) fn assess(
    model: &PeriodicTransport,
    source: &[f64],
    candidate: &[f64],
    duration: Duration,
    limit: EndpointLimit,
    rhs_budget: &mut AuditBudget,
    endpoint_budget: &mut EndpointBudget,
) -> Result<EndpointReport, EndpointAssessmentError> {
    let cells = model.cells;
    if cells < 3 || cells > 64 {
        return Err(EndpointAssessmentError::Input(InputError::Dimension {
            actual: cells,
        }));
    }
    if source.len() != cells {
        return Err(NumericalError::Shape {
            expected: cells,
            actual: source.len(),
        }
        .into());
    }
    if candidate.len() != cells {
        return Err(NumericalError::Shape {
            expected: cells,
            actual: candidate.len(),
        }
        .into());
    }
    let (source_words, candidate_words) = capture(source, candidate)?;
    let right = finite(model.right_rate)?;
    let left = finite(model.left_rate)?;
    let reference = match Periodic::new(&source_words[..cells], right, left) {
        Ok(value) => value,
        Err(error) => return Err(EndpointAssessmentError::Input(error)),
    };
    match reference.assess_endpoint(
        &candidate_words[..cells],
        duration,
        limit,
        rhs_budget,
        endpoint_budget,
    ) {
        Ok(report) => Ok(report),
        Err(error) => Err(EndpointAssessmentError::Audit(error)),
    }
}

fn finite(value: f64) -> Result<FiniteBinary64, NumericalError> {
    match FiniteBinary64::from_bits(value.to_bits()) {
        Some(value) => Ok(value),
        None => Err(NumericalError::Nonfinite),
    }
}

fn capture(
    source: &[f64],
    candidate: &[f64],
) -> Result<([FiniteBinary64; 64], [u64; 64]), NumericalError> {
    let mut source_words = [FiniteBinary64::ZERO; 64];
    let mut candidate_words = [0; 64];
    let mut cell = 0;
    while cell < source.len() {
        source_words[cell] = finite(source[cell])?;
        candidate_words[cell] = candidate[cell].to_bits();
        cell += 1;
    }
    Ok((source_words, candidate_words))
}
