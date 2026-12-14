use super::super::Periodic;
use super::{
    Audit, AuditedError, EndpointBudget, EndpointConclusion, EndpointError, EndpointLimit,
};
use crate::reference::{
    Register,
    duration::Duration,
    rhs::{AuditBudget, AuditError},
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EndpointAuditError {
    Derivative(AuditedError),
    Affine(AuditError),
    Endpoint(EndpointError),
}

/// Owns the exact source, reconstruction and candidate behind one assessment.
/// No installation authority or physical-parameter error bound is granted.
#[derive(Debug)]
pub struct EndpointReport {
    audit: Audit,
    duration: Duration,
    candidate: [u64; 64],
    cells: usize,
    jump: Register<66>,
    numerator: Register<132>,
    limit: EndpointLimit,
    conclusion: EndpointConclusion,
}

impl EndpointReport {
    pub fn audit(&self) -> &Audit {
        &self.audit
    }
    pub fn duration(&self) -> Duration {
        self.duration
    }
    pub fn candidate(&self) -> &[u64] {
        &self.candidate[..self.cells]
    }
    /// Exact distance from the affine reconstruction, in units of `2^-2148`.
    pub fn jump_numerator(&self) -> &Register<66> {
        &self.jump
    }
    /// Exact combined endpoint bound, in units of `2^-4297`.
    pub fn numerator(&self) -> &Register<132> {
        &self.numerator
    }
    pub fn limit(&self) -> EndpointLimit {
        self.limit
    }
    pub fn conclusion(&self) -> EndpointConclusion {
        self.conclusion
    }
}

pub(super) fn assess(
    model: &Periodic<'_>,
    candidate: &[u64],
    duration: Duration,
    limit: EndpointLimit,
    rhs_budget: &mut AuditBudget,
    endpoint_budget: &mut EndpointBudget,
) -> Result<EndpointReport, EndpointAuditError> {
    let derivative = match model.evaluate_audited(rhs_budget) {
        Ok(value) => value,
        Err(error) => return Err(EndpointAuditError::Derivative(error)),
    };
    let (_, audit) = derivative.into_parts();
    let (jump, numerator, conclusion) = {
        let residual = match audit.affine(rhs_budget) {
            Ok(value) => value,
            Err(error) => return Err(EndpointAuditError::Affine(error)),
        };
        let bound = residual.bound(duration);
        let endpoint = match bound.audit_endpoint(candidate, endpoint_budget) {
            Ok(value) => value,
            Err(error) => return Err(EndpointAuditError::Endpoint(error)),
        };
        let assessment = endpoint.assess(limit);
        (
            assessment.bound().jump_numerator().clone(),
            assessment.bound().numerator().clone(),
            assessment.conclusion(),
        )
    };
    let cells = candidate.len();
    let captured = capture(candidate);
    Ok(EndpointReport {
        audit,
        duration,
        candidate: captured,
        cells,
        jump,
        numerator,
        limit,
        conclusion,
    })
}

fn capture(candidate: &[u64]) -> [u64; 64] {
    let cells = candidate.len();
    let mut captured = [0; 64];
    let mut cell = 0;
    while cell < cells {
        captured[cell] = candidate[cell];
        cell += 1;
    }
    captured
}
