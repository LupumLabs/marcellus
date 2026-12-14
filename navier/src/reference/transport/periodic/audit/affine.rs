use super::Audit;
use crate::reference::{
    Register,
    duration::Duration,
    rhs::{AuditBudget, AuditError, Words},
};

mod time;
pub use time::{
    AffineBound, EndpointAssessment, EndpointBound, EndpointBudget, EndpointConclusion,
    EndpointError, EndpointField, EndpointLimit, EndpointLimitError,
};
#[cfg(feature = "simulation")]
pub use time::{
    CellGuardBound, CellGuardBudget, CellGuardConclusion, CellGuardError, CellGuardField,
};
#[cfg(feature = "simulation")]
pub(super) use time::{guard_below, guard_finite};

/// Residual coefficients for the exact affine path `x + t*d`, for `t >= 0`.
///
/// With `R = audit.numerator()` and `S = slope_numerator()`, its integrated
/// residual is at most `(t*R + t*t*S/2) / 2^2148`. Any rounded endpoint jump
/// remains separate. The `bound` method evaluates this polynomial exactly for an admitted
/// stored duration. This report grants no tolerance or installation authority.
#[derive(Debug)]
pub struct AffineResidual<'a> {
    audit: &'a Audit,
    slope: Register<66>,
}

impl<'a> AffineResidual<'a> {
    /// Evaluates the integrated bound exactly, without consuming audit credit.
    pub fn bound(&self, duration: Duration) -> AffineBound<'a> {
        time::evaluate(self, duration)
    }

    pub fn audit(&self) -> &Audit {
        self.audit
    }

    /// Exact `||A*d||_1` in units of `2^-2148`, without rounding `A*d`.
    pub fn slope_numerator(&self) -> &Register<66> {
        &self.slope
    }
}

pub(super) fn evaluate<'a>(
    audit: &'a Audit,
    budget: &mut AuditBudget,
) -> Result<AffineResidual<'a>, AuditError> {
    let attempt = budget.charge()?;
    let words = audit.words();
    let zeros = [0; 64];
    let residual = attempt.evaluate(Words {
        source: words.derivative,
        derivative: &zeros[..words.derivative.len()],
        right_rate: words.right_rate,
        left_rate: words.left_rate,
    })?;
    Ok(AffineResidual {
        audit,
        slope: residual.numerator().clone(),
    })
}
