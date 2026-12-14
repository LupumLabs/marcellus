use super::{AffineResidual, Audit};
use crate::reference::{Register, duration::Duration};

mod endpoint;
#[cfg(feature = "simulation")]
mod guard;
pub use endpoint::{
    EndpointAssessment, EndpointBound, EndpointBudget, EndpointConclusion, EndpointError,
    EndpointField, EndpointLimit, EndpointLimitError,
};
#[cfg(feature = "simulation")]
pub use guard::{
    CellGuardBound, CellGuardBudget, CellGuardConclusion, CellGuardError, CellGuardField,
};
#[cfg(feature = "simulation")]
pub(in crate::reference::transport::periodic::audit) use guard::{
    below as guard_below, finite as guard_finite,
};

/// Exact affine reconstruction error bound in units of `2^-4297`.
///
/// Retains its source audit and stored duration. Rounded endpoint jumps and
/// physical-model errors remain separate; this grants no acceptance authority.
#[derive(Debug)]
pub struct AffineBound<'a> {
    audit: &'a Audit,
    duration: Duration,
    numerator: Register<132>,
}

impl<'a> AffineBound<'a> {
    /// Charges before validation; equality and overlapping bounds remain unresolved.
    #[cfg(feature = "simulation")]
    pub fn check_cell_guard<'r>(
        &self,
        cell: usize,
        inherited: &'r crate::reference::history::AmountRadius,
        threshold: crate::reference::observation::Threshold,
        budget: &mut CellGuardBudget,
    ) -> Result<CellGuardBound<'a, 'r>, CellGuardError> {
        guard::evaluate(self, cell, inherited, threshold, budget)
    }

    /// Charges before validating candidate words; refused attempts keep their debit.
    pub fn audit_endpoint<'c>(
        &self,
        candidate: &'c [u64],
        budget: &mut EndpointBudget,
    ) -> Result<EndpointBound<'a, 'c>, EndpointError> {
        budget.charge()?.evaluate(self, candidate)
    }

    pub fn audit(&self) -> &Audit {
        self.audit
    }

    pub fn duration(&self) -> Duration {
        self.duration
    }

    pub fn numerator(&self) -> &Register<132> {
        &self.numerator
    }
}

fn place(source: &Register<66>, shift: usize) -> Register<132> {
    let mut result = Register { limbs: [0; 132] };
    let mut index = 0;
    while index < 132 {
        result.limbs[index] = source.shifted_limb(shift, index);
        index += 1;
    }
    result
}

pub(super) fn evaluate<'a>(residual: &AffineResidual<'a>, duration: Duration) -> AffineBound<'a> {
    let (significand, shift) = duration.parts();
    let (linear, _) = place(residual.audit.numerator(), shift + 1075).mul_word(significand);
    let (quadratic, _) = place(&residual.slope, shift * 2).mul_word(significand);
    let (mut numerator, _) = quadratic.mul_word(significand);
    // Even full 66-limb coefficients produce fewer than 8421 bits; capacity is 8448.
    let _ = numerator.overflowing_add(&linear);
    AffineBound {
        audit: residual.audit,
        duration,
        numerator,
    }
}
