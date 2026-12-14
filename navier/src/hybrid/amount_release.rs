use super::{
    Acceptance, AmountThreshold, AuditedDelayError, AuditedReleaseError, CellObservationError,
    Horizon, ReleaseAudit, Simulation, State, ThresholdDecision,
};
use crate::{
    binary64::Finite,
    reference::{
        observation::classify,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit, EndpointReport},
    },
};

/// One scheduled cell-amount observation controlling one stock release.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AmountReleaseRequest {
    pub horizon: Horizon,
    pub limit: EndpointLimit,
    pub cell: usize,
    pub threshold: AmountThreshold,
}

#[derive(Debug, thiserror::Error)]
pub enum AmountReleaseError {
    #[error(transparent)]
    Observation(#[from] CellObservationError),
    #[error(transparent)]
    Delay(#[from] AuditedDelayError),
}

/// A definite skip, uncertainty, or the actual result of one audited release.
#[allow(clippy::large_enum_variant)] // Retain actual receipts inline without new allocation.
pub enum AmountReleaseAction {
    Below,
    Unresolved,
    Attempted(Result<(State, Acceptance, ReleaseAudit), AuditedReleaseError>),
}

/// Owns the actual observation and release records from one uninterrupted call.
///
/// The observation concerns the stored transport operator applied to this
/// advance's captured native source for its stored duration. It excludes
/// inherited, parameter, clock and continuum error. The records are history;
/// they grant no release authority, autonomous event-time or hysteresis guarantee.
pub struct AmountReleaseOutcome {
    request: AmountReleaseRequest,
    retired: State,
    receipt: Acceptance,
    assessment: EndpointReport,
    action: AmountReleaseAction,
}

impl AmountReleaseOutcome {
    pub fn request(&self) -> AmountReleaseRequest {
        self.request
    }

    pub fn retired(&self) -> &State {
        &self.retired
    }

    pub fn receipt(&self) -> &Acceptance {
        &self.receipt
    }

    pub fn assessment(&self) -> &EndpointReport {
        &self.assessment
    }

    pub fn action(&self) -> &AmountReleaseAction {
        &self.action
    }

    pub fn decision(&self) -> ThresholdDecision {
        match self.action {
            AmountReleaseAction::Below => ThresholdDecision::Below,
            AmountReleaseAction::Unresolved => ThresholdDecision::Unresolved,
            AmountReleaseAction::Attempted(_) => ThresholdDecision::AtOrAbove,
        }
    }

    /// Returns the actual request, delay records and conditional release result.
    pub fn into_parts(
        self,
    ) -> (
        AmountReleaseRequest,
        State,
        Acceptance,
        EndpointReport,
        AmountReleaseAction,
    ) {
        (
            self.request,
            self.retired,
            self.receipt,
            self.assessment,
            self.action,
        )
    }
}

impl Simulation {
    /// Installs one audited delay and attempts release for an at-or-above reading.
    ///
    /// Malformed cells are refused before delay admission or work. A successful
    /// delay retains the existing measured installation policy, including an
    /// inconclusive endpoint assessment. Below and unresolved readings perform
    /// no release work. A release refusal is an outcome retaining the installed
    /// delay and all spent work. Observation adds no allocation or debit.
    ///
    /// The exclusive borrow binds the fresh decision and release to this owner.
    /// No cancellation point occurs between observation and the release attempt.
    #[allow(clippy::question_mark)] // Keep the returned mutable owner explicit in lowering.
    pub fn advance_then_release_if_amount(
        &mut self,
        request: AmountReleaseRequest,
        rhs: &mut RhsBudget,
        endpoint: &mut EndpointBudget,
        release: &mut ReleaseBudget,
    ) -> Result<AmountReleaseOutcome, AmountReleaseError> {
        let cells = self.model.cells();
        if request.cell >= cells {
            return Err(AmountReleaseError::Observation(
                CellObservationError::Cell {
                    cell: request.cell,
                    cells,
                },
            ));
        }
        let (retired, receipt, assessment) =
            match self.advance_until_audited(request.horizon.value(), request.limit, rhs, endpoint)
            {
                Ok(value) => value,
                Err(error) => return Err(AmountReleaseError::Delay(error)),
            };
        // The installed report has checked every candidate word and its shape.
        let center = Finite::from_bits(assessment.candidate()[request.cell])
            .expect("audited endpoint candidate is finite");
        let decision = classify(center, assessment.numerator(), request.threshold);
        let action = release_if_at_or_above(self, decision, release);
        Ok(AmountReleaseOutcome {
            request,
            retired,
            receipt,
            assessment,
            action,
        })
    }
}

fn release_if_at_or_above(
    simulation: &mut Simulation,
    decision: ThresholdDecision,
    budget: &mut ReleaseBudget,
) -> AmountReleaseAction {
    match decision {
        ThresholdDecision::Below => AmountReleaseAction::Below,
        ThresholdDecision::AtOrAbove => {
            AmountReleaseAction::Attempted(simulation.release_audited(budget))
        }
        ThresholdDecision::Unresolved => AmountReleaseAction::Unresolved,
    }
}
