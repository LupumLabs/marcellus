use super::{
    Acceptance, DelayBudget, HybridError, MassTolerance, PreparedDelay, Simulation, State,
    delay::DelayBuilder, interval::DelayInterval, preparation::prepare_delay,
};
use crate::{
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        duration::{Duration, DurationError},
        rhs::AuditBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit, EndpointReport},
    },
};

#[derive(Debug, thiserror::Error)]
pub enum AuditedDelayError {
    #[error(transparent)]
    Preparation(#[from] HybridError),
    #[error("invalid stored evolution duration: {0:?}")]
    Duration(DurationError),
    #[error(transparent)]
    Assessment(#[from] EndpointAssessmentError),
}

/// One installed delay, its actual records, and a borrow of the continuing owner.
/// Observation and dropping this view leave installation and spent work intact.
///
/// ```compile_fail
/// use navier::{hybrid::Simulation, reference::{rhs::AuditBudget,
///     transport::periodic::audit::{EndpointBudget, EndpointLimit}}};
/// fn overlap(simulation: &mut Simulation, rhs: &mut AuditBudget,
///     endpoints: &mut EndpointBudget) {
///     let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap();
///     let observed = simulation.advance_until_observed(1.0, limit, rhs, endpoints).unwrap();
///     simulation.advance_until(2.0).unwrap();
///     assert_eq!(observed.installed().time(), 1.0);
/// }
/// ```
pub struct ObservedDelay<'a> {
    simulation: &'a Simulation,
    retired: State,
    receipt: Acceptance,
    assessment: EndpointReport,
}

impl ObservedDelay<'_> {
    pub fn simulation(&self) -> &Simulation {
        self.simulation
    }

    pub fn installed(&self) -> &State {
        self.simulation.state()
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

    /// Releases the live borrow and returns historical records without new work.
    pub fn finish(self) -> (State, Acceptance, EndpointReport) {
        (self.retired, self.receipt, self.assessment)
    }
}

impl Simulation {
    /// Installs one audited delay and retains its actual endpoint for observation.
    ///
    /// Uses the existing measured installation policy, including inconclusive
    /// assessments. This adds no acceptance authority or work debit. The view
    /// prevents another mutation of this owner until it is finished or dropped.
    pub fn advance_until_observed(
        &mut self,
        target_time: f64,
        limit: EndpointLimit,
        rhs_budget: &mut AuditBudget,
        endpoint_budget: &mut EndpointBudget,
    ) -> Result<ObservedDelay<'_>, AuditedDelayError> {
        let (retired, receipt, assessment) =
            self.advance_until_audited(target_time, limit, rhs_budget, endpoint_budget)?;
        Ok(ObservedDelay {
            simulation: self,
            retired,
            receipt,
            assessment,
        })
    }
}

/// An immutable candidate with its owned assessment and existing delay capability.
/// Dropping it cancels installation without refunding attempted work.
///
/// ```compile_fail
/// fn replace(pending: &mut navier::hybrid::PreparedAuditedDelay<'_>) {
///     pending.candidate().dissolved()[0] = 0.0;
/// }
/// ```
pub struct PreparedAuditedDelay<'a> {
    prepared: PreparedDelay<'a>,
    assessment: EndpointReport,
}

impl PreparedAuditedDelay<'_> {
    pub fn candidate(&self) -> &State {
        self.prepared.candidate()
    }
    pub fn assessment(&self) -> &EndpointReport {
        &self.assessment
    }

    /// The reserved commit spends one unit of this actual success allowance.
    pub(super) fn committed_delays(&self) -> u64 {
        *self.prepared.remaining - 1
    }

    /// Installs the assessed candidate under the existing measured policy.
    /// Neither assessment conclusion adds or removes commit authority.
    pub fn commit(self) -> (State, Acceptance, EndpointReport) {
        let (retired, acceptance) = self.prepared.commit();
        (retired, acceptance, self.assessment)
    }
}

/// Disjoint numerical fields for the actual audited delay producer.
pub(super) struct AuditedDelayOwner<'a> {
    pub(super) state: &'a mut State,
    pub(super) budget: &'a mut DelayBudget,
    pub(super) model: &'a PeriodicTransport,
    pub(super) initial_inventory: f64,
    pub(super) tolerance: MassTolerance,
}

impl<'a> AuditedDelayOwner<'a> {
    #[allow(clippy::question_mark)] // Preserve the mutable owner on admission refusal.
    pub(super) fn prepare_until_audited(
        self,
        target_time: f64,
        limit: EndpointLimit,
        rhs_budget: &mut AuditBudget,
        endpoint_budget: &mut EndpointBudget,
    ) -> Result<PreparedAuditedDelay<'a>, AuditedDelayError> {
        let Self {
            state,
            budget,
            model,
            initial_inventory,
            tolerance,
        } = self;
        let interval = match DelayInterval::new(state.time, target_time) {
            Ok(value) => value,
            Err(error) => return Err(AuditedDelayError::Preparation(error)),
        };
        let duration = match Duration::from_bits(interval.duration().to_bits()) {
            Ok(value) => value,
            Err(error) => return Err(AuditedDelayError::Duration(error)),
        };
        let cells = model.cells();
        if cells > 64 {
            return Err(crate::periodic::EndpointAssessmentError::Input(
                crate::reference::transport::periodic::InputError::Dimension { actual: cells },
            )
            .into());
        }
        let prepared = match prepare_delay(state, budget, |source| {
            DelayBuilder::new(model, initial_inventory, tolerance, interval).build(source)
        }) {
            Ok(value) => value,
            Err(error) => return Err(AuditedDelayError::Preparation(HybridError::from(error))),
        };
        assess_prepared(
            prepared,
            model,
            duration,
            limit,
            rhs_budget,
            endpoint_budget,
        )
    }
}

#[allow(clippy::question_mark)] // Keep the prepared owner explicit in checked lowering.
pub(super) fn assess_prepared<'a>(
    prepared: PreparedDelay<'a>,
    model: &crate::periodic::PeriodicTransport,
    duration: Duration,
    limit: EndpointLimit,
    rhs_budget: &mut AuditBudget,
    endpoint_budget: &mut EndpointBudget,
) -> Result<PreparedAuditedDelay<'a>, AuditedDelayError> {
    let assessment = match model.assess_endpoint(
        &prepared.state.dissolved,
        &prepared.candidate.dissolved,
        duration,
        limit,
        rhs_budget,
        endpoint_budget,
    ) {
        Ok(value) => value,
        Err(error) => return Err(AuditedDelayError::Assessment(error)),
    };
    Ok(PreparedAuditedDelay {
        prepared,
        assessment,
    })
}
