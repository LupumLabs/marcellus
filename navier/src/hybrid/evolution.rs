//! Bounded audited transport and release over one owned simulation.

use std::collections::TryReserveError;

use super::{
    Acceptance, AuditedDelayError, AuditedReleaseError, Horizon, ReleaseAudit, Simulation, State,
    program::Fuel,
};
use crate::reference::{
    release::audit::AuditBudget as ReleaseBudget,
    rhs::AuditBudget as RhsBudget,
    transport::periodic::audit::{EndpointBudget, EndpointLimit, EndpointReport},
};

pub const MAX_REQUESTS: usize = 256;

#[derive(Debug, Clone, Copy)]
pub enum Request {
    Delay {
        horizon: Horizon,
        limit: EndpointLimit,
    },
    Release,
}

#[derive(Debug, thiserror::Error)]
pub enum AdmissionError {
    #[error("sequence has {actual} requests; maximum is {MAX_REQUESTS}")]
    Size { actual: usize },
    #[error("cannot allocate admitted requests")]
    Allocation(#[source] TryReserveError),
}

/// Owns the complete immutable request sequence; horizons retain their stored words.
pub struct Sequence {
    requests: Vec<Request>,
}

/// Callbacks cannot borrow these resources while execution owns them.
///
/// ```compile_fail
/// use navier::hybrid::evolution::{Owner, Sequence};
/// fn capture(sequence: &Sequence, mut owner: Owner) {
///     let audit = &mut owner.release;
///     sequence.execute(owner, || audit.remaining() == 0);
/// }
/// ```
pub struct Owner {
    pub simulation: Simulation,
    pub rhs: RhsBudget,
    pub endpoint: EndpointBudget,
    pub release: ReleaseBudget,
    pub fuel: Fuel,
}

/// Retains the retired state and exact report from the installed candidate.
#[allow(clippy::large_enum_variant)] // Inline storage is reserved before any commit.
pub enum Receipt {
    Delayed {
        retired: State,
        acceptance: Acceptance,
        report: EndpointReport,
    },
    Released {
        retired: State,
        acceptance: Acceptance,
        report: ReleaseAudit,
    },
}

#[derive(Debug, thiserror::Error)]
pub enum Refusal {
    #[error(transparent)]
    Delay(AuditedDelayError),
    #[error(transparent)]
    Release(AuditedReleaseError),
}

#[derive(Debug)]
pub enum Termination {
    Completed,
    Cancelled,
    FuelExhausted,
    Refused(Refusal),
}

/// The receipt count identifies the next request for every stopped run.
pub struct Run {
    receipts: Vec<Receipt>,
    termination: Termination,
}

impl Run {
    pub fn receipts(&self) -> &[Receipt] {
        &self.receipts
    }

    pub fn termination(&self) -> &Termination {
        &self.termination
    }

    pub fn into_parts(self) -> (Vec<Receipt>, Termination) {
        (self.receipts, self.termination)
    }
}

/// Allocation refusal precedes effects; every ordinary outcome returns its owner.
pub struct Dispatch {
    pub execution: Result<Run, TryReserveError>,
    pub owner: Owner,
}

impl Owner {
    fn apply(&mut self, request: Request) -> Result<Receipt, Refusal> {
        match request {
            Request::Delay { horizon, limit } => {
                match self.simulation.advance_until_audited(
                    horizon.value(),
                    limit,
                    &mut self.rhs,
                    &mut self.endpoint,
                ) {
                    Ok((retired, acceptance, report)) => Ok(Receipt::Delayed {
                        retired,
                        acceptance,
                        report,
                    }),
                    Err(error) => Err(Refusal::Delay(error)),
                }
            }
            Request::Release => match self.simulation.release_audited(&mut self.release) {
                Ok((retired, acceptance, report)) => Ok(Receipt::Released {
                    retired,
                    acceptance,
                    report,
                }),
                Err(error) => Err(Refusal::Release(error)),
            },
        }
    }
}

impl Sequence {
    pub fn new(source: &[Request]) -> Result<Self, AdmissionError> {
        if source.len() > MAX_REQUESTS {
            return Err(AdmissionError::Size {
                actual: source.len(),
            });
        }
        let mut requests = Vec::new();
        match requests.try_reserve_exact(source.len()) {
            Ok(()) => {}
            Err(error) => return Err(AdmissionError::Allocation(error)),
        }
        requests.extend_from_slice(source);
        Ok(Self { requests })
    }

    /// Runs from request zero under the existing measured acceptance policies.
    ///
    /// Reservation precedes effects. Each reached request checks cancellation,
    /// charges one fuel, then invokes its audited caller. Ordinary refusal stops
    /// with the committed prefix and actual spent budgets. Empty sequences complete
    /// without consulting cancellation. Re-execution starts a fresh sequence.
    ///
    /// Cancellation is cooperative between calls. Callback panic unwinds the
    /// exclusively owned resources; completed calls are not rolled back.
    ///
    /// ```compile_fail
    /// use navier::hybrid::evolution::{Owner, Sequence};
    /// fn reuse(sequence: &Sequence, owner: Owner) {
    ///     sequence.execute(owner, || false);
    ///     drop(owner);
    /// }
    /// ```
    pub fn execute(&self, mut owner: Owner, mut cancelled: impl FnMut() -> bool) -> Dispatch {
        let mut receipts = Vec::new();
        let capacity = self.requests.len().min(owner.fuel.remaining());
        match receipts.try_reserve_exact(capacity) {
            Ok(()) => {}
            Err(error) => {
                return Dispatch {
                    execution: Err(error),
                    owner,
                };
            }
        }
        let termination = loop {
            let next = receipts.len();
            if next == self.requests.len() {
                break Termination::Completed;
            }
            if cancelled() {
                break Termination::Cancelled;
            }
            if !owner.fuel.charge() {
                break Termination::FuelExhausted;
            }
            match owner.apply(self.requests[next]) {
                Ok(receipt) => receipts.push(receipt),
                Err(error) => break Termination::Refused(error),
            }
        };
        Dispatch {
            execution: Ok(Run {
                receipts,
                termination,
            }),
            owner,
        }
    }
}
