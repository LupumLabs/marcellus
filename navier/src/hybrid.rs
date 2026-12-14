//! Owned numerical evolution and Petri-controlled material transfers on a
//! periodic ring. This module is available with the `simulation` feature.
//!
//! - [`Simulation`] couples a finite-volume [`PeriodicTransport`] field to a
//!   single salt packet. [`Simulation::prepare_until`] prepares field evolution
//!   and packet advection to a caller-selected time. [`Simulation::prepare_release`]
//!   prepares the one-shot release at the current time.
//! - [`Simulation::prepare_until_audited`] assesses the captured candidate
//!   against the stored transport model. [`Simulation::prepare_release_audited`]
//!   computes the exact discrepancy of the captured reset. These audits supplement
//!   the measured [`Acceptance`] policy. [`Simulation::prepare_until_checked`]
//!   applies an exact cell-inventory policy to the stored amounts.
//! - [`program::Program`] runs bounded, forward-only instructions using committed
//!   readouts. [`Simulation::into_reference_episode`] establishes a cumulative
//!   reference ledger. [`AmountController`] uses scheduled cell-amount observations
//!   to decide whether to attempt release, and [`GuardedEpisode`] checks declared
//!   strict upper bounds over a delay using an enclosure of the stored-model
//!   reference trajectory.
//! - [`suspension::Suspension`] models dissolution and Stokes slip in a prescribed
//!   carrier flow. Its delay can stop at a detected extinction of the modeled
//!   trajectory. A separate prepared firing splits the remaining grain stock
//!   into rounded additions to the dissolved field. Field rounding can absorb
//!   those additions. [`Suspension::prepare_extinguish_checked`](suspension::Suspension::prepare_extinguish_checked)
//!   also enforces the caller's exact stored-word inventory policy.
//!
//! Times are in seconds and ring positions are in metres. [`Simulation`]
//! measures dissolved and packet amounts in moles of 1:1 salt pairs.
//! [`suspension::Suspension`] measures dissolved amounts and grain stock in
//! moles of the selected solid's formula units. The numerical checks and
//! exact-word audits have finite-model scope. Continuum accuracy, physical
//! inputs and Minerva's extracted proof claims have separate evidence requirements.
//!
//! Preparation owns the checked candidate under an exclusive borrow of the
//! live owner. Commit installs that candidate and returns the retired state
//! and its receipt. A refused or dropped preparation leaves committed state
//! and success allowances intact, with reached work still charged. In a
//! multi-operation episode, later refusal retains the committed prefix.

use std::{convert::Infallible, mem};

use minerva::metis::{
    PetriAllocationError, PetriExecution, PetriFiring, PetriLimits, PetriNet, PetriSelectionError,
    PetriTransition,
};

use crate::{
    NumericalError,
    inventory::{InventoryBudget, InventoryError, InventoryPolicy, InventoryReport},
    periodic::PeriodicTransport,
    positive,
};

mod amount_controller;
mod amount_release;
mod audit;
mod continuation;
mod delay;
mod endpoint;
pub mod evolution;
mod horizon;
mod interval;
mod observation;
mod preparation;
pub mod program;
mod reference_episode;
mod release;
mod release_window;
pub mod selection;

pub use amount_controller::{
    AmountController, AmountSample, ControllerAdmissionError, ControllerAdmissionRefusal,
    ControllerError, ControllerStep,
};
pub use amount_release::{
    AmountReleaseAction, AmountReleaseError, AmountReleaseOutcome, AmountReleaseRequest,
};
pub use audit::{AuditedReleaseError, PreparedAuditedRelease, ReleaseAudit};
pub use continuation::{DelayContact, DelayContinuation, DelayPlan};
pub use endpoint::{AuditedDelayError, ObservedDelay, PreparedAuditedDelay};
pub use horizon::Horizon;
pub use observation::{
    AmountThreshold, AmountThresholdError, CellAmountReading, CellObservationError,
    DelayObservation, ThresholdDecision,
};
pub use reference_episode::{
    CellDelayBoundary, EpisodeAdmissionError, EpisodeAdmissionRefusal, EpisodeAmountAction,
    EpisodeAmountRelease, EpisodeCellReading, EpisodeDelay, EpisodeError, EpisodeOrigin,
    EpisodePacketStatus, EpisodeRelease, EpisodeSnapshot, FixedProbeBudget, FixedProbeError,
    FixedProbeReading, GuardedAdmissionError, GuardedAdmissionRefusal, GuardedAnalysisError,
    GuardedAnalysisRefusal, GuardedBeginError, GuardedBeginRefusal, GuardedDelayBudgets,
    GuardedDelayError, GuardedDelayProgress, GuardedDelayStatus, GuardedEpisode,
    GuardedEpisodeDelay, GuardedInterval, GuardedRun, GuardedRunError, GuardedRunInstruction,
    GuardedRunOutcome, GuardedRunStop, PendingGuardedDelay, PreparedGuardedDelay, ReferenceEpisode,
};
pub use release_window::{
    ReleaseTimeWindow, ReleaseTimeWindowError, ReleaseWindowObservationError, ReleaseWindowReading,
};

use delay::{CheckedPreparationError, DelayBuilder, execute_checked_delay, prepare_checked_delay};
use interval::DelayInterval;
use preparation::{PreparationError, execute_delay, prepare_delay};

const INITIAL: [u64; 1] = [1];
const RELEASE: [PetriTransition<'static>; 1] = [PetriTransition {
    pre: &[1],
    post: &[0],
}];

/// An unresolved neutral packet, advected by the prescribed mean fluid flow.
/// Release uses its whole stock in one discrete transition.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Particle {
    pub position: f64,
    pub salt_amount: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct State {
    time: f64,
    dissolved: Vec<f64>,
    particle: Option<Particle>,
}

impl State {
    pub fn time(&self) -> f64 {
        self.time
    }

    /// Moles of 1:1 salt pairs in each equal-volume cell.
    pub fn dissolved(&self) -> &[f64] {
        &self.dissolved
    }

    pub fn particle(&self) -> Option<Particle> {
        self.particle
    }

    pub fn total_salt(&self) -> f64 {
        self.dissolved.iter().sum::<f64>() + self.particle.map_or(0.0, |p| p.salt_amount)
    }
}

/// Numerical work is separate from the successful-firing budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DelayBudget {
    pub attempts: u64,
    pub accepted: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DelayRefusal {
    Attempts,
    Delays,
}

impl DelayBudget {
    /// Both allowances remain; preflight and numerical acceptance are separate.
    pub fn has_allowances(&self) -> bool {
        self.accepted != 0 && self.attempts != 0
    }

    /// Admit one numerical attempt; successful-delay allowance is unchanged.
    /// This accounts for work and grants no physical commit authority.
    pub fn charge_attempt(&mut self) -> Result<(), DelayRefusal> {
        if self.accepted == 0 {
            return Err(DelayRefusal::Delays);
        }
        if self.attempts == 0 {
            return Err(DelayRefusal::Attempts);
        }
        self.attempts -= 1;
        Ok(())
    }
}

/// A bound on measured global inventory drift, in salt-amount units.
/// This is a runtime acceptance policy, not a certified floating-point bound.
#[derive(Debug, Clone, Copy)]
pub struct MassTolerance {
    pub absolute: f64,
    pub relative: f64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Occurrence {
    Delay { from: f64, to: f64 },
    Release { at: f64 },
}

/// Measured diagnostics, without an exact inventory or accuracy claim.
#[derive(Debug, Clone, Copy)]
pub struct Acceptance {
    pub occurrence: Occurrence,
    pub total_salt: f64,
    pub mass_error: f64,
    pub minimum_dissolved: f64,
}

/// Exact cell-inventory checking plus the existing measured physical checks.
/// The packet, endpoint accuracy, and interval validity are outside INV1.
#[derive(Debug, Clone, Copy)]
pub struct InventoryAcceptance {
    pub measured: Acceptance,
    pub inventory: InventoryReport,
}

#[derive(Debug, thiserror::Error)]
pub enum HybridError {
    #[error(transparent)]
    InventoryCheck(#[from] InventoryError),
    #[error(transparent)]
    Numerical(#[from] NumericalError),
    #[error(transparent)]
    Selection(#[from] PetriSelectionError),
    #[error(transparent)]
    Allocation(#[from] PetriAllocationError),
    #[error("the target time must be finite and strictly later than the current time")]
    Time,
    #[error("numerical attempt budget exhausted")]
    Attempts,
    #[error("accepted-delay budget exhausted")]
    Delays,
    #[error("inventory drift {error} exceeds tolerance {allowed}")]
    Inventory { error: f64, allowed: f64 },
    #[error("no suspended packet is available")]
    NoParticle,
}

impl From<DelayRefusal> for HybridError {
    fn from(refusal: DelayRefusal) -> Self {
        match refusal {
            DelayRefusal::Attempts => Self::Attempts,
            DelayRefusal::Delays => Self::Delays,
        }
    }
}

impl From<PreparationError<HybridError>> for HybridError {
    fn from(error: PreparationError<HybridError>) -> Self {
        match error {
            PreparationError::Budget(refusal) => refusal.into(),
            PreparationError::Build(error) => error,
        }
    }
}

impl HybridError {
    fn from_checked(error: CheckedPreparationError<HybridError>) -> Self {
        match error {
            CheckedPreparationError::Preflight(error) => error,
            CheckedPreparationError::Preparation(error) => error.into(),
            CheckedPreparationError::Inventory(error) => error.into(),
        }
    }

    fn from_release(error: release::PreparationError<HybridError>) -> Self {
        match error {
            release::PreparationError::NoParticle => Self::NoParticle,
            release::PreparationError::Check(error) => error,
        }
    }
}

/// Owns a periodic salt field and the one-shot Petri gate for its packet.
///
/// The model is fixed for the simulation's lifetime. An exclusive prepared
/// borrow binds the candidate and its evidence to the live source and model.
/// Initial time is zero seconds.
pub struct Simulation {
    gate: PetriExecution<'static, ()>,
    model: PeriodicTransport,
    state: State,
    initial_inventory: f64,
    tolerance: MassTolerance,
    budget: DelayBudget,
}

impl Simulation {
    pub fn new(
        model: PeriodicTransport,
        dissolved: Vec<f64>,
        particle: Particle,
        action_budget: u64,
        budget: DelayBudget,
        tolerance: MassTolerance,
    ) -> Result<Self, HybridError> {
        if !particle.position.is_finite()
            || particle.position < 0.0
            || particle.position >= model.length()
        {
            return Err(NumericalError::Parameter("particle position in [0,L)").into());
        }
        positive(particle.salt_amount, "particle salt amount")?;
        for value in [tolerance.absolute, tolerance.relative] {
            if !value.is_finite() || value < 0.0 {
                return Err(NumericalError::Parameter("mass tolerance").into());
            }
        }
        let state = State {
            time: 0.0,
            dissolved,
            particle: Some(particle),
        };
        let initial_inventory = state.total_salt();
        positive(initial_inventory, "initial inventory")?;
        let net = PetriNet::check(
            &INITIAL,
            &RELEASE,
            PetriLimits {
                places: 1,
                transitions: 1,
            },
        )
        .expect("static release net has matching rows");
        let simulation = Self {
            gate: net.start((), action_budget)?,
            model,
            state,
            initial_inventory,
            tolerance,
            budget,
        };
        simulation.check(&simulation.state, Occurrence::Release { at: 0.0 })?;
        Ok(simulation)
    }

    pub fn state(&self) -> &State {
        &self.state
    }

    pub fn marking(&self) -> &[u64] {
        self.gate.marking()
    }

    pub fn remaining_actions(&self) -> u64 {
        self.gate.remaining()
    }

    pub fn delay_budget(&self) -> DelayBudget {
        self.budget
    }

    pub fn release_enabled(&self) -> bool {
        self.gate.enabled(0).expect("static action index")
    }

    /// Prepare arrival at an explicit target time in seconds.
    ///
    /// The caller schedules the one-shot release independently. After interval
    /// admission, a reached numerical attempt stays charged on refusal or
    /// cancellation. Commit spends the successful-delay allowance.
    pub fn prepare_until(&mut self, target_time: f64) -> Result<PreparedDelay<'_>, HybridError> {
        let interval = DelayInterval::new(self.state.time, target_time)?;
        prepare_delay(&mut self.state, &mut self.budget, |source| {
            DelayBuilder::new(
                &self.model,
                self.initial_inventory,
                self.tolerance,
                interval,
            )
            .build(source)
        })
        .map_err(HybridError::from)
    }

    /// Prepare one native delay and assess its exact captured endpoint words.
    ///
    /// Interval admission and the 64-cell audit bound precede attempt charging.
    /// Native preparation precedes audit work. Audit refusal or cancellation
    /// retains the source and success allowance; spent work is not refunded.
    /// The assessment uses the same duration word passed to native evolution.
    /// An inconclusive assessment can still be committed under the measured
    /// acceptance policy.
    pub fn prepare_until_audited(
        &mut self,
        target_time: f64,
        limit: crate::reference::transport::periodic::audit::EndpointLimit,
        rhs_budget: &mut crate::reference::rhs::AuditBudget,
        endpoint_budget: &mut crate::reference::transport::periodic::audit::EndpointBudget,
    ) -> Result<PreparedAuditedDelay<'_>, AuditedDelayError> {
        endpoint::AuditedDelayOwner {
            state: &mut self.state,
            budget: &mut self.budget,
            model: &self.model,
            initial_inventory: self.initial_inventory,
            tolerance: self.tolerance,
        }
        .prepare_until_audited(target_time, limit, rhs_budget, endpoint_budget)
    }

    /// Prepare, assess and install one delay under the existing measured policy.
    ///
    /// Returns the retired state, receipt and owned endpoint report. An
    /// inconclusive assessment still permits installation. Refusal preserves
    /// the live state and success allowance without refunding attempted work.
    #[allow(clippy::question_mark)] // Keep the returned mutable owner explicit in lowering.
    pub fn advance_until_audited(
        &mut self,
        target_time: f64,
        limit: crate::reference::transport::periodic::audit::EndpointLimit,
        rhs_budget: &mut crate::reference::rhs::AuditBudget,
        endpoint_budget: &mut crate::reference::transport::periodic::audit::EndpointBudget,
    ) -> Result<
        (
            State,
            Acceptance,
            crate::reference::transport::periodic::audit::EndpointReport,
        ),
        AuditedDelayError,
    > {
        let prepared =
            match self.prepare_until_audited(target_time, limit, rhs_budget, endpoint_budget) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
        Ok(prepared.commit())
    }

    /// Prepare and commit one delay, returning the retired state and receipt.
    pub fn advance_until(&mut self, target_time: f64) -> Result<(State, Acceptance), HybridError> {
        let interval = DelayInterval::new(self.state.time, target_time)?;
        execute_delay(&mut self.state, &mut self.budget, |source| {
            DelayBuilder::new(
                &self.model,
                self.initial_inventory,
                self.tolerance,
                interval,
            )
            .build(source)
        })
        .map_err(HybridError::from)
    }

    /// Adds INV1 to the measured delay checks, with no fallback on refusal.
    ///
    /// The checker reads the live source and owned candidate under the exclusive
    /// source borrow. Work is charged after provider return, before checking; provider
    /// failure spends no checker credit. Checker refusal or cancellation keeps
    /// both success allowances and the source, but does not refund spent work.
    ///
    /// ```compile_fail
    /// use navier::{hybrid::Simulation, inventory::{InventoryBudget, InventoryPolicy}};
    /// fn replace_checked(sim: &mut Simulation, policy: InventoryPolicy) {
    ///     let mut work = InventoryBudget::new(1);
    ///     let prepared = sim.prepare_until_checked(1.0, policy, &mut work).unwrap();
    ///     prepared.candidate().dissolved()[0] = 0.0;
    ///     prepared.commit();
    /// }
    /// ```
    ///
    /// ```compile_fail
    /// use navier::{hybrid::Simulation, inventory::{InventoryBudget, InventoryPolicy}};
    /// fn reuse_checked(sim: &mut Simulation, policy: InventoryPolicy) {
    ///     let mut work = InventoryBudget::new(1);
    ///     let prepared = sim.prepare_until_checked(1.0, policy, &mut work).unwrap();
    ///     prepared.commit();
    ///     prepared.commit();
    /// }
    /// ```
    pub fn prepare_until_checked(
        &mut self,
        target_time: f64,
        policy: InventoryPolicy,
        check_budget: &mut InventoryBudget,
    ) -> Result<PreparedDelay<'_, State, InventoryAcceptance>, HybridError> {
        match prepare_checked_delay(
            &mut self.state,
            &mut self.budget,
            self.model.cells(),
            policy,
            check_budget,
            |source| DelayInterval::new(source.time, target_time),
            |interval, source| {
                DelayBuilder::new(
                    &self.model,
                    self.initial_inventory,
                    self.tolerance,
                    interval,
                )
                .build(source)
            },
        ) {
            Ok(value) => Ok(value),
            Err(error) => Err(HybridError::from_checked(error)),
        }
    }

    /// Commit an INV1-checked delay; refusal retains all spent work debits.
    pub fn advance_until_checked(
        &mut self,
        target_time: f64,
        policy: InventoryPolicy,
        check_budget: &mut InventoryBudget,
    ) -> Result<(State, InventoryAcceptance), HybridError> {
        match execute_checked_delay(
            &mut self.state,
            &mut self.budget,
            self.model.cells(),
            policy,
            check_budget,
            |source| DelayInterval::new(source.time, target_time),
            |interval, source| {
                DelayBuilder::new(
                    &self.model,
                    self.initial_inventory,
                    self.tolerance,
                    interval,
                )
                .build(source)
            },
        ) {
            Ok(value) => Ok(value),
            Err(error) => Err(HybridError::from_checked(error)),
        }
    }

    /// Prepare a release at the current physical time using linear weights at
    /// the neighboring periodic cell centers. Admission checks the measured
    /// inventory tolerance after the rounded cell additions.
    #[allow(clippy::question_mark)] // Keep the returned firing owner explicit in checked lowering.
    pub fn prepare_release(&mut self) -> Result<PreparedRelease<'_>, HybridError> {
        // Selection refusal precedes physical preparation.
        let firing = match self.gate.prepare(0) {
            Ok(firing) => firing,
            Err(error) => return Err(HybridError::Selection(error)),
        };
        match release::prepare(
            firing,
            &mut self.state,
            |source, particle| release::deposit(&self.model, source, particle),
            |candidate, occurrence| {
                Self::check_state(
                    &self.model,
                    self.initial_inventory,
                    self.tolerance,
                    candidate,
                    occurrence,
                )
            },
        ) {
            Ok(prepared) => Ok(prepared),
            Err(error) => Err(HybridError::from_release(error)),
        }
    }

    fn check(&self, state: &State, occurrence: Occurrence) -> Result<Acceptance, HybridError> {
        Self::check_state(
            &self.model,
            self.initial_inventory,
            self.tolerance,
            state,
            occurrence,
        )
    }

    fn check_state(
        model: &PeriodicTransport,
        initial_inventory: f64,
        tolerance: MassTolerance,
        state: &State,
        occurrence: Occurrence,
    ) -> Result<Acceptance, HybridError> {
        if state.dissolved.len() != model.cells() {
            return Err(NumericalError::Shape {
                expected: model.cells(),
                actual: state.dissolved.len(),
            }
            .into());
        }
        Self::assess_state_values(initial_inventory, tolerance, state, occurrence)
    }

    fn assess_state_values(
        initial_inventory: f64,
        tolerance: MassTolerance,
        state: &State,
        occurrence: Occurrence,
    ) -> Result<Acceptance, HybridError> {
        let mut minimum = f64::INFINITY;
        for (cell, &value) in state.dissolved.iter().enumerate() {
            if !value.is_finite() {
                return Err(NumericalError::Nonfinite.into());
            }
            if value < 0.0 {
                return Err(NumericalError::Negative { cell, value }.into());
            }
            minimum = minimum.min(value);
        }
        let total_salt = state.total_salt();
        let mass_error = (total_salt - initial_inventory).abs();
        let allowed = tolerance.absolute + tolerance.relative * initial_inventory;
        if !total_salt.is_finite() || !allowed.is_finite() {
            return Err(NumericalError::Nonfinite.into());
        }
        if mass_error > allowed {
            return Err(HybridError::Inventory {
                error: mass_error,
                allowed,
            });
        }
        Ok(Acceptance {
            occurrence,
            total_salt,
            mass_error,
            minimum_dissolved: minimum,
        })
    }
}

/// Cancels on drop. There is no API to replace or mutate the checked target.
///
/// ```compile_fail
/// fn overlap(sim: &mut navier::hybrid::Simulation) {
///     let first = sim.prepare_until(1.0).unwrap();
///     let second = sim.prepare_release().unwrap();
///     first.commit();
///     second.commit();
/// }
/// ```
pub struct PreparedDelay<'a, X = State, Report = Acceptance> {
    state: &'a mut X,
    remaining: &'a mut u64,
    candidate: X,
    acceptance: Report,
}

impl<X, Report> PreparedDelay<'_, X, Report> {
    pub fn candidate(&self) -> &X {
        &self.candidate
    }

    /// Returns the retired state so its destructor is outside commitment.
    pub fn commit(self) -> (X, Report) {
        let retired = mem::replace(self.state, self.candidate);
        *self.remaining -= 1;
        (retired, self.acceptance)
    }
}

/// Extraction contact for the actual delay commit; contains no alternate logic.
#[doc(hidden)]
pub fn commit_delay_extraction_root<X, Report>(
    prepared: PreparedDelay<'_, X, Report>,
) -> (X, Report) {
    prepared.commit()
}

/// Extraction probe for the actual release commit and its Minerva dependency.
#[doc(hidden)]
pub fn commit_release_extraction_root(prepared: PreparedRelease<'_>) -> (State, Acceptance) {
    prepared.commit()
}

/// A checked reset bound to the live Minerva firing and physical source.
///
/// Commit applies the firing and installs the prepared field. Dropping this
/// capability cancels both writes.
pub struct PreparedRelease<'a> {
    firing: PetriFiring<'a, ()>,
    state: &'a mut State,
    candidate: State,
    acceptance: Acceptance,
}

impl PreparedRelease<'_> {
    pub fn candidate(&self) -> &State {
        &self.candidate
    }

    pub fn commit(self) -> (State, Acceptance) {
        // No provider, user code, allocation, or destructor between these
        // two state writes. Exclusive ownership hides the intermediate state.
        match self.firing.apply(|_, _, _| Ok::<(), Infallible>(())) {
            Ok(()) => {}
            Err(impossible) => match impossible {},
        }
        let retired = mem::replace(self.state, self.candidate);
        (retired, self.acceptance)
    }
}

pub mod suspension;

impl<X, Report> PreparedDelay<'_, X, Report> {
    /// The receipt of the checked candidate; read-only.
    pub fn receipt(&self) -> &Report {
        &self.acceptance
    }
}
