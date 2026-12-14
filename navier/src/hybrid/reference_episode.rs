//! One persistent stored reference through an owned native hybrid episode.

use super::endpoint::AuditedDelayOwner;
use super::{
    Acceptance, AmountReleaseRequest, AmountThreshold, AuditedDelayError, AuditedReleaseError,
    CellObservationError, DelayBudget, PreparedAuditedDelay, ReleaseAudit, Simulation, State,
    ThresholdDecision,
};

mod fixed_probe;
mod guarded;
use crate::{
    binary64::Finite,
    reference::{
        history::{AmountRadius, CircleMotion, ElapsedTime, HistoryError, PositionRadius},
        observation::classify,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::audit::{EndpointBudget, EndpointLimit, EndpointReport},
    },
};
pub use fixed_probe::{FixedProbeBudget, FixedProbeError, FixedProbeReading};
pub use guarded::{
    CellDelayBoundary, GuardedAdmissionError, GuardedAdmissionRefusal, GuardedAnalysisError,
    GuardedAnalysisRefusal, GuardedBeginError, GuardedBeginRefusal, GuardedDelayBudgets,
    GuardedDelayError, GuardedDelayProgress, GuardedDelayStatus, GuardedEpisode,
    GuardedEpisodeDelay, GuardedInterval, GuardedRun, GuardedRunError, GuardedRunInstruction,
    GuardedRunOutcome, GuardedRunStop, PendingGuardedDelay, PreparedGuardedDelay,
};

#[derive(Debug, thiserror::Error)]
pub enum EpisodeAdmissionError {
    #[error("reference episode requires 3..=64 cells, received {actual}")]
    Dimension { actual: usize },
    #[error("reference episode geometry refused: {0:?}")]
    History(HistoryError),
}

/// Admission refusal retains the actual unconverted simulation.
pub struct EpisodeAdmissionRefusal {
    simulation: Simulation,
    error: EpisodeAdmissionError,
}

impl EpisodeAdmissionRefusal {
    pub fn error(&self) -> &EpisodeAdmissionError {
        &self.error
    }

    pub fn simulation(&self) -> &Simulation {
        &self.simulation
    }

    pub fn into_parts(self) -> (Simulation, EpisodeAdmissionError) {
        (self.simulation, self.error)
    }
}

impl std::fmt::Debug for EpisodeAdmissionRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("EpisodeAdmissionRefusal")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

impl std::fmt::Display for EpisodeAdmissionRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.error, formatter)
    }
}

impl std::error::Error for EpisodeAdmissionRefusal {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

#[derive(Debug, thiserror::Error)]
pub enum EpisodeError {
    #[error(transparent)]
    Observation(CellObservationError),
    #[error(transparent)]
    Delay(AuditedDelayError),
    #[error(transparent)]
    Release(AuditedReleaseError),
    #[error("reference history arithmetic refused: {0:?}")]
    History(HistoryError),
    #[error("reference episode commit ordinal exhausted")]
    Ordinal,
    #[error("prepared packet does not match the reference episode")]
    Packet,
}

/// Historical origin words captured at conversion, which may follow raw evolution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpisodeOrigin {
    field: [u64; 64],
    cells: usize,
    time: u64,
    length: u64,
    velocity: u64,
    rates: [u64; 2],
    packet: Option<(u64, u64)>,
}

impl EpisodeOrigin {
    pub fn field(&self) -> &[u64] {
        &self.field[..self.cells]
    }

    pub fn cells(&self) -> usize {
        self.cells
    }

    pub fn time_bits(&self) -> u64 {
        self.time
    }

    pub fn length_bits(&self) -> u64 {
        self.length
    }

    pub fn velocity_bits(&self) -> u64 {
        self.velocity
    }

    /// Stored right and left rate words, in that order.
    pub fn rate_bits(&self) -> [u64; 2] {
        self.rates
    }

    /// Original position and stock words, in that order.
    pub fn packet_bits(&self) -> Option<(u64, u64)> {
        self.packet
    }
}

/// Reference packet mode; copied historical values grant no live stock authority.
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)] // Keep the bounded ledger inline.
pub enum EpisodePacketStatus {
    Present(PositionRadius),
    Released { elapsed: ElapsedTime, ordinal: u64 },
    InitiallyAbsent,
}

/// An immutable historical cut, containing no continuing simulation or firing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpisodeSnapshot {
    origin: EpisodeOrigin,
    field: [u64; 64],
    time: u64,
    packet: Option<(u64, u64)>,
    radius: AmountRadius,
    elapsed: ElapsedTime,
    ordinal: u64,
    status: EpisodePacketStatus,
    delays: DelayBudget,
    actions: u64,
    marking: u64,
}

impl EpisodeSnapshot {
    pub fn origin(&self) -> &EpisodeOrigin {
        &self.origin
    }

    pub fn field(&self) -> &[u64] {
        &self.field[..self.origin.cells]
    }

    pub fn time_bits(&self) -> u64 {
        self.time
    }

    /// Actual installed position and stock words, in that order.
    pub fn packet_bits(&self) -> Option<(u64, u64)> {
        self.packet
    }

    pub fn radius(&self) -> &AmountRadius {
        &self.radius
    }

    pub fn elapsed(&self) -> &ElapsedTime {
        &self.elapsed
    }

    pub fn ordinal(&self) -> u64 {
        self.ordinal
    }

    pub fn packet_status(&self) -> &EpisodePacketStatus {
        &self.status
    }

    pub fn delay_budget(&self) -> DelayBudget {
        self.delays
    }

    pub fn remaining_actions(&self) -> u64 {
        self.actions
    }

    pub fn marking(&self) -> u64 {
        self.marking
    }
}

/// The actual delay records and the accumulated ledger at their installed cut.
pub struct EpisodeDelay {
    retired: State,
    receipt: Acceptance,
    assessment: EndpointReport,
    snapshot: EpisodeSnapshot,
}

impl EpisodeDelay {
    pub fn retired(&self) -> &State {
        &self.retired
    }

    pub fn receipt(&self) -> &Acceptance {
        &self.receipt
    }

    pub fn assessment(&self) -> &EndpointReport {
        &self.assessment
    }

    pub fn snapshot(&self) -> &EpisodeSnapshot {
        &self.snapshot
    }

    pub fn into_parts(self) -> (State, Acceptance, EndpointReport, EpisodeSnapshot) {
        (self.retired, self.receipt, self.assessment, self.snapshot)
    }
}

/// The actual release records and its installed accumulated reference cut.
pub struct EpisodeRelease {
    retired: State,
    receipt: Acceptance,
    audit: ReleaseAudit,
    snapshot: EpisodeSnapshot,
}

impl EpisodeRelease {
    pub fn retired(&self) -> &State {
        &self.retired
    }

    pub fn receipt(&self) -> &Acceptance {
        &self.receipt
    }

    pub fn audit(&self) -> &ReleaseAudit {
        &self.audit
    }

    pub fn snapshot(&self) -> &EpisodeSnapshot {
        &self.snapshot
    }

    pub fn into_parts(self) -> (State, Acceptance, ReleaseAudit, EpisodeSnapshot) {
        (self.retired, self.receipt, self.audit, self.snapshot)
    }
}

/// A current cell reading against the episode's persistent reference target.
pub struct EpisodeCellReading<'a> {
    episode: &'a ReferenceEpisode,
    cell: usize,
    threshold: AmountThreshold,
    decision: ThresholdDecision,
}

impl EpisodeCellReading<'_> {
    pub fn installed(&self) -> &State {
        self.episode.state()
    }

    pub fn origin(&self) -> &EpisodeOrigin {
        self.episode.origin()
    }

    pub fn radius(&self) -> &AmountRadius {
        self.episode.radius()
    }

    pub fn elapsed(&self) -> &ElapsedTime {
        self.episode.elapsed()
    }

    pub fn ordinal(&self) -> u64 {
        self.episode.ordinal()
    }

    pub fn cell(&self) -> usize {
        self.cell
    }

    pub fn center_bits(&self) -> u64 {
        self.episode.state().dissolved()[self.cell].to_bits()
    }

    pub fn threshold(&self) -> AmountThreshold {
        self.threshold
    }

    pub fn decision(&self) -> ThresholdDecision {
        self.decision
    }
}

#[allow(clippy::large_enum_variant)] // Actual fixed records remain inline.
pub enum EpisodeAmountAction {
    Below,
    Unresolved,
    Attempted(Result<EpisodeRelease, EpisodeError>),
}

/// One accumulated reading and the actual result of its conditional intervention.
pub struct EpisodeAmountRelease {
    request: AmountReleaseRequest,
    delay: EpisodeDelay,
    action: EpisodeAmountAction,
}

impl EpisodeAmountRelease {
    pub fn request(&self) -> AmountReleaseRequest {
        self.request
    }

    pub fn delay(&self) -> &EpisodeDelay {
        &self.delay
    }

    pub fn action(&self) -> &EpisodeAmountAction {
        &self.action
    }

    pub fn decision(&self) -> ThresholdDecision {
        match self.action {
            EpisodeAmountAction::Below => ThresholdDecision::Below,
            EpisodeAmountAction::Unresolved => ThresholdDecision::Unresolved,
            EpisodeAmountAction::Attempted(_) => ThresholdDecision::AtOrAbove,
        }
    }

    pub fn into_parts(self) -> (AmountReleaseRequest, EpisodeDelay, EpisodeAmountAction) {
        (self.request, self.delay, self.action)
    }
}

/// Owns the sole continuing simulation and its private cumulative reference ledger.
///
/// The reference starts at conversion, follows the exact sum of committed stored
/// durations, and uses the captured operator and constant carrier velocity.
/// Release resets that same reference at its independently evolved packet
/// position. Clock, parameter, continuum and independent-controller agreement
/// remain separate. No prepared candidate, mutable simulation or restart escapes.
///
/// ```compile_fail
/// use navier::hybrid::Simulation;
/// fn bypass(mut simulation: Simulation) {
///     let episode = simulation.into_reference_episode().unwrap();
///     simulation.advance_until(1.0).unwrap();
///     drop(episode);
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::ReferenceEpisode;
/// fn replace(episode: &mut ReferenceEpisode) {
///     episode.state().dissolved()[0] = 10.0;
/// }
/// ```
pub struct ReferenceEpisode {
    simulation: Simulation,
    origin: EpisodeOrigin,
    motion: CircleMotion,
    radius: AmountRadius,
    elapsed: ElapsedTime,
    ordinal: u64,
    packet: EpisodePacketStatus,
}

struct NextDelayLedger {
    radius: AmountRadius,
    elapsed: ElapsedTime,
    ordinal: u64,
    packet: EpisodePacketStatus,
}

impl NextDelayLedger {
    fn snapshot(
        &self,
        origin: &EpisodeOrigin,
        candidate: &State,
        delays: DelayBudget,
        actions: u64,
        marking: u64,
    ) -> EpisodeSnapshot {
        EpisodeCut {
            state: candidate,
            origin,
            radius: &self.radius,
            elapsed: &self.elapsed,
            ordinal: self.ordinal,
            packet: &self.packet,
            delays,
            actions,
            marking,
        }
        .capture()
    }
}

struct StageOrdinal<'a> {
    current: &'a mut u64,
    next: u64,
}

impl<'a> StageOrdinal<'a> {
    fn new(current: &'a mut u64) -> Result<Self, EpisodeError> {
        let next = match current.checked_add(1) {
            Some(next) => next,
            None => return Err(EpisodeError::Ordinal),
        };
        Ok(Self { current, next })
    }
}

struct EpisodeCut<'a> {
    state: &'a State,
    origin: &'a EpisodeOrigin,
    radius: &'a AmountRadius,
    elapsed: &'a ElapsedTime,
    ordinal: u64,
    packet: &'a EpisodePacketStatus,
    delays: DelayBudget,
    actions: u64,
    marking: u64,
}

impl EpisodeCut<'_> {
    fn capture(self) -> EpisodeSnapshot {
        let mut field = [0; 64];
        let mut cell = 0;
        while cell < self.origin.cells {
            field[cell] = self.state.dissolved()[cell].to_bits();
            cell += 1;
        }
        EpisodeSnapshot {
            origin: self.origin.clone(),
            field,
            time: self.state.time().to_bits(),
            packet: self
                .state
                .particle()
                .map(|packet| (packet.position.to_bits(), packet.salt_amount.to_bits())),
            radius: self.radius.clone(),
            elapsed: self.elapsed.clone(),
            ordinal: self.ordinal,
            status: self.packet.clone(),
            delays: self.delays,
            actions: self.actions,
            marking: self.marking,
        }
    }
}

/// Only the disjoint fields needed to stage one actual delay.
struct EpisodeDelayOwner<'a> {
    physical: AuditedDelayOwner<'a>,
    origin: &'a EpisodeOrigin,
    motion: &'a CircleMotion,
    radius: &'a mut AmountRadius,
    elapsed: &'a mut ElapsedTime,
    ordinal: StageOrdinal<'a>,
    packet: &'a mut EpisodePacketStatus,
    actions: u64,
    marking: u64,
}

impl<'a> EpisodeDelayOwner<'a> {
    #[allow(clippy::question_mark)] // Preserve the established staging/refusal order.
    fn stage(
        self,
        target_time: f64,
        limit: EndpointLimit,
        rhs: &mut RhsBudget,
        endpoint: &mut EndpointBudget,
    ) -> Result<StagedEpisodeDelay<'a>, EpisodeError> {
        let source = EpisodeCut {
            state: self.physical.state,
            origin: self.origin,
            radius: self.radius,
            elapsed: self.elapsed,
            ordinal: *self.ordinal.current,
            packet: self.packet,
            delays: *self.physical.budget,
            actions: self.actions,
            marking: self.marking,
        }
        .capture();
        let source_packet = self.physical.state.particle();
        let prepared = match self
            .physical
            .prepare_until_audited(target_time, limit, rhs, endpoint)
        {
            Ok(value) => value,
            Err(error) => return Err(EpisodeError::Delay(error)),
        };
        let duration = prepared.assessment().duration();
        let radius = match self.radius.after_delay(prepared.assessment().numerator()) {
            Ok(value) => value,
            Err(error) => return Err(EpisodeError::History(error)),
        };
        let elapsed = match self.elapsed.after_delay(duration) {
            Ok(value) => value,
            Err(error) => return Err(EpisodeError::History(error)),
        };
        let candidate_packet = prepared.candidate().particle();
        let position = match &*self.packet {
            EpisodePacketStatus::Present(position) => {
                let (source, candidate) = match (source_packet, candidate_packet) {
                    (Some(source), Some(candidate)) => (source, candidate),
                    _ => return Err(EpisodeError::Packet),
                };
                let stock = match self.origin.packet {
                    Some((_, stock)) => stock,
                    None => return Err(EpisodeError::Packet),
                };
                if source.salt_amount.to_bits() != stock || candidate.salt_amount.to_bits() != stock
                {
                    return Err(EpisodeError::Packet);
                }
                match position.after_delay(
                    self.motion,
                    source.position.to_bits(),
                    candidate.position.to_bits(),
                    duration,
                ) {
                    Ok(value) => Some(value),
                    Err(error) => return Err(EpisodeError::History(error)),
                }
            }
            EpisodePacketStatus::Released { .. } | EpisodePacketStatus::InitiallyAbsent => {
                if source_packet.is_some() || candidate_packet.is_some() {
                    return Err(EpisodeError::Packet);
                }
                None
            }
        };
        let packet = match position {
            Some(position) => EpisodePacketStatus::Present(position),
            None => self.packet.clone(),
        };
        let next = NextDelayLedger {
            radius,
            elapsed,
            ordinal: self.ordinal.next,
            packet,
        };
        let snapshot = next.snapshot(
            self.origin,
            prepared.candidate(),
            DelayBudget {
                // Successful preparation has spent exactly one attempt.
                attempts: source.delays.attempts - 1,
                accepted: prepared.committed_delays(),
            },
            source.actions,
            source.marking,
        );
        Ok(StagedEpisodeDelay {
            prepared,
            radius: self.radius,
            elapsed: self.elapsed,
            ordinal: self.ordinal.current,
            packet: self.packet,
            next,
            source,
            snapshot,
        })
    }
}

/// One candidate and all disjoint ledger borrows, with every update already staged.
struct StagedEpisodeDelay<'a> {
    prepared: PreparedAuditedDelay<'a>,
    radius: &'a mut AmountRadius,
    elapsed: &'a mut ElapsedTime,
    ordinal: &'a mut u64,
    packet: &'a mut EpisodePacketStatus,
    next: NextDelayLedger,
    source: EpisodeSnapshot,
    snapshot: EpisodeSnapshot,
}

impl StagedEpisodeDelay<'_> {
    fn commit(self) -> EpisodeDelay {
        let (retired, receipt, assessment) = self.prepared.commit();
        *self.radius = self.next.radius;
        *self.elapsed = self.next.elapsed;
        *self.ordinal = self.next.ordinal;
        *self.packet = self.next.packet;
        EpisodeDelay {
            retired,
            receipt,
            assessment,
            snapshot: self.snapshot,
        }
    }
}

impl Simulation {
    /// Consumes this owner once; admission refusal restores it without work.
    #[allow(clippy::manual_range_contains)] // Keep bounded admission in scalar lowering.
    #[allow(clippy::result_large_err)] // Refusal restores the actual simulation inline.
    pub fn into_reference_episode(self) -> Result<ReferenceEpisode, EpisodeAdmissionRefusal> {
        let cells = self.model.cells();
        if cells < 3 || cells > 64 {
            return Err(EpisodeAdmissionRefusal {
                simulation: self,
                error: EpisodeAdmissionError::Dimension { actual: cells },
            });
        }
        let length = self.model.length().to_bits();
        let velocity = self.model.velocity().to_bits();
        let motion = match CircleMotion::new(length, velocity) {
            Ok(value) => value,
            Err(error) => {
                return Err(EpisodeAdmissionRefusal {
                    simulation: self,
                    error: EpisodeAdmissionError::History(error),
                });
            }
        };
        let mut field = [0; 64];
        let mut cell = 0;
        while cell < cells {
            field[cell] = self.state().dissolved()[cell].to_bits();
            cell += 1;
        }
        let packet = self
            .state()
            .particle()
            .map(|packet| (packet.position.to_bits(), packet.salt_amount.to_bits()));
        let status = match packet {
            Some(_) => EpisodePacketStatus::Present(PositionRadius::ZERO),
            None => EpisodePacketStatus::InitiallyAbsent,
        };
        let origin = EpisodeOrigin {
            field,
            cells,
            time: self.state().time().to_bits(),
            length,
            velocity,
            rates: self.model.rate_bits(),
            packet,
        };
        Ok(ReferenceEpisode {
            simulation: self,
            origin,
            motion,
            radius: AmountRadius::ZERO,
            elapsed: ElapsedTime::ZERO,
            ordinal: 0,
            packet: status,
        })
    }
}

impl ReferenceEpisode {
    pub fn state(&self) -> &State {
        self.simulation.state()
    }

    pub fn origin(&self) -> &EpisodeOrigin {
        &self.origin
    }

    pub fn radius(&self) -> &AmountRadius {
        &self.radius
    }

    pub fn elapsed(&self) -> &ElapsedTime {
        &self.elapsed
    }

    pub fn ordinal(&self) -> u64 {
        self.ordinal
    }

    pub fn packet_status(&self) -> &EpisodePacketStatus {
        &self.packet
    }

    pub fn delay_budget(&self) -> DelayBudget {
        self.simulation.delay_budget()
    }

    pub fn remaining_actions(&self) -> u64 {
        self.simulation.remaining_actions()
    }

    pub fn marking(&self) -> &[u64] {
        self.simulation.marking()
    }

    pub fn release_enabled(&self) -> bool {
        self.simulation.release_enabled()
    }

    /// Copies historical data while keeping the live owner private.
    pub fn snapshot(&self) -> EpisodeSnapshot {
        EpisodeCut {
            state: self.state(),
            origin: &self.origin,
            radius: &self.radius,
            elapsed: &self.elapsed,
            ordinal: self.ordinal,
            packet: &self.packet,
            delays: self.simulation.delay_budget(),
            actions: self.simulation.remaining_actions(),
            marking: self.simulation.marking()[0],
        }
        .capture()
    }

    /// Publishes a final historical cut and consumes the continuing authority.
    pub fn close(self) -> EpisodeSnapshot {
        self.snapshot()
    }

    /// Precomputes every ledger change before committing the actual audited delay.
    /// Refusal preserves the prefix and retains reached numerical and audit work.
    pub fn advance_until_audited(
        &mut self,
        target_time: f64,
        limit: EndpointLimit,
        rhs: &mut RhsBudget,
        endpoint: &mut EndpointBudget,
    ) -> Result<EpisodeDelay, EpisodeError> {
        let staged = self.stage_delay(target_time, limit, rhs, endpoint)?;
        Ok(staged.commit())
    }

    fn stage_delay(
        &mut self,
        target_time: f64,
        limit: EndpointLimit,
        rhs: &mut RhsBudget,
        endpoint: &mut EndpointBudget,
    ) -> Result<StagedEpisodeDelay<'_>, EpisodeError> {
        let ordinal = StageOrdinal::new(&mut self.ordinal)?;
        let actions = self.simulation.remaining_actions();
        let marking = self.simulation.marking()[0];
        EpisodeDelayOwner {
            physical: AuditedDelayOwner {
                state: &mut self.simulation.state,
                budget: &mut self.simulation.budget,
                model: &self.simulation.model,
                initial_inventory: self.simulation.initial_inventory,
                tolerance: self.simulation.tolerance,
            },
            origin: &self.origin,
            motion: &self.motion,
            radius: &mut self.radius,
            elapsed: &mut self.elapsed,
            ordinal,
            packet: &mut self.packet,
            actions,
            marking,
        }
        .stage(target_time, limit, rhs, endpoint)
    }

    /// Charges native reset discrepancy and reference packet uncertainty before commit.
    #[allow(clippy::question_mark)] // Keep the firing owner explicit on refusal.
    pub fn release_audited(
        &mut self,
        budget: &mut ReleaseBudget,
    ) -> Result<EpisodeRelease, EpisodeError> {
        let ordinal = match self.ordinal.checked_add(1) {
            Some(value) => value,
            None => return Err(EpisodeError::Ordinal),
        };
        let prepared = match self.simulation.prepare_release_audited(budget) {
            Ok(value) => value,
            Err(error) => return Err(EpisodeError::Release(error)),
        };
        let (stock, position) = match (&self.packet, self.origin.packet) {
            (EpisodePacketStatus::Present(position), Some((_, stock))) => (stock, position),
            _ => return Err(EpisodeError::Packet),
        };
        if prepared.audit().words().stock != stock
            || prepared.audit().words().length != self.origin.length
            || prepared.candidate().particle().is_some()
        {
            return Err(EpisodeError::Packet);
        }
        let radius = match self.radius.after_release(
            stock,
            position,
            &self.motion,
            self.origin.cells,
            prepared.audit().numerator(),
        ) {
            Ok(value) => value,
            Err(error) => return Err(EpisodeError::History(error)),
        };
        let status = EpisodePacketStatus::Released {
            elapsed: self.elapsed.clone(),
            ordinal,
        };
        let (retired, receipt, audit) = prepared.commit();
        self.radius = radius;
        self.ordinal = ordinal;
        self.packet = status;
        Ok(EpisodeRelease {
            retired,
            receipt,
            audit,
            snapshot: self.snapshot(),
        })
    }

    /// Reads the persistent field reference using the accumulated radius.
    /// This allocates nothing, charges no allowance and supplies no action authority.
    pub fn cell_amount(
        &self,
        cell: usize,
        threshold: AmountThreshold,
    ) -> Result<EpisodeCellReading<'_>, CellObservationError> {
        let word = match self.state().dissolved().get(cell) {
            Some(value) => value.to_bits(),
            None => {
                return Err(CellObservationError::Cell {
                    cell,
                    cells: self.origin.cells,
                });
            }
        };
        let center = Finite::from_bits(word).expect("installed episode field is finite");
        Ok(EpisodeCellReading {
            episode: self,
            cell,
            threshold,
            decision: classify(center, self.radius.numerator(), threshold),
        })
    }

    /// Installs a tracked delay and conditionally releases on its accumulated reading.
    /// Release refusal retains that delay, its ledger and all reached work.
    #[allow(clippy::question_mark)] // Keep the continuing owner explicit on refusal.
    pub fn advance_then_release_if_amount(
        &mut self,
        request: AmountReleaseRequest,
        rhs: &mut RhsBudget,
        endpoint: &mut EndpointBudget,
        release: &mut ReleaseBudget,
    ) -> Result<EpisodeAmountRelease, EpisodeError> {
        if request.cell >= self.origin.cells {
            return Err(EpisodeError::Observation(CellObservationError::Cell {
                cell: request.cell,
                cells: self.origin.cells,
            }));
        }
        let delay =
            match self.advance_until_audited(request.horizon.value(), request.limit, rhs, endpoint)
            {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
        let center = Finite::from_bits(delay.assessment().candidate()[request.cell])
            .expect("audited episode endpoint is finite");
        let decision = classify(center, self.radius.numerator(), request.threshold);
        let action = match decision {
            ThresholdDecision::Below => EpisodeAmountAction::Below,
            ThresholdDecision::AtOrAbove => {
                EpisodeAmountAction::Attempted(self.release_audited(release))
            }
            ThresholdDecision::Unresolved => EpisodeAmountAction::Unresolved,
        };
        Ok(EpisodeAmountRelease {
            request,
            delay,
            action,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hybrid::{MassTolerance, Particle};
    use crate::{
        periodic::PeriodicTransport,
        reference::{
            Register,
            history::HistoryQuantity,
            transport::periodic::audit::{CellGuardBudget, polygon::PolygonBudget},
        },
    };

    fn episode() -> ReferenceEpisode {
        Simulation::new(
            PeriodicTransport::new(3, 3.0, 1.0, 0.1).unwrap(),
            vec![2.0, 1.0, 1.0],
            Particle {
                position: 2.99,
                salt_amount: 0.1,
            },
            2,
            DelayBudget {
                attempts: 4,
                accepted: 3,
            },
            MassTolerance {
                absolute: 1e-10,
                relative: 1e-10,
            },
        )
        .unwrap()
        .into_reference_episode()
        .unwrap()
    }

    fn fill_radius(owner: &mut ReferenceEpisode) {
        // A conservative saturated test ledger exercises the otherwise remote
        // carry path. The actual prepared candidate and report are never forged.
        owner.radius = AmountRadius::ZERO
            .after_delay(&Register::from_limbs([u64::MAX; 132]))
            .unwrap();
    }

    fn assert_staged_delay_custody(mut owner: ReferenceEpisode) {
        let source = owner.snapshot();
        let source_allocation = owner.state().dissolved().as_ptr();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let staged = owner
            .stage_delay(
                1.0 / 16.0,
                EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
                &mut rhs,
                &mut endpoint,
            )
            .unwrap();
        assert_eq!(staged.source, source);
        assert_eq!(
            staged.prepared.assessment().audit().words().source,
            source.field()
        );
        assert_eq!(
            staged.prepared.assessment().candidate(),
            staged.snapshot.field()
        );
        let candidate_allocation = staged.prepared.candidate().dissolved().as_ptr();
        let prospective = staged.snapshot.clone();
        let installed = staged.commit();
        assert_eq!(installed.retired().dissolved().as_ptr(), source_allocation);
        assert_eq!(owner.state().dissolved().as_ptr(), candidate_allocation);
        assert_eq!(installed.snapshot(), &prospective);
        assert_eq!(owner.snapshot(), prospective);
        assert_eq!((rhs.remaining(), endpoint.remaining()), (0, 0));
    }

    #[test]
    fn present_packet_staging_installs_the_actual_candidate_and_prospective_cut() {
        assert_staged_delay_custody(episode());
    }

    #[test]
    fn released_packet_staging_installs_the_actual_candidate_and_prospective_cut() {
        let mut owner = episode();
        owner.release_audited(&mut ReleaseBudget::new(1)).unwrap();
        assert_staged_delay_custody(owner);
    }

    #[test]
    fn initially_absent_staging_installs_the_actual_candidate_and_prospective_cut() {
        let mut simulation = episode().simulation;
        simulation.prepare_release().unwrap().commit();
        assert_staged_delay_custody(simulation.into_reference_episode().unwrap());
    }

    #[test]
    fn staged_delay_cancellation_keeps_source_allocation_and_every_ledger() {
        let mut owner = episode();
        let source_allocation = owner.state().dissolved().as_ptr();
        let mut expected = owner.snapshot();
        expected.delays.attempts -= 1;
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let staged = owner
            .stage_delay(
                1.0 / 16.0,
                EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
                &mut rhs,
                &mut endpoint,
            )
            .unwrap();
        drop(staged);
        assert_eq!(owner.state().dissolved().as_ptr(), source_allocation);
        assert_eq!(owner.snapshot(), expected);
        assert_eq!((rhs.remaining(), endpoint.remaining()), (0, 0));
    }

    #[test]
    fn exhausted_ordinal_refuses_before_source_capture() {
        let mut owner = episode();
        owner.ordinal = u64::MAX;
        // A poisoned private origin detects accidental capture before admission.
        owner.origin.cells = 65;
        let state = owner.state().clone();
        let budget = owner.delay_budget();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        assert!(matches!(
            owner.stage_delay(
                f64::NAN,
                EndpointLimit::from_bits(0).unwrap(),
                &mut rhs,
                &mut endpoint,
            ),
            Err(EpisodeError::Ordinal)
        ));
        assert_eq!(owner.state(), &state);
        assert_eq!(owner.delay_budget(), budget);
        assert_eq!(owner.origin.cells, 65);
        assert_eq!(owner.ordinal(), u64::MAX);
        assert_eq!((rhs.remaining(), endpoint.remaining()), (2, 1));
    }

    #[test]
    fn amount_capacity_after_delay_audit_cancels_commit_and_keeps_spent_work() {
        let mut owner = episode();
        fill_radius(&mut owner);
        let state = owner.state().clone();
        let before = owner.snapshot();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        assert!(matches!(
            owner.advance_until_audited(
                1.0 / 16.0,
                EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
                &mut rhs,
                &mut endpoint
            ),
            Err(EpisodeError::History(HistoryError::Capacity {
                quantity: HistoryQuantity::FieldAmount
            }))
        ));
        assert_eq!(owner.state(), &state);
        assert_eq!(owner.radius(), before.radius());
        assert_eq!(owner.elapsed(), before.elapsed());
        assert_eq!(owner.packet_status(), before.packet_status());
        assert_eq!(owner.ordinal(), 0);
        assert_eq!(
            owner.delay_budget(),
            DelayBudget {
                attempts: 3,
                accepted: 3
            }
        );
        assert_eq!((rhs.remaining(), endpoint.remaining()), (0, 0));
        assert_eq!(owner.remaining_actions(), 2);
        assert_eq!(owner.marking(), &[1]);

        let mut retry_rhs = RhsBudget::new(2);
        let mut retry_endpoint = EndpointBudget::new(1);
        assert!(matches!(
            owner.advance_until_audited(
                1.0 / 16.0,
                EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
                &mut retry_rhs,
                &mut retry_endpoint
            ),
            Err(EpisodeError::History(HistoryError::Capacity {
                quantity: HistoryQuantity::FieldAmount
            }))
        ));
        assert_eq!(owner.state(), &state);
        assert_eq!(owner.radius(), before.radius());
        assert_eq!(owner.elapsed(), before.elapsed());
        assert_eq!(owner.packet_status(), before.packet_status());
        assert_eq!(owner.ordinal(), 0);
        assert_eq!(
            owner.delay_budget(),
            DelayBudget {
                attempts: 2,
                accepted: 3
            }
        );
        assert_eq!((retry_rhs.remaining(), retry_endpoint.remaining()), (0, 0));
        assert_eq!(owner.remaining_actions(), 2);
        assert_eq!(owner.marking(), &[1]);
    }

    #[test]
    fn amount_capacity_after_release_audit_cancels_firing_and_keeps_audit_debit() {
        let mut owner = episode();
        fill_radius(&mut owner);
        let before = owner.snapshot();
        let mut release = ReleaseBudget::new(1);
        assert!(matches!(
            owner.release_audited(&mut release),
            Err(EpisodeError::History(HistoryError::Capacity {
                quantity: HistoryQuantity::FieldAmount
            }))
        ));
        assert_eq!(owner.snapshot(), before);
        assert_eq!(release.remaining(), 0);
        assert!(owner.release_enabled());

        let mut retry_release = ReleaseBudget::new(1);
        assert!(matches!(
            owner.release_audited(&mut retry_release),
            Err(EpisodeError::History(HistoryError::Capacity {
                quantity: HistoryQuantity::FieldAmount
            }))
        ));
        assert_eq!(owner.snapshot(), before);
        assert_eq!(retry_release.remaining(), 0);
        assert!(owner.release_enabled());
    }

    #[test]
    fn exhausted_ordinal_precedes_every_native_attempt_and_audit_debit() {
        let mut owner = episode();
        owner.ordinal = u64::MAX;
        let before = owner.snapshot();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let mut release = ReleaseBudget::new(1);
        assert!(matches!(
            owner.advance_until_audited(
                1.0 / 16.0,
                EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
                &mut rhs,
                &mut endpoint
            ),
            Err(EpisodeError::Ordinal)
        ));
        assert!(matches!(
            owner.release_audited(&mut release),
            Err(EpisodeError::Ordinal)
        ));
        assert_eq!(owner.snapshot(), before);
        assert_eq!(
            (rhs.remaining(), endpoint.remaining(), release.remaining()),
            (2, 1, 1)
        );
    }

    fn guard(owner: ReferenceEpisode) -> GuardedEpisode {
        GuardedEpisode::new(
            owner,
            &[CellDelayBoundary::new(
                0,
                AmountThreshold::from_bits(100.0_f64.to_bits()).unwrap(),
            )],
        )
        .unwrap()
    }

    #[test]
    fn guarded_ordinal_precedes_invalid_target_empty_chain_and_every_debit() {
        let mut episode = episode();
        episode.ordinal = u64::MAX;
        let mut owner = guard(episode);
        let before = owner.episode().snapshot();
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let mut polygon = PolygonBudget::new(1);
        let mut guards = CellGuardBudget::new(1);
        assert!(matches!(
            owner.prepare_until_guarded(
                f64::NAN,
                EndpointLimit::from_bits(0).unwrap(),
                &[],
                &mut GuardedDelayBudgets::new(&mut rhs, &mut endpoint, &mut polygon, &mut guards,),
            ),
            Err(GuardedDelayError::Episode(EpisodeError::Ordinal))
        ));
        assert_eq!(owner.episode().snapshot(), before);
        assert_eq!(
            (
                rhs.remaining(),
                endpoint.remaining(),
                polygon.remaining(),
                guards.remaining()
            ),
            (2, 1, 1, 1)
        );
    }

    #[test]
    fn guarded_amount_capacity_precedes_polygon_admission_and_guard_work() {
        let mut episode = episode();
        fill_radius(&mut episode);
        let mut owner = guard(episode);
        let mut expected = owner.episode().snapshot();
        expected.delays.attempts -= 1;
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let mut polygon = PolygonBudget::new(1);
        let mut guards = CellGuardBudget::new(1);
        assert!(matches!(
            owner.prepare_until_guarded(
                1.0 / 16.0,
                EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
                &[],
                &mut GuardedDelayBudgets::new(&mut rhs, &mut endpoint, &mut polygon, &mut guards,),
            ),
            Err(GuardedDelayError::Episode(EpisodeError::History(
                HistoryError::Capacity {
                    quantity: HistoryQuantity::FieldAmount
                }
            )))
        ));
        assert_eq!(owner.episode().snapshot(), expected);
        assert_eq!(
            (
                rhs.remaining(),
                endpoint.remaining(),
                polygon.remaining(),
                guards.remaining()
            ),
            (0, 0, 1, 1)
        );
    }

    #[test]
    fn guarded_packet_failure_preserves_history_before_polygon_work() {
        let mut episode = episode();
        // Exercise refusal of a corrupted private ledger, with the actual packet intact.
        episode.packet = EpisodePacketStatus::InitiallyAbsent;
        let mut owner = guard(episode);
        let mut expected = owner.episode().snapshot();
        expected.delays.attempts -= 1;
        let mut rhs = RhsBudget::new(2);
        let mut endpoint = EndpointBudget::new(1);
        let mut polygon = PolygonBudget::new(1);
        let mut guards = CellGuardBudget::new(1);
        assert!(matches!(
            owner.prepare_until_guarded(
                1.0 / 16.0,
                EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap(),
                &[],
                &mut GuardedDelayBudgets::new(&mut rhs, &mut endpoint, &mut polygon, &mut guards,),
            ),
            Err(GuardedDelayError::Episode(EpisodeError::Packet))
        ));
        assert_eq!(owner.episode().snapshot(), expected);
        assert_eq!(
            (
                rhs.remaining(),
                endpoint.remaining(),
                polygon.remaining(),
                guards.remaining()
            ),
            (0, 0, 1, 1)
        );
    }
}
