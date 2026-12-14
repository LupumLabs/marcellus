//! Persistent sites on one original-word response history.
//!
//! A privately constructed `ProbedCell` witnesses an actual call to `commit`.
//! Other probes can follow that same witness without installing the cell again.
//! Checkpoints compare all retained physical words, not just endpoint values.
//! Bit-identical histories are equivalent; there is no global identity service.
//!
//! Spatial readings remain numerical diagnostics. A transfer sample also borrows
//! six exact finite Fourier-phase bounds; none is a bound on the spatial reading
//! or on a continuum trajectory. This wrapper has no source-derived qualification.

use super::*;
use crate::free_surface::phase::TurnCoordinate;

/// Fixed scalar inspection/copy allowance for a cursor/receipt or handoff check.
/// A cursor includes a checkpoint and six full captures, not just endpoint words.
/// This conservative allowance covers their bounded comparisons, captures,
/// masks and copies; it is not a mechanised cost or wall-time guarantee.
pub const PROBE_COMMIT_WORK: u64 = 1 << 15;
/// Precharged scalar arithmetic/inspection allowance for one bounded point readout.
/// This is source-level accounting, not a wall-time or compiler stack bound.
pub const PROBE_READOUT_WORK: u64 = 1 << 16;
/// One full handoff comparison, three numerical readouts and six exact phase queries.
pub const PROBE_TRANSFER_WORK: u64 =
    PROBE_COMMIT_WORK + 3 * PROBE_READOUT_WORK + (MODES * 2) as u64 * DETAIL_PRESSURE_WORK_BOUND;

/// Source-level live storage: retained six-phase result, one kernel workspace,
/// and 32 KiB for bounded capture/readout temporaries. No heap allocation is used.
/// This does not bound compiler/ABI stack allocation or process RSS.
pub const PROBE_TRANSFER_WORKSPACE_BYTES: usize = std::mem::size_of::<
    ProbeTransferSample<'static, 'static, 'static, 'static>,
>() + DETAIL_PRESSURE_WORKSPACE_BYTES
    + 32 * 1024;
const _: () = assert!(PROBE_TRANSFER_WORKSPACE_BYTES <= 256 * 1024);

/// A refusal of probe continuity, work, or the existing diagnostic/exact query.
/// No variant asserts that a physical tolerance has been exceeded.
#[derive(Clone, Debug, PartialEq)]
pub enum ProbeError {
    Owner,
    History,
    Transfer,
    Budget,
    Cancelled,
    Readout(Error),
    Pressure(DetailPressureRefusal),
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), ProbeError> {
    match budget.charge_core(work) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(ProbeError::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(ProbeError::Cancelled),
    }
}

/// Fixed fractions of the horizontal period and the original physical depth.
/// The original parameter words fix the metre scale; no coordinate conversion
/// or camera interpretation is certified by this type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeLocation {
    point: [TurnCoordinate; 2],
    depth: DetailDepth,
    parameters: Parameters,
}

impl ProbeLocation {
    pub const fn point(self) -> [TurnCoordinate; 2] {
        self.point
    }
    pub const fn depth(self) -> DetailDepth {
        self.depth
    }
    pub const fn parameters(self) -> Parameters {
        self.parameters
    }
}

/// One-sided cell-polynomial meaning, independent of rounded absolute clocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeSide {
    StartRight,
    Interior,
    EndLeft,
}

/// Original temporal provenance of a numerical reading. Local physical elapsed
/// time is `duration * theta`; start/stage clocks are rounded metadata, not an
/// exact accumulated physical origin. The parent cell retains history and steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeInstant {
    start: u64,
    duration: u64,
    stage_times: [u64; 2],
    theta: u64,
    temporal: TemporalDescriptor,
    side: ProbeSide,
}

impl ProbeInstant {
    pub const fn start_bits(self) -> u64 {
        self.start
    }
    pub const fn duration_bits(self) -> u64 {
        self.duration
    }
    pub const fn stage_time_bits(self) -> [u64; 2] {
        self.stage_times
    }
    pub const fn theta_bits(self) -> u64 {
        self.theta
    }
    pub const fn temporal(self) -> TemporalDescriptor {
        self.temporal
    }
    pub const fn side(self) -> ProbeSide {
        self.side
    }
}

fn instant(receipt: &Receipt<'_>, theta: f64) -> Result<ProbeInstant, ProbeError> {
    if !theta.is_finite() || !(0.0..=1.0).contains(&theta) {
        return Err(ProbeError::Readout(Error::Time));
    }
    Ok(ProbeInstant {
        start: receipt.start.to_bits(),
        duration: receipt.duration.to_bits(),
        stage_times: receipt.stage_times.map(f64::to_bits),
        theta: theta.to_bits(),
        temporal: receipt.method.descriptor(),
        side: if theta == 0.0 {
            ProbeSide::StartRight
        } else if theta == 1.0 {
            ProbeSide::EndLeft
        } else {
            ProbeSide::Interior
        },
    })
}

fn same_values(left: &Coefficients, right: &Coefficients) -> bool {
    left.iter().zip(right).all(|(a, b)| {
        a.height.map(f64::to_bits) == b.height.map(f64::to_bits)
            && a.poloidal.map(|p| p.map(f64::to_bits)) == b.poloidal.map(|p| p.map(f64::to_bits))
            && a.transverse.map(|p| p.map(f64::to_bits))
                == b.transverse.map(|p| p.map(f64::to_bits))
    })
}

#[derive(Clone, Debug)]
struct Checkpoint<'o> {
    operator: &'o Operator,
    values: Coefficients,
    time: u64,
    steps: u64,
    history: Option<detail::CommitHistory>,
}

impl<'o> Checkpoint<'o> {
    fn from_state(state: &State<'o>) -> Self {
        Self {
            operator: state.operator,
            values: state.values,
            time: state.time.to_bits(),
            steps: state.steps,
            history: state.history,
        }
    }

    fn same(&self, other: &Self) -> bool {
        std::ptr::eq(self.operator, other.operator)
            && self.time == other.time
            && self.steps == other.steps
            && same_values(&self.values, &other.values)
            && match (&self.history, &other.history) {
                (None, None) => true,
                (Some(a), Some(b)) => a.probe_same_history(b),
                _ => false,
            }
    }

    fn matches_state(&self, state: &State<'o>) -> bool {
        self.same(&Self::from_state(state))
    }
}

/// Bounded complete handoff context, including every mode/phase and cumulative
/// survivor mask. Successor source equality alone does not identify a handoff.
#[derive(Clone, Debug)]
struct Handoff<'o> {
    source: &'o Operator,
    target: &'o Operator,
    words: [[DetailTransferWords; 2]; MODES],
}

impl<'o> Handoff<'o> {
    fn capture(transfer: &DetailTransfer<'_, '_, 'o, 'o>) -> Result<Self, ProbeError> {
        let capture = |m, p| transfer.capture(m, p).ok_or(ProbeError::Transfer);
        Ok(Self {
            source: transfer.source_operator(),
            target: transfer.target(),
            words: [
                [capture(0, 0)?, capture(0, 1)?],
                [capture(1, 0)?, capture(1, 1)?],
                [capture(2, 0)?, capture(2, 1)?],
            ],
        })
    }

    fn same(&self, other: &Self) -> bool {
        std::ptr::eq(self.source, other.source)
            && std::ptr::eq(self.target, other.target)
            && self.words == other.words
    }
}

#[derive(Clone, Debug)]
struct Cursor<'o> {
    checkpoint: Checkpoint<'o>,
    handoff: Option<Handoff<'o>>,
}

impl Cursor<'_> {
    fn same(&self, other: &Self) -> bool {
        self.checkpoint.same(&other.checkpoint)
            && match (&self.handoff, &other.handoff) {
                (None, None) => true,
                (Some(a), Some(b)) => a.same(b),
                _ => false,
            }
    }
}

/// An independently located cursor on one response history. Binding starts at
/// the supplied state; earlier commits are retained only as its current history.
/// Commit/follow operations advance this cursor, while queries do not.
#[derive(Debug)]
pub struct ResponseProbe<'o> {
    location: ProbeLocation,
    cursor: Cursor<'o>,
    last_before: Option<Cursor<'o>>,
}

impl<'o> ResponseProbe<'o> {
    pub fn bind(state: &State<'o>, point: [TurnCoordinate; 2], depth: DetailDepth) -> Self {
        Self {
            location: ProbeLocation {
                point,
                depth,
                parameters: state.operator.parameters,
            },
            cursor: Cursor {
                checkpoint: Checkpoint::from_state(state),
                handoff: None,
            },
            last_before: None,
        }
    }

    pub const fn location(&self) -> ProbeLocation {
        self.location
    }

    pub const fn steps(&self) -> u64 {
        self.cursor.checkpoint.steps
    }

    pub const fn time_bits(&self) -> u64 {
        self.cursor.checkpoint.time
    }

    fn check_prepared(&self, prepared: &Prepared<'_, 'o>) -> Result<(), ProbeError> {
        if !std::ptr::eq(self.cursor.checkpoint.operator, prepared.state.operator) {
            return Err(ProbeError::Owner);
        }
        if !self.cursor.checkpoint.matches_state(prepared.state) {
            return Err(ProbeError::History);
        }
        Ok(())
    }

    /// Validates and precharges before the existing installation operation.
    /// Refusal retains the unconsumed Prepared, cursor and physical source.
    /// The returned witness can be followed by any other matching probe.
    #[allow(clippy::result_large_err)] // Recover actual exclusive Prepared authority without allocation.
    pub fn commit<'s>(
        &mut self,
        prepared: Prepared<'s, 'o>,
        budget: &mut Budget,
    ) -> Result<ProbedCell<'o>, ProbeCommitRefusal<'s, 'o>> {
        let checked = self
            .check_prepared(&prepared)
            .and_then(|()| charge(budget, PROBE_COMMIT_WORK));
        if let Err(error) = checked {
            return Err(ProbeCommitRefusal { error, prepared });
        }
        let before = self.cursor.clone();
        // prepare already excluded an exhausted step count. All construction is
        // completed before installation; no fallible operation follows commit.
        let steps = prepared.state.steps + 1;
        let after = Cursor {
            checkpoint: Checkpoint {
                operator: prepared.receipt.operator,
                values: *prepared.receipt.endpoint(),
                time: prepared.receipt.stage_times[prepared.receipt.method.stages() - 1].to_bits(),
                steps,
                history: Some(detail::CommitHistory::new(&prepared.receipt, steps)),
            },
            handoff: None,
        };
        let receipt = prepared.commit();
        self.cursor = after.clone();
        self.last_before = Some(before.clone());
        Ok(ProbedCell {
            receipt,
            before,
            after,
        })
    }

    /// Follows another probe's actual commit without installing it again.
    /// A skipped commit or different predecessor/handoff is a history refusal.
    pub fn follow_commit(
        &mut self,
        cell: &ProbedCell<'o>,
        budget: &mut Budget,
    ) -> Result<(), ProbeError> {
        if !self.cursor.same(&cell.before) {
            return Err(ProbeError::History);
        }
        charge(budget, PROBE_COMMIT_WORK)?;
        self.cursor = cell.after.clone();
        self.last_before = Some(cell.before.clone());
        Ok(())
    }

    /// Follows an actual representation transfer at the current committed end.
    /// The unchanged original history and cumulative survivor masks are checked
    /// before replacing the cursor. Repeated immediate transfers stay bounded.
    pub fn follow_transfer(
        &mut self,
        state: &State<'o>,
        transfer: &DetailTransfer<'_, '_, 'o, 'o>,
        budget: &mut Budget,
    ) -> Result<(), ProbeError> {
        let source = &self.cursor.checkpoint;
        if !std::ptr::eq(source.operator, transfer.source_operator())
            || !std::ptr::eq(state.operator, transfer.target())
            || state.operator.parameters != self.location.parameters
        {
            return Err(ProbeError::Owner);
        }
        let history = source.history.as_ref().ok_or(ProbeError::History)?;
        if source.time != transfer.time.to_bits()
            || source.steps != transfer.steps()
            || !same_values(&source.values, transfer.source_values())
            || !history.probe_matches_receipt(transfer.previous())
            || history.probe_surviving() != transfer.source_surviving()
        {
            return Err(ProbeError::History);
        }
        let checkpoint = Checkpoint {
            operator: transfer.target(),
            values: *transfer.retained_values(),
            time: source.time,
            steps: source.steps,
            history: Some(history.probe_transferred(transfer.target_surviving())),
        };
        if !checkpoint.matches_state(state) {
            return Err(ProbeError::History);
        }
        let handoff = Handoff::capture(transfer)?;
        charge(budget, PROBE_COMMIT_WORK)?;
        self.cursor = Cursor {
            checkpoint,
            handoff: Some(handoff),
        };
        self.last_before = None;
        Ok(())
    }

    /// Reads the latest followed committed cell at this probe's fixed site.
    /// Holding an earlier sample is allowed; querying a stale cell is refused.
    pub fn sample<'r>(
        &self,
        cell: &'r ProbedCell<'o>,
        theta: f64,
        budget: &mut Budget,
    ) -> Result<ProbeSample<'r, 'o>, ProbeError> {
        if !self.matches_cell(cell) {
            return Err(ProbeError::History);
        }
        let instant = instant(&cell.receipt, theta)?;
        charge(budget, PROBE_COMMIT_WORK + PROBE_READOUT_WORK)?;
        let (readout, traction) = reading(&cell.receipt, self.location, theta)?;
        Ok(ProbeSample {
            cell,
            location: self.location,
            instant,
            readout,
            traction,
        })
    }

    /// Candidate-only observation. It cannot be used by follow_commit or by
    /// transfer_sample and never advances the cursor or installs the candidate.
    ///
    /// ```compile_fail
    /// use navier::free_surface::response::*;
    /// fn not_a_commit<'o>(probe: &mut ResponseProbe<'o>, preview: &ProbePreview<'_, 'o>, budget: &mut Budget) {
    ///     probe.follow_commit(preview, budget).unwrap();
    /// }
    /// ```
    pub fn preview<'r>(
        &self,
        prepared: &'r Prepared<'_, 'o>,
        theta: f64,
        budget: &mut Budget,
    ) -> Result<ProbePreview<'r, 'o>, ProbeError> {
        self.check_prepared(prepared)?;
        let instant = instant(&prepared.receipt, theta)?;
        charge(budget, PROBE_COMMIT_WORK + PROBE_READOUT_WORK)?;
        let (readout, traction) = reading(&prepared.receipt, self.location, theta)?;
        Ok(ProbePreview {
            receipt: &prepared.receipt,
            location: self.location,
            instant,
            readout,
            traction,
        })
    }

    /// Connects the same committed successor to the exact handoff this probe
    /// followed. The six finite phase bounds are not a pointwise spatial bound.
    /// Work is precharged atomically; a later capacity/cancellation refusal may
    /// spend it but returns no partial group and changes no lifecycle owner.
    pub fn transfer_sample<'b, 'receipt, 'origin>(
        &self,
        cell: &'b ProbedCell<'o>,
        transfer: &'b DetailTransfer<'receipt, 'origin, 'o, 'o>,
        budget: &mut Budget,
    ) -> Result<ProbeTransferSample<'b, 'receipt, 'origin, 'o>, ProbeError> {
        if !self.matches_cell(cell) {
            return Err(ProbeError::History);
        }
        let handoff = cell.before.handoff.as_ref().ok_or(ProbeError::Transfer)?;
        if !handoff.same(&Handoff::capture(transfer)?) {
            return Err(ProbeError::Transfer);
        }
        transfer
            .validate_successor(&cell.receipt)
            .map_err(|_| ProbeError::Transfer)?;
        charge(budget, PROBE_TRANSFER_WORK)?;
        let numerical = transfer
            .observe(
                &cell.receipt,
                self.location.point,
                f64::from_bits(self.location.depth.bits()),
            )
            .map_err(ProbeError::Readout)?;
        let mut phases = Budget {
            remaining: (MODES * 2) as u64 * DETAIL_PRESSURE_WORK_BOUND,
            cancellation: budget.cancellation.clone(),
        };
        let mut bounds = |mode, phase| {
            transfer
                .pressure_bounds(&cell.receipt, mode, phase, self.location.depth, &mut phases)
                .map_err(ProbeError::Pressure)
        };
        let exact_phases = [
            [bounds(0, 0)?, bounds(0, 1)?],
            [bounds(1, 0)?, bounds(1, 1)?],
            [bounds(2, 0)?, bounds(2, 1)?],
        ];
        Ok(ProbeTransferSample {
            cell,
            location: self.location,
            numerical,
            exact_phases,
        })
    }

    fn matches_cell(&self, cell: &ProbedCell<'o>) -> bool {
        self.cursor.same(&cell.after)
            && self
                .last_before
                .as_ref()
                .is_some_and(|before| before.same(&cell.before))
    }
}

fn reading(
    receipt: &Receipt<'_>,
    location: ProbeLocation,
    theta: f64,
) -> Result<(BulkReadout, [f64; 3]), ProbeError> {
    let readout = receipt
        .bulk_readout(theta, location.point, f64::from_bits(location.depth.bits()))
        .map_err(ProbeError::Readout)?;
    let traction = receipt
        .applied_traction(theta, location.point)
        .map_err(ProbeError::Readout)?;
    Ok((readout, traction))
}

/// Recoverable refusal of the probe's installation wrapper.
#[derive(Debug)]
pub struct ProbeCommitRefusal<'s, 'o> {
    error: ProbeError,
    prepared: Prepared<'s, 'o>,
}

impl<'s, 'o> ProbeCommitRefusal<'s, 'o> {
    pub const fn error(&self) -> &ProbeError {
        &self.error
    }
    pub fn into_parts(self) -> (ProbeError, Prepared<'s, 'o>) {
        (self.error, self.prepared)
    }
}

/// Reusable witness of one actual installation, retaining its full predecessor.
/// Neither Prepared::receipt nor an arbitrary Receipt constructs this type.
#[derive(Debug)]
pub struct ProbedCell<'o> {
    receipt: Receipt<'o>,
    before: Cursor<'o>,
    after: Cursor<'o>,
}

impl<'o> ProbedCell<'o> {
    pub const fn receipt(&self) -> &Receipt<'o> {
        &self.receipt
    }
    pub const fn steps(&self) -> u64 {
        self.after.checkpoint.steps
    }
    pub fn into_receipt(self) -> Receipt<'o> {
        self.receipt
    }
}

/// Numerical reading of an authenticated committed cell at a persistent site.
#[derive(Debug)]
pub struct ProbeSample<'r, 'o> {
    cell: &'r ProbedCell<'o>,
    location: ProbeLocation,
    instant: ProbeInstant,
    readout: BulkReadout,
    traction: [f64; 3],
}

impl<'r, 'o> ProbeSample<'r, 'o> {
    pub const fn cell(&self) -> &'r ProbedCell<'o> {
        self.cell
    }
    pub const fn location(&self) -> ProbeLocation {
        self.location
    }
    pub const fn instant(&self) -> ProbeInstant {
        self.instant
    }
    pub const fn numerical(&self) -> &BulkReadout {
        &self.readout
    }
    pub const fn applied_traction(&self) -> [f64; 3] {
        self.traction
    }
}

/// Prepared numerical reading; this type confers no installation authority.
#[derive(Debug)]
pub struct ProbePreview<'r, 'o> {
    receipt: &'r Receipt<'o>,
    location: ProbeLocation,
    instant: ProbeInstant,
    readout: BulkReadout,
    traction: [f64; 3],
}

impl<'r, 'o> ProbePreview<'r, 'o> {
    pub const fn receipt(&self) -> &'r Receipt<'o> {
        self.receipt
    }
    pub const fn location(&self) -> ProbeLocation {
        self.location
    }
    pub const fn instant(&self) -> ProbeInstant {
        self.instant
    }
    pub const fn numerical(&self) -> &BulkReadout {
        &self.readout
    }
    pub const fn applied_traction(&self) -> [f64; 3] {
        self.traction
    }
}

/// One matched spatial diagnostic and six separate exact finite phase accounts.
/// Phase `(mode, phase)` has the convention and captured words of pressure_bounds;
/// numerical phase evaluation/accumulation is deliberately not called certified.
#[derive(Debug)]
pub struct ProbeTransferSample<'b, 'receipt, 'origin, 'o> {
    cell: &'b ProbedCell<'o>,
    location: ProbeLocation,
    numerical: DetailObservation,
    exact_phases: [[DetailPressureBounds<'b, 'receipt, 'origin, 'o, 'o>; 2]; MODES],
}

impl<'b, 'receipt, 'origin, 'o> ProbeTransferSample<'b, 'receipt, 'origin, 'o> {
    pub const fn cell(&self) -> &'b ProbedCell<'o> {
        self.cell
    }
    pub const fn location(&self) -> ProbeLocation {
        self.location
    }
    pub const fn numerical(&self) -> &DetailObservation {
        &self.numerical
    }
    pub fn phase_bounds(
        &self,
        mode: usize,
        phase: usize,
    ) -> Option<&DetailPressureBounds<'b, 'receipt, 'origin, 'o, 'o>> {
        self.exact_phases.get(mode)?.get(phase)
    }
}

mod point;
pub use point::{
    PROBE_POINT_FRACTIONAL_BITS, PROBE_POINT_LIMBS, PROBE_POINT_WORK, PROBE_POINT_WORKSPACE_BYTES,
    ProbePointEndpoint, ProbePointInterval, ProbePointRefusal, ProbePointTransferBounds,
};

mod surface_normal;
pub use surface_normal::{
    PROBE_SURFACE_NORMAL_WORK, ProbeSurfaceNormalRefusal, ProbeSurfaceNormalTerms,
};

mod catalogue_observation;
pub use catalogue_observation::{
    CATALOGUE_OBSERVATION_WORKSPACE_BYTES, CatalogueObservation, PROBE_CATALOGUE_OBSERVATION_WORK,
};

impl ProbedCell<'_> {
    /// Compares the original physical cell, including across vertical transfers
    /// that preserve its words in the actual state. The caller checks adjacency.
    pub(super) fn footprint_matches_predecessor(&self, previous: &Self) -> bool {
        self.before
            .checkpoint
            .history
            .as_ref()
            .is_some_and(|history| history.probe_matches_receipt(previous.receipt()))
    }
}
