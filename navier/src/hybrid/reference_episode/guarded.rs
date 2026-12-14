//! A finite declared stop-only policy bound to one continuing reference owner.

mod run;

pub use run::{
    GuardedBeginError, GuardedBeginRefusal, GuardedRun, GuardedRunError, GuardedRunInstruction,
    GuardedRunOutcome, GuardedRunStop,
};

use super::{
    EpisodeDelay, EpisodeError, EpisodeOrigin, EpisodeRelease, EpisodeSnapshot, ReferenceEpisode,
    StagedEpisodeDelay,
};
use crate::{
    hybrid::State,
    reference::{
        Register,
        history::{AmountRadius, ElapsedTime, HistoryError},
        observation::Threshold,
        operations::FiniteBinary64,
        release::audit::AuditBudget as ReleaseBudget,
        rhs::AuditBudget as RhsBudget,
        transport::periodic::{
            InputError, Periodic,
            audit::{
                CellGuardBudget, CellGuardConclusion, CellGuardError, EndpointBudget,
                EndpointLimit, EndpointReport,
                polygon::{
                    MAX_POLYGON_SLABS, OwnedPolygonBound, PolygonBound, PolygonBudget,
                    PolygonCaptureBudget, PolygonCaptureError, PolygonError, PolygonSlab,
                },
            },
        },
    },
};

const MAX_BOUNDARIES: usize = 64;

/// This policy stops continuous advance unless the reference amount stays below.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CellDelayBoundary {
    cell: usize,
    threshold: Threshold,
}

impl CellDelayBoundary {
    pub fn new(cell: usize, threshold: Threshold) -> Self {
        Self { cell, threshold }
    }
    pub fn cell(&self) -> usize {
        self.cell
    }
    pub fn threshold(&self) -> Threshold {
        self.threshold
    }
}

#[derive(Debug, Clone)]
struct Manifest {
    entries: [CellDelayBoundary; MAX_BOUNDARIES],
    count: usize,
}

impl Manifest {
    fn entries(&self) -> &[CellDelayBoundary] {
        &self.entries[..self.count]
    }

    fn check_bound(
        &self,
        bound: &PolygonBound<'_, '_, '_>,
        budget: &mut CellGuardBudget,
    ) -> Result<(), ManifestCheckError> {
        self.check_from(0, bound, budget)
    }

    // Admission bounds this ordered traversal to 64 entries and a terminal frame.
    fn check_from(
        &self,
        entry: usize,
        bound: &PolygonBound<'_, '_, '_>,
        budget: &mut CellGuardBudget,
    ) -> Result<(), ManifestCheckError> {
        if entry >= self.count {
            return Ok(());
        }
        let boundary = self.entries[entry];
        {
            let reading = match bound.check_cell_guard(boundary.cell, boundary.threshold, budget) {
                Ok(reading) => reading,
                Err(error) => return Err(ManifestCheckError::Guard { entry, error }),
            };
            match reading.conclusion() {
                CellGuardConclusion::StrictlyBelow => {}
                CellGuardConclusion::Unresolved => {
                    return Err(ManifestCheckError::Unresolved {
                        entry,
                        slab: reading.unresolved_slab().unwrap(),
                    });
                }
            }
        }
        self.check_from(entry + 1, bound, budget)
    }
}

enum ManifestCheckError {
    Guard { entry: usize, error: CellGuardError },
    Unresolved { entry: usize, slab: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum GuardedAdmissionError {
    #[error("guarded episode requires 1..={MAX_BOUNDARIES} boundaries, received {actual}")]
    Count { actual: usize },
    #[error("boundary {entry} names cell {cell}, but the episode has {cells} cells")]
    Cell {
        entry: usize,
        cell: usize,
        cells: usize,
    },
}

/// Admission returns the actual episode if the complete declaration is refused.
pub struct GuardedAdmissionRefusal {
    episode: ReferenceEpisode,
    error: GuardedAdmissionError,
}

impl GuardedAdmissionRefusal {
    pub fn error(&self) -> &GuardedAdmissionError {
        &self.error
    }
    pub fn episode(&self) -> &ReferenceEpisode {
        &self.episode
    }
    pub fn into_parts(self) -> (ReferenceEpisode, GuardedAdmissionError) {
        (self.episode, self.error)
    }
}

impl std::fmt::Debug for GuardedAdmissionRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GuardedAdmissionRefusal")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}
impl std::fmt::Display for GuardedAdmissionRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.error, f)
    }
}
impl std::error::Error for GuardedAdmissionRefusal {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// The four existing work allowances are borrowed for one synchronous attempt.
pub struct GuardedDelayBudgets<'a> {
    rhs: &'a mut RhsBudget,
    endpoint: &'a mut EndpointBudget,
    polygon: &'a mut PolygonBudget,
    guards: &'a mut CellGuardBudget,
}

impl<'a> GuardedDelayBudgets<'a> {
    pub fn new(
        rhs: &'a mut RhsBudget,
        endpoint: &'a mut EndpointBudget,
        polygon: &'a mut PolygonBudget,
        guards: &'a mut CellGuardBudget,
    ) -> Self {
        Self {
            rhs,
            endpoint,
            polygon,
            guards,
        }
    }
}

#[derive(Debug, thiserror::Error)]
pub enum GuardedDelayError {
    #[error(transparent)]
    Episode(#[from] EpisodeError),
    #[error("captured periodic operator refused: {0:?}")]
    Operator(InputError),
    #[error(transparent)]
    Polygon(#[from] PolygonError),
    #[error("relative duration comparison refused: {0}")]
    DurationHistory(#[source] HistoryError),
    #[error("analysis duration sum differs from prepared duration word {prepared_bits:#018x}")]
    DurationMismatch { prepared_bits: u64 },
    #[error("boundary {entry} checking refused: {error}")]
    Guard {
        entry: usize,
        #[source]
        error: CellGuardError,
    },
    #[error("boundary {entry} is unresolved on analysis slab {slab}")]
    Unresolved { entry: usize, slab: usize },
}

#[derive(Debug, Clone)]
struct CheckedSlab {
    duration: u64,
    endpoint: [u64; 64],
    charge: Register<132>,
    radius: AmountRadius,
    cut: ElapsedTime,
}

impl CheckedSlab {
    const ZERO: Self = Self {
        duration: 0,
        endpoint: [0; 64],
        charge: Register::ZERO,
        radius: AmountRadius::ZERO,
        cut: ElapsedTime::ZERO,
    };
}

/// Immutable evidence for every declared boundary over this exact relative interval.
/// It describes the stored reference and grants no independent installation authority.
#[derive(Debug)]
pub struct GuardedInterval {
    source: EpisodeSnapshot,
    rates: [u64; 2],
    duration: u64,
    manifest: Manifest,
    slabs: [CheckedSlab; MAX_POLYGON_SLABS],
    count: usize,
}

impl GuardedInterval {
    pub fn source(&self) -> &EpisodeSnapshot {
        &self.source
    }
    pub fn rate_bits(&self) -> [u64; 2] {
        self.rates
    }
    pub fn duration_bits(&self) -> u64 {
        self.duration
    }
    pub fn boundaries(&self) -> &[CellDelayBoundary] {
        self.manifest.entries()
    }
    pub fn slab_count(&self) -> usize {
        self.count
    }
    pub fn slab_duration_bits(&self, slab: usize) -> Option<u64> {
        self.slabs[..self.count].get(slab).map(|s| s.duration)
    }
    pub fn slab_endpoint(&self, slab: usize) -> Option<&[u64]> {
        self.slabs[..self.count]
            .get(slab)
            .map(|s| &s.endpoint[..self.source.origin().cells()])
    }
    pub fn slab_charge(&self, slab: usize) -> Option<&Register<132>> {
        self.slabs[..self.count].get(slab).map(|s| &s.charge)
    }
    pub fn slab_radius(&self, slab: usize) -> Option<&AmountRadius> {
        self.slabs[..self.count].get(slab).map(|s| &s.radius)
    }
    pub fn slab_cut(&self, slab: usize) -> Option<&ElapsedTime> {
        self.slabs[..self.count].get(slab).map(|s| &s.cut)
    }
}

/// Owns one reference episode and the complete declaration of this stop-only policy.
/// It does not convert the existing scheduled release decision into an urgent event.
///
/// ```compile_fail
/// use navier::hybrid::{CellDelayBoundary, GuardedEpisode, ReferenceEpisode};
/// fn keep_original(mut episode: ReferenceEpisode, boundaries: &[CellDelayBoundary]) {
///     let guarded = GuardedEpisode::new(episode, boundaries).unwrap();
///     episode.close();
///     drop(guarded);
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::{CellDelayBoundary, GuardedEpisode};
/// fn change_policy(episode: &mut GuardedEpisode, replacement: CellDelayBoundary) {
///     episode.boundaries()[0] = replacement;
/// }
/// ```
pub struct GuardedEpisode {
    episode: ReferenceEpisode,
    manifest: Manifest,
}

impl GuardedEpisode {
    #[allow(clippy::result_large_err)] // Admission restores the actual owner inline.
    pub fn new(
        episode: ReferenceEpisode,
        boundaries: &[CellDelayBoundary],
    ) -> Result<Self, GuardedAdmissionRefusal> {
        if boundaries.is_empty() || boundaries.len() > MAX_BOUNDARIES {
            return Err(GuardedAdmissionRefusal {
                episode,
                error: GuardedAdmissionError::Count {
                    actual: boundaries.len(),
                },
            });
        }
        let cells = episode.origin().cells();
        let mut manifest = Manifest {
            entries: [boundaries[0]; MAX_BOUNDARIES],
            count: boundaries.len(),
        };
        for (entry, boundary) in boundaries.iter().copied().enumerate() {
            if boundary.cell >= cells {
                return Err(GuardedAdmissionRefusal {
                    episode,
                    error: GuardedAdmissionError::Cell {
                        entry,
                        cell: boundary.cell,
                        cells,
                    },
                });
            }
            manifest.entries[entry] = boundary;
        }
        Ok(Self { episode, manifest })
    }

    pub fn episode(&self) -> &ReferenceEpisode {
        &self.episode
    }
    pub fn boundaries(&self) -> &[CellDelayBoundary] {
        self.manifest.entries()
    }
    pub fn close(self) -> EpisodeSnapshot {
        self.episode.close()
    }

    /// Applies the existing audited reset at this cut and retains its inherited grade.
    /// The reset grants no absence claim; the next delay must check its new source.
    pub fn release_audited(
        &mut self,
        budget: &mut ReleaseBudget,
    ) -> Result<EpisodeRelease, EpisodeError> {
        self.episode.release_audited(budget)
    }

    /// Prepares once, stages all updates, and excludes every boundary before return.
    /// The analysis may differ from the candidate; its duration must match exactly.
    pub fn prepare_until_guarded<'a, 'p>(
        &'a mut self,
        target_time: f64,
        limit: EndpointLimit,
        slabs: &'p [PolygonSlab<'p>],
        budgets: &mut GuardedDelayBudgets<'_>,
    ) -> Result<PreparedGuardedDelay<'a>, GuardedDelayError> {
        let staged =
            match self
                .episode
                .stage_delay(target_time, limit, budgets.rhs, budgets.endpoint)
            {
                Ok(staged) => staged,
                Err(error) => return Err(GuardedDelayError::Episode(error)),
            };
        PreparedGuardedDelay::check_staged(
            staged,
            &self.manifest,
            slabs,
            budgets.polygon,
            budgets.guards,
        )
    }

    pub fn advance_until_guarded<'p>(
        &mut self,
        target_time: f64,
        limit: EndpointLimit,
        slabs: &'p [PolygonSlab<'p>],
        budgets: &mut GuardedDelayBudgets<'_>,
    ) -> Result<GuardedEpisodeDelay, GuardedDelayError> {
        Ok(self
            .prepare_until_guarded(target_time, limit, slabs, budgets)?
            .commit())
    }
}

/// Exclusive checked preparation; dropping cancels installation without refunding work.
///
/// ```compile_fail
/// use navier::hybrid::{GuardedDelayBudgets, GuardedEpisode};
/// use navier::reference::transport::periodic::audit::{
///     EndpointLimit, polygon::PolygonSlab,
/// };
/// fn reuse_owner<'p>(
///     episode: &mut GuardedEpisode,
///     slabs: &'p [PolygonSlab<'p>],
///     budgets: &mut GuardedDelayBudgets<'_>,
///     limit: EndpointLimit,
/// ) {
///     let prepared = episode.prepare_until_guarded(1.0, limit, slabs, budgets).unwrap();
///     let _ = episode.episode().snapshot();
///     drop(prepared);
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::PreparedGuardedDelay;
/// fn replace_candidate(prepared: PreparedGuardedDelay<'_>) {
///     prepared.candidate().dissolved()[0] = 10.0;
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::PreparedGuardedDelay;
/// fn commit_twice(prepared: PreparedGuardedDelay<'_>) {
///     prepared.commit();
///     prepared.commit();
/// }
/// ```
pub struct PreparedGuardedDelay<'a> {
    staged: StagedEpisodeDelay<'a>,
    interval: GuardedInterval,
}

impl<'a> PreparedGuardedDelay<'a> {
    #[allow(clippy::question_mark)] // Keep the staged owner's refusal explicit.
    fn check_staged<'p>(
        staged: StagedEpisodeDelay<'a>,
        manifest: &Manifest,
        slabs: &'p [PolygonSlab<'p>],
        polygon_budget: &mut PolygonBudget,
        guard_budget: &mut CellGuardBudget,
    ) -> Result<Self, GuardedDelayError> {
        let source = IntervalSource::capture(&staged, manifest);
        let interval = match source.check_interval(slabs, polygon_budget, guard_budget) {
            Ok(interval) => interval,
            Err(error) => return Err(error),
        };
        Ok(Self { staged, interval })
    }

    pub fn candidate(&self) -> &State {
        self.staged.prepared.candidate()
    }
    pub fn assessment(&self) -> &EndpointReport {
        self.staged.prepared.assessment()
    }
    pub fn interval(&self) -> &GuardedInterval {
        &self.interval
    }
    /// Installs the same candidate and staged ledger; performs no solve or checking.
    pub fn commit(self) -> GuardedEpisodeDelay {
        GuardedEpisodeDelay {
            delay: self.staged.commit(),
            interval: self.interval,
        }
    }
}

pub struct GuardedEpisodeDelay {
    delay: EpisodeDelay,
    interval: GuardedInterval,
}

impl GuardedEpisodeDelay {
    pub fn delay(&self) -> &EpisodeDelay {
        &self.delay
    }
    pub fn interval(&self) -> &GuardedInterval {
        &self.interval
    }
}

// The audited source has at most 64 cells; capture retains its original order.
fn capture_source_from(words: &[u64], cell: usize, source: &mut [FiniteBinary64; 64]) {
    if cell >= words.len() {
        return;
    }
    source[cell] = FiniteBinary64::from_bits(words[cell]).unwrap();
    capture_source_from(words, cell + 1, source);
}

// Polygon admission bounds this capture to eight slabs of at most 64 cells.
fn capture_endpoint_from(nodes: &[FiniteBinary64], cell: usize, endpoint: &mut [u64; 64]) {
    if cell >= nodes.len() {
        return;
    }
    endpoint[cell] = nodes[cell].to_bits();
    capture_endpoint_from(nodes, cell + 1, endpoint);
}

fn capture_slabs_from(
    bound: &PolygonBound<'_, '_, '_>,
    slab: usize,
    checked: &mut [CheckedSlab; MAX_POLYGON_SLABS],
) {
    if slab >= bound.slabs().len() {
        return;
    }
    {
        let analysis = &bound.slabs()[slab];
        let target = &mut checked[slab];
        target.duration = analysis.duration().to_bits();
        capture_endpoint_from(analysis.endpoint(), 0, &mut target.endpoint);
        target.charge = bound.slab_charge(slab).unwrap().clone();
        target.radius = bound.slab_radius(slab).unwrap().clone();
        target.cut = bound.slab_cut(slab).unwrap().clone();
    }
    capture_slabs_from(bound, slab + 1, checked);
}

// One staged candidate supplies all source views; callers cannot recombine them.
struct IntervalSource<'a> {
    assessment: &'a EndpointReport,
    inherited: &'a AmountRadius,
    snapshot: &'a EpisodeSnapshot,
    manifest: &'a Manifest,
}

fn same_elapsed_from(first: &[u64; 34], last: &[u64; 34], limb: usize) -> bool {
    if limb >= 34 {
        true
    } else if first[limb] != last[limb] {
        false
    } else {
        same_elapsed_from(first, last, limb + 1)
    }
}

// Retained elapsed times share one exact integer scale.
fn same_elapsed(first: &ElapsedTime, last: &ElapsedTime) -> bool {
    same_elapsed_from(first.numerator().limbs(), last.numerator().limbs(), 0)
}

impl<'a> IntervalSource<'a> {
    fn capture(staged: &'a StagedEpisodeDelay<'_>, manifest: &'a Manifest) -> Self {
        Self {
            assessment: staged.prepared.assessment(),
            inherited: staged.radius,
            snapshot: &staged.source,
            manifest,
        }
    }

    fn check_interval<'p>(
        &self,
        slabs: &'p [PolygonSlab<'p>],
        polygon_budget: &mut PolygonBudget,
        guard_budget: &mut CellGuardBudget,
    ) -> Result<GuardedInterval, GuardedDelayError> {
        let assessment = self.assessment;
        let inherited = self.inherited;
        let manifest = self.manifest;
        let count = slabs.len();
        let words = assessment.audit().words();
        let mut source = [FiniteBinary64::ZERO; 64];
        capture_source_from(words.source, 0, &mut source);
        let right = FiniteBinary64::from_bits(words.right_rate).unwrap();
        let left = FiniteBinary64::from_bits(words.left_rate).unwrap();
        let model = match Periodic::new(&source[..words.source.len()], right, left) {
            Ok(model) => model,
            Err(error) => return Err(GuardedDelayError::Operator(error)),
        };
        let bound = match model.polygon(slabs, inherited, polygon_budget) {
            Ok(bound) => bound,
            Err(error) => return Err(GuardedDelayError::Polygon(error)),
        };
        let expected = match ElapsedTime::ZERO.after_delay(assessment.duration()) {
            Ok(expected) => expected,
            Err(error) => return Err(GuardedDelayError::DurationHistory(error)),
        };
        if !same_elapsed(bound.elapsed(), &expected) {
            return Err(GuardedDelayError::DurationMismatch {
                prepared_bits: assessment.duration().to_bits(),
            });
        }
        match manifest.check_bound(&bound, guard_budget) {
            Ok(()) => {}
            Err(ManifestCheckError::Guard { entry, error }) => {
                return Err(GuardedDelayError::Guard { entry, error });
            }
            Err(ManifestCheckError::Unresolved { entry, slab }) => {
                return Err(GuardedDelayError::Unresolved { entry, slab });
            }
        }
        let mut checked = [const { CheckedSlab::ZERO }; MAX_POLYGON_SLABS];
        capture_slabs_from(&bound, 0, &mut checked);
        Ok(GuardedInterval {
            source: capture_snapshot(self.snapshot),
            rates: bound.rate_bits(),
            duration: assessment.duration().to_bits(),
            manifest: manifest.clone(),
            slabs: checked,
            count,
        })
    }
}

// Historical cuts contain values; capturing them grants no continuing authority.
fn capture_snapshot(source: &EpisodeSnapshot) -> EpisodeSnapshot {
    let origin = &source.origin;
    EpisodeSnapshot {
        origin: EpisodeOrigin {
            field: origin.field,
            cells: origin.cells,
            time: origin.time,
            length: origin.length,
            velocity: origin.velocity,
            rates: origin.rates,
            packet: origin.packet,
        },
        field: source.field,
        time: source.time,
        packet: source.packet,
        radius: source.radius.clone(),
        elapsed: source.elapsed.clone(),
        ordinal: source.ordinal,
        status: source.status.clone(),
        delays: source.delays,
        actions: source.actions,
        marking: source.marking,
    }
}

struct DelayRequest {
    target_time: f64,
    limit: EndpointLimit,
}

#[allow(clippy::large_enum_variant)] // Checked analysis has a bounded inline payload.
enum PendingPhase {
    NeedsAnalysis,
    Checked {
        analysis: OwnedPolygonBound,
        checkpoint: ManifestCheckpoint,
    },
}

enum ManifestCheckpoint {
    Unpaid { entry: usize },
    Unresolved { entry: usize, slab: usize },
    GuardRefused { entry: usize, error: CellGuardError },
}

/// Describes progress on the retained analysis; grants no installation authority.
#[derive(Debug)]
pub enum GuardedDelayStatus<'a> {
    NeedsAnalysis,
    NeedsGuardWork {
        entry: usize,
    },
    Unresolved {
        entry: usize,
        slab: usize,
    },
    GuardRefused {
        entry: usize,
        error: &'a CellGuardError,
    },
}

#[derive(Debug, thiserror::Error)]
pub enum GuardedAnalysisError {
    #[error("captured periodic operator refused: {0:?}")]
    Operator(InputError),
    #[error(transparent)]
    Polygon(#[from] PolygonError),
    #[error("relative duration comparison refused: {0}")]
    DurationHistory(#[source] HistoryError),
    #[error("analysis duration sum differs from prepared duration word {prepared_bits:#018x}")]
    DurationMismatch { prepared_bits: u64 },
    #[error(transparent)]
    Capture(#[from] PolygonCaptureError),
}

/// Failed analysis replacement returns the actual unchanged continuation.
pub struct GuardedAnalysisRefusal<'a> {
    pending: PendingGuardedDelay<'a>,
    error: GuardedAnalysisError,
}

impl<'a> GuardedAnalysisRefusal<'a> {
    pub fn error(&self) -> &GuardedAnalysisError {
        &self.error
    }
    pub fn pending(&self) -> &PendingGuardedDelay<'a> {
        &self.pending
    }
    pub fn into_parts(self) -> (PendingGuardedDelay<'a>, GuardedAnalysisError) {
        (self.pending, self.error)
    }
}

impl std::fmt::Debug for GuardedAnalysisRefusal<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GuardedAnalysisRefusal")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

impl std::fmt::Display for GuardedAnalysisRefusal<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.error, f)
    }
}

impl std::error::Error for GuardedAnalysisRefusal<'_> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// Holds the same candidate and staged ledger through bounded analysis attempts.
/// Dropping cancels installation and retains every reached work debit.
///
/// ```compile_fail
/// use navier::hybrid::PendingGuardedDelay;
/// fn install_unchecked(pending: PendingGuardedDelay<'_>) {
///     pending.commit();
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::GuardedEpisode;
/// use navier::reference::{rhs::AuditBudget, transport::periodic::audit::{
///     EndpointBudget, EndpointLimit,
/// }};
/// fn overlap(owner: &mut GuardedEpisode, limit: EndpointLimit) {
///     let pending = owner.begin_until_guarded(1.0, limit,
///         &mut AuditBudget::new(2), &mut EndpointBudget::new(1)).unwrap();
///     let _ = owner.episode().snapshot();
///     drop(pending);
/// }
/// ```
///
/// ```compile_fail
/// use navier::hybrid::PendingGuardedDelay;
/// use navier::reference::transport::periodic::audit::CellGuardBudget;
/// fn retain_status(pending: PendingGuardedDelay<'_>) {
///     let status = pending.status();
///     let progress = pending.resume(&mut CellGuardBudget::new(1));
///     drop(status);
///     drop(progress);
/// }
/// ```
pub struct PendingGuardedDelay<'a> {
    staged: StagedEpisodeDelay<'a>,
    manifest: Manifest,
    request: DelayRequest,
    phase: PendingPhase,
}

#[allow(clippy::large_enum_variant)] // Both variants retain bounded custody without allocation.
pub enum GuardedDelayProgress<'a> {
    Ready(PreparedGuardedDelay<'a>),
    Pending(PendingGuardedDelay<'a>),
}

impl GuardedEpisode {
    /// Stages once; analysis replacement and ordered guard work remain separate.
    #[allow(clippy::question_mark)] // Keep the actual staging refusal visible to source correspondence.
    pub fn begin_until_guarded(
        &mut self,
        target_time: f64,
        limit: EndpointLimit,
        rhs_budget: &mut RhsBudget,
        endpoint_budget: &mut EndpointBudget,
    ) -> Result<PendingGuardedDelay<'_>, EpisodeError> {
        let request = DelayRequest { target_time, limit };
        let staged = match self
            .episode
            .stage_delay(target_time, limit, rhs_budget, endpoint_budget)
        {
            Ok(staged) => staged,
            Err(error) => return Err(error),
        };
        Ok(PendingGuardedDelay::from_staged(
            staged,
            self.manifest.clone(),
            request,
        ))
    }
}

impl<'a> PendingGuardedDelay<'a> {
    fn from_staged(
        staged: StagedEpisodeDelay<'a>,
        manifest: Manifest,
        request: DelayRequest,
    ) -> Self {
        Self {
            staged,
            manifest,
            request,
            phase: PendingPhase::NeedsAnalysis,
        }
    }

    pub fn candidate(&self) -> &State {
        self.staged.prepared.candidate()
    }
    pub fn assessment(&self) -> &EndpointReport {
        self.staged.prepared.assessment()
    }
    pub fn source(&self) -> &EpisodeSnapshot {
        &self.staged.source
    }
    pub fn boundaries(&self) -> &[CellDelayBoundary] {
        self.manifest.entries()
    }
    pub fn target_time(&self) -> f64 {
        self.request.target_time
    }
    pub fn limit(&self) -> EndpointLimit {
        self.request.limit
    }
    pub fn status(&self) -> GuardedDelayStatus<'_> {
        self.phase.status()
    }

    #[allow(clippy::result_large_err)] // Refusal retains the actual exclusive continuation inline.
    pub fn replace_analysis<'p>(
        self,
        slabs: &'p [PolygonSlab<'p>],
        polygon_budget: &mut PolygonBudget,
        capture_budget: &mut PolygonCaptureBudget,
    ) -> Result<Self, GuardedAnalysisRefusal<'a>> {
        let Self {
            staged,
            manifest,
            request,
            phase,
        } = self;
        let checked = {
            let source = IntervalSource::capture(&staged, &manifest);
            source.check_owned_analysis(slabs, polygon_budget, capture_budget)
        };
        let analysis = match checked {
            Ok(analysis) => analysis,
            Err(error) => {
                return Err(GuardedAnalysisRefusal {
                    pending: Self {
                        staged,
                        manifest,
                        request,
                        phase,
                    },
                    error,
                });
            }
        };
        Ok(Self {
            staged,
            manifest,
            request,
            phase: PendingPhase::Checked {
                analysis,
                checkpoint: ManifestCheckpoint::Unpaid { entry: 0 },
            },
        })
    }

    /// Checks only the unpaid suffix; paid refusals await replacement or cancellation.
    pub fn resume(self, budget: &mut CellGuardBudget) -> GuardedDelayProgress<'a> {
        let Self {
            staged,
            manifest,
            request,
            phase,
        } = self;
        let (analysis, entry) = match phase {
            PendingPhase::Checked {
                analysis,
                checkpoint: ManifestCheckpoint::Unpaid { entry },
            } => (analysis, entry),
            phase => {
                return GuardedDelayProgress::Pending(Self {
                    staged,
                    manifest,
                    request,
                    phase,
                });
            }
        };
        let checkpoint = match manifest.check_owned_from(entry, &analysis, budget) {
            Ok(()) => {
                let interval = GuardedInterval::capture_owned(&staged, manifest, analysis);
                return GuardedDelayProgress::Ready(PreparedGuardedDelay { staged, interval });
            }
            Err(ManifestCheckError::Guard {
                entry,
                error: CellGuardError::Exhausted,
            }) => ManifestCheckpoint::Unpaid { entry },
            Err(ManifestCheckError::Unresolved { entry, slab }) => {
                ManifestCheckpoint::Unresolved { entry, slab }
            }
            Err(ManifestCheckError::Guard { entry, error }) => {
                ManifestCheckpoint::GuardRefused { entry, error }
            }
        };
        GuardedDelayProgress::Pending(Self {
            staged,
            manifest,
            request,
            phase: PendingPhase::Checked {
                analysis,
                checkpoint,
            },
        })
    }
}

impl PendingPhase {
    fn status(&self) -> GuardedDelayStatus<'_> {
        match self {
            PendingPhase::NeedsAnalysis => GuardedDelayStatus::NeedsAnalysis,
            PendingPhase::Checked {
                checkpoint: ManifestCheckpoint::Unpaid { entry },
                ..
            } => GuardedDelayStatus::NeedsGuardWork { entry: *entry },
            PendingPhase::Checked {
                checkpoint: ManifestCheckpoint::Unresolved { entry, slab },
                ..
            } => GuardedDelayStatus::Unresolved {
                entry: *entry,
                slab: *slab,
            },
            PendingPhase::Checked {
                checkpoint: ManifestCheckpoint::GuardRefused { entry, error },
                ..
            } => GuardedDelayStatus::GuardRefused {
                entry: *entry,
                error,
            },
        }
    }
}

impl Manifest {
    // Admission bounds this ordered suffix to 64 entries and a terminal frame.
    fn check_owned_from(
        &self,
        entry: usize,
        bound: &OwnedPolygonBound,
        budget: &mut CellGuardBudget,
    ) -> Result<(), ManifestCheckError> {
        if entry >= self.count {
            return Ok(());
        }
        let boundary = self.entries[entry];
        match bound.check_cell_guard(boundary.cell, boundary.threshold, budget) {
            Ok(None) => self.check_owned_from(entry + 1, bound, budget),
            Ok(Some(slab)) => Err(ManifestCheckError::Unresolved { entry, slab }),
            Err(error) => Err(ManifestCheckError::Guard { entry, error }),
        }
    }
}

impl GuardedInterval {
    fn capture_owned(
        staged: &StagedEpisodeDelay<'_>,
        manifest: Manifest,
        analysis: OwnedPolygonBound,
    ) -> Self {
        let mut slabs = [const { CheckedSlab::ZERO }; MAX_POLYGON_SLABS];
        capture_owned_slabs_from(&analysis, 0, &mut slabs);
        let mut source = capture_snapshot(&staged.source);
        // Successful capture retains the original incoming radius.
        source.radius = analysis.inherited().clone();
        Self {
            source,
            rates: analysis.rate_bits(),
            duration: staged.prepared.assessment().duration().to_bits(),
            manifest,
            slabs,
            count: analysis.slab_count(),
        }
    }
}

fn capture_owned_slabs_from(
    bound: &OwnedPolygonBound,
    slab: usize,
    checked: &mut [CheckedSlab; MAX_POLYGON_SLABS],
) {
    if slab >= bound.slab_count() {
        return;
    }
    {
        let target = &mut checked[slab];
        target.duration = bound.slab_duration(slab).unwrap().to_bits();
        capture_endpoint_from(bound.slab_endpoint(slab).unwrap(), 0, &mut target.endpoint);
        target.charge = bound.slab_charge(slab).unwrap().clone();
        target.radius = bound.slab_radius(slab).unwrap().clone();
        target.cut = bound.slab_cut(slab).unwrap().clone();
    }
    capture_owned_slabs_from(bound, slab + 1, checked);
}

impl IntervalSource<'_> {
    #[allow(clippy::question_mark)] // Keep the replacement's paid refusal order explicit.
    fn check_owned_analysis<'p>(
        &self,
        slabs: &'p [PolygonSlab<'p>],
        polygon_budget: &mut PolygonBudget,
        capture_budget: &mut PolygonCaptureBudget,
    ) -> Result<OwnedPolygonBound, GuardedAnalysisError> {
        let assessment = self.assessment;
        let words = assessment.audit().words();
        let mut source = [FiniteBinary64::ZERO; 64];
        capture_source_from(words.source, 0, &mut source);
        let right = FiniteBinary64::from_bits(words.right_rate).unwrap();
        let left = FiniteBinary64::from_bits(words.left_rate).unwrap();
        let model = match Periodic::new(&source[..words.source.len()], right, left) {
            Ok(model) => model,
            Err(error) => return Err(GuardedAnalysisError::Operator(error)),
        };
        let bound = match model.polygon(slabs, self.inherited, polygon_budget) {
            Ok(bound) => bound,
            Err(error) => return Err(GuardedAnalysisError::Polygon(error)),
        };
        let expected = match ElapsedTime::ZERO.after_delay(assessment.duration()) {
            Ok(expected) => expected,
            Err(error) => return Err(GuardedAnalysisError::DurationHistory(error)),
        };
        if !same_elapsed(bound.elapsed(), &expected) {
            return Err(GuardedAnalysisError::DurationMismatch {
                prepared_bits: assessment.duration().to_bits(),
            });
        }
        match bound.capture(capture_budget) {
            Ok(analysis) => Ok(analysis),
            Err(error) => Err(GuardedAnalysisError::Capture(error)),
        }
    }
}
