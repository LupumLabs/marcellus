//! Prescribed exterior traction on a finite, linear viscous reference slab.
//!
//! Original parameter words define the model. Floating matrix solves and their
//! measured residuals are numerical proposals, not error certificates. The
//! fixed catalogue has no horizontal mean. Wind identification, nonlinear moving
//! geometry, physical preparation, continuum error and optics remain separate.

use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

mod basis;
mod detail;
mod measure;
mod observation_bound;
mod operator;
mod residual;
mod spatial;
mod step;
mod words;

pub use basis::{RationalCoefficient, poloidal_coefficient, transverse_coefficient};
pub use detail::{DetailObservation, DetailTransfer, DetailTransferWords, TransferRefusal};
pub use measure::{Diagnostics, Energy, StageDiagnostics, Work};
pub use observation_bound::{
    DETAIL_PRESSURE_INPUT_BITS, DETAIL_PRESSURE_WORK_BOUND, DETAIL_PRESSURE_WORKSPACE_BYTES,
    DetailDepth, DetailPressureBounds, DetailPressureRatio, DetailPressureRefusal,
    DetailPressureWords, DetailSignedPressureRatio,
};
pub use operator::ModeMatrices;
pub use residual::{
    RESIDUAL_FINAL_BITS, RESIDUAL_INPUT_BITS, RESIDUAL_WORK_BOUND, RESIDUAL_WORKSPACE_BYTES,
    ResidualAssessment, ResidualChart, ResidualOutcome, ResidualProgress, ResidualRefusal,
    ResidualStage, ResidualTerminal, SquaredRatio, SquaredResidualCharge,
};
pub use spatial::Readout;
pub use words::{Equation, RowWords, TemporalDescriptor};

pub const MODES: usize = 3;
pub const MAX_VERTICAL: usize = 8;
pub const WAVES: [[i32; 2]; MODES] = [[1, 0], [0, 2], [1, 2]];
pub type Phase = [f64; 2];
pub type Loads = [Traction; MODES];

/// Six original positive finite binary64 words, ordered h,rho,mu,g,gamma,k0.
/// Dynamic viscosity is in Pa s and k0 is in inverse metres.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameters {
    bits: [u64; 6],
}
impl Parameters {
    /// Integer-only admission preserves every original bit, including subnormals.
    pub fn from_bits(bits: [u64; 6]) -> Result<Self, Error> {
        let mut i = 0;
        while i < 6 {
            if bits[i] >> 63 != 0 || bits[i] == 0 || (bits[i] >> 52) & 2047 == 2047 {
                return Err(Error::Parameter(i));
            }
            i += 1;
        }
        Ok(Self { bits })
    }
    pub fn new(values: [f64; 6]) -> Result<Self, Error> {
        Self::from_bits(values.map(f64::to_bits))
    }
    pub const fn bits(self) -> [u64; 6] {
        self.bits
    }
    pub fn values(self) -> [f64; 6] {
        self.bits.map(f64::from_bits)
    }
}

/// Bounded vertical family. The starting profile is two poloidal and one transverse shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerticalOrder {
    poloidal: usize,
    transverse: usize,
}
impl VerticalOrder {
    pub const STARTING: Self = Self {
        poloidal: 2,
        transverse: 1,
    };
    pub fn new(poloidal: usize, transverse: usize) -> Result<Self, Error> {
        if !(2..=MAX_VERTICAL).contains(&poloidal) || !(1..=MAX_VERTICAL).contains(&transverse) {
            return Err(Error::Order);
        }
        Ok(Self {
            poloidal,
            transverse,
        })
    }
    pub const fn poloidal(self) -> usize {
        self.poloidal
    }
    pub const fn transverse(self) -> usize {
        self.transverse
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ModeCoefficients {
    pub poloidal: [Phase; MAX_VERTICAL],
    /// Potential B: physical transverse velocity is k_perp * sum chi_i B_i.
    pub transverse: [Phase; MAX_VERTICAL],
    pub height: Phase,
}
impl ModeCoefficients {
    pub const ZERO: Self = Self {
        poloidal: [[0.0; 2]; MAX_VERTICAL],
        transverse: [[0.0; 2]; MAX_VERTICAL],
        height: [0.0; 2],
    };
}
pub type Coefficients = [ModeCoefficients; MODES];

/// Upward exterior normal traction and physical Cartesian shear, in Pa.
/// Positive external pressure p gives normal=-p. Restoring load is internal.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Traction {
    pub normal: Phase,
    pub shear: [Phase; 2],
}
impl Traction {
    pub const ZERO: Self = Self {
        normal: [0.0; 2],
        shear: [[0.0; 2]; 2],
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    BackwardEuler,
    RadauIIA,
}
impl Method {
    pub const fn stages(self) -> usize {
        match self {
            Self::BackwardEuler => 1,
            Self::RadauIIA => 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum Error {
    #[error("parameter {0} must be a positive finite original word")]
    Parameter(usize),
    #[error("vertical order outside the bounded family")]
    Order,
    #[error("unsafe numerical range in {0}; original parameters are not changed")]
    Range(&'static str),
    #[error("nonfinite coefficient or nonzero inactive coefficient")]
    Coefficient,
    #[error("field belongs to another response operator")]
    Owner,
    #[error("detail transfer requires identical original parameter words")]
    DetailParameters,
    #[error("detail transfer source does not match the supplied receipt endpoint")]
    DetailSource,
    #[error("supplied receipt differs from the retained last-commit physical words")]
    DetailHistory,
    #[error("successor receipt does not match the transferred owner, source and time")]
    DetailSuccessor,
    #[error("invalid time, source/cell mismatch, or exhausted step counter")]
    Time,
    #[error("invalid numerical limits")]
    Limits,
    #[error("response workspace needs {required} scalar slots; limit is {limit}")]
    Storage { required: usize, limit: usize },
    #[error("response work budget exhausted")]
    Work,
    #[error("response preparation cancelled")]
    Cancelled,
    #[error("singular or nonfinite response pivot {0}")]
    Pivot(usize),
    #[error("measured {quantity}={value} exceeds numerical limit {limit}")]
    Diagnostic {
        quantity: &'static str,
        value: f64,
        limit: f64,
    },
    #[error("spatial query requires finite normalized depth in [0,1]")]
    Depth,
}

#[derive(Debug, Clone, Default)]
pub struct Cancellation(Arc<AtomicBool>);
impl Cancellation {
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }
    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// Credits count bounded scalar arithmetic/inspection batches, not wall time.
#[derive(Debug)]
pub struct Budget {
    remaining: u64,
    cancellation: Option<Cancellation>,
}

/// The charging core can produce only these failures. The solver's wider Error
/// remains an exact wrapper for existing callers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BudgetCoreFailure {
    Work,
    Cancelled,
}

impl Budget {
    pub const fn new(operations: u64) -> Self {
        Self {
            remaining: operations,
            cancellation: None,
        }
    }
    pub fn with_cancellation(operations: u64, cancellation: Cancellation) -> Self {
        Self {
            remaining: operations,
            cancellation: Some(cancellation),
        }
    }
    pub const fn remaining(&self) -> u64 {
        self.remaining
    }
    fn charge_core(&mut self, operations: u64) -> Result<(), BudgetCoreFailure> {
        if operations > self.remaining {
            return Err(BudgetCoreFailure::Work);
        }
        self.remaining -= operations;
        let cancelled = match &self.cancellation {
            Some(cancellation) => cancellation.is_cancelled(),
            None => false,
        };
        if cancelled {
            return Err(BudgetCoreFailure::Cancelled);
        }
        Ok(())
    }

    fn charge(&mut self, operations: u64) -> Result<(), Error> {
        match self.charge_core(operations) {
            Ok(()) => Ok(()),
            Err(BudgetCoreFailure::Work) => Err(Error::Work),
            Err(BudgetCoreFailure::Cancelled) => Err(Error::Cancelled),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub workspace_values: usize,
    pub relative_stage_residual: f64,
    pub relative_work_balance: f64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            workspace_values: 4096,
            relative_stage_residual: 1e-9,
            relative_work_balance: 1e-9,
        }
    }
}

/// Immutable operator; matrix entries are rounded solve proposals only.
#[derive(Debug)]
pub struct Operator {
    parameters: Parameters,
    order: VerticalOrder,
    matrices: [ModeMatrices; MODES],
}

pub struct State<'o> {
    operator: &'o Operator,
    values: Coefficients,
    time: f64,
    steps: u64,
    history: Option<detail::CommitHistory>,
}
impl std::fmt::Debug for State<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Preserve the public state diagnostic without duplicating its internal history.
        f.debug_struct("State")
            .field("operator", &self.operator)
            .field("values", &self.values)
            .field("time", &self.time)
            .field("steps", &self.steps)
            .finish()
    }
}
impl<'o> State<'o> {
    pub const fn operator(&self) -> &'o Operator {
        self.operator
    }
    pub const fn values(&self) -> &Coefficients {
        &self.values
    }
    pub const fn time(&self) -> f64 {
        self.time
    }
    pub const fn steps(&self) -> u64 {
        self.steps
    }
}

/// Original affine load and exact stored duration. Timestamps are rounded readouts.
#[derive(Debug)]
pub struct TractionCell<'o> {
    operator: &'o Operator,
    start: f64,
    duration: f64,
    start_load: Loads,
    end_load: Loads,
}
impl TractionCell<'_> {
    pub const fn start(&self) -> f64 {
        self.start
    }
    pub const fn duration(&self) -> f64 {
        self.duration
    }
    pub const fn start_load(&self) -> &Loads {
        &self.start_load
    }
    pub const fn end_load(&self) -> &Loads {
        &self.end_load
    }
    pub fn at(&self, fraction: f64) -> Result<Loads, Error> {
        if !fraction.is_finite() || !(0.0..=1.0).contains(&fraction) {
            return Err(Error::Time);
        }
        let mut result = [Traction::ZERO; MODES];
        for (m, out) in result.iter_mut().enumerate() {
            for p in 0..2 {
                out.normal[p] = interpolate(
                    self.start_load[m].normal[p],
                    self.end_load[m].normal[p],
                    fraction,
                );
                for j in 0..2 {
                    out.shear[j][p] = interpolate(
                        self.start_load[m].shear[j][p],
                        self.end_load[m].shear[j][p],
                        fraction,
                    );
                }
            }
        }
        validate_loads(&result)?;
        Ok(result)
    }
}

/// Owned actual source/stages/input. It grants no error or continuum privilege.
#[derive(Debug)]
pub struct Receipt<'o> {
    operator: &'o Operator,
    source: Coefficients,
    stages: [Coefficients; 2],
    start: f64,
    duration: f64,
    stage_times: [f64; 2],
    method: Method,
    start_load: Loads,
    end_load: Loads,
    diagnostics: Diagnostics,
}
impl<'o> Receipt<'o> {
    pub const fn operator(&self) -> &'o Operator {
        self.operator
    }
    pub const fn source(&self) -> &Coefficients {
        &self.source
    }
    pub fn stages(&self) -> &[Coefficients] {
        &self.stages[..self.method.stages()]
    }
    pub fn endpoint(&self) -> &Coefficients {
        &self.stages[self.method.stages() - 1]
    }
    pub const fn start(&self) -> f64 {
        self.start
    }
    pub const fn duration(&self) -> f64 {
        self.duration
    }
    pub fn stage_times(&self) -> &[f64] {
        &self.stage_times[..self.method.stages()]
    }
    pub const fn method(&self) -> Method {
        self.method
    }
    pub const fn diagnostics(&self) -> &Diagnostics {
        &self.diagnostics
    }
    pub const fn start_load(&self) -> &Loads {
        &self.start_load
    }
    pub const fn end_load(&self) -> &Loads {
        &self.end_load
    }
}

/// Exclusive installation authority. Dropping preserves source and spent work.
///
/// ```compile_fail
/// use navier::free_surface::response::*;
/// fn conflict<'o>(state: &mut State<'o>, cell: &TractionCell<'o>, budget: &mut Budget) {
///     let pending = state.prepare(cell, Method::RadauIIA, Limits::default(), budget).unwrap();
///     let _source = state.values();
///     pending.commit();
/// }
/// ```
#[derive(Debug)]
#[must_use = "commit installs this exact candidate; drop/cancel preserves source"]
pub struct Prepared<'s, 'o> {
    state: &'s mut State<'o>,
    receipt: Receipt<'o>,
}
impl<'o> Prepared<'_, 'o> {
    pub const fn receipt(&self) -> &Receipt<'o> {
        &self.receipt
    }
    pub fn cancel(self) {}
    pub fn commit(self) -> Receipt<'o> {
        self.state.values = *self.receipt.endpoint();
        self.state.time = self.receipt.stage_times[self.receipt.method.stages() - 1];
        self.state.steps += 1;
        self.state.history = Some(detail::CommitHistory::new(&self.receipt, self.state.steps));
        self.receipt
    }
}

fn interpolate(a: f64, b: f64, fraction: f64) -> f64 {
    (1.0 - fraction) * a + fraction * b
}
fn validate_loads(loads: &Loads) -> Result<(), Error> {
    for load in loads {
        if !load
            .normal
            .iter()
            .chain(load.shear.iter().flatten())
            .all(|v| v.is_finite())
        {
            return Err(Error::Coefficient);
        }
    }
    Ok(())
}
fn validate_values(values: &Coefficients, order: VerticalOrder) -> Result<(), Error> {
    for value in values {
        if !value.height.iter().all(|v| v.is_finite()) {
            return Err(Error::Coefficient);
        }
        for i in 0..MAX_VERTICAL {
            for p in 0..2 {
                if !value.poloidal[i][p].is_finite()
                    || !value.transverse[i][p].is_finite()
                    || (i >= order.poloidal && value.poloidal[i][p] != 0.0)
                    || (i >= order.transverse && value.transverse[i][p] != 0.0)
                {
                    return Err(Error::Coefficient);
                }
            }
        }
    }
    Ok(())
}

fn finite(value: f64, context: &'static str) -> Result<f64, Error> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(Error::Range(context))
    }
}

// Evolution account is appended to preserve the qualified response source spans.
pub use residual::{
    EVOLUTION_WORK_BOUND, EVOLUTION_WORKSPACE_BYTES, EvolutionEnergyBound, EvolutionEnergyRefusal,
};

// A distinct primitive-witness assessment; raw proposals grant no authority.
pub use residual::{
    MomentumRieszInterval, RIESZ_BATCH_BOUND, RIESZ_WORK_BOUND, RIESZ_WORKSPACE_BYTES,
    RieszAssessment, RieszInputDomain, RieszOutcome, RieszPrimitiveWords, RieszProgress,
    RieszRefusal, RieszStage, RieszTerminal, RieszWitnessProposal,
};

pub use spatial::{BulkReadout, SurfaceLoadReadout};

// Additive probe boundary; the qualified response source above stays byte-for-byte intact.
mod probe;
pub use probe::{
    PROBE_COMMIT_WORK, PROBE_READOUT_WORK, PROBE_TRANSFER_WORK, PROBE_TRANSFER_WORKSPACE_BYTES,
    ProbeCommitRefusal, ProbeError, ProbeInstant, ProbeLocation, ProbePreview, ProbeSample,
    ProbeSide, ProbeTransferSample, ProbedCell, ResponseProbe,
};

pub use probe::{
    PROBE_POINT_FRACTIONAL_BITS, PROBE_POINT_LIMBS, PROBE_POINT_WORK, PROBE_POINT_WORKSPACE_BYTES,
    ProbePointEndpoint, ProbePointInterval, ProbePointRefusal, ProbePointTransferBounds,
};

// Additive normalized-depth polynomial core; existing source spans stay intact.
mod piecewise;
pub use piecewise::{
    PIECEWISE_ADMISSION_WORK, PIECEWISE_BUBBLES, PIECEWISE_MAX_DEGREE, PIECEWISE_MAX_ELEMENTS,
    PIECEWISE_Q32, PIECEWISE_QUERY_WORK, PIECEWISE_WORKSPACE_BYTES, PiecewiseCoordinate,
    PiecewiseField, PiecewiseMesh, PiecewisePrimitive, PiecewiseRatio, PiecewiseRefusal,
};

// Additive endpoint surface-normal balance; frozen response source spans stay intact.
mod surface_normal;
pub use probe::{PROBE_SURFACE_NORMAL_WORK, ProbeSurfaceNormalRefusal, ProbeSurfaceNormalTerms};
pub use surface_normal::{
    SURFACE_NORMAL_INPUT_BITS, SURFACE_NORMAL_WORK_BOUND, SURFACE_NORMAL_WORKSPACE_BYTES,
    SurfaceNormalCoefficient, SurfaceNormalRefusal, SurfaceNormalSide, SurfaceNormalTerms,
    SurfaceNormalWords,
};

// Additive full-torus finite-catalogue observation; historical source spans stay intact.
mod catalogue_observation;
pub use catalogue_observation::{
    CATALOGUE_OBSERVATION_FRACTIONAL_BITS, CATALOGUE_OBSERVATION_INPUT_BITS,
    CATALOGUE_OBSERVATION_LIMBS, CATALOGUE_OBSERVATION_UNIT_Q64, CATALOGUE_OBSERVATION_WORK_BOUND,
    CatalogueAcquisition, CatalogueHeightCoefficient, CatalogueNzInterval,
    CatalogueObservationRefusal, CatalogueObservationWords, CatalogueSlopeEnergy, CellLocalTime,
    HorizontalObservationMask,
};
pub use probe::{
    CATALOGUE_OBSERVATION_WORKSPACE_BYTES, CatalogueObservation, PROBE_CATALOGUE_OBSERVATION_WORK,
};

// Independent T9 numerical flow; historical source qualifications stay scoped.
pub mod piecewise_flow;

// The continuum tube is appended to preserve the qualified response source spans.
#[cfg(feature = "tube")]
mod tube;
#[cfg(feature = "tube")]
pub use tube::{
    BlockCell, ChannelCell, DEFECT_WORK_BOUND, DefectRefusal, EvidenceTier, ExactRational,
    InstantDefect, PhaseIntegrals, PhaseNormalStress, PhasePressure, PhaseStressRadius,
    PhaseSurfaceNormalStress, PointCandidateNormal, PointHeight, PointNormalStress, PointPressure,
    PointRadii, PointRestoring, PointSlope, PointStressRadius, PointSurfaceNormalStress,
    PointSurfaceShear, Radius, RateCell, RateEnergy, RateLoss, ResponseDefect, ResponseTube,
    ResponseTubeCertificate, StateEnergy, TUBE_BLOCKS, TUBE_EXTEND_WORK, TubeAxis, TubeBlock,
    TubeCell, TubeChannel, TubePart, TubePremise, TubeRefusal, TubeStart, TubeWindow,
};

// The enclosure ledger, appended for the same reason.
pub mod enclosure;

// Additive exposure covariance decision; existing source spans stay intact.
mod exposure_covariance;
pub use exposure_covariance::{
    BallEvidence, EXPOSURE_COVARIANCE_MAX_CELLS, EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS,
    EXPOSURE_COVARIANCE_WORD_LIMIT, EXPOSURE_TURN_Q64, ExposureCellWords, ExposureClaim,
    ExposureDecision, ExposureEvidence, ExposureIdentity, ExposureInconsistency, ExposureInterval,
    ExposureLineage, ExposureMomentRefusal, ExposurePart, ExposureRectangle, ExposureRefusal,
    ExposureTolerance, ExposureVerdict, ExposureWitness, ExposureWord, MomentEvidence,
};

// Additive exposure calibration across groups; existing source spans stay intact.
mod exposure_calibration;
pub use exposure_calibration::{
    EXPOSURE_CALIBRATION_MAX_GROUPS, EXPOSURE_CALIBRATION_MAX_RECORDS,
    EXPOSURE_CALIBRATION_PRECISION_BITS, ExposureBaseInterval, ExposureCalibratedDecision,
    ExposureCalibratedInterval, ExposureCalibratedVerdict, ExposureCalibration,
    ExposureCalibrationContract, ExposureCalibrationLevel, ExposureCalibrationRecord,
    ExposureCalibrationRefusal, ExposureCalibrationWord, ExposureSelection, ExposureTargetKind,
    ExposureThreshold,
};

mod footprint;
pub use footprint::{
    FOOTPRINT_CELL_WORK, FOOTPRINT_DIRECTION_WORK, FOOTPRINT_MAX_CELLS, FOOTPRINT_SETUP_WORK,
    FOOTPRINT_TURN_Q64, FOOTPRINT_WORKSPACE_BYTES, FootprintExposure, FootprintInterval,
    FootprintObservation, FootprintRectangle, FootprintRefusal,
};

mod camera_omission;
pub use camera_omission::{
    CameraMeanNzOmission, CameraMeanNzOmissionDecision, CameraMeanNzOmissionRefusal,
};

mod vertical_enstrophy;
pub use vertical_enstrophy::{
    VERTICAL_ENSTROPHY_LIMBS, VERTICAL_ENSTROPHY_WORK_BOUND, VerticalEnstrophy,
    VerticalEnstrophyRatio, VerticalEnstrophyRefusal, VerticalEnstrophyWords,
};

pub use vertical_enstrophy::transfer::{
    SignedVerticalEnstrophyRatio, VERTICAL_ENSTROPHY_TRANSFER_WORK_BOUND,
    VerticalEnstrophyTransfer, VerticalEnstrophyTransferRefusal, VerticalEnstrophyTransferWords,
};

mod vorticity;
pub use vorticity::{
    VORTICITY_DENOMINATOR_LIMBS, VORTICITY_NUMERATOR_LIMBS, VORTICITY_WORK_BOUND, Vorticity,
    VorticityCoefficient, VorticityDepth, VorticityInterval, VorticityMode, VorticityPoint,
    VorticityRefusal, VorticityWords,
};

mod owned;
pub use owned::{PreparedStep, Producer, Snapshot, StepRequest};
