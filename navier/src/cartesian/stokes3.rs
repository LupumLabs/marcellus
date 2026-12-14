//! Fully periodic staggered-grid Stokes and momentum transport.
//!
//! FFT-based linear solves support backward Euler and the transport variants,
//! including two-stage Radau IIA, on the finite grid.
//! Stage and endpoint pressures are kinematic pressures in m²/s² with a
//! cell-zero gauge. Residual, divergence and work gates use floating-point
//! measurements of the discrete step.

use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use super::{Axis3, Grid3};
use crate::scaled::Scaled;

mod centered;
mod certificate;
mod energy_balance;
mod momentum;
mod radau;
mod solve;
mod squares;
mod stress;
mod stretching;
mod transport;
mod work;

pub use centered::{
    CenteredEnstrophy3, CenteredTransport3Cost, CenteredTransport3Diagnostics,
    CenteredTransport3Error, CenteredTransport3Iteration, CenteredTransport3Limits,
    CenteredTransport3Outcome, CenteredTransport3Quantity, CenteredTransport3Receipt,
    CenteredTransport3Stage, CenteredTransport3Work, PreparedCenteredTransport3,
};
pub use certificate::{
    ABSOLUTE_PATCH_SIGNED_MODES, AbsolutePatchEnclosure, AbsolutePatchReference,
};
pub use certificate::{
    AnchorControl, AnchorNorm, CentreId, CentreRow, CertifiedAnchor, CoercivityCertificate,
    DECAY_ANCHORS, DYADIC_BITS, DecayAnchor, Dyadic, ENERGY_BOX_WORK, ENERGY_CENTRE_ROWS,
    ENERGY_HIGH_PAIRS, ENERGY_LEVEL_CAP, ENERGY_PAIRS, EnergyCentre, EnergyCentreDefect,
    EnergyCutoff, EnergyMatrices, LEAN_ROOT_BITS, ParitySector, ReferenceDecay,
    ReferenceDecayCertificate, SchurWitness, TransverseBasis, check_energy_coercivity,
    lean_coercivity_region,
};
pub use certificate::{
    AxisPressure3, BridgeMultipliers, CERTIFICATE_LIMBS, CONTINUATION_TAYLOR_BITS,
    CONTINUATION_TAYLOR_ORDER, CandidateWords, CentreBound, CentreJudgment, CentreVerdict,
    CertificateRational, CertificateRefusal, CertifiedQuantity, ContinuationChain,
    ContinuationRecord, ContinuationRestart, ContinuationSubstep, ConvectionFactor,
    DiscriminatorEntry, DiscriminatorSummary, Dominance, ExactDecimal, FieldClass,
    ForcingConvention, FrameworkLabel, GaugeRule, LatticeGapCertificate, MeasuredCost,
    OPERAND_BITS, ObservationBridge, PressureMultiplierCertificate, ProblemId, SharpSurface3,
    SupplierEvidence, SupportId, SupportLattice, SurfaceId, TerminalJudgment, TerminalMode3,
    TerminalProblem3, TerminalVerdict, TractionTolerance, TruthEnclosure, check_angular_pressure,
    check_continuation_substep, check_finite_amplitude_gain, check_lattice_gap, compare_terminal,
};
pub use certificate::{
    BERNSTEIN_CELL_CAP, BERNSTEIN_DEGREE, BERNSTEIN_RECORD_BYTES, BERNSTEIN_RECORD_MAGIC,
    BERNSTEIN_RECORD_VERSION, BERNSTEIN_SCHEMA, BernsteinBound, BernsteinBounds, BernsteinCell,
    BernsteinCodecDefect, BernsteinContinuity, BernsteinDefect, BernsteinDefectCell,
    BernsteinDefectCertificate, BernsteinDefectSums, BernsteinDefectTerm, BernsteinReference,
    BernsteinReferenceCertificate, BernsteinReferenceData, ControlScale, DEFECT_OUTPUT_ROWS,
    DEFECT_PAIR_WORK, PHYSICAL_SUPPORT_CAP, PHYSICAL_SUPPORT_RADIUS, PHYSICAL_SUPPORT_ROWS,
    PackingDefect, PhysicalSupport, PhysicalSupportDefect, PhysicalSupportId,
    check_bernstein_defect,
};
pub use certificate::{
    BoxCoefficient, FoldedSpectrum, NATIVE_GRID, NativeNormingFactor, ScreenNativeStatus,
    ScreenTorusStatus, SupplierFlags, SupremumBoxPolynomial, SupremumCoefficient, SupremumInterval,
    SupremumScalar, SymmetricRow, fold_symmetric_rows,
};
pub use certificate::{
    CENTRE_PAIR_WORK, CENTRE_SUPPORT_CAP, CentreBounds, CentreCertificate, ChainDesign,
    EndpointMismatch, HandoffDesign, SteadyCentre, TerminalChainCertificate, check_terminal_chain,
};
pub use certificate::{
    CONVECTION_TAIL_INTERVALS, ConvectionKernelCertificate, ConvectionKernelOperands,
    KernelEnclosure, check_convection_kernel,
};
pub use certificate::{
    CellValues, ConversionConstant, ConversionConstants, DataBall, ForcingShift, GuardProfile,
    HandoffReport, HandoffTarget, InitialError, SuppliedConversion, TUBE_CELL_CAP,
    TUBE_CONVERSION_WORK, TailEnvelopeCell, TubeCertificate, TubeDesign, TubeGate, TubeInputs,
    TubeParameters, TubeRegion, TubeReport, TubeSource, check_tube,
};
pub use certificate::{
    ComplexCoefficient, PositiveRepresentative, SUPREMUM_PRECISION_BITS, ScreenJudgment,
    ScreenPhysicalStatus, ScreenVerdict, SupremumPolynomial, SupremumRoom, SupremumRoomProvenance,
    SupremumScreens,
};
pub use certificate::{
    FINITE_WAVE_SCALE, FiniteWaveDecision, FiniteWaveOperands, check_finite_wave,
};
pub use certificate::{
    HERMITE, REFERENCE_SCHEMA, REFERENCE_TIME_DEGREE, ReferenceBound, ReferenceCell,
    ReferenceCellBounds, ReferenceCertificate, ReferenceContinuity, ReferenceCurve, ReferenceData,
    ReferencedChain, check_reference_cells, reference_modes,
};
pub use certificate::{
    RESIDUAL_TIME_DEGREE, ReferenceResidualBounds, ReferenceResidualCell,
    ReferenceResidualCertificate, check_reference_residual,
};
pub use certificate::{
    SYNTHESIS_GRID_BITS, SynthesisPlan, SynthesisPlanRefusal, SynthesisRefusal, synthesise_chain,
};
pub use energy_balance::{Stokes3EnergyBalance, Stokes3EnergyMeasurement};
pub use momentum::MomentumRow3;
pub use radau::{
    PreparedRadauTransport3, RadauEndpointDerivativeDivergence3, RadauTransport3Cost,
    RadauTransport3Diagnostics, RadauTransport3Error, RadauTransport3Forcing,
    RadauTransport3Intermediate, RadauTransport3Iteration, RadauTransport3Limits,
    RadauTransport3Outcome, RadauTransport3Quantity, RadauTransport3Receipt, RadauTransport3Stage,
    RadauTransport3StageWork, RadauTransport3Times, RadauTransport3Work,
};
pub use squares::{
    CompleteMomentumSquares3, MomentumSquares3, MomentumSquares3Error, MomentumSquares3Outcome,
};
pub use stress::{
    ExactRational3, InitialPressure3, InitialPressure3Error, InitialPressureCosine3,
    InitialPressureInterval3, InitialPressureTraction3, InitialSineMode3, initial_pressure3,
};
pub use stress::{
    PatchOrientation3, PatchTraction3, PatchTraction3Component, PatchTraction3Cost,
    PatchTraction3Error, PatchTraction3Limits, PatchWeight3, PeriodicPatch3, RationalTurn3,
    TurnSpan3,
};
pub use stress::{StaggeredStress3, Stress3Balance, Stress3Error, Stress3Force, Stress3Stage};
pub use transport::{
    MomentumEnstrophy3, MomentumTransport3Diagnostics, MomentumTransport3Error,
    MomentumTransport3Limits, MomentumTransport3Outcome, MomentumTransport3Quantity,
    MomentumTransport3Receipt, MomentumTransport3Stage, MomentumTransport3Work,
    PreparedMomentumTransport3,
};

pub use certificate::{ROW_WORK, RowBridge, RowPlan, RowSupCertificate};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stokes3Stage {
    Source,
    Transform,
    Symbol,
    Momentum,
    Divergence,
    Work,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stokes3Quantity {
    Momentum,
    Divergence,
    VelocityImaginary,
    PressureImaginary,
    WorkBalance,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum Stokes3Error {
    #[error("periodic Stokes viscosity must be finite and positive")]
    Viscosity,
    #[error("unrepresentable periodic Stokes coefficients on {axis:?}")]
    Geometry { axis: Axis3 },
    #[error("periodic Stokes field requires {expected} values, received {actual}")]
    Shape { expected: usize, actual: usize },
    #[error("nonfinite periodic Stokes field value at index {index}")]
    Nonfinite { index: usize },
    #[error("periodic Stokes fields have different operator owners")]
    Owner,
    #[error("endpoint kinematic pressure must be zero at cell zero")]
    Gauge,
    #[error("invalid or unrepresentable physical time, timestep or step identity")]
    Time,
    #[error("periodic Stokes diagnostic tolerances must be finite and nonnegative")]
    Limits,
    #[error("periodic Stokes workspace needs {requested} binary64 slots, limit {limit}")]
    Storage { requested: usize, limit: usize },
    #[error("periodic Stokes workspace size overflow")]
    StorageOverflow,
    #[error("periodic Stokes workspace allocation failed")]
    Allocation,
    #[error("periodic Stokes work allowance exhausted")]
    Work,
    #[error("periodic Stokes preparation cancelled")]
    Cancelled,
    #[error("periodic Stokes arithmetic failed during {0:?}")]
    Arithmetic(Stokes3Stage),
    #[error("measured {quantity:?} {actual} exceeds limit {limit}")]
    Diagnostic {
        quantity: Stokes3Quantity,
        actual: f64,
        limit: f64,
    },
}

/// Per-step numerical workspace, excluding retained fields and FFT plan tables.
/// Complex entries charge two binary64 slots. Modes that use exact arithmetic
/// charge one slot per 64-bit scratch word. This is not an RSS or CPU bound.
#[derive(Debug, Clone, Copy)]
pub struct Stokes3Limits {
    pub workspace_values: usize,
    /// Maximum complete momentum residual, in m/s².
    pub momentum: f64,
    /// Maximum divergence over every cell, in 1/s.
    pub divergence: f64,
    /// Maximum absolute velocity imaginary part after 1/N normalization, in m/s.
    pub velocity_imaginary: f64,
    /// Maximum absolute pressure imaginary part after 1/N normalization, in m²/s².
    pub pressure_imaginary: f64,
    /// Absolute defect of the volume-weighted work identity, per density.
    pub work_balance: f64,
}

impl Stokes3Limits {
    fn validate(self) -> Result<(), Stokes3Error> {
        if [
            self.momentum,
            self.divergence,
            self.velocity_imaginary,
            self.pressure_imaginary,
            self.work_balance,
        ]
        .into_iter()
        .all(|v| v.is_finite() && v >= 0.0)
        {
            Ok(())
        } else {
            Err(Stokes3Error::Limits)
        }
    }
    fn gate(self, d: &Stokes3Diagnostics) -> Result<(), Stokes3Error> {
        for (quantity, actual, limit) in [
            (
                Stokes3Quantity::Momentum,
                d.maximum_momentum(),
                self.momentum,
            ),
            (
                Stokes3Quantity::Divergence,
                d.maximum_divergence(),
                self.divergence,
            ),
            (
                Stokes3Quantity::VelocityImaginary,
                d.velocity_imaginary,
                self.velocity_imaginary,
            ),
            (
                Stokes3Quantity::PressureImaginary,
                d.pressure_imaginary,
                self.pressure_imaginary,
            ),
            (
                Stokes3Quantity::WorkBalance,
                d.work.defect.abs(),
                self.work_balance,
            ),
        ] {
            if actual > limit {
                return Err(Stokes3Error::Diagnostic {
                    quantity,
                    actual,
                    limit,
                });
            }
        }
        Ok(())
    }
}

/// A cooperative cancellation capability, polled at FFT lines and stencil rows.
#[derive(Debug, Clone, Default)]
pub struct Stokes3Cancellation(Arc<AtomicBool>);

impl Stokes3Cancellation {
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }
    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// One credit per numerical kernel row, exact inspection row or FFT line.
/// Admission, allocation and FFT planning are outside this count. Spent work
/// is never refunded.
#[derive(Debug)]
pub struct Stokes3Budget {
    remaining: u64,
    cancellation: Option<Stokes3Cancellation>,
}

impl Stokes3Budget {
    pub fn new(operations: u64) -> Self {
        Self {
            remaining: operations,
            cancellation: None,
        }
    }
    pub fn with_cancellation(operations: u64, cancellation: Stokes3Cancellation) -> Self {
        Self {
            remaining: operations,
            cancellation: Some(cancellation),
        }
    }
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
    fn observe_cancellation(&self) -> bool {
        self.cancellation
            .as_ref()
            .is_some_and(Stokes3Cancellation::is_cancelled)
    }
    fn charge(&mut self, count: usize) -> Result<(), Stokes3Error> {
        let cancelled = self.observe_cancellation();
        match work::debit(&mut self.remaining, count, cancelled) {
            Ok(()) => Ok(()),
            Err(work::DebitError::Cancelled) => Err(Stokes3Error::Cancelled),
            Err(work::DebitError::Work) => Err(Stokes3Error::Work),
        }
    }
}

/// Uniform, fully periodic, constant-viscosity staggered-grid Stokes operator.
///
/// Use [`Self::state`] to admit the initial velocity and pressure, and
/// [`Self::force`] to bind a body acceleration to this operator for a step.
#[derive(Debug)]
pub struct PeriodicStokes3 {
    grid: Grid3,
    viscosity: f64,
    inverse_spacing: [f64; 3],
    rates: [f64; 3],
}

/// Face-normal velocity in m/s, in [`Grid3::faces`] order.
#[derive(Debug)]
pub struct FaceVelocity3<'a> {
    operator: &'a PeriodicStokes3,
    values: Vec<f64>,
}

/// Cell-ordered kinematic pressure in m²/s², zero at cell zero.
///
/// Used at both endpoints and intermediate Radau stages.
#[derive(Debug)]
pub struct KinematicPressure3<'a> {
    operator: &'a PeriodicStokes3,
    values: Vec<f64>,
}

/// Prescribed body acceleration at a stage or endpoint, in m/s² and
/// [`Grid3::faces`] order.
#[derive(Debug)]
pub struct FaceAcceleration3<'a> {
    operator: &'a PeriodicStokes3,
    values: Vec<f64>,
}

#[derive(Debug)]
pub struct StokesFrame3<'a> {
    velocity: FaceVelocity3<'a>,
    pressure: KinematicPressure3<'a>,
    time: f64,
    step: u64,
}

/// Current velocity-pressure pair and its immediate predecessor after a commit.
///
/// Each supported time step starts from the current frame.
#[derive(Debug)]
pub struct StokesState3<'a> {
    current: StokesFrame3<'a>,
    previous: Option<StokesFrame3<'a>>,
}

/// Volume-weighted energy/work per density, in m⁵/s², except viscous rate.
/// The defect is E-Eold + temporal + dt*viscous - force - residual - pressure.
#[derive(Debug, Clone, Copy)]
pub struct Stokes3Work {
    pub old_energy: f64,
    pub energy: f64,
    pub temporal_dissipation: f64,
    /// Positive viscous loss rate, in m⁵/s³. Multiply by the timestep for work.
    pub viscous_dissipation: f64,
    pub force_work: f64,
    pub residual_work: f64,
    /// Signed dt*volume*sum(p*D u); retains the continuity defect's pressure work.
    pub pressure_work: f64,
    pub defect: f64,
}

/// Measurements of the discrete backward-Euler pair against its source velocity.
///
/// Momentum residuals are in m/s² and divergence is in s⁻¹.
#[derive(Debug)]
pub struct Stokes3Diagnostics {
    momentum: Vec<f64>,
    divergence: Vec<f64>,
    mean_velocity: [f64; 3],
    pressure_mean: f64,
    velocity_imaginary: f64,
    pressure_imaginary: f64,
    work: Stokes3Work,
}

impl Stokes3Diagnostics {
    pub fn momentum_residual(&self) -> &[f64] {
        &self.momentum
    }
    pub fn divergence(&self) -> &[f64] {
        &self.divergence
    }
    pub fn maximum_momentum(&self) -> f64 {
        maximum(&self.momentum)
    }
    pub fn maximum_divergence(&self) -> f64 {
        maximum(&self.divergence)
    }
    pub fn mean_velocity(&self) -> [f64; 3] {
        self.mean_velocity
    }
    pub fn pressure_mean(&self) -> f64 {
        self.pressure_mean
    }
    pub fn velocity_imaginary(&self) -> f64 {
        self.velocity_imaginary
    }
    pub fn pressure_imaginary(&self) -> f64 {
        self.pressure_imaginary
    }
    pub fn work(&self) -> Stokes3Work {
        self.work
    }
}

struct MeasuredStokesRows {
    momentum: Vec<f64>,
    divergence: Vec<f64>,
    means: [WorkSum; 3],
    pressure_sum: WorkSum,
    sums: [WorkSum; 7],
    defect: WorkSum,
}

impl MeasuredStokesRows {
    fn diagnostics(self) -> Result<Stokes3Diagnostics, Stokes3Error> {
        let Self {
            momentum,
            divergence,
            means,
            pressure_sum,
            sums,
            defect,
        } = self;
        let mut mean_velocity = [0.0; 3];
        for (mean, sum) in mean_velocity.iter_mut().zip(means) {
            *mean = sum.round()?;
        }
        let pressure_mean = pressure_sum.round()?;
        let work = Stokes3Work {
            old_energy: sums[0].round()?,
            energy: sums[1].round()?,
            temporal_dissipation: sums[2].round()?,
            viscous_dissipation: sums[3].round()?,
            force_work: sums[4].round()?,
            residual_work: sums[5].round()?,
            pressure_work: sums[6].round()?,
            defect: defect.round()?,
        };
        Ok(Stokes3Diagnostics {
            momentum,
            divergence,
            mean_velocity,
            pressure_mean,
            velocity_imaginary: 0.0,
            pressure_imaginary: 0.0,
            work,
        })
    }
}

/// The forcing, timestep, diagnostic policy and measurements for one
/// backward-Euler candidate. Its step and time identify that same pair
/// after [`PreparedStokes3::commit`] installs it.
#[derive(Debug)]
pub struct Stokes3Receipt<'a> {
    force: FaceAcceleration3<'a>,
    timestep: f64,
    source_time: f64,
    endpoint_time: f64,
    step: u64,
    limits: Stokes3Limits,
    operations: u64,
    workspace_values: usize,
    diagnostics: Stokes3Diagnostics,
}

impl<'a> Stokes3Receipt<'a> {
    pub fn force(&self) -> &FaceAcceleration3<'a> {
        &self.force
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }
    pub fn source_time(&self) -> f64 {
        self.source_time
    }
    pub fn endpoint_time(&self) -> f64 {
        self.endpoint_time
    }
    pub fn step(&self) -> u64 {
        self.step
    }
    pub fn limits(&self) -> Stokes3Limits {
        self.limits
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
    /// Workspace admitted across all phases of preparation, in binary64 slots.
    pub fn workspace_values(&self) -> usize {
        self.workspace_values
    }
    pub fn diagnostics(&self) -> &Stokes3Diagnostics {
        &self.diagnostics
    }
}

/// Exclusive installation authority for one measured backward-Euler pair.
///
/// Inspect the [`Self::candidate`] and [`Self::receipt`] before consuming this
/// handle with [`Self::commit`] to install that pair. Dropping the preparation
/// cancels installation. Spent work stays charged.
///
/// ```compile_fail,E0506
/// use navier::cartesian::{StokesState3, PreparedStokes3};
/// fn replace<'s, 'a>(
///     state: &'s mut StokesState3<'a>, replacement: StokesState3<'a>,
///     prepare: impl FnOnce(&'s mut StokesState3<'a>) -> PreparedStokes3<'s, 'a>,
/// ) {
///     let prepared = prepare(state);
///     *state = replacement;
///     prepared.commit();
/// }
/// ```
#[derive(Debug)]
#[must_use = "drop cancels installation; commit installs the measured complete pair"]
pub struct PreparedStokes3<'s, 'a> {
    source: &'s mut StokesState3<'a>,
    candidate: StokesFrame3<'a>,
    receipt: Stokes3Receipt<'a>,
}

/// The immutable state borrow keeps the receipt's source and endpoint fixed.
///
/// ```compile_fail,E0506
/// use navier::cartesian::{StokesState3, PreparedStokes3};
/// fn replace<'s, 'a>(
///     state: &'s mut StokesState3<'a>, replacement: StokesState3<'a>,
///     prepare: impl FnOnce(&'s mut StokesState3<'a>) -> PreparedStokes3<'s, 'a>,
/// ) {
///     let outcome = prepare(state).commit();
///     *state = replacement;
///     let _ = outcome.receipt();
/// }
/// ```
#[derive(Debug)]
pub struct Stokes3Outcome<'s, 'a> {
    state: &'s StokesState3<'a>,
    retired_history: Option<StokesFrame3<'a>>,
    receipt: Stokes3Receipt<'a>,
}

impl PeriodicStokes3 {
    /// Construct an operator with positive kinematic viscosity in m²/s.
    pub fn new(grid: Grid3, viscosity: f64) -> Result<Self, Stokes3Error> {
        if !viscosity.is_finite() || viscosity <= 0.0 {
            return Err(Stokes3Error::Viscosity);
        }
        let mut inverse_spacing = [0.0; 3];
        let mut inverse_square = [0.0; 3];
        let mut rates = [0.0; 3];
        for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
            let i = axis.index();
            let h = Scaled::new(grid.spacing()[i]);
            let inverse = Scaled::ONE.div(h);
            inverse_spacing[i] = inverse
                .round()
                .map_err(|_| Stokes3Error::Geometry { axis })?;
            inverse_square[i] = inverse
                .mul(inverse)
                .round()
                .map_err(|_| Stokes3Error::Geometry { axis })?;
            rates[i] = Scaled::new(viscosity)
                .mul(inverse)
                .mul(inverse)
                .round()
                .map_err(|_| Stokes3Error::Geometry { axis })?;
            // Bound the largest three-axis discrete symbols before any solve.
            if !(12.0 * inverse_square[i]).is_finite() || !(12.0 * rates[i]).is_finite() {
                return Err(Stokes3Error::Geometry { axis });
            }
        }
        Ok(Self {
            grid,
            viscosity,
            inverse_spacing,
            rates,
        })
    }
    pub fn grid(&self) -> &Grid3 {
        &self.grid
    }
    pub fn viscosity(&self) -> f64 {
        self.viscosity
    }

    /// Native work credits debited by a successful [`StokesState3::prepare`].
    ///
    /// Count RHS assembly, the spectral rows, output normalization, pressure
    /// gauging, and the frozen-load measurement. The three forward and four
    /// inverse transforms charge one credit per line in each direction.
    /// A preparation that refuses may finish before spending this total.
    ///
    /// # Errors
    ///
    /// Returns [`Stokes3Error::Work`] if the total exceeds `u64::MAX`.
    pub fn prepare_work_credits(&self) -> Result<u64, Stokes3Error> {
        let cells = self.grid.cells();
        let transform_lines = self
            .grid
            .shape()
            .into_iter()
            .map(|length| (cells / length) as u128)
            .sum::<u128>();
        let cell_work = (3 + 1 + 4 + 1 + 4) * cells as u128;
        u64::try_from(cell_work + 7 * transform_lines).map_err(|_| Stokes3Error::Work)
    }

    pub fn velocity(&self, values: Vec<f64>) -> Result<FaceVelocity3<'_>, Stokes3Error> {
        admit(&values, self.grid.face_count())?;
        Ok(FaceVelocity3 {
            operator: self,
            values,
        })
    }
    pub fn pressure(&self, values: Vec<f64>) -> Result<KinematicPressure3<'_>, Stokes3Error> {
        admit(&values, self.grid.cells())?;
        if values[0] != 0.0 {
            return Err(Stokes3Error::Gauge);
        }
        Ok(KinematicPressure3 {
            operator: self,
            values,
        })
    }
    pub fn force(&self, values: Vec<f64>) -> Result<FaceAcceleration3<'_>, Stokes3Error> {
        admit(&values, self.grid.face_count())?;
        Ok(FaceAcceleration3 {
            operator: self,
            values,
        })
    }
    /// Admit a step-zero frame. `time` is finite nonnegative seconds, with
    /// face velocity in m/s and cell pressure in m²/s², zero at cell zero.
    pub fn state(
        &self,
        velocity: Vec<f64>,
        pressure: Vec<f64>,
        time: f64,
    ) -> Result<StokesState3<'_>, Stokes3Error> {
        if !time.is_finite() || time < 0.0 {
            return Err(Stokes3Error::Time);
        }
        Ok(StokesState3 {
            current: StokesFrame3 {
                velocity: self.velocity(velocity)?,
                pressure: self.pressure(pressure)?,
                time,
                step: 0,
            },
            previous: None,
        })
    }

    /// Compatible gradient in component-contiguous positive-face order.
    pub fn gradient(&self, pressure: &KinematicPressure3<'_>) -> Result<Vec<f64>, Stokes3Error> {
        self.owner(pressure.operator)?;
        let mut result = zeros(self.grid.face_count())?;
        for (i, face) in self.grid.faces().enumerate() {
            result[i] = finite(
                (pressure.values[face.head()] - pressure.values[face.tail()])
                    * self.inverse_spacing[face.axis().index()],
                Stokes3Stage::Momentum,
            )?;
        }
        Ok(result)
    }
    pub fn divergence(&self, velocity: &FaceVelocity3<'_>) -> Result<Vec<f64>, Stokes3Error> {
        self.owner(velocity.operator)?;
        let n = self.grid.cells();
        let mut result = zeros(n)?;
        for (cell, value) in result.iter_mut().enumerate() {
            *value = self.cell_divergence(&velocity.values, cell)?;
        }
        Ok(result)
    }
    pub fn viscous(&self, velocity: &FaceVelocity3<'_>) -> Result<Vec<f64>, Stokes3Error> {
        self.owner(velocity.operator)?;
        let n = self.grid.cells();
        let mut result = zeros(self.grid.face_count())?;
        for (i, value) in result.iter_mut().enumerate() {
            *value = self.face_viscous(&velocity.values, i / n, i % n)?;
        }
        Ok(result)
    }

    /// Independently measure a supplied backward-Euler pair against `old`.
    ///
    /// Imaginary-part readouts are zero because the assessment uses real
    /// fields directly. The returned residual and divergence arrays use `4N`
    /// real slots for `N` cells. Use [`StokesState3::prepare`] to solve and
    /// prepare a step for installation.
    pub fn measure(
        &self,
        old: &FaceVelocity3<'_>,
        velocity: &FaceVelocity3<'_>,
        pressure: &KinematicPressure3<'_>,
        force: &FaceAcceleration3<'_>,
        timestep: f64,
        budget: &mut Stokes3Budget,
    ) -> Result<Stokes3Diagnostics, Stokes3Error> {
        self.measure_rows(old, velocity, pressure, force, timestep, budget, None)?
            .diagnostics()
    }

    #[allow(clippy::too_many_arguments)]
    fn measure_rows(
        &self,
        old: &FaceVelocity3<'_>,
        velocity: &FaceVelocity3<'_>,
        pressure: &KinematicPressure3<'_>,
        force: &FaceAcceleration3<'_>,
        timestep: f64,
        budget: &mut Stokes3Budget,
        mut exact: Option<&mut energy_balance::NativeEnergySums>,
    ) -> Result<MeasuredStokesRows, Stokes3Error> {
        for owner in [
            old.operator,
            velocity.operator,
            pressure.operator,
            force.operator,
        ] {
            self.owner(owner)?;
        }
        admit_timestep(timestep)?;
        let n = self.grid.cells();
        let mut momentum = zeros(self.grid.face_count())?;
        let mut divergence = zeros(n)?;
        let volume = self.grid.cell_volume();
        let mut means = std::array::from_fn::<_, 3, _>(|_| WorkSum::default());
        let mut pressure_sum = WorkSum::default();
        let mut sums = std::array::from_fn::<_, 7, _>(|_| WorkSum::default());
        for (i, r) in momentum.iter_mut().enumerate() {
            budget.charge(1)?;
            let component = i / n;
            let cell = i % n;
            let axis = [Axis3::X, Axis3::Y, Axis3::Z][component];
            let head = self.grid.neighbor(cell, axis, true).expect("admitted cell");
            let u = velocity.values[i];
            let delta = finite(u - old.values[i], Stokes3Stage::Momentum)?;
            let gradient = finite(
                (pressure.values[head] - pressure.values[cell]) * self.inverse_spacing[component],
                Stokes3Stage::Momentum,
            )?;
            *r = finite(
                delta / timestep - self.face_viscous(&velocity.values, component, cell)? + gradient
                    - force.values[i],
                Stokes3Stage::Momentum,
            )?;
            if let Some(energy) = exact.as_deref_mut() {
                energy.face(old.values[i], u, force.values[i], *r);
            }
            means[component].product(&[u, 1.0 / n as f64]);
            sums[0].product(&[volume, 0.5, old.values[i], old.values[i]]);
            sums[1].product(&[volume, 0.5, u, u]);
            sums[2].product(&[volume, 0.5, delta, delta]);
            sums[4].product(&[volume, timestep, u, force.values[i]]);
            sums[5].product(&[volume, timestep, u, *r]);
            for direction in [Axis3::X, Axis3::Y, Axis3::Z] {
                let next = self
                    .grid
                    .neighbor(cell, direction, true)
                    .expect("admitted cell");
                let difference = finite(
                    velocity.values[component * n + next] - u,
                    Stokes3Stage::Work,
                )?;
                if let Some(energy) = exact.as_deref_mut() {
                    energy
                        .velocity
                        .neighbor(u, velocity.values[component * n + next], direction);
                }
                sums[3].product(&[
                    volume,
                    self.rates[direction.index()],
                    difference,
                    difference,
                ]);
            }
        }
        for (cell, d) in divergence.iter_mut().enumerate() {
            budget.charge(1)?;
            *d = self.cell_divergence(&velocity.values, cell)?;
            if let Some(energy) = exact.as_deref_mut() {
                energy.cell(pressure.values[cell], *d);
            }
            pressure_sum.product(&[pressure.values[cell], 1.0 / n as f64]);
            sums[6].product(&[volume, timestep, pressure.values[cell], *d]);
        }
        let defect = Scaled::total(sums.iter().enumerate().map(|(i, sum)| {
            sum.0.map(|value| match i {
                0 | 4 | 5 | 6 => value.neg(),
                3 => value.mul(Scaled::new(timestep)),
                _ => value,
            })
        }));
        Ok(MeasuredStokesRows {
            momentum,
            divergence,
            means,
            pressure_sum,
            sums,
            defect: WorkSum(defect),
        })
    }

    fn owner(&self, owner: &Self) -> Result<(), Stokes3Error> {
        if std::ptr::eq(self, owner) {
            Ok(())
        } else {
            Err(Stokes3Error::Owner)
        }
    }
    fn cell_divergence(&self, u: &[f64], cell: usize) -> Result<f64, Stokes3Error> {
        let n = self.grid.cells();
        let mut result = 0.0;
        for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
            let component = axis.index();
            let back = self
                .grid
                .neighbor(cell, axis, false)
                .expect("admitted cell");
            result = finite(
                result
                    + (u[component * n + cell] - u[component * n + back])
                        * self.inverse_spacing[component],
                Stokes3Stage::Divergence,
            )?;
        }
        Ok(result)
    }
    fn face_viscous(&self, u: &[f64], component: usize, cell: usize) -> Result<f64, Stokes3Error> {
        let offset = component * self.grid.cells();
        let mut result = 0.0;
        for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
            let ahead = self.grid.neighbor(cell, axis, true).expect("admitted cell");
            let back = self
                .grid
                .neighbor(cell, axis, false)
                .expect("admitted cell");
            result = finite(
                result
                    + self.rates[axis.index()]
                        * ((u[offset + ahead] - u[offset + cell])
                            + (u[offset + back] - u[offset + cell])),
                Stokes3Stage::Momentum,
            )?;
        }
        Ok(result)
    }
}

impl<'a> FaceVelocity3<'a> {
    pub fn operator(&self) -> &'a PeriodicStokes3 {
        self.operator
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
}
impl<'a> KinematicPressure3<'a> {
    pub fn operator(&self) -> &'a PeriodicStokes3 {
        self.operator
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
}
impl<'a> FaceAcceleration3<'a> {
    pub fn operator(&self) -> &'a PeriodicStokes3 {
        self.operator
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
}
impl<'a> StokesFrame3<'a> {
    pub fn velocity(&self) -> &FaceVelocity3<'a> {
        &self.velocity
    }
    pub fn pressure(&self) -> &KinematicPressure3<'a> {
        &self.pressure
    }
    pub fn time(&self) -> f64 {
        self.time
    }
    pub fn step(&self) -> u64 {
        self.step
    }
}
impl<'a> StokesState3<'a> {
    pub fn current(&self) -> &StokesFrame3<'a> {
        &self.current
    }
    pub fn previous(&self) -> Option<&StokesFrame3<'a>> {
        self.previous.as_ref()
    }

    /// Solve and assess one coupled backward-Euler velocity-pressure pair from
    /// the current velocity and the supplied endpoint body acceleration.
    pub fn prepare(
        &mut self,
        force: FaceAcceleration3<'a>,
        timestep: f64,
        limits: Stokes3Limits,
        budget: &mut Stokes3Budget,
    ) -> Result<PreparedStokes3<'_, 'a>, Stokes3Error> {
        limits.validate()?;
        admit_timestep(timestep)?;
        let source_time = self.current.time;
        let endpoint_time = source_time + timestep;
        if !endpoint_time.is_finite() || endpoint_time <= source_time {
            return Err(Stokes3Error::Time);
        }
        let step = self.current.step.checked_add(1).ok_or(Stokes3Error::Time)?;
        let operator = self.current.velocity.operator;
        operator.owner(force.operator)?;
        budget.charge(0)?;
        let start = budget.remaining();
        let solved = solve::backward_euler(
            operator,
            &self.current.velocity.values,
            &force.values,
            timestep,
            limits,
            budget,
        )?;
        let velocity = operator.velocity(solved.velocity)?;
        let pressure = operator.pressure(solved.pressure)?;
        let mut diagnostics = operator.measure(
            &self.current.velocity,
            &velocity,
            &pressure,
            &force,
            timestep,
            budget,
        )?;
        diagnostics.velocity_imaginary = solved.velocity_imaginary;
        diagnostics.pressure_imaginary = solved.pressure_imaginary;
        limits.gate(&diagnostics)?;
        let candidate = StokesFrame3 {
            velocity,
            pressure,
            time: endpoint_time,
            step,
        };
        let receipt = Stokes3Receipt {
            force,
            timestep,
            source_time,
            endpoint_time,
            step,
            limits,
            operations: start - budget.remaining(),
            workspace_values: solved.workspace_values,
            diagnostics,
        };
        Ok(PreparedStokes3 {
            source: self,
            candidate,
            receipt,
        })
    }
}
impl<'s, 'a> PreparedStokes3<'s, 'a> {
    pub fn source(&self) -> &StokesFrame3<'a> {
        &self.source.current
    }
    pub fn candidate(&self) -> &StokesFrame3<'a> {
        &self.candidate
    }
    pub fn receipt(&self) -> &Stokes3Receipt<'a> {
        &self.receipt
    }
    pub fn commit(self) -> Stokes3Outcome<'s, 'a> {
        let previous = std::mem::replace(&mut self.source.current, self.candidate);
        let retired_history = self.source.previous.replace(previous);
        Stokes3Outcome {
            state: self.source,
            retired_history,
            receipt: self.receipt,
        }
    }
}
impl<'a> Stokes3Outcome<'_, 'a> {
    pub fn committed(&self) -> &StokesFrame3<'a> {
        &self.state.current
    }
    pub fn previous(&self) -> &StokesFrame3<'a> {
        self.state
            .previous
            .as_ref()
            .expect("committed complete-step history")
    }
    pub fn receipt(&self) -> &Stokes3Receipt<'a> {
        &self.receipt
    }
    pub fn retired_history(&self) -> Option<&StokesFrame3<'a>> {
        self.retired_history.as_ref()
    }
}

fn admit_timestep(timestep: f64) -> Result<(), Stokes3Error> {
    if !timestep.is_finite() || timestep <= 0.0 || !(1.0 / timestep).is_finite() {
        Err(Stokes3Error::Time)
    } else {
        Ok(())
    }
}
fn admit(values: &[f64], expected: usize) -> Result<(), Stokes3Error> {
    if values.len() != expected {
        return Err(Stokes3Error::Shape {
            expected,
            actual: values.len(),
        });
    }
    for (index, v) in values.iter().enumerate() {
        if !v.is_finite() {
            return Err(Stokes3Error::Nonfinite { index });
        }
    }
    Ok(())
}
fn zeros(len: usize) -> Result<Vec<f64>, Stokes3Error> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(len)
        .map_err(|_| Stokes3Error::Allocation)?;
    result.resize(len, 0.0);
    Ok(result)
}
fn finite(value: f64, stage: Stokes3Stage) -> Result<f64, Stokes3Error> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(Stokes3Error::Arithmetic(stage))
    }
}
fn maximum(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |m, v| m.max(v.abs()))
}

/// Weight before rounding products, so volume can rescue intermediate range loss.
#[derive(Default)]
struct WorkSum(Option<Scaled>);

impl WorkSum {
    fn product(&mut self, factors: &[f64]) {
        debug_assert!(factors.iter().all(|v| v.is_finite()));
        if factors.contains(&0.0) {
            return;
        }
        let product = factors
            .iter()
            .fold(Scaled::ONE, |p, &v| p.mul(Scaled::new(v)));
        self.0 = Scaled::total([self.0, Some(product)]);
    }
    fn round(&self) -> Result<f64, Stokes3Error> {
        self.0.map_or(Ok(0.0), |value| {
            value
                .round()
                .map_err(|_| Stokes3Error::Arithmetic(Stokes3Stage::Work))
        })
    }
}
