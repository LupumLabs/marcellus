//! Coupled transient Stokes flow: periodic X/Z and stationary no-slip Y walls.
//! Physical stage pressures are solved with velocity, rather than inferred
//! from a split projection. Native acceptance is measured, not a proof of error.
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use super::{Axis3, GridLimits, clock};
use crate::scaled::Scaled;

mod advection_layout;
mod band;
mod geometry;
mod layout;
mod measure;
mod spectral;
mod step;
mod temporal;
mod transport;

pub use advection_layout::ChannelSide3;
use layout::{ChannelLayout3, WallCoefficient3};
pub use transport::{
    AccuracyRowBudget3, ChannelTransportCost3, ChannelTransportDiagnostics3,
    ChannelTransportError3, ChannelTransportIteration3, ChannelTransportLimits3,
    ChannelTransportOutcome3, ChannelTransportQuantity3, ChannelTransportReceipt3,
    ChannelTransportRefinement3, ChannelTransportStageDiagnostics3, ChannelTransportStageWork3,
    ChannelTransportWork3, CompleteStageMomentumSquares3, PreparedChannelTransport3,
    StageMomentumSquares3, StageMomentumSquares3Error, StageMomentumSquares3Outcome,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelMethod3 {
    BackwardEuler,
    RadauIIA,
}
impl ChannelMethod3 {
    fn stages(self) -> usize {
        self.descriptor().stages()
    }
    fn scale(self) -> f64 {
        f64::from(self.descriptor().scale())
    }
    fn weight(self, stage: usize) -> f64 {
        match self {
            Self::BackwardEuler => 1.0,
            Self::RadauIIA => {
                let descriptor = self.descriptor();
                f64::from(descriptor.weight(stage)) / f64::from(descriptor.weight_denominator())
            }
        }
    }
    fn temporal(self, row: usize, col: usize) -> f64 {
        match self {
            Self::BackwardEuler => 1.0,
            Self::RadauIIA => f64::from(self.descriptor().coefficient(row, col)),
        }
    }
    fn source(self, stage: usize) -> f64 {
        match self {
            Self::BackwardEuler => 1.0,
            Self::RadauIIA => f64::from(self.descriptor().source(stage)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelQuantity3 {
    SourceDivergence,
    Momentum,
    Divergence,
    VelocityImaginary,
    PressureImaginary,
    Gauge,
    ResidualWork,
    PressureWork,
    ExternalWork,
    TemporalLoss,
    ViscousLoss,
    WallMomentum,
    MomentumBalance,
    WorkBalance,
    Reconstruction,
    DerivativeRounding,
}

#[derive(Debug, thiserror::Error)]
pub enum ChannelError3 {
    #[error("invalid channel dimensions or overflowing compact counts")]
    Dimensions,
    #[error("channel {kind} count {requested} exceeds limit {limit}")]
    Count {
        kind: &'static str,
        requested: usize,
        limit: usize,
    },
    #[error("unrepresentable positive channel geometry on {0:?}")]
    Geometry(Axis3),
    #[error("unrepresentable channel volume or positive viscosity")]
    Viscosity,
    #[error("channel field has {actual} words, expected {expected}")]
    Length { expected: usize, actual: usize },
    #[error("nonfinite channel field word {0}")]
    Nonfinite(usize),
    #[error("physical pressure must have cell-zero gauge")]
    Gauge,
    #[error("channel field belongs to a different operator")]
    Owner,
    #[error("channel limits must be finite and nonnegative")]
    Limits,
    #[error("invalid timestep, source time, stage ordering or step counter")]
    Time,
    #[error("exact clock error at stage {stage} exceeds {limit}; rounded readout {reading}")]
    Clock {
        stage: usize,
        reading: f64,
        limit: f64,
    },
    #[error("exact clock row refused: {0}")]
    ExactClock(#[from] crate::reference::triple::Error),
    #[error("channel native arithmetic refused during {0}")]
    Arithmetic(&'static str),
    #[error("channel allocation refused")]
    Allocation,
    #[error("channel storage/work count overflow")]
    StorageOverflow,
    #[error("channel workspace needs {requested} values, limit {limit}")]
    Storage { requested: usize, limit: usize },
    #[error("channel preflight needs {required} credits, available {available}")]
    WorkAdmission { required: u64, available: u64 },
    #[error("channel work budget exhausted")]
    Work,
    #[error("channel preparation cancelled")]
    Cancelled,
    #[error("singular/nonfinite channel band pivot at row {row}")]
    Pivot { row: usize },
    #[error("channel stage {stage:?} measured {quantity:?}={actual}, limit {limit}")]
    Diagnostic {
        stage: Option<usize>,
        quantity: ChannelQuantity3,
        actual: f64,
        limit: f64,
    },
}
type Error = ChannelError3;

/// Constant positive-viscosity operator with its own compact channel geometry.
#[derive(Debug)]
pub struct ChannelStokes3 {
    layout: ChannelLayout3,
    lengths: [f64; 3],
    spacing: [f64; 3],
    inverse: [f64; 3],
    rates: [f64; 3],
    volume: f64,
    viscosity: f64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChannelFaceInfo3 {
    pub axis: Axis3,
    pub tail: usize,
    pub head: usize,
}

#[derive(Debug)]
pub struct ChannelVelocity3<'a> {
    operator: &'a ChannelStokes3,
    values: Vec<f64>,
}
#[derive(Debug)]
pub struct ChannelAcceleration3<'a> {
    operator: &'a ChannelStokes3,
    values: Vec<f64>,
}
/// Kinematic physical pressure (m²/s²), gauged at cell zero.
#[derive(Debug)]
pub struct ChannelPressure3<'a> {
    operator: &'a ChannelStokes3,
    values: Vec<f64>,
}
impl ChannelVelocity3<'_> {
    pub fn values(&self) -> &[f64] {
        &self.values
    }
}
impl ChannelAcceleration3<'_> {
    pub fn values(&self) -> &[f64] {
        &self.values
    }
}
impl ChannelPressure3<'_> {
    pub fn values(&self) -> &[f64] {
        &self.values
    }
}

#[derive(Debug)]
pub enum ChannelForcing3<'a> {
    BackwardEuler(ChannelAcceleration3<'a>),
    RadauIIA {
        one_third: ChannelAcceleration3<'a>,
        endpoint: ChannelAcceleration3<'a>,
    },
}
impl<'a> ChannelForcing3<'a> {
    pub fn method(&self) -> ChannelMethod3 {
        match self {
            Self::BackwardEuler(_) => ChannelMethod3::BackwardEuler,
            Self::RadauIIA { .. } => ChannelMethod3::RadauIIA,
        }
    }
    pub fn at(&self, stage: usize) -> Option<&ChannelAcceleration3<'a>> {
        match (self, stage) {
            (Self::BackwardEuler(f), 0) => Some(f),
            (Self::RadauIIA { one_third, .. }, 0) => Some(one_third),
            (Self::RadauIIA { endpoint, .. }, 1) => Some(endpoint),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ChannelTimes3 {
    pub source: f64,
    /// BE uses entry zero; Radau uses one-third then endpoint.
    pub stages: [f64; 2],
    pub rounding: [f64; 2],
    pub rounding_nonzero: [bool; 2],
    pub method: ChannelMethod3,
}

#[derive(Debug, Clone, Copy)]
pub struct ChannelLimits3 {
    /// Live numerical values, in binary64-equivalent slots; plan tables and
    /// previously retained state/input storage are separate.
    pub workspace_values: usize,
    pub source_divergence: f64,
    pub momentum: f64,
    pub divergence: f64,
    pub velocity_imaginary: f64,
    pub pressure_imaginary: f64,
    pub clock_error: f64,
    pub residual_work: f64,
    pub pressure_work: f64,
    pub external_work: f64,
    pub temporal_loss: f64,
    pub viscous_loss: f64,
    pub wall_momentum: f64,
    pub momentum_balance: f64,
    pub work_balance: f64,
    /// Velocity reconstruction and acceleration evaluation discrepancies.
    pub reconstruction: f64,
    pub derivative_rounding: f64,
}
impl ChannelLimits3 {
    fn validate(self) -> Result<(), Error> {
        if ![
            self.source_divergence,
            self.momentum,
            self.divergence,
            self.velocity_imaginary,
            self.pressure_imaginary,
            self.clock_error,
            self.residual_work,
            self.pressure_work,
            self.external_work,
            self.temporal_loss,
            self.viscous_loss,
            self.wall_momentum,
            self.momentum_balance,
            self.work_balance,
            self.reconstruction,
            self.derivative_rounding,
        ]
        .into_iter()
        .all(|x| x.is_finite() && x >= 0.0)
        {
            return Err(Error::Limits);
        }
        Ok(())
    }
}

/// Cancellation is polled at FFT lines, physical rows and bounded band work.
#[derive(Debug, Clone, Default)]
pub struct ChannelCancellation3(Arc<AtomicBool>);
impl ChannelCancellation3 {
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }
    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}
/// Credits count physical rows/FFT lines and individual band arithmetic or
/// pivot inspection entries. Allocation and FFT planning are outside this count.
#[derive(Debug)]
pub struct ChannelBudget3 {
    remaining: u64,
    cancellation: Option<ChannelCancellation3>,
}
impl ChannelBudget3 {
    pub fn new(operations: u64) -> Self {
        Self {
            remaining: operations,
            cancellation: None,
        }
    }
    pub fn with_cancellation(operations: u64, cancellation: ChannelCancellation3) -> Self {
        Self {
            remaining: operations,
            cancellation: Some(cancellation),
        }
    }
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
    fn charge(&mut self, count: usize) -> Result<(), Error> {
        if self
            .cancellation
            .as_ref()
            .is_some_and(ChannelCancellation3::is_cancelled)
        {
            return Err(Error::Cancelled);
        }
        let count = u64::try_from(count).map_err(|_| Error::StorageOverflow)?;
        if count > self.remaining {
            return Err(Error::Work);
        }
        self.remaining -= count;
        Ok(())
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ChannelCost3 {
    pub worst_case_operations: u64,
    pub minimum_workspace_values: usize,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct ChannelStageWork3 {
    /// Interior and wall loss rates, m⁵/s³ per density.
    pub interior_dissipation: f64,
    pub wall_dissipation: f64,
    /// Operator momentum transfer rates on the represented fluid faces.
    /// These component Laplacian transfers are not general Cauchy traction.
    pub wall_momentum: [[f64; 3]; 2],
    pub pressure_momentum: [f64; 3],
    pub external_momentum: [f64; 3],
    pub residual_momentum: [f64; 3],
    pub external_work: f64,
    pub absolute_external_work: f64,
    pub residual_work: f64,
    pub absolute_residual_work: f64,
    pub pressure_work: f64,
    pub absolute_pressure_work: f64,
}
#[derive(Debug, Clone, Copy, Default)]
pub struct ChannelWork3 {
    pub old_energy: f64,
    pub energy: f64,
    pub temporal_loss: f64,
    pub interior_loss: f64,
    pub wall_loss: f64,
    pub external_work: f64,
    pub absolute_external_work: f64,
    pub residual_work: f64,
    pub absolute_residual_work: f64,
    pub pressure_work: f64,
    pub absolute_pressure_work: f64,
    /// E-Eold+temporal+interior+wall-external-residual-pressure.
    pub defect: f64,
    pub momentum_defect: [f64; 3],
}
#[derive(Debug)]
pub struct ChannelStageDiagnostics3 {
    momentum: Vec<f64>,
    divergence: Vec<f64>,
    pub velocity_imaginary: f64,
    pub pressure_imaginary: f64,
    pub pressure_gauge: f64,
    pub work: ChannelStageWork3,
    pub reconstruction: f64,
    pub derivative_rounding: f64,
}
impl ChannelStageDiagnostics3 {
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
}
#[derive(Debug)]
pub struct ChannelDiagnostics3 {
    stages: Vec<ChannelStageDiagnostics3>,
    pub source_divergence: f64,
    pub work: ChannelWork3,
}
impl ChannelDiagnostics3 {
    pub fn stages(&self) -> &[ChannelStageDiagnostics3] {
        &self.stages
    }
}

#[derive(Debug)]
pub struct ChannelPair3<'a> {
    velocity: ChannelVelocity3<'a>,
    pressure: ChannelPressure3<'a>,
    time: f64,
}
impl<'a> ChannelPair3<'a> {
    pub fn velocity(&self) -> &ChannelVelocity3<'a> {
        &self.velocity
    }
    pub fn pressure(&self) -> &ChannelPressure3<'a> {
        &self.pressure
    }
    pub fn time(&self) -> f64 {
        self.time
    }
}
#[derive(Debug)]
pub struct ChannelFrame3<'a> {
    pair: ChannelPair3<'a>,
    step: u64,
}
impl<'a> ChannelFrame3<'a> {
    pub fn velocity(&self) -> &ChannelVelocity3<'a> {
        &self.pair.velocity
    }
    pub fn pressure(&self) -> &ChannelPressure3<'a> {
        &self.pair.pressure
    }
    pub fn time(&self) -> f64 {
        self.pair.time
    }
    pub fn step(&self) -> u64 {
        self.step
    }
}
#[derive(Debug)]
pub struct ChannelState3<'a> {
    current: ChannelFrame3<'a>,
    previous: Option<ChannelFrame3<'a>>,
}
impl<'a> ChannelState3<'a> {
    pub fn current(&self) -> &ChannelFrame3<'a> {
        &self.current
    }
    pub fn previous(&self) -> Option<&ChannelFrame3<'a>> {
        self.previous.as_ref()
    }
}
#[derive(Debug)]
pub struct ChannelReceipt3<'a> {
    forcing: ChannelForcing3<'a>,
    intermediate: Option<ChannelPair3<'a>>,
    timestep: f64,
    times: ChannelTimes3,
    limits: ChannelLimits3,
    diagnostics: ChannelDiagnostics3,
    operations: u64,
    workspace_values: usize,
}
impl<'a> ChannelReceipt3<'a> {
    pub fn forcing(&self) -> &ChannelForcing3<'a> {
        &self.forcing
    }
    pub fn intermediate(&self) -> Option<&ChannelPair3<'a>> {
        self.intermediate.as_ref()
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }
    pub fn times(&self) -> ChannelTimes3 {
        self.times
    }
    pub fn limits(&self) -> ChannelLimits3 {
        self.limits
    }
    pub fn diagnostics(&self) -> &ChannelDiagnostics3 {
        &self.diagnostics
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
    pub fn workspace_values(&self) -> usize {
        self.workspace_values
    }
}
#[derive(Debug)]
pub struct PreparedChannel3<'s, 'a> {
    state: &'s mut ChannelState3<'a>,
    candidate: ChannelFrame3<'a>,
    receipt: ChannelReceipt3<'a>,
}
impl<'a> PreparedChannel3<'_, 'a> {
    pub fn candidate(&self) -> &ChannelFrame3<'a> {
        &self.candidate
    }
    pub fn receipt(&self) -> &ChannelReceipt3<'a> {
        &self.receipt
    }
    pub fn commit(self) -> ChannelOutcome3<'a> {
        let old = std::mem::replace(&mut self.state.current, self.candidate);
        let retired = self.state.previous.replace(old);
        ChannelOutcome3 {
            receipt: self.receipt,
            retired,
        }
    }
}
#[derive(Debug)]
pub struct ChannelOutcome3<'a> {
    pub receipt: ChannelReceipt3<'a>,
    pub retired: Option<ChannelFrame3<'a>>,
}

fn maximum(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |a, x| a.max(x.abs()))
}
fn finite(value: f64, context: &'static str) -> Result<f64, Error> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(Error::Arithmetic(context))
    }
}
fn rounded(value: Option<Scaled>, context: &'static str) -> Result<f64, Error> {
    value.map_or(Ok(0.0), |v| {
        v.round().map_err(|_| Error::Arithmetic(context))
    })
}
fn product(values: &[f64]) -> Option<Scaled> {
    if values.contains(&0.0) {
        None
    } else {
        Some(
            values
                .iter()
                .fold(Scaled::ONE, |p, &x| p.mul(Scaled::new(x))),
        )
    }
}
#[derive(Clone, Copy, Default)]
struct Sum(Option<Scaled>);
impl Sum {
    fn add(&mut self, value: Option<Scaled>) {
        self.0 = Scaled::total([self.0, value]);
    }
    fn read(self) -> Result<f64, Error> {
        rounded(self.0, "measurement sum")
    }
}
fn absolute(value: Option<Scaled>) -> Option<Scaled> {
    value.map(|v| if v.is_negative() { v.neg() } else { v })
}
fn gate(
    stage: Option<usize>,
    quantity: ChannelQuantity3,
    actual: f64,
    limit: f64,
) -> Result<(), Error> {
    if !actual.is_finite() || actual.abs() > limit {
        Err(Error::Diagnostic {
            stage,
            quantity,
            actual,
            limit,
        })
    } else {
        Ok(())
    }
}
fn storage(requested: usize, limit: usize) -> Result<usize, Error> {
    if requested > limit {
        Err(Error::Storage { requested, limit })
    } else {
        Ok(requested)
    }
}
fn zeros(len: usize) -> Result<Vec<f64>, Error> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| Error::Allocation)?;
    values.resize(len, 0.0);
    Ok(values)
}
fn timestep(dt: f64) -> Result<(), Error> {
    if !dt.is_finite() || dt <= 0.0 || !(1.0 / dt).is_finite() {
        Err(Error::Time)
    } else {
        Ok(())
    }
}
fn clock_error(error: clock::ClockError) -> Error {
    match error {
        clock::ClockError::Arithmetic => Error::Arithmetic("exact clock readout"),
        clock::ClockError::Exact(e) => Error::ExactClock(e),
    }
}
