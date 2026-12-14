//! Coupled two-stage Radau IIA with original-source nonlinear assessment.
//! Observed residual halving is not an existence, uniqueness or contraction proof.
use super::*;
mod clock;
mod endpoint_divergence;
mod measure;
mod spectral;
pub use endpoint_divergence::RadauEndpointDerivativeDivergence3;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RadauTransport3Stage {
    OneThird,
    Endpoint,
}
impl RadauTransport3Stage {
    fn index(self) -> usize {
        match self {
            Self::OneThird => 0,
            Self::Endpoint => 1,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RadauTransport3Quantity {
    SourceDivergence,
    Momentum,
    Divergence,
    VelocityImaginary,
    PressureImaginary,
    DivergenceInheritance,
    MomentumDrift,
    ResidualWork,
    AbsoluteResidualWork,
    DivergenceWork,
    AbsoluteDivergenceWork,
    PressureWork,
    AbsolutePressureWork,
    ExternalWork,
    AbsoluteExternalWork,
    TemporalLoss,
    WorkBalance,
    Reconstruction,
    DerivativeRounding,
    NativeWork,
    StageTime,
}
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum RadauTransport3Error {
    #[error(transparent)]
    Stokes(#[from] Stokes3Error),
    #[error(transparent)]
    Kernel(#[from] CenteredTransport3Error),
    #[error("Radau limits require finite nonnegative bounds, 1..=12 iterations and CFL in (0,.25]")]
    Limits,
    #[error("Radau stage times must be finite and strictly ordered")]
    Time,
    #[error(
        "exact {stage:?} timestamp error exceeds {limit}; rounded signed discrepancy {reading}"
    )]
    Clock {
        stage: RadauTransport3Stage,
        reading: f64,
        limit: f64,
    },
    #[error("exact clock row refused: {0}")]
    ExactClock(#[from] crate::reference::triple::Error),
    #[error("Radau native arithmetic refused")]
    Arithmetic,
    #[error("Radau preflight needs {required} credits, available {available}")]
    WorkAdmission { required: u64, available: u64 },
    #[error("Radau {stage:?} CFL at iteration {iteration}, face {face}: {reading} exceeds {limit}")]
    Cfl {
        stage: Option<RadauTransport3Stage>,
        iteration: usize,
        face: usize,
        reading: f64,
        limit: f64,
    },
    #[error("Radau iteration {iteration} residual {actual} did not halve {previous}")]
    Noncontraction {
        iteration: usize,
        previous: f64,
        actual: f64,
    },
    #[error("Radau exhausted {iterations} iterations with residual {residual}")]
    Exhausted { iterations: usize, residual: f64 },
    #[error("Radau {stage:?} measured {quantity:?} {actual} exceeds {limit}")]
    Diagnostic {
        stage: Option<RadauTransport3Stage>,
        quantity: RadauTransport3Quantity,
        actual: f64,
        limit: f64,
    },
}
type Error = RadauTransport3Error;
const STAGES: [RadauTransport3Stage; 2] = [
    RadauTransport3Stage::OneThird,
    RadauTransport3Stage::Endpoint,
];
const WEIGHTS: [f64; 2] = [0.75, 0.25];

#[derive(Debug, Clone, Copy)]
pub struct RadauTransport3Times {
    pub source: f64,
    pub one_third: f64,
    pub endpoint: f64,
    /// Rounded readout of stored first-stage time minus t0+dt/3, in seconds.
    pub one_third_rounding: f64,
    /// Rounded readout of stored endpoint minus source minus dt, in seconds.
    pub endpoint_rounding: f64,
    /// Exact nonzero flags remain true when a readout underflows to signed zero.
    pub one_third_rounding_nonzero: bool,
    pub endpoint_rounding_nonzero: bool,
}
#[derive(Debug)]
pub struct RadauTransport3Forcing<'a> {
    one_third: FaceAcceleration3<'a>,
    endpoint: FaceAcceleration3<'a>,
}
impl<'a> RadauTransport3Forcing<'a> {
    pub fn new(one_third: FaceAcceleration3<'a>, endpoint: FaceAcceleration3<'a>) -> Self {
        Self {
            one_third,
            endpoint,
        }
    }
    pub fn at(&self, stage: RadauTransport3Stage) -> &FaceAcceleration3<'a> {
        match stage {
            RadauTransport3Stage::OneThird => &self.one_third,
            RadauTransport3Stage::Endpoint => &self.endpoint,
        }
    }
}
#[derive(Debug, Clone, Copy)]
pub struct RadauTransport3Limits {
    /// Full live numerical workspace; momentum/divergence/imaginary bounds apply to both stages.
    pub endpoint: Stokes3Limits,
    pub max_iterations: usize,
    pub outgoing_cfl: f64,
    pub source_divergence: f64,
    pub divergence_inheritance: f64,
    pub momentum_drift: f64,
    /// Signed and absolute integrated work limits, per density in m⁵/s².
    pub residual_work: f64,
    pub divergence_work: f64,
    pub pressure_work: f64,
    pub external_work: f64,
    pub temporal_loss: f64,
    /// Velocity units m/s, acceleration units m/s², work units m⁵/s².
    pub stage_reconstruction: f64,
    pub derivative_rounding: f64,
    pub native_work: f64,
    pub stage_time_error: f64,
}
impl RadauTransport3Limits {
    fn validate(self) -> Result<(), Error> {
        self.endpoint.validate()?;
        if !(1..=12).contains(&self.max_iterations)
            || !self.outgoing_cfl.is_finite()
            || self.outgoing_cfl <= 0.0
            || self.outgoing_cfl > 0.25
            || ![
                self.source_divergence,
                self.divergence_inheritance,
                self.momentum_drift,
                self.residual_work,
                self.divergence_work,
                self.pressure_work,
                self.external_work,
                self.temporal_loss,
                self.stage_reconstruction,
                self.derivative_rounding,
                self.native_work,
                self.stage_time_error,
            ]
            .into_iter()
            .all(|x| x.is_finite() && x >= 0.0)
        {
            return Err(Error::Limits);
        }
        Ok(())
    }
    fn gate(self, d: &RadauTransport3Diagnostics, converged: bool) -> Result<(), Error> {
        use RadauTransport3Quantity as Q;
        for stage in STAGES {
            let i = stage.index();
            for (q, x, l) in [
                (
                    Q::Divergence,
                    d.maximum_divergence[i],
                    self.endpoint.divergence,
                ),
                (
                    Q::VelocityImaginary,
                    d.velocity_imaginary[i],
                    self.endpoint.velocity_imaginary,
                ),
                (
                    Q::PressureImaginary,
                    d.pressure_imaginary[i],
                    self.endpoint.pressure_imaginary,
                ),
                (
                    Q::DivergenceInheritance,
                    d.divergence_inheritance[i],
                    self.divergence_inheritance,
                ),
                (
                    Q::Reconstruction,
                    d.stage_reconstruction[i],
                    self.stage_reconstruction,
                ),
                (
                    Q::DerivativeRounding,
                    d.derivative_rounding[i],
                    self.derivative_rounding,
                ),
            ] {
                gate(Some(stage), q, x, l)?;
            }
            if converged {
                gate(
                    Some(stage),
                    Q::Momentum,
                    d.maximum_momentum[i],
                    self.endpoint.momentum,
                )?;
            }
        }
        gate(
            None,
            Q::MomentumDrift,
            maximum(&d.momentum_drift),
            self.momentum_drift,
        )?;
        gate(
            None,
            Q::WorkBalance,
            d.work.defect.abs(),
            self.endpoint.work_balance,
        )?;
        if converged {
            for (q, x, l) in [
                (
                    Q::ExternalWork,
                    d.work.external_work.abs(),
                    self.external_work,
                ),
                (
                    Q::AbsoluteExternalWork,
                    d.work.absolute_external_work,
                    self.external_work,
                ),
                (
                    Q::ResidualWork,
                    d.work.residual_work.abs(),
                    self.residual_work,
                ),
                (
                    Q::AbsoluteResidualWork,
                    d.work.absolute_residual_work,
                    self.residual_work,
                ),
                (
                    Q::DivergenceWork,
                    d.work.divergence_work.abs(),
                    self.divergence_work,
                ),
                (
                    Q::AbsoluteDivergenceWork,
                    d.work.absolute_divergence_work,
                    self.divergence_work,
                ),
                (
                    Q::PressureWork,
                    d.work.pressure_work.abs(),
                    self.pressure_work,
                ),
                (
                    Q::AbsolutePressureWork,
                    d.work.absolute_pressure_work,
                    self.pressure_work,
                ),
                (
                    Q::TemporalLoss,
                    d.work.temporal_dissipation,
                    self.temporal_loss,
                ),
                (
                    Q::NativeWork,
                    d.work.absolute_derivative_rounding_work,
                    self.native_work,
                ),
                (
                    Q::NativeWork,
                    d.work.absolute_residual_rounding_work,
                    self.native_work,
                ),
            ] {
                gate(None, q, x, l)?;
            }
            // A small sum must not hide opposing stage work.
            for stage in STAGES {
                let w = d.stage_work[stage.index()];
                for (q, x, l) in [
                    (
                        Q::AbsoluteResidualWork,
                        w.absolute_residual_work,
                        self.residual_work,
                    ),
                    (
                        Q::AbsoluteDivergenceWork,
                        w.absolute_divergence_work,
                        self.divergence_work,
                    ),
                    (
                        Q::AbsolutePressureWork,
                        w.absolute_pressure_work,
                        self.pressure_work,
                    ),
                ] {
                    gate(Some(stage), q, x, l)?;
                }
            }
        }
        Ok(())
    }
}
fn gate(
    stage: Option<RadauTransport3Stage>,
    quantity: RadauTransport3Quantity,
    actual: f64,
    limit: f64,
) -> Result<(), Error> {
    if actual > limit {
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
#[derive(Debug, Clone, Copy, Default)]
pub struct RadauTransport3StageWork {
    pub viscous_loss: f64,
    pub divergence_work: f64,
    pub absolute_divergence_work: f64,
    pub external_work: f64,
    pub absolute_external_work: f64,
    pub residual_work: f64,
    pub absolute_residual_work: f64,
    pub pressure_work: f64,
    pub absolute_pressure_work: f64,
}
#[derive(Debug, Clone, Copy)]
pub struct RadauTransport3Work {
    pub source_energy: f64,
    pub energy: f64,
    pub temporal_dissipation: f64,
    pub viscous_loss: f64,
    pub divergence_work: f64,
    pub absolute_divergence_work: f64,
    pub external_work: f64,
    pub absolute_external_work: f64,
    pub residual_work: f64,
    pub absolute_residual_work: f64,
    pub pressure_work: f64,
    pub absolute_pressure_work: f64,
    pub derivative_rounding_work: f64,
    pub absolute_derivative_rounding_work: f64,
    pub residual_rounding_work: f64,
    pub absolute_residual_rounding_work: f64,
    pub defect: f64,
}
#[derive(Debug)]
pub struct RadauTransport3Diagnostics {
    momentum: [Vec<f64>; 2],
    divergence: [Vec<f64>; 2],
    maximum_momentum: [f64; 2],
    maximum_divergence: [f64; 2],
    mean_velocity: [[f64; 3]; 2],
    pressure_mean: [f64; 2],
    velocity_imaginary: [f64; 2],
    pressure_imaginary: [f64; 2],
    divergence_inheritance: [f64; 2],
    momentum_drift: [f64; 3],
    stage_reconstruction: [f64; 2],
    derivative_rounding: [f64; 2],
    stage_work: [RadauTransport3StageWork; 2],
    work: RadauTransport3Work,
}
impl RadauTransport3Diagnostics {
    pub fn momentum_residual(&self, s: RadauTransport3Stage) -> &[f64] {
        &self.momentum[s.index()]
    }
    pub fn divergence(&self, s: RadauTransport3Stage) -> &[f64] {
        &self.divergence[s.index()]
    }
    pub fn maximum_momentum(&self, s: RadauTransport3Stage) -> f64 {
        self.maximum_momentum[s.index()]
    }
    pub fn maximum_divergence(&self, s: RadauTransport3Stage) -> f64 {
        self.maximum_divergence[s.index()]
    }
    pub fn mean_velocity(&self, s: RadauTransport3Stage) -> [f64; 3] {
        self.mean_velocity[s.index()]
    }
    pub fn pressure_mean(&self, s: RadauTransport3Stage) -> f64 {
        self.pressure_mean[s.index()]
    }
    pub fn velocity_imaginary(&self, s: RadauTransport3Stage) -> f64 {
        self.velocity_imaginary[s.index()]
    }
    pub fn pressure_imaginary(&self, s: RadauTransport3Stage) -> f64 {
        self.pressure_imaginary[s.index()]
    }
    pub fn divergence_inheritance(&self, s: RadauTransport3Stage) -> f64 {
        self.divergence_inheritance[s.index()]
    }
    pub fn stage_reconstruction(&self, s: RadauTransport3Stage) -> f64 {
        self.stage_reconstruction[s.index()]
    }
    pub fn derivative_rounding(&self, s: RadauTransport3Stage) -> f64 {
        self.derivative_rounding[s.index()]
    }
    pub fn momentum_drift(&self) -> [f64; 3] {
        self.momentum_drift
    }
    pub fn stage_work(&self, s: RadauTransport3Stage) -> RadauTransport3StageWork {
        self.stage_work[s.index()]
    }
    pub fn work(&self) -> RadauTransport3Work {
        self.work
    }
    fn residual(&self) -> f64 {
        self.maximum_momentum.into_iter().fold(0.0, f64::max)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RadauTransport3Cost {
    pub worst_case_operations: u64,
    pub minimum_workspace_values: usize,
}
#[derive(Debug, Clone, Copy)]
pub struct RadauTransport3Iteration {
    pub iteration: usize,
    pub residual: [f64; 2],
    pub outgoing_cfl: [f64; 2],
    pub operations: u64,
}
#[derive(Debug)]
pub struct RadauTransport3Intermediate<'a> {
    velocity: FaceVelocity3<'a>,
    pressure: KinematicPressure3<'a>,
    time: f64,
}
impl<'a> RadauTransport3Intermediate<'a> {
    pub fn velocity(&self) -> &FaceVelocity3<'a> {
        &self.velocity
    }
    pub fn pressure(&self) -> &KinematicPressure3<'a> {
        &self.pressure
    }
    pub fn time(&self) -> f64 {
        self.time
    }
}

fn stamp_radau_frames<'a>(
    first_velocity: FaceVelocity3<'a>,
    first_pressure: KinematicPressure3<'a>,
    endpoint_velocity: FaceVelocity3<'a>,
    endpoint_pressure: KinematicPressure3<'a>,
    times: RadauTransport3Times,
    step: u64,
) -> (RadauTransport3Intermediate<'a>, StokesFrame3<'a>) {
    (
        RadauTransport3Intermediate {
            velocity: first_velocity,
            pressure: first_pressure,
            time: times.one_third,
        },
        StokesFrame3 {
            velocity: endpoint_velocity,
            pressure: endpoint_pressure,
            time: times.endpoint,
            step,
        },
    )
}

#[derive(Debug)]
pub struct RadauTransport3Receipt<'a> {
    forcing: RadauTransport3Forcing<'a>,
    times: RadauTransport3Times,
    timestep: f64,
    step: u64,
    limits: RadauTransport3Limits,
    cost: RadauTransport3Cost,
    initial_residual: f64,
    source_cfl: f64,
    iterations: Vec<RadauTransport3Iteration>,
    operations: u64,
    workspace_values: usize,
    one_third: RadauTransport3Intermediate<'a>,
    diagnostics: RadauTransport3Diagnostics,
}
impl<'a> RadauTransport3Receipt<'a> {
    pub fn forcing(&self) -> &RadauTransport3Forcing<'a> {
        &self.forcing
    }
    pub fn times(&self) -> RadauTransport3Times {
        self.times
    }
    pub fn timestep(&self) -> f64 {
        self.timestep
    }
    pub fn step(&self) -> u64 {
        self.step
    }
    pub fn limits(&self) -> RadauTransport3Limits {
        self.limits
    }
    pub fn cost(&self) -> RadauTransport3Cost {
        self.cost
    }
    pub fn initial_residual(&self) -> f64 {
        self.initial_residual
    }
    pub fn source_cfl(&self) -> f64 {
        self.source_cfl
    }
    pub fn iterations(&self) -> &[RadauTransport3Iteration] {
        &self.iterations
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
    pub fn workspace_values(&self) -> usize {
        self.workspace_values
    }
    pub fn one_third(&self) -> &RadauTransport3Intermediate<'a> {
        &self.one_third
    }
    pub fn diagnostics(&self) -> &RadauTransport3Diagnostics {
        &self.diagnostics
    }
}
/// One endpoint install authority; a live stage/receipt borrow prevents commit.
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedRadauTransport3;
/// fn live_stage<'s,'a>(prepared:PreparedRadauTransport3<'s,'a>) {
///     let stage=prepared.receipt().one_third();
///     let _outcome=prepared.commit();
///     let _=stage.pressure();
/// }
/// ```
#[derive(Debug)]
#[must_use = "dropping preserves the complete physical source and history"]
pub struct PreparedRadauTransport3<'s, 'a> {
    source: &'s mut StokesState3<'a>,
    candidate: StokesFrame3<'a>,
    receipt: RadauTransport3Receipt<'a>,
}

struct RadauTransport3ReceiptParts<'a> {
    forcing: RadauTransport3Forcing<'a>,
    times: RadauTransport3Times,
    timestep: f64,
    step: u64,
    limits: RadauTransport3Limits,
    cost: RadauTransport3Cost,
    initial_residual: f64,
    source_cfl: f64,
    iterations: Vec<RadauTransport3Iteration>,
    workspace_values: usize,
    diagnostics: RadauTransport3Diagnostics,
}

fn prepare_converged_fields<'a>(
    velocity: (FaceVelocity3<'a>, FaceVelocity3<'a>),
    pressure: (KinematicPressure3<'a>, KinematicPressure3<'a>),
    parts: RadauTransport3ReceiptParts<'a>,
    start: u64,
    budget: &Stokes3Budget,
) -> (StokesFrame3<'a>, RadauTransport3Receipt<'a>) {
    let (one_third, candidate) = stamp_radau_frames(
        velocity.0,
        pressure.0,
        velocity.1,
        pressure.1,
        parts.times,
        parts.step,
    );
    let receipt = RadauTransport3Receipt {
        forcing: parts.forcing,
        times: parts.times,
        timestep: parts.timestep,
        step: parts.step,
        limits: parts.limits,
        cost: parts.cost,
        initial_residual: parts.initial_residual,
        source_cfl: parts.source_cfl,
        iterations: parts.iterations,
        operations: start - budget.remaining(),
        workspace_values: parts.workspace_values,
        one_third,
        diagnostics: parts.diagnostics,
    };
    (candidate, receipt)
}

#[derive(Debug)]
pub struct RadauTransport3Outcome<'s, 'a> {
    state: &'s StokesState3<'a>,
    retired_history: Option<StokesFrame3<'a>>,
    receipt: RadauTransport3Receipt<'a>,
}
impl<'s, 'a> PreparedRadauTransport3<'s, 'a> {
    pub fn source(&self) -> &StokesFrame3<'a> {
        &self.source.current
    }
    pub fn candidate(&self) -> &StokesFrame3<'a> {
        &self.candidate
    }
    pub fn receipt(&self) -> &RadauTransport3Receipt<'a> {
        &self.receipt
    }
    pub fn commit(self) -> RadauTransport3Outcome<'s, 'a> {
        let previous = std::mem::replace(&mut self.source.current, self.candidate);
        let retired_history = self.source.previous.replace(previous);
        RadauTransport3Outcome {
            state: self.source,
            retired_history,
            receipt: self.receipt,
        }
    }
}
impl<'a> RadauTransport3Outcome<'_, 'a> {
    pub fn committed(&self) -> &StokesFrame3<'a> {
        &self.state.current
    }
    pub fn previous(&self) -> &StokesFrame3<'a> {
        self.state.previous.as_ref().expect("committed history")
    }
    pub fn retired_history(&self) -> Option<&StokesFrame3<'a>> {
        self.retired_history.as_ref()
    }
    pub fn receipt(&self) -> &RadauTransport3Receipt<'a> {
        &self.receipt
    }
}
fn base_workspace(n: usize) -> Result<usize, Stokes3Error> {
    let s = std::mem::size_of::<WorkSum>().div_ceil(std::mem::size_of::<f64>());
    let coefficient = s
        .checked_mul(3)
        .and_then(|v| v.checked_add(12))
        .ok_or(Stokes3Error::StorageOverflow)?
        .max(36);
    n.checked_mul(coefficient)
        .and_then(|v| v.checked_add(4096))
        .ok_or(Stokes3Error::StorageOverflow)
}
fn cfl(
    op: &PeriodicStokes3,
    u: &[f64],
    dt: f64,
    theta: f64,
    iteration: usize,
    stage: Option<RadauTransport3Stage>,
    budget: &mut Stokes3Budget,
) -> Result<f64, Error> {
    centered::flux::check_cfl(op, u, dt, theta, iteration, budget).map_err(|e| match e {
        CenteredTransport3Error::Cfl {
            iteration,
            face,
            limit,
            reading,
        } => Error::Cfl {
            stage,
            iteration,
            face,
            limit,
            reading,
        },
        other => Error::Kernel(other),
    })
}
fn round(v: Option<Scaled>) -> Result<f64, Error> {
    v.map_or(Ok(0.0), |x| x.round().map_err(|_| Error::Arithmetic))
}
fn accumulate(sum: &mut WorkSum, v: Option<Scaled>) {
    sum.0 = Scaled::total([sum.0, v]);
}
fn abs(v: Scaled) -> Scaled {
    if v.is_negative() { v.neg() } else { v }
}

fn product(factors: &[f64]) -> Option<Scaled> {
    if factors.contains(&0.0) {
        None
    } else {
        Some(
            factors
                .iter()
                .fold(Scaled::ONE, |p, &v| p.mul(Scaled::new(v))),
        )
    }
}

impl PeriodicStokes3 {
    pub fn radau_transport_cost(
        &self,
        limits: RadauTransport3Limits,
    ) -> Result<RadauTransport3Cost, Error> {
        limits.validate()?;
        let n = self.grid.cells();
        let line = *self.grid.shape().iter().max().expect("three axes");
        let minimum_workspace_values = base_workspace(n)?
            .checked_add(line.checked_mul(2).ok_or(Stokes3Error::StorageOverflow)?)
            .ok_or(Stokes3Error::StorageOverflow)?;
        let n = u64::try_from(n).map_err(|_| Stokes3Error::StorageOverflow)?;
        let s = self
            .grid
            .shape()
            .into_iter()
            .try_fold(0_u64, |s, a| s.checked_add(n / a as u64))
            .ok_or(Stokes3Error::StorageOverflow)?;
        let per = n
            .checked_mul(55)
            .and_then(|v| s.checked_mul(14).and_then(|s| v.checked_add(s)))
            .ok_or(Stokes3Error::StorageOverflow)?;
        let worst_case_operations = per
            .checked_mul(limits.max_iterations as u64)
            .and_then(|v| n.checked_mul(11).and_then(|n| v.checked_add(n)))
            .ok_or(Stokes3Error::StorageOverflow)?;
        Ok(RadauTransport3Cost {
            worst_case_operations,
            minimum_workspace_values,
        })
    }
    /// Independent two-stage assessment. Neither inner RHS nor energy closure grants acceptance.
    pub fn measure_radau_transport(
        &self,
        source: &FaceVelocity3<'_>,
        stages: [(&FaceVelocity3<'_>, &KinematicPressure3<'_>); 2],
        forcing: &RadauTransport3Forcing<'_>,
        dt: f64,
        budget: &mut Stokes3Budget,
    ) -> Result<RadauTransport3Diagnostics, Error> {
        self.owner(source.operator)?;
        for (i, (u, p)) in stages.iter().enumerate() {
            self.owner(u.operator)?;
            self.owner(p.operator)?;
            self.owner(forcing.at(STAGES[i]).operator)?;
        }
        admit_timestep(dt)?;
        measure::assess(self, source, stages, forcing, dt, budget)
    }
}
impl<'a> StokesState3<'a> {
    /// Times of distinct physical supplied forces; both timestamp errors are reported.
    pub fn radau_stage_times(&self, dt: f64) -> Result<RadauTransport3Times, Error> {
        clock::times(self.current.time, dt).map(|(times, _)| times)
    }
    /// Observed Picard halving is not a proof of contraction, existence or uniqueness.
    pub fn prepare_radau_transport(
        &mut self,
        forcing: RadauTransport3Forcing<'a>,
        dt: f64,
        limits: RadauTransport3Limits,
        budget: &mut Stokes3Budget,
    ) -> Result<PreparedRadauTransport3<'_, 'a>, Error> {
        limits.validate()?;
        let times = clock::admitted_times(self.current.time, dt, &limits)?;
        let step = self.current.step.checked_add(1).ok_or(Stokes3Error::Time)?;
        let op = self.current.velocity.operator;
        for stage in STAGES {
            op.owner(forcing.at(stage).operator)?;
        }
        budget.charge(0)?;
        let cost = op.radau_transport_cost(limits)?;
        if cost.minimum_workspace_values > limits.endpoint.workspace_values {
            return Err(Stokes3Error::Storage {
                requested: cost.minimum_workspace_values,
                limit: limits.endpoint.workspace_values,
            }
            .into());
        }
        if budget.remaining() < cost.worst_case_operations {
            return Err(Error::WorkAdmission {
                required: cost.worst_case_operations,
                available: budget.remaining(),
            });
        }
        let start = budget.remaining();
        let source_cfl = cfl(
            op,
            self.current.velocity.as_slice(),
            dt,
            limits.outgoing_cfl,
            0,
            None,
            budget,
        )?;
        let baseline = op.measure_radau_transport(
            &self.current.velocity,
            [
                (&self.current.velocity, &self.current.pressure),
                (&self.current.velocity, &self.current.pressure),
            ],
            &forcing,
            dt,
            budget,
        )?;
        gate(
            None,
            RadauTransport3Quantity::SourceDivergence,
            baseline.maximum_divergence[0],
            limits.source_divergence,
        )?;
        let initial_residual = baseline.residual();
        let mut previous = initial_residual;
        drop(baseline);
        let mut iterations = Vec::new();
        iterations
            .try_reserve_exact(limits.max_iterations)
            .map_err(|_| Stokes3Error::Allocation)?;
        let mut iterate: Option<[FaceVelocity3<'a>; 2]> = None;
        let mut workspace_values = cost.minimum_workspace_values;
        for iteration in 1..=limits.max_iterations {
            let before = budget.remaining();
            let u = iterate
                .as_ref()
                .map(|v| [v[0].as_slice(), v[1].as_slice()])
                .unwrap_or([self.current.velocity.as_slice(); 2]);
            let e1 =
                centered::flux::effective_force(op, u[0], forcing.one_third.as_slice(), budget)?;
            let e2 =
                centered::flux::effective_force(op, u[1], forcing.endpoint.as_slice(), budget)?;
            let solved = spectral::solve(
                op,
                self.current.velocity.as_slice(),
                [&e1, &e2],
                dt,
                limits.endpoint.workspace_values,
                budget,
            )?;
            drop(e1);
            drop(e2);
            drop(iterate.take());
            workspace_values = workspace_values.max(solved.workspace_values);
            let [a, b] = solved.velocity;
            let [pa, pb] = solved.pressure;
            let y1 = op.velocity(a)?;
            let y2 = op.velocity(b)?;
            let p1 = op.pressure(pa)?;
            let p2 = op.pressure(pb)?;
            let outgoing_cfl = [
                cfl(
                    op,
                    y1.as_slice(),
                    dt,
                    limits.outgoing_cfl,
                    iteration,
                    Some(STAGES[0]),
                    budget,
                )?,
                cfl(
                    op,
                    y2.as_slice(),
                    dt,
                    limits.outgoing_cfl,
                    iteration,
                    Some(STAGES[1]),
                    budget,
                )?,
            ];
            let mut diagnostics = op.measure_radau_transport(
                &self.current.velocity,
                [(&y1, &p1), (&y2, &p2)],
                &forcing,
                dt,
                budget,
            )?;
            diagnostics.velocity_imaginary = solved.velocity_imaginary;
            diagnostics.pressure_imaginary = solved.pressure_imaginary;
            let residual = diagnostics.residual();
            let converged = residual <= limits.endpoint.momentum;
            limits.gate(&diagnostics, converged)?;
            iterations.push(RadauTransport3Iteration {
                iteration,
                residual: diagnostics.maximum_momentum,
                outgoing_cfl,
                operations: before - budget.remaining(),
            });
            if converged {
                let (candidate, receipt) = prepare_converged_fields(
                    (y1, y2),
                    (p1, p2),
                    RadauTransport3ReceiptParts {
                        forcing,
                        times,
                        timestep: dt,
                        step,
                        limits,
                        cost,
                        initial_residual,
                        source_cfl,
                        iterations,
                        workspace_values,
                        diagnostics,
                    },
                    start,
                    budget,
                );
                return Ok(PreparedRadauTransport3 {
                    source: self,
                    candidate,
                    receipt,
                });
            }
            if residual > 0.5 * previous {
                return Err(Error::Noncontraction {
                    iteration,
                    previous,
                    actual: residual,
                });
            }
            previous = residual;
            iterate = Some([y1, y2]);
        }
        Err(Error::Exhausted {
            iterations: limits.max_iterations,
            residual: previous,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn radau_native_stage_rhs_may_refuse_a_representable_constant_endpoint() {
        let op = PeriodicStokes3::new(
            Grid3::new(
                [3; 3],
                [3.0; 3],
                super::super::super::GridLimits {
                    cells: 27,
                    faces: 81,
                },
            )
            .unwrap(),
            0.25,
        )
        .unwrap();
        let source = zeros(81).unwrap();
        let force = vec![1.0e308; 81];
        let mut budget = Stokes3Budget::new(100000);
        // Formal constant stage2=dt*f is finite; construction of 2dt*f is
        // conservatively refused. This does not assert finite endpoint energy.
        assert!(matches!(
            spectral::solve(&op, &source, [&force, &force], 1.0, 100000, &mut budget),
            Err(Error::Arithmetic)
        ));
        assert!(budget.remaining() < 100000);
    }

    #[test]
    fn radau_kernel_cancellation_after_real_work_retains_debits() {
        let op = PeriodicStokes3::new(
            Grid3::new(
                [3; 3],
                [3.0; 3],
                super::super::super::GridLimits {
                    cells: 27,
                    faces: 81,
                },
            )
            .unwrap(),
            0.25,
        )
        .unwrap();
        let n = op.grid.cells();
        let u = op.velocity(zeros(3 * n).unwrap()).unwrap();
        let p = op.pressure(zeros(n).unwrap()).unwrap();
        let f = RadauTransport3Forcing::new(
            op.force(zeros(3 * n).unwrap()).unwrap(),
            op.force(zeros(3 * n).unwrap()).unwrap(),
        );
        let token = Stokes3Cancellation::default();
        let mut budget = Stokes3Budget::with_cancellation(100000, token.clone());
        cfl(&op, u.as_slice(), 0.125, 0.25, 0, None, &mut budget).unwrap();
        op.measure_radau_transport(&u, [(&u, &p), (&u, &p)], &f, 0.125, &mut budget)
            .unwrap();
        let after = budget.remaining();
        assert_eq!(100000 - after, 11 * n as u64);
        token.cancel();
        assert!(matches!(
            spectral::solve(
                &op,
                u.as_slice(),
                [f.one_third.as_slice(), f.endpoint.as_slice()],
                0.125,
                100000,
                &mut budget
            ),
            Err(Error::Stokes(Stokes3Error::Cancelled))
        ));
        assert!(
            op.measure_radau_transport(&u, [(&u, &p), (&u, &p)], &f, 0.125, &mut budget)
                .is_err()
        );
        assert_eq!(budget.remaining(), after);
    }
}
