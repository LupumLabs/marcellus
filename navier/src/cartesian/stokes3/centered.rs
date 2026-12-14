//! Conservative centered endpoint transport with observed Picard convergence.
//! Internal effective accelerations are construction scratch, never external work.
//! Residual halving is a measured guard, not a proved contraction, existence or
//! uniqueness guarantee. Native diagnostics are measurements, not certified bounds.
use super::*;
mod enstrophy;
pub(super) mod flux;
mod measure;

pub use enstrophy::CenteredEnstrophy3;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CenteredTransport3Stage {
    Average,
    Force,
    Assessment,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CenteredTransport3Quantity {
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
    TemporalLoss,
    WorkBalance,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CenteredTransport3Error {
    #[error(transparent)]
    Stokes(#[from] Stokes3Error),
    #[error(
        "centered limits require finite nonnegative bounds, 1..=12 iterations and outgoing CFL in (0,0.25]"
    )]
    Limits,
    #[error("centered arithmetic refused during {0:?}")]
    Arithmetic(CenteredTransport3Stage),
    #[error("centered preflight needs {required} work credits, available {available}")]
    WorkAdmission { required: u64, available: u64 },
    #[error(
        "centered exact CFL exceeds {limit} at iteration {iteration}, face {face}; rounded reading {reading}"
    )]
    Cfl {
        iteration: usize,
        face: usize,
        limit: f64,
        reading: f64,
    },
    #[error("centered exact CFL row refused: {0}")]
    ExactCfl(#[from] crate::reference::triple::Error),
    #[error(
        "centered iteration {iteration} residual {actual} did not halve previous residual {previous}"
    )]
    Noncontraction {
        iteration: usize,
        previous: f64,
        actual: f64,
    },
    #[error("centered iteration limit {iterations} exhausted with residual {residual}")]
    Exhausted { iterations: usize, residual: f64 },
    #[error("centered measured {quantity:?} {actual} exceeds {limit}")]
    Diagnostic {
        quantity: CenteredTransport3Quantity,
        actual: f64,
        limit: f64,
    },
}
type Error = CenteredTransport3Error;

/// `endpoint.workspace_values` bounds all live numerical construction buffers.
#[derive(Debug, Clone, Copy)]
pub struct CenteredTransport3Limits {
    pub endpoint: Stokes3Limits,
    pub max_iterations: usize,
    /// Exact stored-word resolution/iteration guard, not an implicit stability theorem.
    pub outgoing_cfl: f64,
    pub source_divergence: f64,
    pub divergence_inheritance: f64,
    pub momentum_drift: f64,
    /// Signed and absolute work bounds, per density in m⁵/s².
    pub residual_work: f64,
    pub divergence_work: f64,
    pub pressure_work: f64,
    pub temporal_loss: f64,
}
impl CenteredTransport3Limits {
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
                self.temporal_loss,
            ]
            .into_iter()
            .all(|v| v.is_finite() && v >= 0.0)
        {
            return Err(Error::Limits);
        }
        Ok(())
    }
    fn gate(self, d: &CenteredTransport3Diagnostics, converged: bool) -> Result<(), Error> {
        use CenteredTransport3Quantity as Q;
        for (q, x, limit) in [
            (
                Q::Divergence,
                d.maximum_divergence,
                self.endpoint.divergence,
            ),
            (
                Q::VelocityImaginary,
                d.velocity_imaginary,
                self.endpoint.velocity_imaginary,
            ),
            (
                Q::PressureImaginary,
                d.pressure_imaginary,
                self.endpoint.pressure_imaginary,
            ),
            (
                Q::DivergenceInheritance,
                d.divergence_inheritance,
                self.divergence_inheritance,
            ),
            (
                Q::MomentumDrift,
                maximum(&d.momentum_drift),
                self.momentum_drift,
            ),
            (
                Q::WorkBalance,
                d.work.defect.abs(),
                self.endpoint.work_balance,
            ),
        ] {
            gate(q, x, limit)?;
        }
        if converged {
            for (q, x, limit) in [
                (Q::Momentum, d.maximum_momentum, self.endpoint.momentum),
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
            ] {
                gate(q, x, limit)?;
            }
        }
        Ok(())
    }
}
fn gate(quantity: CenteredTransport3Quantity, actual: f64, limit: f64) -> Result<(), Error> {
    if actual > limit {
        Err(Error::Diagnostic {
            quantity,
            actual,
            limit,
        })
    } else {
        Ok(())
    }
}

#[derive(Debug, Clone, Copy)]
pub struct CenteredTransport3Work {
    pub source_energy: f64,
    pub energy: f64,
    pub temporal_dissipation: f64,
    /// V sum rates_beta*(forward jump)², in m⁵/s³.
    pub viscous_dissipation: f64,
    pub divergence_work: f64,
    pub absolute_divergence_work: f64,
    pub external_work: f64,
    pub residual_work: f64,
    pub absolute_residual_work: f64,
    pub pressure_work: f64,
    pub absolute_pressure_work: f64,
    pub defect: f64,
}
#[derive(Debug)]
pub struct CenteredTransport3Diagnostics {
    momentum: Vec<f64>,
    divergence: Vec<f64>,
    maximum_momentum: f64,
    maximum_divergence: f64,
    mean_velocity: [f64; 3],
    pressure_mean: f64,
    velocity_imaginary: f64,
    pressure_imaginary: f64,
    divergence_inheritance: f64,
    momentum_drift: [f64; 3],
    work: CenteredTransport3Work,
}
impl CenteredTransport3Diagnostics {
    pub fn momentum_residual(&self) -> &[f64] {
        &self.momentum
    }
    pub fn divergence(&self) -> &[f64] {
        &self.divergence
    }
    pub fn maximum_momentum(&self) -> f64 {
        self.maximum_momentum
    }
    pub fn maximum_divergence(&self) -> f64 {
        self.maximum_divergence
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
    pub fn divergence_inheritance(&self) -> f64 {
        self.divergence_inheritance
    }
    pub fn momentum_drift(&self) -> [f64; 3] {
        self.momentum_drift
    }
    pub fn work(&self) -> CenteredTransport3Work {
        self.work
    }
}

/// Worst-case debits are admitted before numerical allocation, not spent upfront.
/// The actual FFT scratch reservation is additionally admitted by the solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CenteredTransport3Cost {
    pub worst_case_operations: u64,
    pub minimum_workspace_values: usize,
}
#[derive(Debug, Clone, Copy)]
pub struct CenteredTransport3Iteration {
    pub iteration: usize,
    pub residual: f64,
    pub outgoing_cfl: f64,
    pub operations: u64,
}
#[derive(Debug)]
pub struct CenteredTransport3Receipt<'a> {
    external: FaceAcceleration3<'a>,
    timestep: f64,
    source_time: f64,
    endpoint_time: f64,
    step: u64,
    limits: CenteredTransport3Limits,
    cost: CenteredTransport3Cost,
    initial_residual: f64,
    source_cfl: f64,
    iterations: Vec<CenteredTransport3Iteration>,
    operations: u64,
    workspace_values: usize,
    diagnostics: CenteredTransport3Diagnostics,
}
impl<'a> CenteredTransport3Receipt<'a> {
    pub fn external_force(&self) -> &FaceAcceleration3<'a> {
        &self.external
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
    pub fn limits(&self) -> CenteredTransport3Limits {
        self.limits
    }
    pub fn cost(&self) -> CenteredTransport3Cost {
        self.cost
    }
    pub fn initial_residual(&self) -> f64 {
        self.initial_residual
    }
    pub fn source_cfl(&self) -> f64 {
        self.source_cfl
    }
    pub fn iterations(&self) -> &[CenteredTransport3Iteration] {
        &self.iterations
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
    pub fn workspace_values(&self) -> usize {
        self.workspace_values
    }
    pub fn diagnostics(&self) -> &CenteredTransport3Diagnostics {
        &self.diagnostics
    }
}

/// One final install authority; no nonlinear iterate is installed.
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedCenteredTransport3;
/// fn stale<'s,'a>(prepared:PreparedCenteredTransport3<'s,'a>){
///     let diagnostics=prepared.receipt().diagnostics();
///     let _outcome=prepared.commit();
///     let _=diagnostics.momentum_residual();
/// }
/// ```
#[derive(Debug)]
#[must_use = "dropping preserves the complete physical source and history"]
pub struct PreparedCenteredTransport3<'s, 'a> {
    source: &'s mut StokesState3<'a>,
    candidate: StokesFrame3<'a>,
    receipt: CenteredTransport3Receipt<'a>,
}
#[derive(Debug)]
pub struct CenteredTransport3Outcome<'s, 'a> {
    state: &'s StokesState3<'a>,
    retired_history: Option<StokesFrame3<'a>>,
    receipt: CenteredTransport3Receipt<'a>,
}

pub(super) struct CenteredVorticityOperands3<'a> {
    previous: &'a [f64],
    committed: &'a [f64],
    external: &'a [f64],
    momentum_residual: &'a [f64],
    grid: &'a Grid3,
    timestep: u64,
    inverse_spacing: [u64; 3],
    rates: [u64; 3],
}

/// Read the original endpoints and the accepted centered equation's stored data.
#[allow(clippy::question_mark)] // Keep source branches explicit for pinned Aeneas.
pub(super) fn phase_operands<'r>(
    outcome: &'r CenteredTransport3Outcome<'_, '_>,
) -> Option<CenteredVorticityOperands3<'r>> {
    let Some(ref previous) = outcome.state.previous else {
        return None;
    };
    let [sx, sy, sz] = outcome.state.current.velocity.operator.inverse_spacing;
    let [rx, ry, rz] = outcome.state.current.velocity.operator.rates;
    Some(CenteredVorticityOperands3 {
        previous: previous.velocity.values.as_slice(),
        committed: outcome.state.current.velocity.values.as_slice(),
        external: outcome.receipt.external.values.as_slice(),
        momentum_residual: outcome.receipt.diagnostics.momentum.as_slice(),
        grid: &outcome.state.current.velocity.operator.grid,
        timestep: outcome.receipt.timestep.to_bits(),
        inverse_spacing: [sx.to_bits(), sy.to_bits(), sz.to_bits()],
        rates: [rx.to_bits(), ry.to_bits(), rz.to_bits()],
    })
}

impl<'s, 'a> PreparedCenteredTransport3<'s, 'a> {
    pub fn source(&self) -> &StokesFrame3<'a> {
        &self.source.current
    }
    pub fn candidate(&self) -> &StokesFrame3<'a> {
        &self.candidate
    }
    pub fn receipt(&self) -> &CenteredTransport3Receipt<'a> {
        &self.receipt
    }
    pub fn commit(self) -> CenteredTransport3Outcome<'s, 'a> {
        let previous = std::mem::replace(&mut self.source.current, self.candidate);
        let retired_history = self.source.previous.replace(previous);
        CenteredTransport3Outcome {
            state: self.source,
            retired_history,
            receipt: self.receipt,
        }
    }
}
impl<'a> CenteredTransport3Outcome<'_, 'a> {
    pub fn committed(&self) -> &StokesFrame3<'a> {
        &self.state.current
    }
    pub fn previous(&self) -> &StokesFrame3<'a> {
        self.state.previous.as_ref().expect("committed history")
    }
    pub fn retired_history(&self) -> Option<&StokesFrame3<'a>> {
        self.retired_history.as_ref()
    }
    pub fn receipt(&self) -> &CenteredTransport3Receipt<'a> {
        &self.receipt
    }
}

fn extra_workspace(n: usize) -> Result<usize, Stokes3Error> {
    let slots = std::mem::size_of::<WorkSum>().div_ceil(std::mem::size_of::<f64>());
    let coefficient = slots
        .checked_mul(3)
        .and_then(|s| s.checked_add(6))
        .ok_or(Stokes3Error::StorageOverflow)?;
    n.checked_mul(coefficient)
        .and_then(|s| s.checked_add(4096))
        .ok_or(Stokes3Error::StorageOverflow)
}
impl PeriodicStokes3 {
    pub fn centered_transport_cost(
        &self,
        limits: CenteredTransport3Limits,
    ) -> Result<CenteredTransport3Cost, Error> {
        limits.validate()?;
        let n = self.grid.cells();
        let line = *self.grid.shape().iter().max().expect("three axes");
        let minimum_workspace_values = n
            .checked_mul(16)
            .and_then(|v| line.checked_mul(2).and_then(|l| v.checked_add(l)))
            .and_then(|v| extra_workspace(n).ok().and_then(|e| v.checked_add(e)))
            .ok_or(Stokes3Error::StorageOverflow)?;
        let n64 = u64::try_from(n).map_err(|_| Stokes3Error::StorageOverflow)?;
        let lines = self
            .grid
            .shape()
            .into_iter()
            .try_fold(0_u64, |s, a| s.checked_add(n64 / a as u64))
            .ok_or(Stokes3Error::StorageOverflow)?;
        let iteration = n64
            .checked_mul(28)
            .and_then(|s| lines.checked_mul(7).and_then(|l| s.checked_add(l)))
            .ok_or(Stokes3Error::StorageOverflow)?;
        let worst_case_operations = iteration
            .checked_mul(limits.max_iterations as u64)
            .and_then(|s| n64.checked_mul(7).and_then(|b| s.checked_add(b)))
            .ok_or(Stokes3Error::StorageOverflow)?;
        Ok(CenteredTransport3Cost {
            worst_case_operations,
            minimum_workspace_values,
        })
    }
    /// Independent full endpoint equation/work assessment; no installation authority.
    pub fn measure_centered_transport(
        &self,
        source: &FaceVelocity3<'_>,
        velocity: &FaceVelocity3<'_>,
        pressure: &KinematicPressure3<'_>,
        external: &FaceAcceleration3<'_>,
        timestep: f64,
        budget: &mut Stokes3Budget,
    ) -> Result<CenteredTransport3Diagnostics, Error> {
        for owner in [
            source.operator,
            velocity.operator,
            pressure.operator,
            external.operator,
        ] {
            self.owner(owner)?;
        }
        admit_timestep(timestep)?;
        measure::assess(self, source, velocity, pressure, external, timestep, budget)
    }
}
impl<'a> StokesState3<'a> {
    /// Measures original-state nonlinear residuals and admits one final pair.
    /// Observed halving does not prove contraction, existence or uniqueness.
    pub fn prepare_centered_transport(
        &mut self,
        external: FaceAcceleration3<'a>,
        timestep: f64,
        limits: CenteredTransport3Limits,
        budget: &mut Stokes3Budget,
    ) -> Result<PreparedCenteredTransport3<'_, 'a>, Error> {
        limits.validate()?;
        admit_timestep(timestep)?;
        let source_time = self.current.time;
        let endpoint_time = source_time + timestep;
        if !endpoint_time.is_finite() || endpoint_time <= source_time {
            return Err(Stokes3Error::Time.into());
        }
        let step = self.current.step.checked_add(1).ok_or(Stokes3Error::Time)?;
        let op = self.current.velocity.operator;
        op.owner(external.operator)?;
        budget.charge(0)?;
        let cost = op.centered_transport_cost(limits)?;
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
        let source_cfl = flux::check_cfl(
            op,
            &self.current.velocity.values,
            timestep,
            limits.outgoing_cfl,
            0,
            budget,
        )?;
        let baseline = op.measure_centered_transport(
            &self.current.velocity,
            &self.current.velocity,
            &self.current.pressure,
            &external,
            timestep,
            budget,
        )?;
        gate(
            CenteredTransport3Quantity::SourceDivergence,
            baseline.maximum_divergence,
            limits.source_divergence,
        )?;
        let initial_residual = baseline.maximum_momentum;
        let mut previous = initial_residual;
        drop(baseline);
        let extra = extra_workspace(op.grid.cells())?;
        let mut reduced = limits.endpoint;
        reduced.workspace_values -= extra;
        let mut iterations = Vec::new();
        iterations
            .try_reserve_exact(limits.max_iterations)
            .map_err(|_| Stokes3Error::Allocation)?;
        let mut iterate: Option<FaceVelocity3<'a>> = None;
        let mut workspace_values = cost.minimum_workspace_values;
        for iteration in 1..=limits.max_iterations {
            let iteration_start = budget.remaining();
            let effective = flux::effective_force(
                op,
                iterate
                    .as_ref()
                    .unwrap_or(&self.current.velocity)
                    .as_slice(),
                external.as_slice(),
                budget,
            )?;
            let solved = solve::backward_euler(
                op,
                &self.current.velocity.values,
                &effective,
                timestep,
                reduced,
                budget,
            )
            .map_err(|e| match e {
                Stokes3Error::Storage { requested, .. } => match requested.checked_add(extra) {
                    Some(requested) => Stokes3Error::Storage {
                        requested,
                        limit: limits.endpoint.workspace_values,
                    },
                    None => Stokes3Error::StorageOverflow,
                },
                other => other,
            })?;
            drop(effective);
            drop(iterate.take());
            workspace_values = workspace_values.max(
                solved
                    .workspace_values
                    .checked_add(extra)
                    .ok_or(Stokes3Error::StorageOverflow)?,
            );
            let velocity = op.velocity(solved.velocity)?;
            let pressure = op.pressure(solved.pressure)?;
            let cfl = flux::check_cfl(
                op,
                &velocity.values,
                timestep,
                limits.outgoing_cfl,
                iteration,
                budget,
            )?;
            let mut diagnostics = op.measure_centered_transport(
                &self.current.velocity,
                &velocity,
                &pressure,
                &external,
                timestep,
                budget,
            )?;
            diagnostics.velocity_imaginary = solved.velocity_imaginary;
            diagnostics.pressure_imaginary = solved.pressure_imaginary;
            let residual = diagnostics.maximum_momentum;
            let converged = residual <= limits.endpoint.momentum;
            limits.gate(&diagnostics, converged)?;
            iterations.push(CenteredTransport3Iteration {
                iteration,
                residual,
                outgoing_cfl: cfl,
                operations: iteration_start - budget.remaining(),
            });
            if converged {
                let candidate = StokesFrame3 {
                    velocity,
                    pressure,
                    time: endpoint_time,
                    step,
                };
                let receipt = CenteredTransport3Receipt {
                    external,
                    timestep,
                    source_time,
                    endpoint_time,
                    step,
                    limits,
                    cost,
                    initial_residual,
                    source_cfl,
                    iterations,
                    operations: start - budget.remaining(),
                    workspace_values,
                    diagnostics,
                };
                return Ok(PreparedCenteredTransport3 {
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
            iterate = Some(velocity);
        }
        Err(Error::Exhausted {
            iterations: limits.max_iterations,
            residual: previous,
        })
    }
}
fn round(value: Option<Scaled>, stage: CenteredTransport3Stage) -> Result<f64, Error> {
    value.map_or(Ok(0.0), |v| v.round().map_err(|_| Error::Arithmetic(stage)))
}
fn accumulate(sum: &mut WorkSum, value: Option<Scaled>) {
    sum.0 = Scaled::total([sum.0, value]);
}
fn product(factors: &[f64]) -> Option<Scaled> {
    if factors.contains(&0.0) {
        None
    } else {
        Some(
            factors
                .iter()
                .fold(Scaled::ONE, |v, f| v.mul(Scaled::new(*f))),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn centered_kernel_cancellation_preserves_prior_debits() {
        let op = PeriodicStokes3::new(
            Grid3::new(
                [3; 3],
                [3.0; 3],
                crate::cartesian::GridLimits {
                    cells: 27,
                    faces: 81,
                },
            )
            .unwrap(),
            0.25,
        )
        .unwrap();
        let u = op.velocity(vec![0.125; 81]).unwrap();
        let p = op.pressure(vec![0.0; 27]).unwrap();
        let f = op.force(vec![0.0; 81]).unwrap();
        let token = Stokes3Cancellation::default();
        let mut budget = Stokes3Budget::with_cancellation(1000, token.clone());
        flux::check_cfl(&op, &u.values, 0.125, 0.25, 0, &mut budget).unwrap();
        op.measure_centered_transport(&u, &u, &p, &f, 0.125, &mut budget)
            .unwrap();
        let remaining = budget.remaining();
        assert!(remaining < 1000);
        token.cancel();
        assert!(matches!(
            flux::check_cfl(&op, &u.values, 0.125, 0.25, 0, &mut budget),
            Err(Error::Stokes(Stokes3Error::Cancelled))
        ));
        assert!(matches!(
            flux::effective_force(&op, &u.values, &f.values, &mut budget),
            Err(Error::Stokes(Stokes3Error::Cancelled))
        ));
        assert!(matches!(
            op.measure_centered_transport(&u, &u, &p, &f, 0.125, &mut budget),
            Err(Error::Stokes(Stokes3Error::Cancelled))
        ));
        assert_eq!(budget.remaining(), remaining);
        assert_eq!(u.values, vec![0.125; 81]);
    }
}
