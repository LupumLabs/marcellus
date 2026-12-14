//! Frozen-source conservative donor-cell transport followed by the coupled BE pair.
//! All acceptance quantities are native measurements except the stored-word CFL test.

use super::*;

mod enstrophy;
mod flux;
mod measure;

pub use enstrophy::MomentumEnstrophy3;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MomentumTransport3Stage {
    Speed,
    Flux,
    Predictor,
    Assessment,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MomentumTransport3Quantity {
    SourceDivergence,
    DivergenceInheritance,
    PredictorResidual,
    FullMomentum,
    MomentumDrift,
    AdvectionEnergyGrowth,
    AdvectionEnergyLoss,
    AdvectionWorkBalance,
    CompleteWorkBalance,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum MomentumTransport3Error {
    #[error(transparent)]
    Stokes(#[from] Stokes3Error),
    #[error("transport limits require finite nonnegative thresholds and CFL in (0,1]")]
    Limits,
    #[error("transport arithmetic failed during {0:?}")]
    Arithmetic(MomentumTransport3Stage),
    #[error("exact stored-word CFL exceeds {limit} at face {face}; rounded reading {reading}")]
    Cfl {
        face: usize,
        limit: f64,
        reading: f64,
    },
    #[error("exact CFL row refused: {0}")]
    ExactCfl(#[from] crate::reference::triple::Error),
    #[error("measured transport {quantity:?} {actual} exceeds limit {limit}")]
    Diagnostic {
        quantity: MomentumTransport3Quantity,
        actual: f64,
        limit: f64,
    },
}

/// Complete-step policy, declared before construction. `linear.workspace_values`
/// bounds the entire transport preparation, including the live predictor.
#[derive(Debug, Clone, Copy)]
pub struct MomentumTransport3Limits {
    pub linear: Stokes3Limits,
    pub cfl: f64,
    /// Original source divergence, in 1/s; initialization does not establish it.
    pub source_divergence: f64,
    /// Native dual-divergence/averaged-primal-divergence discrepancy, in 1/s.
    pub divergence_inheritance: f64,
    /// Maximum predictor equation residual, in m/s².
    pub predictor_residual: f64,
    /// Component integrated momentum drift per density, in m⁴/s.
    pub momentum_drift: f64,
    /// Allowed positive E(predictor)-E(source), per density in m⁵/s².
    pub advection_energy_growth: f64,
    /// Allowed positive E(source)-E(predictor), per density in m⁵/s².
    pub advection_energy_loss: f64,
}

impl MomentumTransport3Limits {
    fn validate(self) -> Result<(), MomentumTransport3Error> {
        self.linear.validate()?;
        if !self.cfl.is_finite()
            || self.cfl <= 0.0
            || self.cfl > 1.0
            || ![
                self.source_divergence,
                self.divergence_inheritance,
                self.predictor_residual,
                self.momentum_drift,
                self.advection_energy_growth,
                self.advection_energy_loss,
            ]
            .into_iter()
            .all(|v| v.is_finite() && v >= 0.0)
        {
            return Err(MomentumTransport3Error::Limits);
        }
        Ok(())
    }

    fn gate(self, d: &MomentumTransport3Diagnostics) -> Result<(), MomentumTransport3Error> {
        self.linear.gate(&d.linear)?;
        for (quantity, actual, limit) in [
            (
                MomentumTransport3Quantity::SourceDivergence,
                maximum(&d.source_divergence),
                self.source_divergence,
            ),
            (
                MomentumTransport3Quantity::DivergenceInheritance,
                d.divergence_inheritance,
                self.divergence_inheritance,
            ),
            (
                MomentumTransport3Quantity::PredictorResidual,
                maximum(&d.predictor_residual),
                self.predictor_residual,
            ),
            (
                MomentumTransport3Quantity::FullMomentum,
                maximum(&d.momentum),
                self.linear.momentum,
            ),
            (
                MomentumTransport3Quantity::MomentumDrift,
                maximum(&d.momentum_drift),
                self.momentum_drift,
            ),
            (
                MomentumTransport3Quantity::AdvectionEnergyGrowth,
                d.work.advection_energy_change.max(0.0),
                self.advection_energy_growth,
            ),
            (
                MomentumTransport3Quantity::AdvectionEnergyLoss,
                (-d.work.advection_energy_change).max(0.0),
                self.advection_energy_loss,
            ),
            (
                MomentumTransport3Quantity::AdvectionWorkBalance,
                d.work.advection_defect.abs(),
                self.linear.work_balance,
            ),
            (
                MomentumTransport3Quantity::CompleteWorkBalance,
                d.work.defect.abs(),
                self.linear.work_balance,
            ),
        ] {
            gate(quantity, actual, limit)?;
        }
        Ok(())
    }
}

fn gate(
    quantity: MomentumTransport3Quantity,
    actual: f64,
    limit: f64,
) -> Result<(), MomentumTransport3Error> {
    if actual > limit {
        Err(MomentumTransport3Error::Diagnostic {
            quantity,
            actual,
            limit,
        })
    } else {
        Ok(())
    }
}

/// Energy/work per density, in m⁵/s², except the viscous loss rate.
/// Complete defect is change + upwind + divergence - FE + BE + dt*viscous
/// - external - predictor-residual - Stokes-residual - pressure work.
#[derive(Debug, Clone, Copy)]
pub struct MomentumTransport3Work {
    pub source_energy: f64,
    pub predictor_energy: f64,
    pub energy: f64,
    pub advection_energy_change: f64,
    /// dt*V/2 sum(inv_spacing*abs(speed)*jump²), nonnegative.
    pub upwind_dissipation: f64,
    /// dt*V/2 sum(dual_divergence*u0²), signed.
    pub divergence_work: f64,
    /// V/2 sum((predictor-u0)²); equals dt²*V/2 sum(C²) for an exact predictor.
    pub forward_euler_correction: f64,
    /// dt*V sum(u0*((predictor-u0)/dt+C)), signed.
    pub predictor_residual_work: f64,
    pub advection_defect: f64,
    pub temporal_dissipation: f64,
    /// Positive viscous loss rate; multiply by dt for integrated work.
    pub viscous_dissipation: f64,
    /// Work of the original supplied endpoint acceleration only.
    pub external_work: f64,
    pub stokes_residual_work: f64,
    pub pressure_work: f64,
    pub defect: f64,
}

#[derive(Debug)]
pub struct MomentumTransport3Diagnostics {
    linear: Stokes3Diagnostics,
    momentum: Vec<f64>,
    predictor_residual: Vec<f64>,
    source_divergence: Vec<f64>,
    divergence_inheritance: f64,
    momentum_drift: [f64; 3],
    work: MomentumTransport3Work,
}

impl MomentumTransport3Diagnostics {
    /// The BE account uses the derived predictor as source and the original force.
    pub fn linear(&self) -> &Stokes3Diagnostics {
        &self.linear
    }
    pub fn momentum_residual(&self) -> &[f64] {
        &self.momentum
    }
    pub fn predictor_residual(&self) -> &[f64] {
        &self.predictor_residual
    }
    pub fn source_divergence(&self) -> &[f64] {
        &self.source_divergence
    }
    pub fn divergence_inheritance(&self) -> f64 {
        self.divergence_inheritance
    }
    pub fn momentum_drift(&self) -> [f64; 3] {
        self.momentum_drift
    }
    pub fn work(&self) -> MomentumTransport3Work {
        self.work
    }
}

#[derive(Debug)]
pub struct MomentumTransport3Receipt<'a> {
    external: FaceAcceleration3<'a>,
    predictor: FaceVelocity3<'a>,
    timestep: f64,
    source_time: f64,
    endpoint_time: f64,
    step: u64,
    limits: MomentumTransport3Limits,
    operations: u64,
    workspace_values: usize,
    maximum_cfl: f64,
    diagnostics: MomentumTransport3Diagnostics,
}

impl<'a> MomentumTransport3Receipt<'a> {
    pub fn external_force(&self) -> &FaceAcceleration3<'a> {
        &self.external
    }
    pub fn predictor(&self) -> &FaceVelocity3<'a> {
        &self.predictor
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
    pub fn limits(&self) -> MomentumTransport3Limits {
        self.limits
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
    pub fn workspace_values(&self) -> usize {
        self.workspace_values
    }
    /// Rounded readout only; admission uses exact stored-word comparisons.
    pub fn maximum_cfl(&self) -> f64 {
        self.maximum_cfl
    }
    pub fn diagnostics(&self) -> &MomentumTransport3Diagnostics {
        &self.diagnostics
    }
}

/// Exclusive authority for the final complete IMEX pair. The predictor is never installed.
///
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedMomentumTransport3;
/// fn stale<'s, 'a>(prepared: PreparedMomentumTransport3<'s, 'a>) {
///     let predictor = prepared.receipt().predictor();
///     let _outcome = prepared.commit();
///     let _ = predictor.as_slice();
/// }
/// ```
#[derive(Debug)]
#[must_use = "dropping preserves the source; commit installs only the measured final pair"]
pub struct PreparedMomentumTransport3<'s, 'a> {
    source: &'s mut StokesState3<'a>,
    candidate: StokesFrame3<'a>,
    receipt: MomentumTransport3Receipt<'a>,
}

#[derive(Debug)]
pub struct MomentumTransport3Outcome<'s, 'a> {
    state: &'s StokesState3<'a>,
    retired_history: Option<StokesFrame3<'a>>,
    receipt: MomentumTransport3Receipt<'a>,
}

pub(super) struct MomentumVorticityOperands3<'a> {
    previous: &'a [f64],
    predictor: &'a [f64],
    committed: &'a [f64],
    external: &'a [f64],
    linear_residual: &'a [f64],
    grid: &'a Grid3,
    timestep: u64,
    inverse_spacing: [u64; 3],
    rates: [u64; 3],
}

/// Read the actual completed phases and their stored coefficients in one borrow.
#[allow(clippy::question_mark)] // Keep source branches explicit for pinned Aeneas.
pub(super) fn phase_operands<'r>(
    outcome: &'r MomentumTransport3Outcome<'_, '_>,
) -> Option<MomentumVorticityOperands3<'r>> {
    let Some(ref previous) = outcome.state.previous else {
        return None;
    };
    let [sx, sy, sz] = outcome.state.current.velocity.operator.inverse_spacing;
    let [rx, ry, rz] = outcome.state.current.velocity.operator.rates;
    Some(MomentumVorticityOperands3 {
        previous: previous.velocity.values.as_slice(),
        predictor: outcome.receipt.predictor.values.as_slice(),
        committed: outcome.state.current.velocity.values.as_slice(),
        external: outcome.receipt.external.values.as_slice(),
        linear_residual: outcome.receipt.diagnostics.linear.momentum.as_slice(),
        grid: &outcome.state.current.velocity.operator.grid,
        timestep: outcome.receipt.timestep.to_bits(),
        inverse_spacing: [sx.to_bits(), sy.to_bits(), sz.to_bits()],
        rates: [rx.to_bits(), ry.to_bits(), rz.to_bits()],
    })
}

// A conservative additional reservation covers predictor, construction accumulators,
// source/independent residual arrays and 32 KiB for bounded exact-CFL stack scratch.
fn extra_workspace(n: usize) -> Result<usize, Stokes3Error> {
    let accumulator_slots = std::mem::size_of::<WorkSum>().div_ceil(std::mem::size_of::<f64>());
    let coefficient = accumulator_slots
        .checked_mul(3)
        .and_then(|v| v.checked_add(4))
        .ok_or(Stokes3Error::StorageOverflow)?
        .max(10);
    n.checked_mul(coefficient)
        .and_then(|v| v.checked_add(4096))
        .ok_or(Stokes3Error::StorageOverflow)
}

impl<'a> StokesState3<'a> {
    pub fn prepare_momentum_transport(
        &mut self,
        external: FaceAcceleration3<'a>,
        timestep: f64,
        limits: MomentumTransport3Limits,
        budget: &mut Stokes3Budget,
    ) -> Result<PreparedMomentumTransport3<'_, 'a>, MomentumTransport3Error> {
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
        let start = budget.remaining();
        let extra = extra_workspace(op.grid.cells())?;
        let line = *op.grid.shape().iter().max().expect("three axes");
        let minimum = op
            .grid
            .cells()
            .checked_mul(16)
            .and_then(|v| line.checked_mul(2).and_then(|l| v.checked_add(l)))
            .and_then(|v| v.checked_add(extra))
            .ok_or(Stokes3Error::StorageOverflow)?;
        if minimum > limits.linear.workspace_values {
            return Err(Stokes3Error::Storage {
                requested: minimum,
                limit: limits.linear.workspace_values,
            }
            .into());
        }
        for cell in 0..op.grid.cells() {
            budget.charge(1)?;
            gate(
                MomentumTransport3Quantity::SourceDivergence,
                op.cell_divergence(&self.current.velocity.values, cell)?
                    .abs(),
                limits.source_divergence,
            )?;
        }
        let maximum_cfl = flux::check_cfl(
            op,
            &self.current.velocity.values,
            timestep,
            limits.cfl,
            budget,
        )?;
        let predictor = op.velocity(flux::predict(
            op,
            &self.current.velocity.values,
            timestep,
            budget,
        )?)?;
        let mut reduced = limits.linear;
        reduced.workspace_values -= extra;
        let solved = solve::backward_euler(
            op,
            &predictor.values,
            &external.values,
            timestep,
            reduced,
            budget,
        )
        .map_err(|error| match error {
            Stokes3Error::Storage { requested, .. } => match requested.checked_add(extra) {
                Some(requested) => Stokes3Error::Storage {
                    requested,
                    limit: limits.linear.workspace_values,
                },
                None => Stokes3Error::StorageOverflow,
            },
            other => other,
        })?;
        let workspace_values = solved
            .workspace_values
            .checked_add(extra)
            .ok_or(Stokes3Error::StorageOverflow)?;
        let velocity = op.velocity(solved.velocity)?;
        let pressure = op.pressure(solved.pressure)?;
        let mut diagnostics = op.measure_momentum_transport(
            &self.current.velocity,
            &predictor,
            &velocity,
            &pressure,
            &external,
            timestep,
            budget,
        )?;
        diagnostics.linear.velocity_imaginary = solved.velocity_imaginary;
        diagnostics.linear.pressure_imaginary = solved.pressure_imaginary;
        limits.gate(&diagnostics)?;
        let candidate = StokesFrame3 {
            velocity,
            pressure,
            time: endpoint_time,
            step,
        };
        let receipt = MomentumTransport3Receipt {
            external,
            predictor,
            timestep,
            source_time,
            endpoint_time,
            step,
            limits,
            operations: start - budget.remaining(),
            workspace_values,
            maximum_cfl,
            diagnostics,
        };
        Ok(PreparedMomentumTransport3 {
            source: self,
            candidate,
            receipt,
        })
    }
}

impl PeriodicStokes3 {
    /// Read-only complete-step assessment; allocates 11N diagnostic values.
    /// This performs no CFL admission and grants no installation authority.
    #[allow(clippy::too_many_arguments)]
    pub fn measure_momentum_transport(
        &self,
        source: &FaceVelocity3<'_>,
        predictor: &FaceVelocity3<'_>,
        velocity: &FaceVelocity3<'_>,
        pressure: &KinematicPressure3<'_>,
        external: &FaceAcceleration3<'_>,
        timestep: f64,
        budget: &mut Stokes3Budget,
    ) -> Result<MomentumTransport3Diagnostics, MomentumTransport3Error> {
        self.owner(source.operator)?;
        let linear = self.measure(predictor, velocity, pressure, external, timestep, budget)?;
        measure::assess(
            self, source, predictor, velocity, pressure, external, timestep, linear, budget,
        )
    }
}

impl<'s, 'a> PreparedMomentumTransport3<'s, 'a> {
    pub fn source(&self) -> &StokesFrame3<'a> {
        &self.source.current
    }
    pub fn candidate(&self) -> &StokesFrame3<'a> {
        &self.candidate
    }
    pub fn receipt(&self) -> &MomentumTransport3Receipt<'a> {
        &self.receipt
    }
    pub fn commit(self) -> MomentumTransport3Outcome<'s, 'a> {
        let previous = std::mem::replace(&mut self.source.current, self.candidate);
        let retired_history = self.source.previous.replace(previous);
        MomentumTransport3Outcome {
            state: self.source,
            retired_history,
            receipt: self.receipt,
        }
    }
}

impl<'a> MomentumTransport3Outcome<'_, 'a> {
    pub fn committed(&self) -> &StokesFrame3<'a> {
        &self.state.current
    }
    pub fn previous(&self) -> &StokesFrame3<'a> {
        self.state.previous.as_ref().expect("committed history")
    }
    pub fn receipt(&self) -> &MomentumTransport3Receipt<'a> {
        &self.receipt
    }
    pub fn retired_history(&self) -> Option<&StokesFrame3<'a>> {
        self.retired_history.as_ref()
    }
}

fn round(
    value: Option<Scaled>,
    stage: MomentumTransport3Stage,
) -> Result<f64, MomentumTransport3Error> {
    value.map_or(Ok(0.0), |v| {
        v.round()
            .map_err(|_| MomentumTransport3Error::Arithmetic(stage))
    })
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
    fn each_numerical_phase_polls_cancellation_without_refunding_prior_work() {
        let grid = Grid3::new(
            [3; 3],
            [3.0; 3],
            crate::cartesian::GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        let op = PeriodicStokes3::new(grid, 0.25).unwrap();
        let u = op.velocity(vec![0.25; 81]).unwrap();
        let p = op.pressure(vec![0.0; 27]).unwrap();
        let f = op.force(vec![0.0; 81]).unwrap();
        let limits = Stokes3Limits {
            workspace_values: 8192,
            momentum: 1e-8,
            divergence: 1e-8,
            velocity_imaginary: 1e-8,
            pressure_imaginary: 1e-8,
            work_balance: 1e-8,
        };
        let token = Stokes3Cancellation::default();
        let mut work = Stokes3Budget::with_cancellation(1000, token.clone());
        work.charge(27).unwrap();
        flux::check_cfl(&op, &u.values, 0.125, 0.8, &mut work).unwrap();
        let remaining = work.remaining();
        token.cancel();
        assert!(matches!(
            flux::check_cfl(&op, &u.values, 0.125, 0.8, &mut work),
            Err(MomentumTransport3Error::Stokes(Stokes3Error::Cancelled))
        ));
        assert!(matches!(
            flux::predict(&op, &u.values, 0.125, &mut work),
            Err(MomentumTransport3Error::Stokes(Stokes3Error::Cancelled))
        ));
        assert!(matches!(
            solve::backward_euler(&op, &u.values, &f.values, 0.125, limits, &mut work),
            Err(Stokes3Error::Cancelled)
        ));
        let linear = op
            .measure(&u, &u, &p, &f, 0.125, &mut Stokes3Budget::new(1000))
            .unwrap();
        assert!(matches!(
            measure::assess(&op, &u, &u, &u, &p, &f, 0.125, linear, &mut work),
            Err(MomentumTransport3Error::Stokes(Stokes3Error::Cancelled))
        ));
        assert_eq!(work.remaining(), remaining);
        assert_eq!(u.values, vec![0.25; 81]);
    }
}
