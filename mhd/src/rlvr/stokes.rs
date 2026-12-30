//! Periodic 3D Stokes-MHD RLVR backend, step verifier, and error mapping.

use std::{fmt, sync::Arc};

use num_bigint::{BigInt, BigUint};

use crate::{
    ArithmeticStage, CouplingError, CouplingWorkspace, Error, Grid3, GridLimits, MhdCheckpoint,
    OwnedMhdState, PeriodicMhd3, ReplayStepError, StepBudget, StepLimits, Stokes3Cancellation,
    Stokes3Error, Stokes3Quantity, TransverseTransfer,
    binary64::{nearest, units},
    signed_current_replay::{ReplayError, ReplayLimits, midpoint::MidpointError},
};

use super::{
    Action, CertificateRecord, GateReport, ObjectiveScore, Observation, ObservationPayload,
    RefusalReason, RlvrEnv, RlvrError, StepOutcome, StokesObservation, TaskGoal, TaskPhysics,
    VerdictKind,
    env::{EnvBackend, passes_horizon, reaches_horizon},
    task::stokes_kinetic_energy,
    time_error::{InstalledStep, StepBound, Upper, kinetic_range},
};

#[derive(Default)]
struct StokesWorkspaceCache {
    cached: Option<(usize, CouplingWorkspace)>,
}

impl fmt::Debug for StokesWorkspaceCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StokesWorkspaceCache")
            .field("depth", &self.cached.as_ref().map(|(d, _)| *d))
            .finish()
    }
}

impl StokesWorkspaceCache {
    fn get_or_alloc(
        &mut self,
        model: &PeriodicMhd3,
        depth: usize,
    ) -> Result<&mut CouplingWorkspace, CouplingError> {
        let needs_new = self.cached.as_ref().is_none_or(|(d, _)| *d != depth);
        if needs_new {
            let ws = CouplingWorkspace::for_model(model, depth)?;
            self.cached = Some((depth, ws));
        }
        Ok(&mut self.cached.as_mut().expect("workspace cached").1)
    }
}

#[derive(Debug)]
pub(super) struct StokesBackend {
    pub(super) model: Arc<PeriodicMhd3>,
    initial_checkpoint: MhdCheckpoint,
    initial_kinetic_energy: f64,
    pub(super) state: OwnedMhdState,
    pub(super) budget: StepBudget,
    pub(super) cancellation: Stokes3Cancellation,
    workspaces: StokesWorkspaceCache,
    // Exact integer sums of accepted energy words in units of 2^-1074 J.
    pub(super) cumulative_ohmic_heat_units: BigInt,
    cumulative_viscous_dissipation_units: BigInt,
    /// Lower bound on the Ohmic heat of the exact flow, in the same units.
    pub(super) ohmic_floor_units: BigInt,
    cumulative_ohmic_heat: f64,
    cumulative_viscous_dissipation: f64,
    last_kinetic_energy: f64,
    last_ohmic_heat: f64,
    last_viscous_dissipation: f64,
    last_energy_balance: f64,
    last_current_residual_amperes: f64,
    /// Bound on the distance between the installed velocity and the exact flow under the same
    /// inductions, as the square root of a kinetic energy in J.
    pub(super) time_error: Upper,
    #[cfg(test)]
    pub(super) after_measurement: Option<fn(&Stokes3Cancellation)>,
}

fn map_init_error(err: Error) -> RlvrError {
    match err {
        Error::Allocation
        | Error::Fluid(Stokes3Error::Allocation)
        | Error::Circuit(max::Error::Allocation)
        | Error::Potential(max::SolveError::Evaluation(max::Error::Allocation)) => {
            RlvrError::Allocation
        }
        other => RlvrError::PeriodicMhd(other),
    }
}

impl StokesBackend {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        shape: [usize; 3],
        lengths: [f64; 3],
        density: f64,
        viscosity: f64,
        conductivity: &[f64],
        default_induction: [f64; 3],
        transfer: TransverseTransfer,
        initial_velocity: &[f64],
        limits: StepLimits,
        budget_credits: u64,
    ) -> Result<Self, RlvrError> {
        let cells = shape[0]
            .checked_mul(shape[1])
            .and_then(|v| v.checked_mul(shape[2]))
            .ok_or(RlvrError::InvalidTask)?;
        let faces = cells.checked_mul(3).ok_or(RlvrError::InvalidTask)?;
        let grid = Grid3::new(shape, lengths, GridLimits { cells, faces })
            .map_err(|_| RlvrError::InvalidTask)?;
        let model = PeriodicMhd3::new(grid, density, viscosity, conductivity, default_induction)
            .map_err(map_init_error)?
            .with_transverse_transfer(transfer);
        let model = Arc::new(model);

        let mut vel = Vec::new();
        vel.try_reserve_exact(initial_velocity.len())
            .map_err(|_| RlvrError::Allocation)?;
        vel.extend_from_slice(initial_velocity);

        let state = OwnedMhdState::new(Arc::clone(&model), vel, 0.0, limits.fluid.divergence)
            .map_err(map_init_error)?;
        let initial_checkpoint = state.checkpoint().map_err(map_init_error)?;
        let initial_kinetic_energy =
            stokes_kinetic_energy(density, model.grid().cell_volume(), state.velocity())?;

        let cancellation = Stokes3Cancellation::default();
        let budget = StepBudget::with_cancellation(budget_credits, cancellation.clone());

        Ok(Self {
            model,
            initial_checkpoint,
            initial_kinetic_energy,
            state,
            budget,
            cancellation,
            workspaces: StokesWorkspaceCache::default(),
            cumulative_ohmic_heat_units: BigInt::default(),
            cumulative_viscous_dissipation_units: BigInt::default(),
            ohmic_floor_units: BigInt::default(),
            cumulative_ohmic_heat: 0.0,
            cumulative_viscous_dissipation: 0.0,
            last_kinetic_energy: initial_kinetic_energy,
            last_ohmic_heat: 0.0,
            last_viscous_dissipation: 0.0,
            last_energy_balance: 0.0,
            last_current_residual_amperes: 0.0,
            time_error: Upper::ZERO,
            #[cfg(test)]
            after_measurement: None,
        })
    }

    pub(super) fn reset(&mut self, budget_credits: u64) -> Result<(), RlvrError> {
        self.state
            .restore_checkpoint(&self.initial_checkpoint)
            .map_err(|_| RlvrError::InvalidTask)?;
        if self.cancellation.is_cancelled() {
            self.cancellation = Stokes3Cancellation::default();
        }
        self.budget = StepBudget::with_cancellation(budget_credits, self.cancellation.clone());
        self.cumulative_ohmic_heat_units = BigInt::default();
        self.cumulative_viscous_dissipation_units = BigInt::default();
        self.ohmic_floor_units = BigInt::default();
        self.cumulative_ohmic_heat = 0.0;
        self.cumulative_viscous_dissipation = 0.0;
        self.last_kinetic_energy = self.initial_kinetic_energy;
        self.last_ohmic_heat = 0.0;
        self.last_viscous_dissipation = 0.0;
        self.last_energy_balance = 0.0;
        self.last_current_residual_amperes = 0.0;
        self.time_error = Upper::ZERO;
        Ok(())
    }

    pub(super) fn fork(&self) -> Result<Self, RlvrError> {
        let cancellation = Stokes3Cancellation::default();
        if self.cancellation.is_cancelled() {
            cancellation.cancel();
        }
        let budget = StepBudget::with_cancellation(self.budget.remaining(), cancellation.clone());
        Ok(Self {
            model: Arc::clone(&self.model),
            initial_checkpoint: self.initial_checkpoint.clone(),
            initial_kinetic_energy: self.initial_kinetic_energy,
            state: self.state.clone(),
            budget,
            cancellation,
            workspaces: StokesWorkspaceCache::default(),
            cumulative_ohmic_heat_units: self.cumulative_ohmic_heat_units.clone(),
            cumulative_viscous_dissipation_units: self.cumulative_viscous_dissipation_units.clone(),
            ohmic_floor_units: self.ohmic_floor_units.clone(),
            cumulative_ohmic_heat: self.cumulative_ohmic_heat,
            cumulative_viscous_dissipation: self.cumulative_viscous_dissipation,
            last_kinetic_energy: self.last_kinetic_energy,
            last_ohmic_heat: self.last_ohmic_heat,
            last_viscous_dissipation: self.last_viscous_dissipation,
            last_energy_balance: self.last_energy_balance,
            last_current_residual_amperes: self.last_current_residual_amperes,
            time_error: self.time_error,
            #[cfg(test)]
            after_measurement: self.after_measurement,
        })
    }

    pub(super) fn remaining_budget(&self) -> u64 {
        self.budget.remaining()
    }

    pub(super) fn restore_budget(&mut self, remaining: u64) {
        self.budget = StepBudget::with_cancellation(remaining, self.cancellation.clone());
    }

    pub(super) fn model_fingerprint(&self) -> [u8; 32] {
        self.model.fingerprint()
    }

    pub(super) fn observation(
        &self,
        horizon_time: f64,
        spent_budget: u64,
    ) -> Result<Observation, RlvrError> {
        self.build_observation(
            horizon_time,
            spent_budget,
            self.last_kinetic_energy,
            self.cumulative_ohmic_heat,
            self.cumulative_viscous_dissipation,
            self.last_ohmic_heat,
            self.last_viscous_dissipation,
            self.last_energy_balance,
            self.last_current_residual_amperes,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build_observation(
        &self,
        horizon_time: f64,
        spent_budget: u64,
        kinetic_energy: f64,
        cumulative_ohmic_heat: f64,
        cumulative_viscous_dissipation: f64,
        last_ohmic_heat: f64,
        last_viscous_dissipation: f64,
        last_energy_balance: f64,
        last_current_residual_amperes: f64,
    ) -> Result<Observation, RlvrError> {
        let mut max_velocity = 0.0_f64;
        for &u in self.state.velocity() {
            if !u.is_finite() {
                return Err(RlvrError::PeriodicMhd(Error::Arithmetic(
                    ArithmeticStage::VelocityTransfer,
                )));
            }
            max_velocity = max_velocity.max(u.abs());
        }
        Ok(Observation {
            time: self.state.time(),
            step: self.state.step(),
            horizon_time,
            remaining_budget: self.budget.remaining(),
            spent_budget,
            payload: ObservationPayload::Stokes(StokesObservation {
                kinetic_energy,
                cumulative_ohmic_heat,
                cumulative_viscous_dissipation,
                max_divergence: self.state.divergence(),
                max_velocity,
                last_ohmic_heat,
                last_viscous_dissipation,
                last_energy_balance,
                last_current_residual_amperes,
            }),
        })
    }
}

impl RlvrEnv {
    fn roll_back_stokes(&mut self, backup: &MhdCheckpoint) -> Result<(), RlvrError> {
        let EnvBackend::PeriodicStokes(stokes) = &mut self.backend else {
            return Err(RlvrError::InvalidTask);
        };
        let restored = stokes.state.restore_checkpoint(backup);
        restored.map_err(|_| RlvrError::InvalidTask)
    }

    fn stokes_cancelled(&self) -> Result<bool, RlvrError> {
        let EnvBackend::PeriodicStokes(stokes) = &self.backend else {
            return Err(RlvrError::InvalidTask);
        };
        #[cfg(test)]
        if let Some(hook) = stokes.after_measurement {
            hook(&stokes.cancellation);
        }
        Ok(stokes.cancellation.is_cancelled())
    }

    /// Roll back a step that the solver installed and refuse it. A cancellation during the
    /// measurements takes precedence over their result.
    fn refuse_solved_step(
        &mut self,
        action: Action,
        backup: &MhdCheckpoint,
        refusal: RefusalReason,
        gates: GateReport,
        credits: u64,
    ) -> Result<StepOutcome, RlvrError> {
        self.roll_back_stokes(backup)?;
        let (verdict, refusal, gates) = if self.stokes_cancelled()? {
            let gates = GateReport::failed();
            (VerdictKind::Cancelled, RefusalReason::Cancelled, gates)
        } else {
            (VerdictKind::Refuted, refusal, gates)
        };
        self.finish_step_refusal(action, verdict, refusal, gates, credits, false)
    }

    pub(super) fn step_stokes_shear_control(
        &mut self,
        action: Action,
    ) -> Result<StepOutcome, RlvrError> {
        let TaskGoal::StokesShearControl {
            horizon_time,
            target_kinetic_lo,
            target_kinetic_hi,
            min_ohmic_heat,
            max_cell_ohmic_heat,
            max_induction_tesla,
            max_timestep,
            midpoint_current_exponent,
        } = self.task.goal
        else {
            return Err(RlvrError::InvalidTask);
        };
        let TaskPhysics::PeriodicStokes { limits, .. } = self.task.physics else {
            return Err(RlvrError::InvalidTask);
        };
        let Action::StokesStep {
            timestep,
            induction,
            anderson_depth,
        } = action
        else {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("StokesShearControl requires Action::StokesStep"),
                GateReport::failed(),
                0,
                false,
            );
        };
        if timestep > max_timestep {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("timestep exceeds task max_timestep"),
                GateReport::failed(),
                0,
                false,
            );
        }
        if induction.iter().any(|b| b.abs() > max_induction_tesla) {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("imposed induction exceeds task max_induction_tesla"),
                GateReport::failed(),
                0,
                false,
            );
        }
        let current_time = match &self.backend {
            EnvBackend::PeriodicStokes(stokes) => stokes.state.time(),
            EnvBackend::HallCt(_) => return Err(RlvrError::InvalidTask),
        };
        let endpoint_time = current_time + timestep;
        if passes_horizon(endpoint_time, horizon_time) {
            return self.finish_step_refusal(
                action,
                VerdictKind::InvalidAction,
                RefusalReason::InvalidAction("timestep would exceed task horizon_time"),
                GateReport::failed(),
                0,
                false,
            );
        }

        let spent_before = self.total_spent_credits();
        let (backup, step_result) = {
            let EnvBackend::PeriodicStokes(stokes) = &mut self.backend else {
                return Err(RlvrError::InvalidTask);
            };
            let backup = stokes.state.checkpoint().map_err(map_init_error)?;
            let ws = if anderson_depth > 0 {
                match stokes
                    .workspaces
                    .get_or_alloc(&stokes.model, usize::from(anderson_depth))
                {
                    Ok(ws) => Some(ws),
                    Err(err) => {
                        let remaining = stokes.budget.remaining();
                        let (verdict, refusal, gates) = map_coupling_error(err, remaining)?;
                        return self.finish_step_refusal(action, verdict, refusal, gates, 0, false);
                    }
                }
            } else {
                None
            };

            let grid = stokes.model.grid();
            let replay_limits = ReplayLimits {
                faces: grid.face_count(),
                cells: grid.cells(),
                owners: grid.cells(),
            };
            let step_result = stokes.state.run_step(
                timestep,
                Some(induction),
                limits,
                ws,
                &mut stokes.budget,
                |receipt| {
                    let heat_exponent = midpoint_current_exponent
                        .map(|exponent| receipt.midpoint_replay(exponent, replay_limits))
                        .transpose()?
                        .map(|midpoint| midpoint.units().heat_exponent());
                    let words = receipt.electric().cell_potential();
                    let mut potential = Vec::new();
                    potential
                        .try_reserve_exact(words.len())
                        .map_err(|_| CouplingError::Solve(Error::Allocation))?;
                    potential.extend_from_slice(words);
                    Ok((heat_exponent, potential))
                },
            );
            (backup, step_result)
        };

        let (receipt, (midpoint_heat_exponent, potential)) = match step_result {
            Ok(pair) => pair,
            Err(err) => {
                let credits = self.total_spent_credits().saturating_sub(spent_before);
                let remaining = self.remaining_budget();
                let (verdict, refusal, gates) = map_replay_step_error(err, remaining)?;
                return self.finish_step_refusal(action, verdict, refusal, gates, credits, false);
            }
        };

        let credits = self.total_spent_credits().saturating_sub(spent_before);

        let balance_ceiling = receipt.energy_balance_ceiling();
        let energy = receipt.energy();
        let certificate = CertificateRecord::StokesCoupledEnergy {
            coupling_iterations: receipt.coupling_iterations(),
            max_momentum_residual: receipt.max_momentum_residual(),
            max_divergence: receipt.max_divergence(),
            max_current_residual_amperes: receipt.max_current_residual_amperes(),
            energy_balance_joules: energy.balance(),
            energy_balance_ceiling_joules: balance_ceiling,
            ohmic_heat_joules: energy.ohmic_heat(),
            viscous_dissipation_joules: energy.viscous_dissipation(),
            midpoint_heat_exponent,
        };

        let (cell_heat, heat_floor, time_error) = {
            let EnvBackend::PeriodicStokes(stokes) = &mut self.backend else {
                return Err(RlvrError::InvalidTask);
            };
            let measured = StepBound::measure(&InstalledStep {
                physics: &self.task.physics,
                grid: stokes.model.grid(),
                timestep,
                induction,
                before: backup.velocity(),
                after: stokes.state.velocity(),
                pressure: stokes.state.pressure(),
                potential: &potential,
            });
            match measured {
                Ok(bound) => (
                    bound.cell_heat(stokes.time_error),
                    bound.ohmic_heat_floor(stokes.time_error),
                    stokes.time_error + bound.velocity_error(),
                ),
                Err(err) => {
                    stokes
                        .state
                        .restore_checkpoint(&backup)
                        .map_err(|_| RlvrError::InvalidTask)?;
                    return Err(err);
                }
            }
        };
        // The solver settled these gates before it installed the step.
        let solved = GateReport {
            faraday_ok: true,
            divergence_ok: true,
            energy_ok: true,
            budget_ok: true,
            ..GateReport::failed()
        };
        // A coarse step must not hide a hotspot of the exact flow or of the ledger.
        let max_cell_heat = receipt
            .cell_ohmic_heat()
            .iter()
            .copied()
            .fold(cell_heat.get(), f64::max);
        // A bound that overflows decides nothing.
        let cells_finite = receipt.cell_ohmic_heat().iter().all(|q| q.is_finite());
        if !(cells_finite && max_cell_heat.is_finite() && time_error.get().is_finite()) {
            return self.refuse_solved_step(
                action,
                &backup,
                RefusalReason::NonFinite,
                solved,
                credits,
            );
        }
        // Enforce the per-cell Joule heating safety envelope and roll back atomically on exceedance.
        if max_cell_heat > max_cell_ohmic_heat {
            let gates = GateReport {
                certificate_ok: true,
                certificate: Some(certificate),
                ..solved
            };
            return self.refuse_solved_step(
                action,
                &backup,
                RefusalReason::ThermalHotspotExceeded {
                    max_cell_heat,
                    limit: max_cell_ohmic_heat,
                },
                gates,
                credits,
            );
        }

        // The certificate gate stays closed, so a refused step never passes every gate.
        let safe = GateReport {
            safety_ok: true,
            ..solved
        };

        // Accumulate exact accepted heat words in units of 2^-1074 J and round once for
        // observations BEFORE mutating episode metadata so repeated rounding cannot trigger
        // premature verification and overflow rolls back atomically.
        let one = BigUint::from(1_u8);
        let spent_total = self.total_spent_credits();
        let (
            next_cum_ohmic_units,
            next_cum_viscous_units,
            next_floor_units,
            next_cum_ohmic,
            next_cum_viscous,
            observation,
            current_end_time,
        ) = {
            let EnvBackend::PeriodicStokes(stokes) = &self.backend else {
                return Err(RlvrError::InvalidTask);
            };
            let next_cum_ohmic_units =
                &stokes.cumulative_ohmic_heat_units + units(energy.ohmic_heat());
            let next_cum_viscous_units =
                &stokes.cumulative_viscous_dissipation_units + units(energy.viscous_dissipation());
            let next_floor_units = &stokes.ohmic_floor_units + units(heat_floor);
            let next_cum_ohmic = nearest(next_cum_ohmic_units.clone(), &one, -1074);
            let next_cum_viscous = nearest(next_cum_viscous_units.clone(), &one, -1074);
            if !next_cum_ohmic.is_finite() || !next_cum_viscous.is_finite() {
                return self.refuse_solved_step(
                    action,
                    &backup,
                    RefusalReason::NonFinite,
                    safe,
                    credits,
                );
            }
            let obs = match stokes.build_observation(
                horizon_time,
                spent_total,
                energy.kinetic_after(),
                next_cum_ohmic,
                next_cum_viscous,
                energy.ohmic_heat(),
                energy.viscous_dissipation(),
                energy.balance(),
                receipt.max_current_residual_amperes(),
            ) {
                Ok(obs) => obs,
                Err(err) => {
                    if matches!(err, RlvrError::PeriodicMhd(Error::Arithmetic(_))) {
                        return self.refuse_solved_step(
                            action,
                            &backup,
                            RefusalReason::NonFinite,
                            safe,
                            credits,
                        );
                    }
                    self.roll_back_stokes(&backup)?;
                    return Err(err);
                }
            };
            (
                next_cum_ohmic_units,
                next_cum_viscous_units,
                next_floor_units,
                next_cum_ohmic,
                next_cum_viscous,
                obs,
                stokes.state.time(),
            )
        };

        // The exact flow must make the target heat. Sum its floor exactly.
        let min_ohmic_units = units(min_ohmic_heat);
        let ohmic_met = next_floor_units >= min_ohmic_units;
        let ohmic_deficit = if ohmic_met {
            0.0
        } else {
            nearest(&min_ohmic_units - &next_floor_units, &one, -1074).max(f64::from_bits(1))
        };

        // The last check before the commit covers every measurement of the step.
        if self.stokes_cancelled()? {
            return self.refuse_solved_step(
                action,
                &backup,
                RefusalReason::Cancelled,
                GateReport::failed(),
                credits,
            );
        }

        // Commit accumulators and episode counters.
        if let EnvBackend::PeriodicStokes(stokes) = &mut self.backend {
            stokes.cumulative_ohmic_heat_units = next_cum_ohmic_units;
            stokes.cumulative_viscous_dissipation_units = next_cum_viscous_units;
            stokes.ohmic_floor_units = next_floor_units;
            stokes.cumulative_ohmic_heat = next_cum_ohmic;
            stokes.cumulative_viscous_dissipation = next_cum_viscous;
            stokes.last_kinetic_energy = energy.kinetic_after();
            stokes.last_ohmic_heat = energy.ohmic_heat();
            stokes.last_viscous_dissipation = energy.viscous_dissipation();
            stokes.last_energy_balance = energy.balance();
            stokes.last_current_residual_amperes = receipt.max_current_residual_amperes();
            stokes.time_error = time_error;
        }
        self.actions.push(action);
        self.steps_attempted += 1;
        self.steps_accepted += 1;
        self.worst_certified_error = self.worst_certified_error.max(balance_ceiling);

        // Every kinetic energy that the exact flow could have must lie inside the band.
        let [ke_lo, ke_hi] = kinetic_range(energy.kinetic_after(), time_error);
        let ke_dist = (target_kinetic_lo - ke_lo)
            .max(ke_hi - target_kinetic_hi)
            .clamp(0.0, f64::MAX);
        let goal_met = ke_dist == 0.0 && ohmic_met;
        let target_error = (ke_dist + ohmic_deficit).min(f64::MAX);
        let scale = target_kinetic_hi.max(min_ohmic_heat).max(1e-6);
        let progress = if goal_met {
            1.0
        } else {
            (1.0 - target_error / scale).clamp(0.0, 0.99)
        };
        let energy_slack = if limits.energy_joules > 0.0 {
            (1.0 - balance_ceiling / limits.energy_joules).max(0.0)
        } else {
            1.0
        };
        let thermal_slack = if max_cell_ohmic_heat > 0.0 {
            (1.0 - max_cell_heat / max_cell_ohmic_heat).max(0.0)
        } else {
            1.0
        };
        let objective = ObjectiveScore {
            progress,
            target_error,
            certificate_margin: energy_slack.min(thermal_slack),
            work_credits: credits,
        };
        self.last_objective = objective;
        self.last_verdict = VerdictKind::Certified;

        let reached_horizon = reaches_horizon(current_end_time, horizon_time);
        if goal_met {
            self.episode_verified = true;
            self.done = true;
        } else if reached_horizon
            || self.steps_attempted >= u64::from(self.task.max_steps)
            || self.remaining_budget() == 0
        {
            self.done = true;
        }

        let gates = GateReport {
            faraday_ok: true,
            divergence_ok: true,
            energy_ok: true,
            certificate_ok: true,
            safety_ok: true,
            budget_ok: true,
            certificate: Some(certificate),
        };
        Ok(StepOutcome {
            verdict: VerdictKind::Certified,
            gates,
            refusal: None,
            objective,
            done: self.done,
            observation,
        })
    }
}

pub(super) fn map_periodic_error(
    err: Error,
    remaining_budget: u64,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    let mut gates = GateReport::failed();
    match err {
        Error::Allocation
        | Error::Fluid(Stokes3Error::Allocation)
        | Error::Circuit(max::Error::Allocation)
        | Error::Potential(max::SolveError::Evaluation(max::Error::Allocation)) => {
            Err(RlvrError::Allocation)
        }
        Error::Fluid(Stokes3Error::Cancelled) => {
            Ok((VerdictKind::Cancelled, RefusalReason::Cancelled, gates))
        }
        Error::Fluid(Stokes3Error::Work) => Ok((
            VerdictKind::BudgetExhausted,
            RefusalReason::BudgetExhausted {
                requested: None,
                remaining: remaining_budget,
            },
            gates,
        )),
        Error::Coupling {
            iterations,
            momentum,
        } => {
            gates.budget_ok = true;
            Ok((
                VerdictKind::Inconclusive,
                RefusalReason::CouplingDidNotConverge {
                    iterations,
                    momentum_residual: momentum,
                },
                gates,
            ))
        }
        Error::Potential(
            max::SolveError::Nonconvergence {
                iterations,
                residual_amperes,
            }
            | max::SolveError::Stagnation {
                iterations,
                residual_amperes,
            },
        ) => {
            gates.budget_ok = true;
            Ok((
                VerdictKind::Inconclusive,
                RefusalReason::ElectricPotentialDidNotConverge {
                    iterations: u32::try_from(iterations).unwrap_or(u32::MAX),
                    residual_amperes,
                },
                gates,
            ))
        }
        Error::SourceDivergence { actual, limit }
        | Error::Fluid(Stokes3Error::Diagnostic {
            quantity: Stokes3Quantity::Divergence,
            actual,
            limit,
        }) => {
            gates.budget_ok = true;
            Ok((
                VerdictKind::Refuted,
                RefusalReason::DivergenceExceeded { actual, limit },
                gates,
            ))
        }
        Error::Fluid(Stokes3Error::Diagnostic {
            quantity: Stokes3Quantity::Momentum,
            actual,
            limit,
        }) => {
            gates.budget_ok = true;
            Ok((
                VerdictKind::Refuted,
                RefusalReason::MomentumResidualExceeded {
                    residual: actual,
                    limit,
                },
                gates,
            ))
        }
        Error::Fluid(Stokes3Error::Diagnostic {
            quantity: Stokes3Quantity::WorkBalance,
            actual,
            limit,
        }) => {
            // Native Stokes work balance can fail during frozen-load preparation before coupled
            // endpoint momentum or divergence gates are evaluated, so leave those false.
            gates.budget_ok = true;
            Ok((
                VerdictKind::Refuted,
                RefusalReason::FluidWorkBalanceExceeded {
                    defect: actual,
                    limit,
                },
                gates,
            ))
        }
        Error::Energy { joules, limit, .. } => {
            // `energy::account` runs only after coupled endpoint momentum, divergence, continuity,
            // and native work-balance gates have all passed.
            gates.faraday_ok = true;
            gates.divergence_ok = true;
            gates.budget_ok = true;
            Ok((
                VerdictKind::Refuted,
                RefusalReason::EnergyBalanceExceeded {
                    defect: joules.abs(),
                    limit,
                },
                gates,
            ))
        }
        Error::Arithmetic(_)
        | Error::Fluid(Stokes3Error::Arithmetic(_) | Stokes3Error::Nonfinite { .. })
        | Error::Potential(max::SolveError::Arithmetic | max::SolveError::Breakdown) => {
            gates.budget_ok = true;
            Ok((VerdictKind::Refuted, RefusalReason::NonFinite, gates))
        }
        Error::Induction | Error::Fluid(Stokes3Error::Time) => Ok((
            VerdictKind::InvalidAction,
            RefusalReason::InvalidAction("invalid timestep or imposed induction"),
            gates,
        )),
        _ => Ok((VerdictKind::Refuted, RefusalReason::VerifierRejected, gates)),
    }
}

pub(super) fn map_coupling_error(
    err: CouplingError,
    remaining_budget: u64,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    match err {
        CouplingError::Solve(inner) => map_periodic_error(inner, remaining_budget),
        CouplingError::Depth(_) => Ok((
            VerdictKind::InvalidAction,
            RefusalReason::InvalidAction("stokes coupling anderson depth out of range"),
            GateReport::failed(),
        )),
        CouplingError::FaceCount { .. } => Err(RlvrError::InvalidTask),
    }
}

pub(super) fn map_replay_step_error(
    err: ReplayStepError,
    remaining_budget: u64,
) -> Result<(VerdictKind, RefusalReason, GateReport), RlvrError> {
    match err {
        ReplayStepError::Coupling(c) => map_coupling_error(c, remaining_budget),
        ReplayStepError::Midpoint(MidpointError::Layout(ReplayError::Allocation(_))) => {
            Err(RlvrError::Allocation)
        }
        ReplayStepError::Midpoint(_) => Ok((
            VerdictKind::Refuted,
            RefusalReason::MidpointReplayFailed,
            GateReport {
                faraday_ok: true,
                divergence_ok: true,
                energy_ok: true,
                certificate_ok: false,
                safety_ok: false,
                budget_ok: true,
                certificate: None,
            },
        )),
    }
}
