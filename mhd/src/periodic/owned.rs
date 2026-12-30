//! Owned `'static` periodic Stokes-MHD state, checkpoints, receipts, and midpoint replay binding.

use std::sync::Arc;

use navier::cartesian::Stokes3Error;

#[cfg(any(test, feature = "cert"))]
use crate::signed_current_replay::{
    ReplayLimits,
    midpoint::{MidpointError, MidpointModel},
};
use crate::{EnergyLedger, Error};

use super::acceleration::{AndersonHistory, StepScratch};
use super::{
    CouplingError, CouplingWorkspace, LoadKey, PeriodicMhd3, QuasiStaticWorkspace, StepBudget,
    StepLimits, StepReceipt,
};

/// Refusal to restore an [`MhdCheckpoint`] onto an [`OwnedMhdState`] with a different model.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("checkpoint model parameters do not match the installed model")]
pub struct CheckpointError;

#[cfg(any(test, feature = "cert"))]
/// Failure advancing an [`OwnedMhdState`] while binding an exact [`MidpointModel`].
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum ReplayStepError {
    /// Coupled fluid-electromagnetic solve or workspace check failed.
    #[error(transparent)]
    Coupling(#[from] CouplingError),
    /// Exact Tier-1 midpoint heat replay binding failed.
    #[error("midpoint heat replay binding failed: {0}")]
    Midpoint(#[from] MidpointError),
}

/// Owned `'static` measured diagnostics for one accepted periodic Stokes-MHD step.
///
/// ```compile_fail,E0616
/// fn rewrite_endpoint_time(receipt: &mut mhd::OwnedStepReceipt) {
///     receipt.endpoint_time = 0.0;
/// }
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct OwnedStepReceipt {
    source_time: f64,
    endpoint_time: f64,
    duration: f64,
    step: u64,
    coupling_iterations: u32,
    max_momentum_residual: f64,
    max_divergence: f64,
    max_current_residual_amperes: f64,
    energy: EnergyLedger,
    cell_ohmic_heat: Vec<f64>,
    imposed_induction: [f64; 3],
    energy_balance_ceiling: f64,
}

impl OwnedStepReceipt {
    /// Stored time of the source state, in s.
    pub const fn source_time(&self) -> f64 {
        self.source_time
    }

    /// Rounded time of the installed velocity and pressure, in s.
    pub const fn endpoint_time(&self) -> f64 {
        self.endpoint_time
    }

    /// Timestep duration supplied to the accepted solve, in s.
    pub const fn duration(&self) -> f64 {
        self.duration
    }

    /// Monotone installed step number, starting at one.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Number of Stokes trials needed to accept this endpoint.
    pub const fn coupling_iterations(&self) -> u32 {
        self.coupling_iterations
    }

    /// Maximum momentum residual with the accepted endpoint's Lorentz load, in m/s^2.
    pub const fn max_momentum_residual(&self) -> f64 {
        self.max_momentum_residual
    }

    /// Maximum measured absolute divergence, in 1/s.
    pub const fn max_divergence(&self) -> f64 {
        self.max_divergence
    }

    /// Maximum absolute continuity residual from the endpoint potential solve, in A.
    pub const fn max_current_residual_amperes(&self) -> f64 {
        self.max_current_residual_amperes
    }

    /// Volume-weighted energy and work measurements, in J.
    pub const fn energy(&self) -> &EnergyLedger {
        &self.energy
    }

    /// Allocated Ohmic energy in J, in native cell order.
    pub fn cell_ohmic_heat(&self) -> &[f64] {
        &self.cell_ohmic_heat
    }

    /// Take the cell energies in native order without copying them.
    pub fn into_cell_ohmic_heat(self) -> Vec<f64> {
        self.cell_ohmic_heat
    }

    /// Uniform imposed magnetic induction `[Bx, By, Bz]` in T used for this step.
    pub const fn imposed_induction(&self) -> [f64; 3] {
        self.imposed_induction
    }

    /// Outward upper bound on the exact full-step energy balance magnitude, in J.
    pub const fn energy_balance_ceiling(&self) -> f64 {
        self.energy_balance_ceiling
    }

    fn from_borrowed(receipt: StepReceipt<'_>, imposed_induction: [f64; 3]) -> Self {
        let max_current_residual_amperes = receipt.electric().max_residual_amperes();
        let duration = receipt.duration();
        let energy_balance_ceiling = receipt.energy_balance_ceiling();
        Self {
            source_time: receipt.source_time,
            endpoint_time: receipt.endpoint_time,
            duration,
            step: receipt.step,
            coupling_iterations: receipt.coupling_iterations,
            max_momentum_residual: receipt.max_momentum_residual,
            max_divergence: receipt.max_divergence,
            max_current_residual_amperes,
            energy: receipt.energy,
            cell_ohmic_heat: receipt.into_cell_ohmic_heat(),
            imposed_induction,
            energy_balance_ceiling,
        }
    }
}

/// Sealed validated checkpoint bound to a specific compiled [`PeriodicMhd3`] model.
///
/// Restoring via [`OwnedMhdState::restore_checkpoint`] copies fields in place
/// without heap allocation or model recompilation.
#[derive(Clone, Debug, PartialEq)]
pub struct MhdCheckpoint {
    model_fingerprint: [u8; 32],
    velocity: Vec<f64>,
    pressure: Vec<f64>,
    time: f64,
    step: u64,
    divergence: f64,
}

impl MhdCheckpoint {
    /// Canonical SHA-256 fingerprint of the [`PeriodicMhd3`] model that created this checkpoint.
    pub const fn model_fingerprint(&self) -> [u8; 32] {
        self.model_fingerprint
    }
    /// Captured normal velocities in native face order, in m/s.
    pub fn velocity(&self) -> &[f64] {
        &self.velocity
    }
    /// Captured kinematic pressure in native cell order, in m^2/s^2.
    pub fn pressure(&self) -> &[f64] {
        &self.pressure
    }
    /// Captured simulation time in s.
    pub const fn time(&self) -> f64 {
        self.time
    }
    /// Captured installed step count.
    pub const fn step(&self) -> u64 {
        self.step
    }
    /// Captured maximum absolute velocity divergence in 1/s.
    pub const fn divergence(&self) -> f64 {
        self.divergence
    }
}

/// Owned `'static` periodic Stokes-MHD trajectory state sharing `Arc<PeriodicMhd3>`.
///
/// Suitable for RLVR environments, parallel batch stepping, and long-lived scene state.
#[derive(Clone, Debug)]
pub struct OwnedMhdState {
    model: Arc<PeriodicMhd3>,
    velocity: Vec<f64>,
    pressure: Vec<f64>,
    time: f64,
    step: u64,
    divergence: f64,
    /// Lorentz load that the last accepted step measured at `velocity`.
    load: Option<(LoadKey, Vec<f64>)>,
}

fn clone_f64_vec(src: &[f64]) -> Result<Vec<f64>, Error> {
    let mut out = Vec::new();
    out.try_reserve_exact(src.len())
        .map_err(|_| Error::Allocation)?;
    out.extend_from_slice(src);
    Ok(out)
}

impl OwnedMhdState {
    /// Admit an initial staggered velocity field in m/s at `time` in s.
    pub fn new(
        model: Arc<PeriodicMhd3>,
        velocity: Vec<f64>,
        time: f64,
        divergence_limit: f64,
    ) -> Result<Self, Error> {
        let admitted = model.state(velocity, time, divergence_limit)?;
        Self::from_admitted(&model, admitted)
    }

    pub(crate) fn from_admitted(
        model: &Arc<PeriodicMhd3>,
        admitted: super::MhdState<'_>,
    ) -> Result<Self, Error> {
        if !std::ptr::eq(&**model, admitted.model()) {
            return Err(Stokes3Error::Owner.into());
        }
        let vel = clone_f64_vec(admitted.velocity())?;
        let pres = clone_f64_vec(admitted.pressure())?;
        let admitted_time = admitted.time();
        let admitted_step = admitted.step();
        let divergence = admitted.divergence;
        Ok(Self {
            model: Arc::clone(model),
            velocity: vel,
            pressure: pres,
            time: admitted_time,
            step: admitted_step,
            divergence,
            load: None,
        })
    }

    /// Shared immutable periodic MHD model.
    pub const fn model(&self) -> &Arc<PeriodicMhd3> {
        &self.model
    }
    /// Current simulation time in s.
    pub const fn time(&self) -> f64 {
        self.time
    }
    /// Number of installed steps.
    pub const fn step(&self) -> u64 {
        self.step
    }
    /// Maximum measured absolute divergence of the installed velocity, in 1/s.
    pub const fn divergence(&self) -> f64 {
        self.divergence
    }
    /// Current normal velocities in native face order, in m/s.
    pub fn velocity(&self) -> &[f64] {
        &self.velocity
    }
    /// Kinematic pressure in native cell order, in m^2/s^2.
    pub fn pressure(&self) -> &[f64] {
        &self.pressure
    }

    /// Capture a validated [`MhdCheckpoint`] bound to this state's model fingerprint.
    pub fn checkpoint(&self) -> Result<MhdCheckpoint, Error> {
        Ok(MhdCheckpoint {
            model_fingerprint: self.model.fingerprint(),
            velocity: clone_f64_vec(&self.velocity)?,
            pressure: clone_f64_vec(&self.pressure)?,
            time: self.time,
            step: self.step,
            divergence: self.divergence,
        })
    }

    /// Restore a [`MhdCheckpoint`] in place without allocating or recompiling the model.
    ///
    /// Fails closed (leaving `self` untouched) if the checkpoint belongs to a different model.
    pub fn restore_checkpoint(
        &mut self,
        checkpoint: &MhdCheckpoint,
    ) -> Result<(), CheckpointError> {
        if checkpoint.model_fingerprint != self.model.fingerprint()
            || checkpoint.velocity.len() != self.velocity.len()
            || checkpoint.pressure.len() != self.pressure.len()
        {
            return Err(CheckpointError);
        }
        self.velocity.copy_from_slice(&checkpoint.velocity);
        self.pressure.copy_from_slice(&checkpoint.pressure);
        self.time = checkpoint.time;
        self.step = checkpoint.step;
        self.divergence = checkpoint.divergence;
        self.load = None;
        Ok(())
    }

    /// Advance one backward-Euler step using the model's default uniform induction.
    pub fn advance(
        &mut self,
        timestep: f64,
        limits: StepLimits,
        budget: &mut StepBudget,
    ) -> Result<OwnedStepReceipt, Error> {
        self.advance_core(timestep, None, limits, None, None, budget)
            .map_err(|e| match e {
                CouplingError::Solve(err) => err,
                CouplingError::Depth(_) | CouplingError::FaceCount { .. } => {
                    unreachable!("no workspace supplied")
                }
            })
    }

    /// Advance one backward-Euler step under an explicit per-step uniform induction `[Bx, By, Bz]` in T.
    pub fn advance_with_induction(
        &mut self,
        timestep: f64,
        induction: [f64; 3],
        limits: StepLimits,
        budget: &mut StepBudget,
    ) -> Result<OwnedStepReceipt, Error> {
        self.advance_core(timestep, Some(induction), limits, None, None, budget)
            .map_err(|e| match e {
                CouplingError::Solve(err) => err,
                CouplingError::Depth(_) | CouplingError::FaceCount { .. } => {
                    unreachable!("no workspace supplied")
                }
            })
    }

    /// Advance one backward-Euler step reusing `mhd`-owned scratch buffers from `workspace`.
    ///
    /// Uses Picard iteration when `workspace` was created with [`QuasiStaticWorkspace::for_model`]
    /// and restarted Anderson mixing when created with [`QuasiStaticWorkspace::with_anderson`].
    pub fn advance_with_workspace(
        &mut self,
        timestep: f64,
        limits: StepLimits,
        workspace: &mut QuasiStaticWorkspace,
        budget: &mut StepBudget,
    ) -> Result<OwnedStepReceipt, CouplingError> {
        workspace.check_size(self.velocity.len())?;
        let (scratch, history) = workspace.split_mut();
        self.advance_core(timestep, None, limits, Some(scratch), history, budget)
    }

    /// Advance one backward-Euler step under an explicit per-step induction `[Bx, By, Bz]` in T,
    /// reusing `mhd`-owned scratch buffers from `workspace`.
    pub fn advance_with_induction_and_workspace(
        &mut self,
        timestep: f64,
        induction: [f64; 3],
        limits: StepLimits,
        workspace: &mut QuasiStaticWorkspace,
        budget: &mut StepBudget,
    ) -> Result<OwnedStepReceipt, CouplingError> {
        workspace.check_size(self.velocity.len())?;
        let (scratch, history) = workspace.split_mut();
        self.advance_core(
            timestep,
            Some(induction),
            limits,
            Some(scratch),
            history,
            budget,
        )
    }

    /// Advance one step with restarted Anderson mixing using the model's default induction.
    pub fn advance_with_anderson(
        &mut self,
        timestep: f64,
        limits: StepLimits,
        workspace: &mut CouplingWorkspace,
        budget: &mut StepBudget,
    ) -> Result<OwnedStepReceipt, CouplingError> {
        workspace.check_size(self.velocity.len())?;
        let (scratch, history) = workspace.split_mut();
        self.advance_core(timestep, None, limits, Some(scratch), Some(history), budget)
    }

    /// Advance one step with restarted Anderson mixing under an explicit per-step induction `[Bx, By, Bz]` in T.
    pub fn advance_with_anderson_with_induction(
        &mut self,
        timestep: f64,
        induction: [f64; 3],
        limits: StepLimits,
        workspace: &mut CouplingWorkspace,
        budget: &mut StepBudget,
    ) -> Result<OwnedStepReceipt, CouplingError> {
        workspace.check_size(self.velocity.len())?;
        let (scratch, history) = workspace.split_mut();
        self.advance_core(
            timestep,
            Some(induction),
            limits,
            Some(scratch),
            Some(history),
            budget,
        )
    }

    #[cfg(any(test, feature = "cert"))]
    /// Advance one step and bind the exact Tier-1 [`MidpointModel`] heat verifier atomically.
    ///
    /// If either the coupled solve or exact `MidpointModel` binding fails, `self` remains
    /// untouched while any billed native Stokes work stays charged to `budget`.
    #[allow(clippy::too_many_arguments)]
    pub fn advance_and_bind_midpoint(
        &mut self,
        timestep: f64,
        induction: Option<[f64; 3]>,
        limits: StepLimits,
        workspace: Option<&mut CouplingWorkspace>,
        current_exponent: i16,
        replay_limits: ReplayLimits,
        budget: &mut StepBudget,
    ) -> Result<(OwnedStepReceipt, MidpointModel), ReplayStepError> {
        self.run_step(timestep, induction, limits, workspace, budget, |receipt| {
            Ok(receipt.midpoint_replay(current_exponent, replay_limits)?)
        })
    }

    fn advance_core(
        &mut self,
        timestep: f64,
        induction: Option<[f64; 3]>,
        limits: StepLimits,
        scratch: Option<&mut StepScratch>,
        history: Option<&mut AndersonHistory>,
        budget: &mut StepBudget,
    ) -> Result<OwnedStepReceipt, CouplingError> {
        self.run_step_with_scratch(
            timestep,
            induction,
            limits,
            scratch,
            history,
            budget,
            |_| Ok(()),
        )
        .map(|(receipt, ())| receipt)
    }

    #[cfg(any(test, feature = "cert"))]
    /// Advance one step and read its borrowed receipt before anything is installed.
    pub(crate) fn run_step<T>(
        &mut self,
        timestep: f64,
        induction: Option<[f64; 3]>,
        limits: StepLimits,
        workspace: Option<&mut CouplingWorkspace>,
        budget: &mut StepBudget,
        bind: impl FnOnce(&StepReceipt<'_>) -> Result<T, ReplayStepError>,
    ) -> Result<(OwnedStepReceipt, T), ReplayStepError> {
        let (scratch, history) = match workspace {
            Some(ws) => {
                ws.check_size(self.velocity.len())?;
                let (s, h) = ws.split_mut();
                (Some(s), Some(h))
            }
            None => (None, None),
        };
        self.run_step_with_scratch(timestep, induction, limits, scratch, history, budget, bind)
    }

    #[allow(clippy::too_many_arguments)]
    fn run_step_with_scratch<T, E: From<CouplingError>>(
        &mut self,
        timestep: f64,
        induction: Option<[f64; 3]>,
        limits: StepLimits,
        scratch: Option<&mut StepScratch>,
        history: Option<&mut AndersonHistory>,
        budget: &mut StepBudget,
        bind: impl FnOnce(&StepReceipt<'_>) -> Result<T, E>,
    ) -> Result<(OwnedStepReceipt, T), E> {
        self.step
            .checked_add(1)
            .ok_or_else(|| CouplingError::Solve(Stokes3Error::Time.into()))?;
        // Run the shared zero-allocation preflight before cloning velocity or allocating transient state.
        let _ = self
            .model
            .preflight_step(
                self.time,
                self.divergence,
                timestep,
                induction,
                limits,
                budget,
            )
            .map_err(CouplingError::Solve)?;
        let vel_copy = clone_f64_vec(&self.velocity).map_err(CouplingError::Solve)?;
        let mut transient = self
            .model
            .state_with_divergence(
                vel_copy,
                self.time,
                self.step,
                self.divergence,
                limits.fluid.divergence,
            )
            .map_err(CouplingError::Solve)?;
        // Losing the load, here or on a refusal, only costs its solve again.
        transient.load = self
            .load
            .take()
            .and_then(|(key, load)| Some((key, self.model.stokes.force(load).ok()?)));
        let imposed = induction.unwrap_or_else(|| self.model.default_induction());
        let receipt = transient
            .advance_inner(timestep, induction, limits, budget, scratch, history)
            .map_err(CouplingError::Solve)?;
        let bound = bind(&receipt)?;
        budget.check_cancellation().map_err(CouplingError::Solve)?;
        let owned_receipt = OwnedStepReceipt::from_borrowed(receipt, imposed);
        self.velocity.copy_from_slice(transient.velocity());
        self.pressure.copy_from_slice(transient.pressure());
        self.time = transient.time();
        self.step = owned_receipt.step;
        self.divergence = owned_receipt.max_divergence;
        self.load = transient
            .load
            .as_ref()
            .and_then(|(key, load)| Some((*key, clone_f64_vec(load.as_slice()).ok()?)));
        Ok((owned_receipt, bound))
    }
}
