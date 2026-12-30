//! Cumulative bounds for a contiguous coupled trajectory.

use num_bigint::BigUint;

use crate::{
    binary64::ExactWordSum,
    hall_ct::{
        HallCtBudget,
        coupled::{
            CoupledHallError, CoupledHallLimits, CoupledHallState, CoupledHallWorkspace,
            CoupledStepReceipt,
        },
    },
};

#[cfg(test)]
mod tests;
mod upper;

/// Absolute bounds from the start of an observed segment to its current endpoint.
/// All three sums use the solver's outward bounds before any reporting roundoff.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DriftBounds {
    start_step: u64,
    end_step: u64,
    mean_flux: f64,
    divergence: f64,
    energy_balance: f64,
}

impl DriftBounds {
    /// Installed step at the start of the segment.
    pub const fn start_step(&self) -> u64 {
        self.start_step
    }

    /// Last installed step. Equals `start_step` for an empty segment.
    pub const fn end_step(&self) -> u64 {
        self.end_step
    }

    /// Change of the mean normal face flux through any Cartesian cut, in Wb per face.
    pub const fn mean_flux(&self) -> f64 {
        self.mean_flux
    }

    /// Change of any cell's signed net outgoing flux, in Wb.
    pub const fn divergence(&self) -> f64 {
        self.divergence
    }

    /// Absolute value of the energy change plus both accumulated losses, in J.
    pub const fn energy_balance(&self) -> f64 {
        self.energy_balance
    }
}

/// A bound exceeds the largest finite binary64 value. The trajectory is unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum DriftOverflow {
    /// The mean normal flux bound overflowed.
    #[error("mean flux drift exceeds the binary64 range")]
    MeanFlux,
    /// Six times the cumulative magnetic residual overflowed.
    #[error("divergence drift exceeds the binary64 range")]
    Divergence,
    /// The sum of the total energy defect bounds overflowed.
    #[error("energy balance bound exceeds the binary64 range")]
    Energy,
}

/// Observe a segment of one live fixed-guide Hall-Alfven run.
///
/// The exclusive borrow keeps receipt order and state identity together.
/// Start at any installed state, including a restart. The bounds cover only
/// subsequent accepted steps. Dropping the observer returns control of the
/// advanced state. Use [`Self::state`] for diagnostics and checkpoints.
///
/// Assuming the native residual enclosures and periodic grid operators,
/// summing the Faraday residual bounds controls the drift of every planar
/// mean. Six times that sum controls the change of each flux divergence.
/// The energy bound uses unrounded physical balances. Recombining rounded
/// receipt columns can give a larger discrepancy. These are conservation
/// bounds, with no implication for solution error or continuum accuracy.
pub struct CoupledTrajectory<'a> {
    state: &'a mut CoupledHallState,
    start_step: u64,
    residual: ExactWordSum,
    defect: ExactWordSum,
}

impl<'a> CoupledTrajectory<'a> {
    /// Begin a segment with zero accumulated drift.
    pub fn new(state: &'a mut CoupledHallState) -> Self {
        Self {
            start_step: state.step(),
            state,
            residual: ExactWordSum::new(),
            defect: ExactWordSum::new(),
        }
    }

    /// Inspect the installed fields or write a checkpoint.
    pub fn state(&self) -> &CoupledHallState {
        self.state
    }

    /// Advance once with the native cancellation and work accounting semantics.
    /// A refusal leaves both the trajectory and its sums unchanged.
    pub fn advance(
        &mut self,
        timestep: f64,
        limits: CoupledHallLimits,
        workspace: &mut CoupledHallWorkspace,
        budget: &mut HallCtBudget,
    ) -> Result<CoupledStepReceipt, CoupledHallError> {
        let receipt = self.state.advance(timestep, limits, workspace, budget)?;
        // The native step counter admits at most u64::MAX finite summands.
        self.residual.add(receipt.max_magnetic_residual());
        self.defect.add(receipt.energy().total_energy_defect());
        Ok(receipt)
    }

    /// Round each exact bound once toward positive infinity.
    /// Reporting uses bounded integer scratch. Accumulation itself does not allocate.
    pub fn bounds(&self) -> Result<DriftBounds, DriftOverflow> {
        let flux = self.residual.clone().into_bigint();
        let energy = self.defect.clone().into_bigint();
        Ok(DriftBounds {
            start_step: self.start_step,
            end_step: self.state.step(),
            mean_flux: ceiling(flux.magnitude()).ok_or(DriftOverflow::MeanFlux)?,
            divergence: ceiling(&(flux.magnitude() * 6u8)).ok_or(DriftOverflow::Divergence)?,
            energy_balance: ceiling(energy.magnitude()).ok_or(DriftOverflow::Energy)?,
        })
    }
}

fn ceiling(units: &BigUint) -> Option<f64> {
    let shift = units.bits().saturating_sub(53);
    let head = u64::try_from(units >> shift).ok()?;
    let tail = units.trailing_zeros().is_some_and(|zeros| zeros < shift);
    upper::encode(shift, head, tail).map(f64::from_bits)
}
