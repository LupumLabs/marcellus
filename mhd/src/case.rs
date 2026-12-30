//! Checked starting points for periodic SI experiments.
//!
//! The convenience grid caps the size of a small run. Larger runs can pass a
//! caller-bounded [`Grid3`] directly. The model, tolerances and credits remain
//! ordinary solver inputs. Refusals never trigger automatic tolerance changes.

use std::num::NonZeroU32;

use crate::{
    Axis3, Error, Grid3, Grid3Error, GridLimits, MhdState, PeriodicMhd3, SolveOptions, StepBudget,
    StepLimits, Stokes3Error, Stokes3Limits,
};

mod presets;
mod scaling;
#[cfg(test)]
mod tests;

pub use presets::{EddyRing, HallWave, Hartmann, PresetError, Reference};

/// Construct a periodic box of at most 64³ cells with lengths in metres.
///
/// Each axis needs at least three cells. Use [`Grid3::new`] with explicit
/// [`GridLimits`] for a different resource ceiling.
pub fn grid(shape: [usize; 3], lengths: [f64; 3]) -> Result<Grid3, Grid3Error> {
    const CELLS: usize = 64 * 64 * 64;
    Grid3::new(
        shape,
        lengths,
        GridLimits {
            cells: CELLS,
            faces: 3 * CELLS,
        },
    )
}

/// Initial absolute tolerances for order-one SI data. Tune the individual
/// limits for other scales. Neither tier guarantees convergence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Precision {
    /// 1e-9 for field residuals and current, 1e-7 for work per density and 1e-6 J for energy.
    Standard,
    /// 1e-12 for field residuals and current, 1e-10 for work per density and 1e-9 J for energy.
    Tight,
}

impl StepLimits {
    /// Allow 40 trials and cap iterations per potential solve at twice the
    /// cell count (clamped to 200..=4096). Workspace uses binary64 slots.
    /// The workspace allowance includes headroom for FFT and exact scratch.
    /// The native solver still checks the actual demand for every solve.
    pub fn for_grid(grid: &Grid3, precision: Precision) -> Result<Self, Stokes3Error> {
        let workspace_values = grid
            .cells()
            .checked_mul(32)
            .and_then(|n| n.checked_add(8192))
            .ok_or(Stokes3Error::StorageOverflow)?;
        let (residual, work_balance, energy_joules) = match precision {
            Precision::Standard => (1e-9, 1e-7, 1e-6),
            Precision::Tight => (1e-12, 1e-10, 1e-9),
        };
        Ok(Self {
            fluid: Stokes3Limits {
                workspace_values,
                momentum: residual,
                divergence: residual,
                velocity_imaginary: residual,
                pressure_imaginary: residual,
                work_balance,
            },
            electric: SolveOptions {
                tolerance_amperes: residual,
                max_iterations: (2 * grid.cells()).clamp(200, 4096),
            },
            coupling_iterations: NonZeroU32::new(40).expect("positive trial count"),
            energy_joules,
        })
    }
}

/// A compiled quasi-static experiment and its editable acceptance policy.
#[derive(Debug)]
pub struct Case {
    model: PeriodicMhd3,
    limits: StepLimits,
}

impl Case {
    /// Constant conductivity in S/m. Density is in kg/m³, kinematic viscosity
    /// in m²/s and imposed induction in T.
    pub fn uniform(
        grid: Grid3,
        density: f64,
        viscosity: f64,
        conductivity: f64,
        induction: [f64; 3],
    ) -> Result<Self, Error> {
        let limits = StepLimits::for_grid(&grid, Precision::Tight)?;
        let sigma = crate::filled(grid.face_count(), conductivity)?;
        let model = PeriodicMhd3::new(grid, density, viscosity, &sigma, induction)?;
        Ok(Self { model, limits })
    }

    /// As [`Self::uniform`], sampling one positive scalar conductivity per
    /// oriented face in native order. Positions are face centres in m.
    /// The normal coordinate of a periodic seam is the domain length.
    pub fn from_fn(
        grid: Grid3,
        density: f64,
        viscosity: f64,
        conductivity: impl FnMut(Axis3, [f64; 3]) -> f64,
        induction: [f64; 3],
    ) -> Result<Self, Error> {
        let limits = StepLimits::for_grid(&grid, Precision::Tight)?;
        let sigma = sample(&grid, conductivity)?;
        let model = PeriodicMhd3::new(grid, density, viscosity, &sigma, induction)?;
        Ok(Self { model, limits })
    }

    /// Geometry, materials and imposed field.
    pub fn model(&self) -> &PeriodicMhd3 {
        &self.model
    }

    /// Take the compiled model for use with an owned state.
    pub fn into_model(self) -> PeriodicMhd3 {
        self.model
    }

    /// Select the velocity transfer and its force transpose before admission.
    #[must_use]
    pub fn with_transverse_transfer(mut self, transfer: crate::TransverseTransfer) -> Self {
        self.model = self.model.with_transverse_transfer(transfer);
        self
    }

    /// Copy the current policy, initially [`Precision::Tight`]. Install edits with [`Self::set_limits`].
    pub fn limits(&self) -> StepLimits {
        self.limits
    }

    /// Replace the policy after checking its numerical ceilings.
    /// Resource ceilings can still refuse a particular step.
    ///
    /// ```
    /// use mhd::case::{Case, grid};
    ///
    /// let mesh = grid([4; 3], [1.0; 3])?;
    /// let mut case = Case::uniform(mesh, 1.0, 0.1, 2.0, [0.0, 1.0, 0.0])?;
    /// let mut limits = case.limits();
    /// limits.energy_joules = 1e-10;
    /// case.set_limits(limits)?;
    /// assert_eq!(case.limits().energy_joules, 1e-10);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn set_limits(&mut self, limits: StepLimits) -> Result<(), Error> {
        limits.validate()?;
        self.limits = limits;
        Ok(())
    }

    /// Admit a spatially constant velocity in m/s at time in s.
    pub fn uniform_state(&self, velocity: [f64; 3], time: f64) -> Result<MhdState<'_>, Error> {
        self.state_from_fn(|axis, _| velocity[axis.index()], time)
    }

    /// Sample the normal component in m/s at each face centre in m, using
    /// the same order and coordinates as [`Self::from_fn`]. Time is in s.
    /// Admission checks the full staggered divergence.
    pub fn state_from_fn(
        &self,
        velocity: impl FnMut(Axis3, [f64; 3]) -> f64,
        time: f64,
    ) -> Result<MhdState<'_>, Error> {
        let values = sample(self.model.grid(), velocity)?;
        self.model.state(values, time, self.limits.fluid.divergence)
    }

    /// Allocate credits for one step under the current trial limit.
    /// For cancellation or a shared ceiling, use [`PeriodicMhd3::step_work_credits`].
    pub fn budget(&self) -> Result<StepBudget, Stokes3Error> {
        self.model
            .step_work_credits(self.limits.coupling_iterations)
            .map(StepBudget::new)
    }
}

fn sample(grid: &Grid3, mut field: impl FnMut(Axis3, [f64; 3]) -> f64) -> Result<Vec<f64>, Error> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(grid.face_count())
        .map_err(|_| Error::Allocation)?;
    for face in grid.faces() {
        let center = grid
            .face_center(face.tail(), face.axis())
            .expect("grid face has a tail cell");
        values.push(field(face.axis(), center));
    }
    Ok(values)
}
